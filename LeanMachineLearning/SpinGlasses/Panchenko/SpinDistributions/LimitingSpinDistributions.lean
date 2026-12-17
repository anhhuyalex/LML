/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFormula
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.CascadeCavityCoordinates
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.RegularizedGhirlandaGuerra
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.SpinStability

/-!
# The limits of the spin distributions of mixed `p`-spin models

The averages of functions of finitely many spins of finitely many replicas are described in the
limit by Ruelle cascades (Panchenko, Section 4.4). Consider a mixed `p`-spin model with two small
perturbations: the Gaussian perturbation with the weight `s N`, which gives the Ghirlanda–Guerra
identities, and the regularizing perturbation with two Poisson numbers of terms of the mean `c N`.
For a suitable choice of the parameters of the first perturbation, every limit of the laws of the
overlaps along a subsequence satisfies the Ghirlanda–Guerra identities. Along the same subsequence
the mean averages of functions of the spins converge, uniformly in the positions of the spins, and
the limits are limits of the averages for the cascades of any sequence that approximates the limit
of the laws of the overlaps: the replicas are leaves `α` sampled from the
weights of the cascade, and the spin `i` at the leaf `α` has the mean
`tanh (g (y i) (labels i of α))`.

In the book the Gaussian perturbation is not a part of the notation. Its parameters depend on `N`,
and the free energy with both perturbations has to be concentrated. These two points are treated in
`SpinStability.lean` and `RegularizedFreeEnergy.lean`.

## Main results

* `SpinGlasses.exists_perturbation_weights`: the weights `s N` and the means `c N` exist.
* `SpinGlasses.exists_strictMono_tendsto_overlapLaw`: the laws of the overlaps converge along a
  subsequence.
* `SpinGlasses.eventually_abs_perturbedMean_mixed_sub_cavityMean_le`: the spins are cavity
  coordinates.
* `SpinGlasses.exists_parameters_forall_tendsto_cascadeSpinMean`: the limits of the spin
  distributions.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 4.2–4.4,
  Theorem 4.2, Eqs. (4.36), (4.37).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Function
open scoped ENNReal NNReal Matrix

namespace SpinGlasses

open scoped CavityPerturbation IsingPerturbation

/-- The law of the overlaps of Ising systems: it is exchangeable and gives mass one to the positive
semidefinite arrays with the diagonal `1`. -/
theorem gram_array_overlapLaw {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → (Fin N → ℤˣ) → ℝ} (hH : ∀ σ, Measurable fun ω => H ω σ)
    (A B : Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ) (c : ℝ≥0) {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = overlapLaw[P, H, A, B; c; fun σ τ => overlap[N, σ, τ]]) :
    (∀ᵐ R ∂Λ, (Matrix.of R).PosSemidef ∧ ∀ l, R l l ∈ ({1} : Set ℝ)) ∧
      ∀ e : ℕ → ℕ, Injective e → Λ.map (fun R l l' => R (e l) (e l')) = Λ := by
  have hp : ∀ ω, IsProbabilityMeasure (perturbedGibbs[H; ω]) := fun ω =>
    isProbabilityMeasure_tilted .of_finite
  exact (annealed_gram_array (measurable_count_tilted _ fun a => measurable_add_regularizing hH a)
    .of_discrete (Matrix.posSemidef_of_const_mul_dotProduct
      (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)) (by positivity)) (measurableSet_singleton _)
    (fun σ => inv_mul_units_dotProduct_self (by simp) (by positivity) σ) hΛ).2

/-- The weights `s N` of the Gaussian perturbation and the means `c N` of the Poisson numbers can be
chosen as in `exists_parameters_forall_tendsto_cascadeSpinMean`, for example `s N = N ^ (1 / 3)` and
`c N = (s N) ^ 2`. -/
theorem exists_perturbation_weights : ∃ (s : ℕ → ℝ) (c : ℕ → ℝ≥0), (∀ N, 0 ≤ s N) ∧
    Tendsto s atTop atTop ∧ Tendsto (fun N : ℕ => ((N : ℝ) + 1) / s N ^ 4) atTop (𝓝 0) ∧
    Tendsto (fun N => s (N + 1) ^ 2 - s N ^ 2) atTop (𝓝 0) ∧ Tendsto c atTop atTop ∧
    Tendsto (fun N => (c (N + 1) : ℝ) - c N) atTop (𝓝 0) := by
  obtain ⟨s, h0, h1, h2, h3⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  exact ⟨s, fun N => ⟨s N ^ 2, sq_nonneg _⟩, h0, h1, h2, h3,
    NNReal.tendsto_coe_atTop.1 ((tendsto_pow_atTop two_ne_zero).comp h1), h3⟩

/-- **Convergent subsequences.** For any sequence of Ising systems, with sizes `φ k → ∞`, the laws
of the overlaps converge along a subsequence. -/
theorem exists_strictMono_tendsto_overlapLaw {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} (hP : ∀ N, 0 < N → IsProbabilityMeasure (P N))
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N σ, Measurable fun ω => H N ω σ)
    (A B : ∀ N, Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ) (c : ℕ → ℝ≥0) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    ∃ (ψ : ℕ → ℕ) (Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)) (Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)),
      StrictMono ψ ∧ Tendsto Λ atTop (𝓝 Λ') ∧ ∀ k, (Λ k : Measure (ℕ → ℕ → ℝ)) =
        overlapLaw[P (φ (ψ k)), H (φ (ψ k)), A (φ (ψ k)), B (φ (ψ k)); c (φ (ψ k));
          fun σ τ => overlap[φ (ψ k), σ, τ]] := by
  obtain ⟨K, hK⟩ := (hφ.eventually_gt_atTop 0).exists_forall_of_atTop
  have h0 := fun k : ℕ => hK (k + K) (by omega)
  have := fun k => hP _ (h0 k)
  let Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ) := fun k =>
    ⟨_, isProbabilityMeasure_overlapLaw (P := P (φ (k + K))) (hH (φ (k + K)))
      (A (φ (k + K))) (B (φ (k + K))) (c (φ (k + K))) fun σ τ => overlap[φ (k + K), σ, τ]⟩
  have h := fun k => gram_array_overlapLaw (h0 k) (hH (φ (k + K))) (A (φ (k + K)))
    (B (φ (k + K))) (c (φ (k + K)))
    (Λ := (Λ k : Measure (ℕ → ℕ → ℝ))) rfl
  obtain ⟨χ, Λ', hχ, hlim, -⟩ := exists_tendsto_exchangeable_arrays
    (Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => {1})
      fun _ => isCompact_singleton) Λ (fun k => (h k).1) fun k e _ => (h k).2 e e.injective
  exact ⟨fun k => χ k + K, Λ ∘ χ, Λ', fun k l hkl => Nat.add_lt_add_right (hχ hkl) K, hlim,
    fun k => rfl⟩

/-- The energy `H N` with the perturbation of the weight `s N` and with the parameters `x N`. -/
local notation "energy[" H ", " s ", " x "; " N "]" =>
  fun ω σ => H N (Prod.fst ω) σ + perturbation[N, s N, x N, σ, Prod.snd ω]

variable {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha0 : a 0 = 0)
  (hs : Summable fun p : ℕ => (p : ℝ) ^ 2 * a p) {s : ℕ → ℝ} {c : ℕ → ℝ≥0} (hs0 : ∀ N, 0 ≤ s N)
  (hss : Tendsto (fun N => s (N + 1) ^ 2 - s N ^ 2) atTop (𝓝 0)) (hcT : Tendsto c atTop atTop)
  (hc : Tendsto (fun N => (c (N + 1) : ℝ) - c N) atTop (𝓝 0)) {Ω : ℕ → Type}
  [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
  (hH : ∀ N, 0 < N → HasGaussianLaw (H N) (P N)) (hHm : ∀ N σ, Measurable fun ω => H N ω σ)
  (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P N = 0)
  (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P N =
    N * ∑' p, a p * overlap[N, σ, τ] ^ p) {ξ' θ : ℝ → ℝ}
  (hξ' : ∀ x, ξ' x = ∑' p : ℕ, p * a p * x ^ (p - 1))
  (hθ : ∀ x, θ x = x * ξ' x - ∑' p, a p * x ^ p)

include ha hs in
private theorem summable_natCast_mul_coeff : Summable fun p : ℕ => (p : ℝ) * a p := by
  refine .of_nonneg_of_le (fun p => mul_nonneg p.cast_nonneg (ha p)) (fun p => ?_) hs
  refine mul_le_mul_of_nonneg_right ?_ (ha p)
  exact_mod_cast Nat.le_self_pow two_ne_zero p

include ha ha0 hs hξ' hθ in
/-- The covariances of the regularizing perturbation are positive semidefinite. -/
private theorem posSemidef_overlapCov (N : ℕ) :
    overlapCov[N, ξ'].PosSemidef ∧ overlapCov[N, θ].PosSemidef := by
  have h := (posSemidef_cavity_covariances ha ha0 (summable_natCast_mul_coeff ha hs) N).2
  simp only [hθ, hξ']
  exact h

include ha ha0 hs hs0 hss hcT hc hH hH0 hHc hξ' hθ in
/-- **The spins are cavity coordinates** in a mixed `p`-spin model with the two perturbations
(Panchenko, proof of Theorem 4.2). -/
theorem eventually_abs_perturbedMean_mixed_sub_cavityMean_le {x : ℕ → ℕ → ℝ}
    (hx : ∀ N q, |x N q| ≤ 2) {m n : ℕ} (hn : 0 < n) (Ψ : (Fin m → Fin n → ℤˣ) → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i : Fin n ↪ Fin N,
      |perturbedMean[(P N).prod tensorField[N], energy[H, s, x; N], overlapCov[N, ξ'],
          overlapCov[N, θ]; c N; fun σ : Fin m → Fin N → ℤˣ => Ψ fun r k => σ r (i k)] -
        cavityMean[(P N).prod tensorField[N], energy[H, s, x; N], overlapCov[N, ξ'],
          overlapCov[N, θ]; n, c N;
          fun σ : Fin m → (Fin N → ℤˣ) × (Fin n → ℤˣ) => Ψ fun r => (σ r).2]| ≤ ε := by
  have hs1 := summable_natCast_mul_coeff ha hs
  have hsa := summable_of_summable_natCast_mul ha hs1
  have hpsd := posSemidef_overlapCov ha ha0 hs hξ' hθ
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_forall_abs_tsum_perturbation_le
  obtain ⟨b, hb⟩ := Finite.exists_le fun e => |Ψ e|
  have hb1 : 0 < |b| + 1 := by positivity
  have hχ0 : Summable fun q : ℕ => ((1 / 2 : ℝ) ^ (q + 1) * 2) ^ 2 := by
    refine (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).congr
      fun q => ?_
    rw [mul_pow, ← pow_mul, mul_comm (q + 1) 2, pow_mul, pow_succ]
    norm_num
    ring
  have hg : ∀ N, 0 < N → _ := fun N hN => hasGaussianLaw_add_perturbation
    (X := fun σ ω => H N ω σ) (b := fun q => s N * (1 / 2 : ℝ) ^ (q + 1)) (y := x N) (hH N hN)
    (hH0 N hN) (((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _)
    (fun q => mul_nonneg (hs0 N) (by positivity)) tensor_dotProduct_tensor
    (inv_mul_units_dotProduct_self (by simp) (by positivity)) (hx N)
  have key := eventually_abs_perturbedMean_comp_sub_cavityMean_le (R := Fin m) (ξ' := ξ') (θ := θ)
    (ξ := fun x => ∑' p, a p * x ^ p)
    (χ := fun N y => ∑' q : ℕ, ((1 / 2) ^ (q + 1) * x N q) ^ 2 * y ^ (q + 1))
    (L := ∑' p : ℕ, (p : ℝ) ^ 2 * a p) (K := L₁) (t := fun N => s N ^ 2) (c := c)
    (P := fun N => (P N).prod tensorField[N]) (H := fun N => energy[H, s, x; N])
    (fun y hy => hξ' y ▸ hasDerivWithinAt_tsum_mul_pow
      (by simpa only [abs_of_nonneg (ha _)] using hs1) hy) hθ
    (fun y hy z hz => by
      rw [hξ', hξ']
      refine abs_tsum_mul_pow_sub_tsum_mul_pow_le hs (fun p => ?_) hs1.abs hy hz
      rw [abs_of_nonneg (mul_nonneg p.cast_nonneg (ha p)), sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le p 1))
        (mul_nonneg p.cast_nonneg (ha p)))
    (fun N => (hL₁ (x N) (hx N)).1) (fun N => (hL₁ (x N) (hx N)).2)
    (fun N => (hpsd N).1) (fun N => (hpsd N).2) (fun N => sq_nonneg _) hss hc hn
    (fun N hN => (hg N hN).1) (fun N hN => (hg N hN).2.1)
    (fun N hN σ τ => ((hg N hN).2.2 σ τ).trans ?_)
    (fun N => posSemidef_tsum_mul_overlap_pow ha hsa id N)
    (fun N => posSemidef_add_mul_tsum_overlap_div ha hsa N (Nat.cast_pos.2 hn))
    (fun M N => posSemidef_tsum_mul_overlap_pow (fun q => sq_nonneg _)
      (.of_nonneg_of_le (fun q => sq_nonneg _) (fun q => ?_) hχ0) _ N) hcT
    (div_pos hε hb1)
  · filter_upwards [key] with N hN i
    have h := hN i (fun e => (|b| + 1)⁻¹ * Ψ e) fun e => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hb1), inv_mul_le_one₀ hb1]
      linarith [hb e, le_abs_self b]
    simp only [integral_const_mul] at h
    rwa [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hb1), inv_mul_le_iff₀ hb1,
      mul_div_cancel₀ _ hb1.ne'] at h
  · rw [hHc N hN, ← tsum_mul_left (a := s N ^ 2)]
    exact congrArg _ (tsum_congr fun q => by ring)
  · exact sq_le_sq' (by nlinarith [abs_le.1 (hx M q), pow_pos (one_half_pos (α := ℝ)) (q + 1)])
      (by nlinarith [abs_le.1 (hx M q), pow_pos (one_half_pos (α := ℝ)) (q + 1)])

include ha ha0 hs hs0 hss hcT hc hH hHm hH0 hHc hξ' hθ in
/-- **The limits of the spin distributions are described by cascades** (Panchenko, Section 4.4,
Eq. (4.37)). Consider a mixed `p`-spin model with `ξ(x) = ∑ₚ a p x^p`, `∑ p² a p < ∞`, with the
Gaussian perturbation of the weight `s N` and the regularizing perturbation of the mean `c N`. There
are parameters `x N` of the Gaussian perturbation, with values in `[1, 2]`, with the following
property. Let the laws of the overlaps converge to `Λ'` along a sequence of sizes `φ k → ∞`. Then:

* `Λ'` satisfies the Ghirlanda–Guerra identities, so it is a limit of the laws of the overlaps of
  Ruelle cascades (`exists_tendsto_cascade_overlapLaw`);
* let `Γ k` be any sequence of laws of the overlaps of cascades, with the parameters `ζ k`, `q k`,
  that converges to `Λ'`. There are measurable functions `g k` such that, for every function `Ψ` of
  `n` spins of `m` replicas, the mean averages of `Ψ` converge along the sequence, uniformly in the
  choice of the `n` spins, to the limit of the averages `cascadeSpinMean[r k, ζ k, g k; n, Ψ]` for
  the cascades. The functions `g k` do not depend on `m`, `n` and `Ψ`. -/
theorem exists_parameters_forall_tendsto_cascadeSpinMean (hst : Tendsto s atTop atTop)
    (hNs : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / s N ^ 4) atTop (𝓝 0)) :
    ∃ x : ℕ → ℕ → ℝ, (∀ N q, x N q ∈ Icc 1 2) ∧
      ∀ {φ : ℕ → ℕ} {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, Tendsto φ atTop atTop → Tendsto Λ atTop (𝓝 Λ') →
        (∀ᶠ k in atTop, (Λ k : Measure (ℕ → ℕ → ℝ)) = overlapLaw[(P (φ k)).prod tensorField[φ k],
          energy[H, s, x; φ k], overlapCov[φ k, ξ'], overlapCov[φ k, θ]; c (φ k);
            fun σ τ => overlap[φ k, σ, τ]]) →
        IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) ∧
        ∀ {Γ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)} {r : ℕ → ℕ} {ζ q : ℕ → ℕ → ℝ},
          Tendsto Γ atTop (𝓝 Λ') →
          (∀ k, IsGhirlandaGuerraOverlapLaw 1 (Γ k : Measure (ℕ → ℕ → ℝ)) ∧
            (∀ p < r k, 0 < ζ k p) ∧ (∀ p < r k, ζ k p < 1) ∧ StrictMonoOn (ζ k) (Iio (r k)) ∧
            MonotoneOn (q k) (Iic (r k)) ∧ q k 0 = 0 ∧ q k (r k) = 1 ∧
            ((Γ k : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
              Measure.sum (fun p : Fin (r k + 1) => ENNReal.ofReal
                ((if p.val < r k then ζ k p.val else 1) -
                  (if p.val = 0 then 0 else ζ k (p.val - 1))) • Measure.dirac (q k p))) →
          ∃ g : ∀ k, ℝ → (Fin (r k) → unitInterval) → ℝ, (∀ k, Measurable (uncurry (g k))) ∧
          ∀ (m n : ℕ), 0 < n → ∀ Ψ : (Fin m → Fin n → ℤˣ) → ℝ, ∃ L : ℝ,
            Tendsto (fun k => cascadeSpinMean[r k, ζ k, g k; n, Ψ]) atTop (𝓝 L) ∧
            ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin n ↪ Fin (φ k),
              |perturbedMean[(P (φ k)).prod tensorField[φ k], energy[H, s, x; φ k],
                overlapCov[φ k, ξ'], overlapCov[φ k, θ]; c (φ k);
                fun σ : Fin m → Fin (φ k) → ℤˣ => Ψ fun l j => σ l (i j)] - L| ≤ ε := by
  have hs1 := summable_natCast_mul_coeff ha hs
  have hsa := summable_of_summable_natCast_mul ha hs1
  have hpsd := posSemidef_overlapCov ha ha0 hs hξ' hθ
  have hξc : ContinuousOn ξ' (Icc (-1) 1) := by
    rw [funext hξ']
    exact continuousOn_tsum_mul_pow hs1.abs _
  have hθc : ContinuousOn θ (Icc (-1) 1) := by
    rw [funext hθ]
    exact (continuousOn_id.mul hξc).sub (continuousOn_tsum_mul_pow hsa.abs fun p => p)
  obtain ⟨a₀, ha₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hξc
  obtain ⟨b₀, hb₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hθc
  have hNs' : Tendsto (fun N : ℕ => (N : ℝ) / s N ^ 4) atTop (𝓝 0) :=
    squeeze_zero (fun N => by positivity) (fun N => by gcongr; linarith) hNs
  have hcs : Tendsto (fun N => (c N : ℝ) / s N ^ 4) atTop (𝓝 0) := by
    have h := (Tendsto.div_natCast_of_tendsto_sub (u := fun N => (c N : ℝ)) hc).mul hNs'
    rw [zero_mul] at h
    refine h.congr' ((eventually_ne_atTop 0).mono fun N hN => ?_)
    rw [mul_comm, div_mul_div_cancel₀' (Nat.cast_ne_zero.2 hN)]
  have hVs : Tendsto (fun N : ℕ => (N * ∑' p, a p) / s N ^ 4) atTop (𝓝 0) := by
    simpa only [zero_mul, div_mul_eq_mul_div] using hNs'.mul_const (∑' p, a p)
  obtain ⟨x, hx, hGG⟩ := exists_parameters_forall_ghirlandaGuerra_overlapLaw_ising
    (V := fun N => N * ∑' p, a p) hH hHm hH0 (fun N hN σ => by
      simp only [sq]
      rw [hHc N hN, inv_mul_units_dotProduct_self (by simp) (by positivity)]
      simp) (fun N => (hpsd N).1)
    (fun N => (hpsd N).2) (fun N σ τ => ha₀ _ (overlap_mem_Icc σ τ))
    (fun N σ τ => hb₀ _ (overlap_mem_Icc σ τ)) hst hVs hcs
  have hx2 : ∀ N q, |x N q| ≤ 2 := fun N q => abs_le.2 ⟨by linarith [(hx N q).1], (hx N q).2⟩
  refine ⟨x, hx, fun {φ Λ Λ'} hφ hΛ' hΛ => ?_⟩
  have hEm : ∀ N σ, Measurable fun ω : Ω N × ∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ =>
      energy[H, s, x; N] ω σ := fun N σ =>
    ((hHm N σ).comp measurable_fst).add ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hsym := exchangeable_array_of_tendsto (Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ)
    (B := fun _ : ℕ => {1}) fun _ => isCompact_singleton) hΛ' (by
      filter_upwards [hΛ, hφ.eventually_gt_atTop 0] with k hk hk0
      have := (hH _ hk0).isProbabilityMeasure
      have h := gram_array_overlapLaw hk0 (hEm (φ k)) _ _ _ hk
      exact ⟨h.1, fun e _ => h.2 e e.injective⟩)
  have hΛg : IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) :=
    ⟨hGG hφ hΛ' hΛ, fun e _ => hsym.2 e e.injective, hsym.1.mono fun _ h => h.1,
      hsym.1.mono fun _ h => h.2⟩
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_continuousMap_cavityMean_eq_cascadeSpinMean hξc
    (fun y hy z hz hyz => by
      rw [hξ', hξ']
      exact (mul_sub_le_of_subgradient (fun x hx y hy => tsum_mul_pow_add_mul_sub_le ha hs1
        (x := x) (y := y) hx hy) (a := y) (b := z) hy hz hyz).1)
    (by rw [hξ']
        exact tsum_nonneg fun p => mul_nonneg (mul_nonneg p.cast_nonneg (ha p)) (by positivity))
  refine ⟨hΛg, fun {Γ r ζ q} hΓ h => ?_⟩
  choose hΓg hζ0 hζ1 hmono hq hq0 hqr h01 using h
  choose g hg hgΦ using fun k => hΦc (hζ0 k) (hζ1 k) (hmono k) (hq k) (hq0 k) (hqr k)
  refine ⟨g, hg, fun m n hn Ψ => ⟨Φ m n Ψ Λ', ?_, fun ε hε => ?_⟩⟩
  · exact (((Φ m n Ψ).continuous.tendsto Λ').comp hΓ).congr fun k =>
      hgΦ k (Γ k) (hΓg k) (h01 k) m n Ψ
  · filter_upwards [hφ.eventually (eventually_abs_perturbedMean_mixed_sub_cavityMean_le ha ha0 hs
      hs0 hss hcT hc hH hH0 hHc hξ' hθ hx2 hn Ψ (half_pos hε)), hΛ, hφ.eventually_gt_atTop 0,
      Metric.tendsto_nhds.1 (((Φ m n Ψ).continuous.tendsto Λ').comp hΛ') _ (half_pos hε)]
      with k h1 hk hk0 h2 i
    have := (hH _ hk0).isProbabilityMeasure
    have e := hΦ m n Ψ (Fin (φ k) → ℤˣ) (fun σ τ => overlap[φ k, σ, τ]) overlap_mem_Icc _ _
      (hpsd (φ k)).1 (hpsd (φ k)).2 (fun _ _ => rfl) _ ((P (φ k)).prod tensorField[φ k])
      (energy[H, s, x; φ k]) (hEm (φ k)) (c (φ k)) (Λ k) hk
    rw [comp_apply, Real.dist_eq, e] at h2
    linarith [abs_sub_le (perturbedMean[(P (φ k)).prod tensorField[φ k], energy[H, s, x; φ k],
      overlapCov[φ k, ξ'], overlapCov[φ k, θ]; c (φ k);
        fun σ : Fin m → Fin (φ k) → ℤˣ => Ψ fun l j => σ l (i j)])
      (cavityMean[(P (φ k)).prod tensorField[φ k], energy[H, s, x; φ k], overlapCov[φ k, ξ'],
        overlapCov[φ k, θ]; n, c (φ k);
          fun σ : Fin m → (Fin (φ k) → ℤˣ) × (Fin n → ℤˣ) => Ψ fun r => (σ r).2])
      (Φ m n Ψ Λ'), h1 i, h2.le]

end SpinGlasses

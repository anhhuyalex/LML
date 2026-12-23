/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ComparisonMinimizerDerivatives
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# The upper bound for the Ising perceptron (Proposition 5.1)

This file assembles the enriched affine comparison argument of OpenAI Section 5 to prove the upper
bound on the mean free energy per spin of the Ising random perceptron. Each pattern may have its own
random activation function: it consists of a type `θ_j` with the law `ν` and an independent Gaussian
vector `g_j`, and `f` is a jointly measurable bounded family of activation functions. For every
`α ≥ 0`, and every sequence of pattern counts `M N` with `M N / N → α`,

`limsup_{N → ∞} N⁻¹ 𝔼 log (2⁻ᴺ ∑_σ exp (∑_{j < M N} f θ_j (N⁻¹/² σ · g_j)))` is at most
`randomPerceptronParisiValue ν f α`.

The comparison argument itself uses only that the patterns are independent with the same law on an
arbitrary space and have bounded energies. The Gaussian vectors are used once, in the limit of the
mean free energy of one fresh pattern. One activation function is the case of one type. The
first-order conditions at a fixed number of spins are in `ComparisonMinimizerDerivatives.lean`.

## Main results

* `SpinGlasses.exists_perturbation_isQuantilePath_limit_of_isMinOn`: perturbations of vanishing cost
  for which every weak limit of the overlap laws at the minimizers has a Ghirlanda–Guerra spin
  overlap law and tail integrals given by its quantile path.
* `SpinGlasses.nonpos_of_isMinOn_typedEnergy_of_tendsto`: a positive slack `δ` contradicts the
  first-order conditions (5.7) and (5.8) in the limit.
* `SpinGlasses.eventually_integral_isingPatternFreeEnergy_le_stepPath`: for every step path `q`
  with `q k < 1` and finite entropy, `N⁻¹ 𝔼 F_N ≤ α ∫ θ, V_{f θ}(q) ∂ν + S_I(q) + η` eventually.
* `SpinGlasses.eventually_integral_isingPatternFreeEnergy_le`,
  `SpinGlasses.limsup_integral_isingPatternFreeEnergy_le`: the upper bound for patterns with random
  activation functions.
* `SpinGlasses.eventually_integral_perceptronFreeEnergy_le`,
  `SpinGlasses.limsup_integral_perceptronFreeEnergy_le`: Proposition 5.1, for one activation
  function.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5, Proposition 5.1,
  Lemmas 5.3–5.6, (5.1), (5.7)–(5.9), (5.11), (5.20)–(5.21).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology Set Asymptotics
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

section UpperBound

/-- Under the image of any law of samples, every entry of the overlap array of the enriched model
has a spin overlap in `[-1, 1]` and a leaf overlap on the grid `{(k + 1) / (r + 1) : k ≤ r}`. -/
theorem ae_map_enrichedOverlapArray_mem {r N : ℕ} {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] (Q : Measure (ℕ → (Fin N → ℤˣ) × L)) (l l' : ℕ) :
    ∀ᵐ B ∂Q.map enrichedOverlapArray[N, r], |(B l l').1| ≤ 1 ∧
      (B l l').2 ∈ Set.range fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ℝ) / (r + 1) :=
  ae_map_enrichedOverlapArray_mem_of_forall Q
    (P := {z | |z.1| ≤ 1 ∧ z.2 ∈ Set.range fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ℝ) / (r + 1)})
    ((measurableSet_le (f := fun z : ℝ × ℝ => |z.1|) (by fun_prop) measurable_const).inter
      ((Set.finite_range _).isClosed.measurableSet.preimage measurable_snd))
    (fun x y => ⟨(abs_enrichedOverlap_le_one x y).1, Fin.prefixOverlap x.2.val y.2.val,
      by push_cast; rfl⟩) l l'

/-- **The comparison functional has a minimizer** on the compact box `comparisonBox[r, m, α, H]`.
For `N = 0` the functional is an explicit affine function of the parameters. -/
theorem exists_isMinOn_cascadeComparisonFunctional {r N m : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) :
    ∃ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x := by
  refine exists_isMinOn_enriched_box hα hH ?_
  rcases eq_or_ne N 0 with rfl | hN
  · have heq : cascadeComparisonFunctional (N := 0) ρ ζ L f b q S_q V_q δ enum pen = fun x =>
        -(2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
          (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
            q i * x.2.1 i + S_q + x.1 * (V_q + δ) + ∑ j, pen j * (x.2.2 j - 3 / 2) ^ 2 := by
      funext x; simp [cascadeComparisonFunctional]
    rw [heq]
    exact Continuous.continuousOn (by fun_prop)
  · exact continuousOn_cascadeComparisonFunctional hN hζ0 hζ1 hmono hf hC hb hb0 q S_q V_q δ enum
      pen

/-- **The perturbation has vanishing cost per spin**: if `∑ₚ b_N(p)² ≤ c a_N²` and
`a_N² / N → 0`, then `N⁻¹ (1 + 2 ∑ₚ b_N(p)²) → 0`. -/
theorem tendsto_inv_mul_one_add_two_mul_tsum_sq {ι : Type*} {a : ℕ → ℝ} {b : ℕ → ι → ℝ} {c : ℝ}
    (hb : ∀ N, ∑' p, b N p ^ 2 ≤ c * a N ^ 2)
    (ha : Tendsto (fun N : ℕ => a N ^ 2 / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ + 2 * c * (a N ^ 2 / N)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
      (ha.const_mul (2 * c))
  refine squeeze_zero (fun N => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) ?_) (fun N => ?_) h0
  · linarith [(tsum_nonneg fun p => sq_nonneg (b N p) : 0 ≤ ∑' p, b N p ^ 2)]
  · calc (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2) ≤ (N : ℝ)⁻¹ * (1 + 2 * (c * a N ^ 2)) := by
          gcongr; exact hb N
      _ = (N : ℝ)⁻¹ + 2 * c * (a N ^ 2 / N) := by ring

/-- **The error of a Poisson number of patterns vanishes**: if `M N / N → α`, then
`C (√α / √N + |α - M N / N|) → 0`. -/
theorem tendsto_mul_sqrt_div_sqrt_add_abs_sub {α : ℝ} {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (C : ℝ) :
    Tendsto (fun N : ℕ => C * (√α / √N + |α - (M N : ℝ) / N|)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => √α / √(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (h1.add ((tendsto_const_nhds (x := α)).sub hM).abs).const_mul C

/-- **The perturbation and the overlap limits at the minimizers** (OpenAI, Lemma 5.5 with the
parameters of the proof of Proposition 5.1). There are perturbation strengths, penalties and leaf
sets, of vanishing cost per spin, with the following property. If `x N` minimizes the comparison
functional for every `N`, then every weak limit `Γ` of the overlap laws at the minimizers has spin
overlaps with a Ghirlanda–Guerra law, and the integrals of its spin overlap over the events
`{T₀₁ ≥ (j + 1) / (r + 1)}` are the tail integrals of the quantile path of the spin overlap. -/
theorem exists_perturbation_isQuantilePath_limit_of_isMinOn {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {𝒳 : ℕ → Type*} [∀ N, MeasurableSpace (𝒳 N)] {ρ : ∀ N, Measure (𝒳 N)}
    [∀ N, IsProbabilityMeasure (ρ N)] {f : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ}
    (hf : ∀ N σ, Measurable (f N σ)) {C : ℝ≥0} (hC : ∀ N σ y, |f N σ y| ≤ C)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ α H : ℝ) :
    ∃ (b : ℕ → ℕ × ℕ → ℝ) (enum : ∀ N, Fin N ↪ ℕ × ℕ) (pen : ∀ N, Fin N → ℝ)
      (L : ℕ → Finset (Fin r → ℕ)), (∀ N, Summable (b N)) ∧ (∀ N p, 0 ≤ b N p) ∧
      (∀ N j, 0 ≤ pen N j) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2)) atTop (𝓝 0) ∧
      (∀ N, (fun _ : Fin r => (0 : ℕ)) ∈ L N) ∧
      (∀ N ≠ 0, ∫ u_c, -Real.log (∑ β ∈ L N, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) ≤ 1) ∧
      ∀ x : ∀ N, ℝ × (Fin (r + 1) → ℝ) × (Fin N → ℝ),
      (∀ N, x N ∈ comparisonBox[r, N, α, H]) →
      (∀ N, IsMinOn (cascadeComparisonFunctional (ρ N) ζ (L N) (f N) (b N) q S_q V_q δ (enum N)
        (pen N)) comparisonBox[r, N, α, H] (x N)) →
      ∀ μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (∀ N, (μ N : Measure (ℕ → ℕ → ℝ × ℝ)) =
        cascadeOverlapLaw[N, r, ρ N, ζ; f N, L N, b N;
          (x N).1, (x N).2.1, extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ)]) →
      ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ Γ, Tendsto μ l (𝓝 Γ) →
        IsGhirlandaGuerraOverlapLaw 1
          ((Γ : Measure (ℕ → ℕ → ℝ × ℝ)).map fun B l l' => (B l l').1) ∧
        ∃ p, IsQuantilePath ((Γ : Measure (ℕ → ℕ → ℝ × ℝ)).map fun B l l' => (B l l').1) p ∧
          ∀ j ≤ r + 1, ∫ B : ℕ → ℕ → ℝ × ℝ,
            (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂Γ =
              ∫ u in cascadePartition[r, ζ] j..1, p u := by
  let a : ℕ → ℝ := fun N => √N * (N : ℝ) ^ (-(1 / 16 : ℝ))
  let b : ℕ → ℕ × ℕ → ℝ := fun N p =>
    if Nat.pair p.1 p.2 ∈ Finset.Icc 1 N then a N * (1 / 2) ^ Nat.pair p.1 p.2 else 0
  let enum : ∀ N, Fin N ↪ ℕ × ℕ := fun N =>
    ⟨fun i => Nat.unpair (i.val + 1), fun i j hij =>
      Fin.ext (by have := congrArg (fun p => Nat.pair p.1 p.2) hij; simpa using this)⟩
  obtain ⟨hs, ha2, has, hsa⟩ := tendsto_rpow_perturbation_scaling
    (γ := 1 / 16) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L, hL, hGG⟩ := exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn_dyadic
    hζ0 hζ1 hmono hf hC (ρ := ρ) (a := a) (b := b) (fun _ _ => rfl)
    (pen := fun _ p => (1 / 2) ^ Nat.pair p.1 p.2) (fun _ _ => rfl) enum (fun _ _ => rfl)
    (fun _ => by positivity)
    ((eventually_gt_atTop 0).mono fun N hN => by
      have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity)
    ((eventually_gt_atTop 0).mono fun N hN => by
      have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity)
    hs ha2 has hsa (fun _ => q) (fun _ => S_q) (fun _ => V_q) (fun _ => δ) α H
  have hb N : Summable (b N) ∧ ∑' p, b N p ^ 2 ≤ 4 / 3 * a N ^ 2 :=
    summable_and_tsum_sq_le_of_abs_le_pow_pair
      (abs_le_of_eq_ite_pow_pair (by positivity) fun _ => rfl)
  refine ⟨b, enum, fun N j => (1 / 2) ^ Nat.pair (enum N j).1 (enum N j).2, L, fun N => (hb N).1,
    fun N p => by simp only [b]; split_ifs <;> positivity, fun _ _ => by positivity,
    tendsto_inv_mul_one_add_two_mul_tsum_sq (fun N => (hb N).2) ha2, fun N => (hL N).1,
    fun N => (hL N).2, fun x hx hmin μ hμ l _ hl Γ hΓ => ?_⟩
  obtain ⟨hgg, hT, hexch, hpsd⟩ := hGG x hx hmin μ hμ l hl Γ hΓ
  exact ⟨isGhirlandaGuerraOverlapLaw_map_fst hgg hexch
      (hpsd.mono fun B h => ⟨h.1, fun l => (h.2.2 l).1⟩),
    exists_isQuantilePath_integral_spin_mul_indicator_eq hζ0 hζ1 hmono hgg hT hexch hpsd⟩

section MinimizerLimits

/-! ### The two limits along a sequence of minimizers

Along any filter, let `x i` minimize the comparison functional with `N i ≠ 0` spins on the box,
and let the laws `μ i` of the overlap arrays at the minimizers converge weakly to `ν`. Passing
(5.7) and (5.8) to the limit gives the two inequalities that contradict each other in the proof of
Proposition 5.1. -/

variable {ι : Type*} {l : Filter ι} {r : ℕ} {N m : ι → ℕ} {ζ : ℕ → ℝ}
  {L : ι → Finset (Fin r → ℕ)} [∀ i, Nonempty (L i)] {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)]
  {ρ : ∀ i, Measure (𝒳 i)} [∀ i, IsProbabilityMeasure (ρ i)]
  {f : ∀ i, (Fin (N i) → ℤˣ) → 𝒳 i → ℝ} {C : ℝ≥0}
  {b : ι → ℕ × ℕ → ℝ} {q : Fin (r + 1) → ℝ} {S_q V_q δ : ℝ} {enum : ∀ i, Fin (m i) ↪ ℕ × ℕ}
  {pen : ∀ i, Fin (m i) → ℝ} {α H : ℝ} {x : ∀ i, ℝ × (Fin (r + 1) → ℝ) × (Fin (m i) → ℝ)}
  {μ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} {ν : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
  {p : ℝ → ℝ}

variable (hN : ∀ i, N i ≠ 0) (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  (hmono : StrictMonoOn ζ (Set.Iio r)) (hf : ∀ i σ, Measurable (f i σ))
  (hC : ∀ i σ y, |f i σ y| ≤ C)
  (hb : ∀ i, Summable (b i)) (hb0 : ∀ i p, 0 ≤ b i p)
  (hx : ∀ i, x i ∈ comparisonBox[r, m i, α, H])
  (hmin : ∀ i, IsMinOn (cascadeComparisonFunctional (N := N i) (ρ i) ζ (L i) (f i) (b i) q S_q V_q δ
    (enum i) (pen i)) comparisonBox[r, m i, α, H] (x i))
  (hμ : ∀ i, (μ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
    cascadeOverlapLaw[N i, r, ρ i, ζ; f i, L i, b i;
      (x i).1, (x i).2.1, extend (enum i) (x i).2.2 fun _ => (3 / 2 : ℝ)])
  (hlim : Tendsto μ l (𝓝 ν))
include hN hζ0 hζ1 hmono hf hC hb hb0 hx hmin hμ hlim

/-- **(5.7) in the limit gives the tail order** (OpenAI, (5.20)). If `h_r < H` eventually at the
minimizers and the tail integrals of the limit `ν` are those of a path `p` (the identity of Lemma
5.5), then the tail integrals of the step path `q` at the nodes of its partition are at most those
of `p`. -/
theorem integral_stepPath_le_of_isMinOn_tendsto (q0 : 0 ≤ q 0) (hqm : Monotone q)
    (hH : ∀ᶠ i in l, (x i).2.1 (Fin.last r) < H) [l.NeBot]
    (htail : ∀ j ≤ r + 1, ∫ B : ℕ → ℕ → ℝ × ℝ,
      (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂ν =
        ∫ u in cascadePartition[r, ζ] j..1, p u) (j : ℕ) (hj : j ≤ r + 1) :
    ∫ u in cascadePartition[r, ζ] j..1,
      stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q) u ≤
        ∫ u in cascadePartition[r, ζ] j..1, p u := by
  rcases hj.eq_or_lt with rfl | hjlt
  · simp
  let jf : Fin (r + 1) := ⟨j, hjlt⟩
  let Sfin : Finset ℝ := univ.image fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ)
  have hconv := (ProbabilityMeasure.tendsto_integral_mul_comp_of_ae_mem_finset hlim
    (g₁ := fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).1) (by fun_prop) (K := 1)
    (.of_forall fun i => by
      simpa [hμ i] using (ae_map_enrichedOverlapArray_mem _ 0 1).mono fun _ h => h.1)
    (g₂ := fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).2) (by fun_prop) (S := Sfin)
    (.of_forall fun i => by
      simpa [hμ i, Sfin] using (ae_map_enrichedOverlapArray_mem _ 0 1).mono fun _ h => h.2)
    (fun y => if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ y then 1 else 0)).2
  have hle_lim := ge_of_tendsto hconv (hH.mono fun i hi =>
    sum_tail_le_integral_overlap_of_isMinOn (hN i) hζ0 hζ1 hmono (hf i) (hC i) (hb i) (hb0 i) q S_q
      V_q δ (enum i) (pen i) (hx i) (hmin i) hi jf (hμ i))
  rw [← integral_stepPath_extendFieldPath_eq_sum hζ0 hζ1 hmono q0 hqm jf] at hle_lim
  exact hle_lim.trans_eq (htail j hj)

omit hμ hlim in
/-- **(5.8) in the limit gives `V_q + δ ≤ V(p)`** (OpenAI, end of the proof of Proposition 5.1,
with Lemma 4.8). Let `V(p)` be the limit of the mean free energy of one fresh pattern along the
minimizers. If `t > 0` eventually at the minimizers, then `V_q + δ ≤ V(p)`. -/
theorem le_of_isMinOn_of_tendsto_freshPattern (ht : ∀ᶠ i in l, 0 < (x i).1) [l.NeBot] {V : ℝ}
    (hV : Tendsto (fun i => ∫ a, ∫ z, Real.log (∫ σ, Real.exp (f i σ.1 z)
      ∂enrichedGibbs[N i, f i, truncatedCascadeWeight (L i) a.1, (x i).2.1, b i,
        extend (enum i) (x i).2.2 fun _ => (3 / 2 : ℝ), a.2.1, a.2.2]) ∂ρ i
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N i * (x i).1).toNNReal).prod
        enrichedLaw[N i, L i, ρ i]))) l (𝓝 V)) : V_q + δ ≤ V :=
  ge_of_tendsto hV (ht.mono fun i hi =>
    le_freshPattern_of_isMinOn_t (hN i) hζ0 hζ1 hmono (hf i) (hC i) (hb i) (hb0 i) q S_q V_q δ
      (enum i) (pen i) (hx i) (hmin i) hi)

end MinimizerLimits

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- **The interior minimizers contradict a positive slack `δ`** (OpenAI, end of the proof of
Proposition 5.1). Along a filter, let `x i` minimize the comparison functional of the step path `q`
with the slack `δ`, away from the faces `t = 0` and `h_r = H`. If the overlap laws at the minimizers
converge weakly to a law with the quantile path `p`, and the tail integrals of `p` are given by
Lemma 5.5, then `V(p) ≤ V(q)` by (5.7) and `V(q) + δ ≤ V(p)` by (5.8), hence `δ ≤ 0`. -/
theorem nonpos_of_isMinOn_typedEnergy_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {r : ℕ} {N m : ι → ℕ} (hN : ∀ i, N i ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : ι → Finset (Fin r → ℕ)} [∀ i, Nonempty (L i)] {f : Θ → ℝ → ℝ}
    (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {b : ι → ℕ × ℕ → ℝ}
    (hb : ∀ i, Summable (b i)) (hb0 : ∀ i p, 0 ≤ b i p) {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0)
    (hqm : Monotone q) (hql : q (Fin.last r) ≤ 1) {S_q δ α H : ℝ} {enum : ∀ i, Fin (m i) ↪ ℕ × ℕ}
    {pen : ∀ i, Fin (m i) → ℝ} {x : ∀ i, ℝ × (Fin (r + 1) → ℝ) × (Fin (m i) → ℝ)}
    (hx : ∀ i, x i ∈ comparisonBox[r, m i, α, H])
    (hmin : ∀ i, IsMinOn (cascadeComparisonFunctional typedPatternLaw[ν, N i] ζ (L i)
      typedEnergy[N i, f] (b i) q S_q
      (∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν) δ
      (enum i) (pen i)) comparisonBox[r, m i, α, H] (x i))
    (hint : ∀ᶠ i in l, 0 < (x i).1 ∧ (x i).2.1 (Fin.last r) < H)
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hμ : ∀ i, (μ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
      cascadeOverlapLaw[N i, r, typedPatternLaw[ν, N i], ζ; typedEnergy[N i, f], L i, b i;
        (x i).1, (x i).2.1, extend (enum i) (x i).2.2 fun _ => (3 / 2 : ℝ)])
    (hlim : Tendsto μ l (𝓝 Γ))
    (hgg : IsGhirlandaGuerraOverlapLaw 1
      ((Γ : Measure (ℕ → ℕ → ℝ × ℝ)).map fun B l l' => (B l l').1))
    {p : ℝ → ℝ} (hp : IsQuantilePath ((Γ : Measure (ℕ → ℕ → ℝ × ℝ)).map fun B l l' => (B l l').1) p)
    (htail : ∀ j ≤ r + 1, ∫ B : ℕ → ℕ → ℝ × ℝ,
      (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂Γ =
        ∫ u in cascadePartition[r, ζ] j..1, p u) : δ ≤ 0 := by
  have hU i (σ : Fin (N i) → ℤˣ) := measurable_typedEnergy hf σ
  have hUC i (σ : Fin (N i) → ℤˣ) (y : Θ × (Fin (N i) → ℝ)) : |typedEnergy[N i, f] σ y| ≤ C :=
    hC _ _
  have hle := integral_monotonePathRecursion_le_of_forall_node hf hC (ν := ν)
    (isStepPath_extendFieldPath hζ0 hζ1 hmono q0 hqm)
    (by simpa [Fin.last] using (extendFieldPath_succ q (Fin.last r)).trans_le hql)
    hp.isMonotonePath (integral_stepPath_le_of_isMinOn_tendsto hN hζ0 hζ1 hmono hU hUC hb hb0 hx
      hmin hμ hlim q0 hqm (hint.mono fun _ hk => hk.2) htail)
  have hfresh := tendsto_integral_log_integral_exp_typedField_comp (ν := ν) hN hf hC
    (hG := fun i => measurable_enrichedGibbs_uncurry (hU i)
      (measurable_truncatedCascadeWeight (L i)) (x i).2.1 (b i)
      (extend (enum i) (x i).2.2 fun _ => (3 / 2 : ℝ))) (fun _ => Prod.fst)
    (Λ := fun i => (μ i).map fun B l l' => (B l l').1)
    (fun i => by
      change (μ i : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun B l l' => (B l l').1) = _
      rw [hμ, Measure.map_map (by fun_prop) measurable_enrichedOverlapArray]
      rfl)
    (((ProbabilityMeasure.continuous_map (by fun_prop :
      Continuous fun (B : ℕ → ℕ → ℝ × ℝ) l l' => (B l l').1)).tendsto Γ).comp hlim) hgg hp
  linarith [le_of_isMinOn_of_tendsto_freshPattern hN hζ0 hζ1 hmono hU hUC hb hb0 hx hmin
    (hint.mono fun _ hk => hk.1) hfresh]

/-- **Proposition 5.1 for a step path on a cascade partition** (OpenAI, (5.1)): for every jointly
measurable and bounded family `f` of activation functions, every `α > 0`, every sequence `M N` with
`M N / N → α`, every step path `q` on a cascade partition with `q (Fin.last r) < 1` and finite
entropy, and every `η > 0`, eventually `N⁻¹ 𝔼 F_N ≤ α V(q) + S_I(q) + η`, where `V(q)` is the mean
of `V_{f θ}(q)` over the types. -/
theorem eventually_integral_isingPatternFreeEnergy_le_cascade_stepPath {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    (hS : isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)) ≠ ⊤)
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] (fun a : Fin (M N) => x a)
        ∂patternSeqLaw[typedPatternLaw[ν, N]] ≤
        α * ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν +
          (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal +
          η := by
  have hU (N : ℕ) (σ : Fin N → ℤˣ) := measurable_typedEnergy hf σ
  have hUC (N : ℕ) (σ : Fin N → ℤˣ) (y : Θ × (Fin N → ℝ)) : |typedEnergy[N, f] σ y| ≤ C := hC _ _
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop (not_eventually.1 hnot)
  have hφ0 k : φ (k + 1) ≠ 0 := ((Nat.zero_le _).trans_lt (hφ_mono k.succ_pos)).ne'
  set S_q := (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal
  set V_q := ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν
  have hδ : 0 < η / (4 * α) := by positivity
  have hαδ : α * (η / (4 * α)) ≤ η / 4 := by field_simp; rfl
  obtain ⟨H, hH, hcap⟩ := exists_fieldCap_of_isMinOn hζ0 hζ1 hmono q0 hqm hql hS C V_q
    (η / (4 * α)) α η hη
  obtain ⟨b, enum, pen, L, hb, hb0, hpen, hsmall, hL0, hL1, hlimit⟩ :=
    exists_perturbation_isQuantilePath_limit_of_isMinOn hζ0 hζ1 hmono hU hUC
      (ρ := fun N => typedPatternLaw[ν, N]) q S_q V_q (η / (4 * α)) α H
  have hLne N : Nonempty (L N) := ⟨⟨_, hL0 N⟩⟩
  choose x hx hmin using fun N => exists_isMinOn_cascadeComparisonFunctional
    (ρ := typedPatternLaw[ν, N]) (L := L N) hζ0 hζ1 hmono (hU N) (hUC N) (hb N) (hb0 N) q S_q V_q
    (η / (4 * α)) (enum N) (pen N) hα.le hH.le
  let μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ) := fun N =>
    ⟨_, isProbabilityMeasure_cascadeOverlapLaw (ρ := typedPatternLaw[ν, N]) (hU N) (L := L N) ζ
      (x N).1 (x N).2.1 (b N) (extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ))⟩
  obtain ⟨ψ, hψ, Γ, hΓ⟩ := exists_strictMono_tendsto_overlapArray (μ := fun k => μ (φ (k + 1))) hφ0
    (fun k => measurable_enrichedGibbs_uncurry (hU (φ (k + 1)))
      (measurable_truncatedCascadeWeight (L _)) (x _).2.1 (b _)
      (extend (enum _) (x _).2.2 fun _ => (3 / 2 : ℝ))) fun _ => rfl
  have hidx : Tendsto (fun k => φ (ψ k + 1)) atTop atTop :=
    (hφ_mono.comp ((strictMono_id.add_const 1).comp hψ)).tendsto_atTop
  obtain ⟨hgg, p, hp, htail⟩ := hlimit x hx hmin μ (fun _ => rfl) (Filter.map _ atTop) hidx Γ hΓ
  refine hδ.not_ge (nonpos_of_isMinOn_typedEnergy_of_tendsto (l := atTop)
    (fun k => hφ0 (ψ k)) hζ0 hζ1 hmono hf hC (fun _ => hb _) (fun _ => hb0 _) q0 hqm hql.le
    (fun _ => hx _) (fun _ => hmin _) ?_ (fun _ => rfl) hΓ hgg hp htail)
  filter_upwards [hidx.eventually (hsmall.eventually
      (gt_mem_nhds (lt_min (half_pos hη) one_pos))),
    hidx.eventually ((tendsto_mul_sqrt_div_sqrt_add_abs_sub hM C).eventually
      (ge_mem_nhds (by positivity : 0 < η / 4)))] with k hsm herr
  exact hcap (hφ0 _) (hL0 _) (hL1 _ (hφ0 _)) (hU _) (hUC _) (hb _) (hb0 _) (enum _) (hpen _) hsm
    (cascadeComparisonFunctional_test_le_neg_half (hφ0 _) hζ0 hζ1 hmono (hU _) (hUC _) (hb _)
      (hb0 _) q (enum _) (pen _) hα.le (lt_of_not_ge (hφ _)) herr hαδ) _ (hx _) (hmin _)

/-- **Proposition 5.1 for an arbitrary step path** `q` with `q k < 1` and finite entropy. -/
theorem eventually_integral_isingPatternFreeEnergy_le_stepPath {k : ℕ} {ζ q : ℕ → ℝ}
    (hq : IsStepPath k ζ q) (hql : q k < 1) (hS : isingEntropy (stepPath k ζ q) ≠ ⊤)
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] (fun a : Fin (M N) => x a)
        ∂patternSeqLaw[typedPatternLaw[ν, N]] ≤
        α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν + (isingEntropy (stepPath k ζ q)).toReal + η :=
          by
  rcases Nat.exists_eq_succ_of_ne_zero (by have := hq.one_le; omega : k ≠ 0) with ⟨r, rfl⟩
  let ζ' : ℕ → ℝ := fun p => ζ (p + 1)
  let q' : Fin (r + 1) → ℝ := fun i => q (i.val + 1)
  have hζ0 : ∀ p < r, 0 < ζ' p := fun p hp => by
    rw [← hq.weight_zero]
    exact hq.strictMonoOn_weight (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  have hζ1 : ∀ p < r, ζ' p < 1 := fun p hp => by
    rw [← hq.weight_last]
    exact hq.strictMonoOn_weight (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  have hmono : StrictMonoOn ζ' (Set.Iio r) := fun a ha b hb hab =>
    hq.strictMonoOn_weight (mem_Iic.2 (by rw [Set.mem_Iio] at ha; omega))
      (mem_Iic.2 (by rw [Set.mem_Iio] at hb; omega)) (by omega)
  have hq0 : 0 ≤ q' 0 := hq.value_nonneg (by omega)
  have hqm : Monotone q' := fun a b hab =>
    hq.monotoneOn_value (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  have hql' : q' (Fin.last r) < 1 := hql
  have hζ_eq : ∀ i ≤ r + 1, cascadePartition[r, ζ'] i = ζ i := fun i hi => by
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa using hq.weight_zero.symm
    · rcases hi.eq_or_lt with rfl | hilt
      · simpa using hq.weight_last.symm
      · simp [hi0, show i ≤ r by omega, ζ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
  have hq_eq : ∀ i ≤ r + 1, extendFieldPath q' i = q i := fun i hi => by
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [extendFieldPath_zero] using hq.value_zero.symm
    · simp only [extendFieldPath, hi0, ↓reduceIte, hi, ↓reduceDIte, q',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
  have hpath : stepPath (r + 1) cascadePartition[r, ζ'] (extendFieldPath q') =
      stepPath (r + 1) ζ q := by
    funext u
    simp only [stepPath_def]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [show (if i = 0 then (0 : ℝ) else if i ≤ r then ζ' (i - 1) else 1) = ζ i from hζ_eq i hi'.le,
      hq_eq i hi'.le, hq_eq (i + 1) hi']
  have hrec (θ : Θ) : stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ']
      (extendFieldPath q') = stepPathRecursion (f θ) 1 (r + 1) ζ q := by
    have hst := isStepPath_extendFieldPath hζ0 hζ1 hmono hq0 hqm
    exact stepPathRecursion_eq_of_ae_eq hf.of_uncurry_left
      (isBigO_one_add_abs_of_forall_abs_le (hC θ)) hst hq
      (by rw [hq_eq (r + 1) le_rfl]; exact hql.le) hql.le (ae_of_all _ fun u => congrFun hpath u)
  simp only [← hpath, ← hrec]
  exact eventually_integral_isingPatternFreeEnergy_le_cascade_stepPath hζ0 hζ1 hmono hq0 hqm hql'
    (hpath ▸ hS) hf hC hα hM hη

/-- **Proposition 5.1 (upper bound), for patterns with random activation functions:** for every
jointly measurable and bounded family `f` of activation functions, every law `ν` of the types, every
`α ≥ 0`, every sequence `M N` with `M N / N → α`, and every `ε > 0`, the mean free energy per spin
is eventually at most `randomPerceptronParisiValue ν f α + ε`. -/
theorem eventually_integral_isingPatternFreeEnergy_le {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f))
    {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤
          randomPerceptronParisiValue ν f α + ε := by
  have hseq (N : ℕ) := integral_isingPatternFreeEnergy_infinitePi typedPatternLaw[ν, N] (M N)
    (measurable_typedEnergy hf)
  simp only [← hseq]
  rcases hα.eq_or_lt with rfl | hαpos
  · have hP0 : randomPerceptronParisiValue ν f 0 = 0 := abs_nonpos_iff.1
      ((abs_randomPerceptronParisiValue_le (fun _ => hf.of_uncurry_left) hC le_rfl).trans_eq
        (zero_mul _))
    rw [hP0, zero_add]
    have hlim : Tendsto (fun N : ℕ => (C : ℝ) * ((M N : ℝ) / N)) atTop (𝓝 0) := by
      simpa using hM.const_mul (C : ℝ)
    filter_upwards [hlim.eventually (ge_mem_nhds hε)] with N hle
    refine le_trans ?_ hle
    rw [mul_div_assoc', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_of_abs_le (abs_integral_isingPatternFreeEnergy_le
      _ (fun _ _ => hC _ _) _)) (by positivity)
  · have hlt : (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
        ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
          isingEntropy (stepPath k ζ q)) <
        ((randomPerceptronParisiValue ν f α + ε / 2 : ℝ) : EReal) := by
      rw [iInf_isStepPath_lt_one_eq_random hf hC α,
        ← coe_randomPerceptronParisiValue (fun _ => hf.of_uncurry_left) hC hαpos.le]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨k, ζ, q, hq, hql, hval⟩ := hlt
    have hS : isingEntropy (stepPath k ζ q) ≠ ⊤ := fun htop => by
      rw [htop, EReal.coe_add_top] at hval
      exact not_top_lt hval
    rw [← EReal.coe_toReal hS (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne',
      ← EReal.coe_add, EReal.coe_lt_coe_iff] at hval
    filter_upwards [eventually_integral_isingPatternFreeEnergy_le_stepPath (ν := ν) hq hql hS hf hC
      hαpos hM (half_pos hε)] with N hN
    linarith

/-- **Proposition 5.1 (upper bound)** (OpenAI, (5.1)): for every bounded measurable activation `f`,
every `α ≥ 0`, every sequence `M N` with `M N / N → α`, and every `ε > 0`, eventually
`N⁻¹ 𝔼 log (2⁻ᴺ ∑_σ exp (∑_{j < M N} f(N⁻¹/² σ · g_j))) ≤ perceptronParisiValue f α + ε`. This is
the case of one type. -/
theorem eventually_integral_perceptronFreeEnergy_le {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ≥0} (hC : ∀ x, |f x| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N] ≤
        perceptronParisiValue f α + ε := by
  simpa only [integral_isingPatternFreeEnergy_const_eq hf, randomPerceptronParisiValue_const] using
    eventually_integral_isingPatternFreeEnergy_le (ν := Measure.dirac ()) (f := fun _ : Unit => f)
      (hf.comp measurable_snd) (fun _ => hC) hα hM hε

/-- **Proposition 5.1 in `limsup` form** (OpenAI, (5.1)), for patterns with random activation
functions. -/
theorem limsup_integral_isingPatternFreeEnergy_le {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f))
    {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Filter.limsup (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop ≤
      randomPerceptronParisiValue ν f α := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -((C : ℝ) * (α + 1))) ?_)
    (eventually_integral_isingPatternFreeEnergy_le hf hC hα hM hε)
  filter_upwards [hM.eventually (ge_mem_nhds (lt_add_one α))] with N hMN
  have h1 := neg_le_of_abs_le (abs_integral_isingPatternFreeEnergy_le
    (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) (U := typedEnergy[N, f])
      (fun _ _ => hC _ _) fun x => x)
  calc -((C : ℝ) * (α + 1))
      ≤ -((C : ℝ) * ((M N : ℝ) / N)) := neg_le_neg (mul_le_mul_of_nonneg_left hMN C.coe_nonneg)
    _ = (N : ℝ)⁻¹ * -(C * M N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Proposition 5.1 in `limsup` form** (OpenAI, (5.1)):
`limsup_{N → ∞} N⁻¹ 𝔼 F_N ≤ perceptronParisiValue f α`. -/
theorem limsup_integral_perceptronFreeEnergy_le {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ≥0} (hC : ∀ x, |f x| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Filter.limsup (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop ≤
      perceptronParisiValue f α := by
  simpa only [integral_isingPatternFreeEnergy_const_eq hf, randomPerceptronParisiValue_const] using
    limsup_integral_isingPatternFreeEnergy_le (ν := Measure.dirac ()) (f := fun _ : Unit => f)
      (hf.comp measurable_snd) (fun _ => hC) hα hM

end UpperBound

end SpinGlasses

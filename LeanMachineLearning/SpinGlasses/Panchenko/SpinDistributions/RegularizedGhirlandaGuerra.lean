/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedGibbsMeasures
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIncrement
import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.RegularizedFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.CavityOverlapFunctional
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The Ghirlanda–Guerra identities with the regularizing perturbation

The description of the spin distributions needs two perturbations of the energy. The first one gives
the Ghirlanda–Guerra identities in the limit. The second one, the regularizing perturbation, makes
the spin distributions continuous functions of the law of the overlaps. Here it is proved that the
first perturbation still has its effect when the second one is present, because the free energy with
the regularizing perturbation is concentrated.

The parameters of the first perturbation are chosen for every system, and they do not depend on the
subsequence along which the limit is taken.

## Main results

* `SpinGlasses.exists_parameters_forall_ghirlandaGuerra_overlapLaw`: systems on finite sets.
* `SpinGlasses.exists_parameters_forall_ghirlandaGuerra_overlapLaw_ising`: systems of Ising spins.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2 and 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Function
open scoped NNReal Matrix

namespace SpinGlasses

open scoped CavityPerturbation IsingPerturbation

/-- The deviation of the free energy is small compared with the perturbation. -/
private theorem tendsto_sqrt_deviation_div {ι : Type*} {l : Filter ι} {V s : ι → ℝ} {c : ι → ℝ≥0}
    (a : ℝ) (hs0 : ∀ i, 0 < s i) (hst : Tendsto s l atTop)
    (hVs : Tendsto (fun i => V i / s i ^ 4) l (𝓝 0))
    (hcs : Tendsto (fun i => (c i : ℝ) / s i ^ 4) l (𝓝 0)) :
    Tendsto (fun i => √(√(V i + 3 ^ 2 * (s i ^ 2 / 3) + c i * a) + 2 * a * √(c i)) / s i) l
      (𝓝 0) := by
  have h1 : Tendsto (fun i => V i / s i ^ 4 + 3 * (s i ^ 2)⁻¹ + c i / s i ^ 4 * a) l (𝓝 0) := by
    simpa using (hVs.add (((tendsto_pow_atTop two_ne_zero).comp hst).inv_tendsto_atTop.const_mul
      3)).add (hcs.mul_const a)
  have h2 := (h1.sqrt.add (hcs.sqrt.const_mul (2 * a))).sqrt
  simp only [sqrt_zero, mul_zero, add_zero] at h2
  refine h2.congr fun i => ?_
  have hs := hs0 i
  have e0 : √((s i ^ 2) ^ 2) = s i ^ 2 := sqrt_sq (sq_nonneg _)
  have e : V i / s i ^ 4 + 3 * (s i ^ 2)⁻¹ + c i / s i ^ 4 * a =
      (V i + 3 ^ 2 * (s i ^ 2 / 3) + c i * a) / (s i ^ 2) ^ 2 := by
    field_simp
  have e1 : √(V i / s i ^ 4 + 3 * (s i ^ 2)⁻¹ + c i / s i ^ 4 * a) =
      √(V i + 3 ^ 2 * (s i ^ 2 / 3) + c i * a) / s i ^ 2 := by
    rw [e, sqrt_div' _ (by positivity), e0]
  have e2 : √(c i / s i ^ 4) = √(c i) / s i ^ 2 := by
    rw [show s i ^ 4 = (s i ^ 2) ^ 2 by ring, sqrt_div' _ (by positivity), e0]
  rw [e1, e2, ← mul_div_assoc (2 * a), ← add_div]
  exact (sqrt_div' _ (by positivity)).trans (by rw [sqrt_sq hs.le])

/-- The disorder of the regularizing perturbation, with an independent field: the field may be
added to the disorder of the system. -/
private theorem measurePreserving_perturbedDisorder_prod {α Ω S : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    (A B : Matrix α α ℝ) (c : ℝ≥0) (Q : Measure S) [IsProbabilityMeasure Q] :
    MeasurePreserving (fun q : ((ℕ × ℕ) × Ω × (ℕ → EuclideanSpace ℝ α) ×
      (ℕ → EuclideanSpace ℝ α)) × S => (q.1.1, (q.1.2.1, q.2), q.1.2.2))
      (perturbedDisorder[P, A, B; c].prod Q) perturbedDisorder[P.prod Q, A, B; c] :=
  ((MeasurePreserving.id _).prod (measurePreserving_prodRightComm _ _ _)).comp
    (measurePreserving_prodAssoc _ _ _)

/-- **The deviation of the free energy of a system with both perturbations.** The weights of the
Gaussian perturbation are `s 2^{-(q + 1)} y q` with `0 ≤ y q ≤ 3`. -/
private theorem integral_abs_log_sum_exp_add_perturbation_sub_le {α Ω : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℕ → Type*}
    [∀ p, Fintype (ρ p)] {w : α → ∀ p, ρ p → ℝ} {K : α → α → ℝ} {X : Ω → α → ℝ}
    (hX : HasGaussianLaw X P) (hX0 : ∀ a, ∫ ω, X ω a ∂P = 0) {V s : ℝ}
    (hV : ∀ a, ∫ ω, X ω a ^ 2 ∂P ≤ V) {A B : Matrix α α ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a₀ b₀ : ℝ} (hAa : ∀ a a', |A a a'| ≤ a₀) (hBb : ∀ a a', |B a a'| ≤ b₀) (c : ℝ≥0) (hs : 0 ≤ s)
    (hw : ∀ a a' p, w a p ⬝ᵥ w a' p = K a a' ^ (p + 1)) (hK : ∀ a, K a a = 1) {y : ℕ → ℝ}
    (hy : ∀ q, y q ∈ Set.Icc 0 3) :
    ∫ ω, |log (∑ a, exp (X ω.1.2.1 a + regularizing(ω.1.1.1, ω.1.1.2, ω.1.2.2; a) +
        ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • w a q) ⬝ᵥ ω.2 q)) -
      ∫ ω', log (∑ a, exp (X ω'.1.2.1 a + regularizing(ω'.1.1.1, ω'.1.1.2, ω'.1.2.2; a) +
        ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • w a q) ⬝ᵥ ω'.2 q))
          ∂(perturbedDisorder[P, A, B; c].prod gaussianField[ρ])|
        ∂(perturbedDisorder[P, A, B; c].prod gaussianField[ρ]) ≤
      √(V + 3 ^ 2 * (s ^ 2 / 3) + c * (a₀ + b₀)) + 2 * (a₀ + b₀) * √c := by
  have := hX.isProbabilityMeasure
  have he := measurePreserving_perturbedDisorder_prod (P := P) A B c gaussianField[ρ]
  have hy' : ∀ q, |y q| ≤ 3 := fun q => abs_le.2 ⟨by linarith [(hy q).1], (hy q).2⟩
  have hb : Summable fun p => s * (1 / 2 : ℝ) ^ (p + 1) :=
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _
  have hb0 : ∀ q, 0 ≤ s * (1 / 2 : ℝ) ^ (q + 1) := fun q => mul_nonneg hs (by positivity)
  obtain ⟨g1, g2, g3⟩ := hasGaussianLaw_add_perturbation (X := fun a ω => X ω a) hX hX0 hb hb0 hw hK
    hy'
  have h := integral_abs_log_sum_exp_perturbedDisorder_sub_le (V := V + 3 ^ 2 * (s ^ 2 / 3))
    g1 g2 hA hB (fun a => ?_) hAa hBb c fun _ => rfl
  · have hi := h.1.aestronglyMeasurable
    have h2 := h.2
    rw [← he.hasLaw.integral_comp hi] at h2
    have h3 := fun C : ℝ => he.hasLaw.integral_comp (f := fun ω => |_ - C|)
      (hi.sub aestronglyMeasurable_const).norm
    rw [← h3] at h2
    simp only [Function.comp_def, add_right_comm _ (∑' q, _)] at h2
    exact h2
  · simp only [sq] at g3 ⊢
    rw [g3 a a]
    refine add_le_add (by simpa only [sq] using hV a) (le_trans (le_of_eq ?_)
      ((tsum_smul_dotProduct_self_le (c := w) hb (fun a p => by rw [hw, hK, one_pow])
        hy' a).trans_eq (by rw [(hasSum_sq_mul_half_pow_succ s).tsum_eq]; ring)))
    refine tsum_congr fun q => ?_
    simp only [smul_dotProduct, dotProduct_smul, hw, smul_eq_mul]
    ring

/-- The law of the overlaps for an energy `X + T` with an independent part `T` does not change if
`X` changes on a null set. -/
private theorem overlapLaw_add_congr_ae {α Ω S : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {X X' : Ω → α → ℝ} (h : X =ᵐ[P] X') (Q : Measure S) (A B : Matrix α α ℝ) (c : ℝ≥0)
    (K : α → α → ℝ) (T : S → α → ℝ) :
    overlapLaw[P.prod Q, (fun ω a => X ω.1 a + T ω.2 a), A, B; c; K] =
      overlapLaw[P.prod Q, (fun ω a => X' ω.1 a + T ω.2 a), A, B; c; K] :=
  overlapLaw_congr_ae ((Measure.quasiMeasurePreserving_fst.ae h).mono fun ω hω =>
    funext fun a => congrArg (· + T ω.2 a) (congrFun hω a)) A B c K

/-- **The Ghirlanda–Guerra identities for systems with the regularizing perturbation.** For every
`i` let `X i` be a centered Gaussian field on a finite set with second moments at most `V i`, with
the regularizing perturbation: two Poisson numbers with the mean `c i` of terms `log cosh z k` and
`y k`, where the covariances of the `z k` and `y k` are at most `a₀` and `b₀`. Let `K i` be a kernel
with `K i a a = 1` such that `K i ^ (p + 1)` is the kernel of the scalar products of the vectors
`w i a p`. If `s i → ∞`, `V i / (s i)⁴ → 0` and `c i / (s i)⁴ → 0`, then there are parameters `x i`
in `[1, 2]` such that all limits of the overlap laws of the systems with the additional energy
`∑' q, s i 2^{-(q + 1)} x i q (w i a q ⬝ᵥ g q)` satisfy the Ghirlanda–Guerra identities. -/
theorem exists_parameters_forall_ghirlandaGuerra_overlapLaw {ι : Type*} {l : Filter ι}
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {ρ : ι → ℕ → Type*}
    [∀ i p, Fintype (ρ i p)] {w : ∀ i, α i → ∀ p, ρ i p → ℝ} {K : ∀ i, α i → α i → ℝ}
    {X : ∀ i, Ω i → α i → ℝ} (hX : ∀ i, HasGaussianLaw (X i) (P i))
    (hX0 : ∀ i a, ∫ ω, X i ω a ∂P i = 0)
    {V s : ι → ℝ} (hV : ∀ i a, ∫ ω, X i ω a ^ 2 ∂P i ≤ V i) {A B : ∀ i, Matrix (α i) (α i) ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) {a₀ b₀ : ℝ}
    (hAa : ∀ i a a', |A i a a'| ≤ a₀) (hBb : ∀ i a a', |B i a a'| ≤ b₀) {c : ι → ℝ≥0}
    (hs0 : ∀ i, 0 < s i) (hst : Tendsto s l atTop) (hVs : Tendsto (fun i => V i / s i ^ 4) l (𝓝 0))
    (hcs : Tendsto (fun i => (c i : ℝ) / s i ^ 4) l (𝓝 0))
    (hw : ∀ i a a' p, w i a p ⬝ᵥ w i a' p = K i a a' ^ (p + 1)) (hK : ∀ i a, K i a a = 1) :
    ∃ x : ι → ℕ → ℝ, (∀ i q, x i q ∈ Set.Icc 1 2) ∧
      ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
        (∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) = overlapLaw[(P i).prod gaussianField[ρ i],
          (fun ω a => X i ω.1 a + ∑' q, ((s i * (1 / 2) ^ (q + 1) * x i q) • w i a q) ⬝ᵥ ω.2 q),
          A i, B i; c i; K i]) →
        GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  have := fun i => (hX i).isProbabilityMeasure
  wlog hXm : ∀ i, Measurable (X i) generalizing X
  · choose X' hX' h using fun i => (hX i).aemeasurable
    have h0 : ∀ i, ∀ f : (α i → ℝ) → ℝ, ∫ ω, f (X' i ω) ∂P i = ∫ ω, f (X i ω) ∂P i := fun i f =>
      integral_congr_ae ((h i).symm.fun_comp f)
    obtain ⟨x, hx, hGG⟩ := this (X := X') (fun i => (hX i).congr (h i))
      (fun i a => (h0 i fun g => g a).trans (hX0 i a))
      (fun i a => (h0 i fun g => g a ^ 2).trans_le (hV i a)) hX'
    refine ⟨x, hx, fun hl hΛ' hΛ => hGG hl hΛ' fun i => (hΛ i).trans ?_⟩
    have e := overlapLaw_add_congr_ae (h i) gaussianField[ρ i] (A i) (B i) (c i) (K i)
      fun (g : ∀ p, ρ i p → ℝ) a => ∑' q, ((s i * (1 / 2) ^ (q + 1) * x i q) • w i a q) ⬝ᵥ g q
    exact e
  replace hXm := fun i => measurable_pi_iff.1 (hXm i)
  have he := fun i => measurePreserving_perturbedDisorder_prod (P := P i) (A i) (B i) (c i)
    gaussianField[ρ i]
  have hYm : ∀ i (y : ℕ → ℝ) a, Measurable fun ω : Ω i × ∀ p, ρ i p → ℝ =>
      X i ω.1 a + ∑' q, ((s i * (1 / 2) ^ (q + 1) * y q) • w i a q) ⬝ᵥ ω.2 q := fun i y a =>
    ((hXm i a).comp measurable_fst).add ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hb : ∀ i, Summable fun p => s i * (1 / 2 : ℝ) ^ (p + 1) := fun i =>
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _
  let v : ι → ℝ := fun i => √(V i + 3 ^ 2 * (s i ^ 2 / 3) + c i * (a₀ + b₀)) +
    2 * (a₀ + b₀) * √(c i)
  have hdev : ∀ i, ∀ y : ℕ → ℝ, (∀ q, y q ∈ Set.Icc 0 3) → _ ≤ v i := fun i y hy =>
    integral_abs_log_sum_exp_add_perturbation_sub_le (hX i) (hX0 i) (hV i) (hA i) (hB i) (hAa i)
      (hBb i) (c i) (hs0 i).le (hw i) (hK i) hy
  have hlim : ∀ p : ℕ, Tendsto (fun i => √(v i) / (s i * (1 / 2) ^ (p + 1))) l (𝓝 0) := fun p => by
    simpa only [zero_div, div_div] using
      (tendsto_sqrt_deviation_div (a₀ + b₀) hs0 hst hVs hcs).div_const ((1 / 2 : ℝ) ^ (p + 1))
  obtain ⟨x, _, _, hx, hGG⟩ := exists_parameters_forall_ghirlandaGuerra (l := l)
    (P₀ := fun i => perturbedDisorder[P i, A i, B i; c i]) (ρ := ρ) (c := w) (K := K) (v := v)
    (b := fun i p => s i * (1 / 2) ^ (p + 1))
    (H := fun i ω a => X i ω.2.1 a + regularizing(ω.1.1, ω.1.2, ω.2.2; a))
    (fun i a => measurable_add_regularizing (hXm i) a)
    (fun i => (integral_abs_log_sum_exp_perturbedDisorder_sub_le (hX i) (hX0 i) (hA i) (hB i)
      (hV i) (hAa i) (hBb i) (c i) fun _ => rfl).1)
    hb (fun i p => mul_pos (hs0 i) (by positivity)) hw hK
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hdev
    (fun p => hst.atTop_mul_const (by positivity)) hlim (A := fun _ _ => 0)
    (fun i => integrable_const _) (m := 0) (M := 0) (fun i => ae_of_all _ fun _ => le_rfl)
    fun i => by simp
  refine ⟨x, fun i => (hx i).1, fun {l' _ Λ Λ'} hl hΛ' hΛ => hGG hl hΛ' fun i => ?_⟩
  have hm : Measurable fun ω => perturbedGibbs[(fun (ω : Ω i × ∀ p, ρ i p → ℝ) a => X i ω.1 a +
      ∑' q, ((s i * (1 / 2) ^ (q + 1) * x i q) • w i a q) ⬝ᵥ ω.2 q); ω] :=
    measurable_count_tilted _ fun a => measurable_add_regularizing (hYm i (x i)) a
  have hp : ∀ ω, IsProbabilityMeasure (perturbedGibbs[(fun (ω : Ω i × ∀ p, ρ i p → ℝ) a =>
      X i ω.1 a + ∑' q, ((s i * (1 / 2) ^ (q + 1) * x i q) • w i a q) ⬝ᵥ ω.2 q); ω]) := fun ω =>
    isProbabilityMeasure_tilted .of_finite
  rw [hΛ i, ← (he i).map_eq, Measure.bind_map (he i).measurable.aemeasurable
    (Measure.measurable_infinitePi_const hm).aemeasurable]
  simp only [add_right_comm]

/-- **The Ghirlanda–Guerra identities for Ising systems with the regularizing perturbation.** Let
the energy `H N` on `{-1, 1}^N` be a centered Gaussian field with second moments at most `V N`, with
the regularizing perturbation. There are parameters `x N` in `[1, 2]` of the perturbation
`∑' q, s N 2^{-(q + 1)} x N q (tensor σ q ⬝ g q)` such that all limits of the laws of the overlaps
along subsequences satisfy the Ghirlanda–Guerra identities. The parameters do not depend on the
subsequence. -/
theorem exists_parameters_forall_ghirlandaGuerra_overlapLaw_ising {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (H N) (P N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P N = 0) {V s : ℕ → ℝ}
    (hV : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ^ 2 ∂P N ≤ V N)
    {A B : ∀ N, Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ} (hA : ∀ N, (A N).PosSemidef)
    (hB : ∀ N, (B N).PosSemidef) {a₀ b₀ : ℝ} (hAa : ∀ N σ τ, |A N σ τ| ≤ a₀)
    (hBb : ∀ N σ τ, |B N σ τ| ≤ b₀) {c : ℕ → ℝ≥0} (hst : Tendsto s atTop atTop)
    (hVs : Tendsto (fun N => V N / s N ^ 4) atTop (𝓝 0))
    (hcs : Tendsto (fun N => (c N : ℝ) / s N ^ 4) atTop (𝓝 0)) :
    ∃ x : ℕ → ℕ → ℝ, (∀ N q, x N q ∈ Set.Icc 1 2) ∧
      ∀ {φ : ℕ → ℕ} {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, Tendsto φ atTop atTop → Tendsto Λ atTop (𝓝 Λ') →
        (∀ᶠ k in atTop, (Λ k : Measure (ℕ → ℕ → ℝ)) = overlapLaw[(P (φ k)).prod tensorField[φ k],
          (fun ω σ => H (φ k) ω.1 σ + perturbation[φ k, s (φ k), x (φ k), σ, ω.2]), A (φ k),
            B (φ k); c (φ k); fun σ τ => overlap[φ k, σ, τ]]) →
        GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨N₀, hN₀⟩ :=
    ((hst.eventually_gt_atTop 0).and (eventually_gt_atTop 0)).exists_forall_of_atTop
  have hp := fun i : ℕ => (hN₀ (i + N₀) (by omega)).2
  have ht : Tendsto (fun i : ℕ => i + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  obtain ⟨x, hx, hGG⟩ := exists_parameters_forall_ghirlandaGuerra_overlapLaw (l := atTop)
    (P := fun i => P (i + N₀)) (X := fun i => H (i + N₀)) (s := fun i => s (i + N₀))
    (w := fun i σ q => tensor[i + N₀, σ, q]) (K := fun i σ τ => overlap[i + N₀, σ, τ])
    (fun i => hH _ (hp i)) (fun i => hH0 _ (hp i)) (fun i => hV _ (hp i))
    (fun i => hA _) (fun i => hB _) (fun i => hAa _) (fun i => hBb _)
    (fun i => (hN₀ (i + N₀) (by omega)).1) (hst.comp ht) (hVs.comp ht) (hcs.comp ht)
    (fun i => tensor_dotProduct_tensor)
    fun i => inv_mul_units_dotProduct_self (by simp) (by have := hp i; positivity)
  refine ⟨fun N => x (N - N₀), fun N => hx _, fun {φ Λ Λ'} hφ hΛ' hΛ => ?_⟩
  have hl : Tendsto (fun k => φ k - N₀) atTop atTop := (tendsto_sub_atTop_nat N₀).comp hφ
  have := fun i => (hH _ (hp i)).isProbabilityMeasure
  let Γ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ) := fun i => ⟨_, isProbabilityMeasure_overlapLaw
    (P := (P (i + N₀)).prod tensorField[i + N₀])
    (H := fun ω σ => H (i + N₀) ω.1 σ + perturbation[i + N₀, s (i + N₀), x i, σ, ω.2])
    (aemeasurable_pi_iff.2 fun σ => ((hH _ (hp i)).aemeasurable.eval σ).comp_fst.add
      ((measurable_tsum_dotProduct _).comp measurable_snd).aemeasurable)
      (A (i + N₀)) (B (i + N₀)) (c (i + N₀))
      fun σ τ => overlap[i + N₀, σ, τ]⟩
  refine hGG (l' := map (fun k => φ k - N₀) atTop) (Λ := Γ) hl (tendsto_map'_iff.2
    (hΛ'.congr' ?_)) fun i => rfl
  filter_upwards [hΛ, hφ.eventually_ge_atTop N₀] with k hk hkN
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hkN
  refine ProbabilityMeasure.toMeasure_injective (hk.trans ?_)
  simp only [comp_apply]
  generalize φ k = M at hj
  subst hj
  simp only [Nat.add_sub_cancel]
  rfl
end SpinGlasses

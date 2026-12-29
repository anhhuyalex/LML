/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.CGFGaussianPoint
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.DensityInvariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import TauCeti.MeasureTheory.Measure.Tilted
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDensityDerivative
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiResample
import Mathlib.Probability.Moments.Tilted

/-!
# The weights of a partition under a change of density

Let `σ` be an i.i.d. sample from a random measure `G`, and suppose that its array
`R l l' = K (σ l) (σ l')` satisfies the Ghirlanda–Guerra identities.  Divide the space into sets
that may depend on the first `n` points through their overlaps, and consider the `G`-measures of
these sets.  If the density of Theorem 2.18 is introduced, the joint law of the overlaps and of the
measures does not change, provided that the measures are computed for the tilted measure
`exp F dG / ∫ exp F dG`.

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.map_prodMk_integral_eq_map_withDensity`: the equality of the
  two joint laws, for an infinite sample.
* `ProbabilityTheory.GhirlandaGuerra.integral_comp_prodMk_integral_eq`: Theorem 2.19.

## Proof

A product of `k` integrals against `G` is an average over `k` further points of the sample.  In the
density for `n + k` replicas each further point contributes the factor `exp F / ∫ exp F dG`, which
is the density of the tilted measure.  So the mixed moments of the two laws agree, and these
determine the laws, because the measures are bounded.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.5, Theorem 2.19.
-/

@[expose] public section

open MeasureTheory Function Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
  {K : X → X → E} {Λ : Measure (ℕ → ℕ → E)}

/-- **Further replicas under a change of density.**  Multiply `Φ(R^n)` by functions of `k` further
replicas.  In the density for `n + k` replicas, the further replica `n + i` has the factor
`exp (F (σ (n + i))) / ∫ exp F dG`. -/
private theorem GhirlandaGuerra.integral_mul_prod_apply_eq {κ : Kernel Ω (ℕ → X)}
    [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) {η : Kernel (Ω × (ℕ → X)) X} [IsMarkovKernel η]
    (hη : ∀ w, η w = G w.1) [IsProbabilityMeasure Λ]
    (hΛ : (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ) (h : GhirlandaGuerra Λ) {n k : ℕ}
    {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L)
    {u : Fin k → ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → (Fin n → E) → ℝ}
    (hu : ∀ i, Measurable (uncurry (u i))) {D : ℝ} (hub : ∀ i x y, |u i x y| ≤ D)
    {Φ : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ x, |Φ x| ≤ C) :
    ∫ w, Φ (fun p => K (w.2 p.val.1) (w.2 p.val.2)) * ∏ i : Fin k, u i
        (fun p => K (w.2 p.val.1) (w.2 p.val.2)) (fun j => K (w.2 j) (w.2 (n + i))) ∂(P ⊗ₘ κ) =
      ∫ w, Φ (fun p => K (w.2 p.val.1) (w.2 p.val.2)) * Real.exp ((∑ l ∈ range n, ∑ j : Fin n,
        if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else f j (K (w.2 j) (w.2 l))) -
          n * cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1) *
        ∏ i : Fin k, u i (fun p => K (w.2 p.val.1) (w.2 p.val.2))
            (fun j => K (w.2 j) (w.2 (n + i))) *
          Real.exp ((∑ j : Fin n, f j (K (w.2 j) (w.2 (n + i)))) -
            cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1) ∂(P ⊗ₘ κ) := by
  let res : ({p : Fin (n + k) × Fin (n + k) // p.1 ≠ p.2} → E) →
      {p : Fin n × Fin n // p.1 ≠ p.2} → E := fun x p =>
    x ⟨(p.val.1.castAdd k, p.val.2.castAdd k), fun h => p.property (Fin.castAdd_injective n k h)⟩
  let row : Fin k → ({p : Fin (n + k) × Fin (n + k) // p.1 ≠ p.2} → E) → Fin n → E := fun i x j =>
    x ⟨(j.castAdd k, i.natAdd n), fun h => by simp [Fin.ext_iff] at h; omega⟩
  have hres : Measurable res := measurable_pi_iff.2 fun p => measurable_pi_apply _
  have hrow : ∀ i, Measurable (row i) := fun i => measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hΦ'm : Measurable fun x => Φ (res x) * ∏ i, u i (res x) (row i x) := (hΦ.comp hres).mul
    (Finset.measurable_prod _ fun i _ => (hu i).comp (hres.prodMk (hrow i)))
  have hΦ'b : ∀ x, |Φ (res x) * ∏ i, u i (res x) (row i x)| ≤ C * D ^ k := fun x => by
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul (hC _) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      ((abs_nonneg _).trans (hC (res x)))
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hub i _ _).trans (by simp)
  have h2 := h.integral_compProd_mul_exp_sub_mul_cgf (P := P) hκ hG hK hη hΛ (Nat.le_add_right n k)
    hf hL hΦ'm hΦ'b
  have h3 : ∫ R, Φ (res offDiag[n + k, R]) * ∏ i, u i (res offDiag[n + k, R])
      (row i offDiag[n + k, R]) ∂Λ = ∫ w, Φ (fun p => K (w.2 p.val.1) (w.2 p.val.2)) *
        ∏ i : Fin k, u i (fun p => K (w.2 p.val.1) (w.2 p.val.2))
          (fun j => K (w.2 j) (w.2 (n + i))) ∂(P ⊗ₘ κ) := by
    have hm := hΦ'm.comp (show Measurable fun R : ℕ → ℕ → E => offDiag[n + k, R] by fun_prop)
    have harrm : Measurable fun (w : Ω × (ℕ → X)) l l' => K (w.2 l) (w.2 l') :=
      (measurable_array_of_uncurry hK).comp measurable_snd
    rw [← hΛ]
    exact integral_map harrm.aemeasurable hm.aestronglyMeasurable
  rw [← h3, ← h2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  have hT : ∀ i : Fin k, (∑ j : Fin n, if (j : ℕ) = n + i then ∫ R, f j (R 0 1) ∂Λ else
      f j (K (w.2 j) (w.2 (n + i)))) = ∑ j : Fin n, f j (K (w.2 j) (w.2 (n + i))) := fun i =>
    sum_congr rfl fun j _ => ite_eq_right (by omega)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_range_add, Finset.sum_range (n := k)]
  simp only [hT, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add]
  rw [show ∀ a b z : ℝ, a + b - (n + k) * z = (a - n * z) + (b - k * z) from fun a b z => by ring,
    Real.exp_add]
  change Φ (fun p => K (w.2 p.val.1) (w.2 p.val.2)) * (∏ i : Fin k, u i
    (fun p => K (w.2 p.val.1) (w.2 p.val.2)) fun j => K (w.2 j) (w.2 (n + i))) * _ = _
  ring

/-- **The mixed moments in Theorem 2.19.**  The average of `Φ(R^n)` and a product of integrals
against `G` does not change if the density of Theorem 2.18 is introduced and `G` is replaced by the
tilted measure in the integrals. -/
theorem GhirlandaGuerra.integral_mul_prod_integral_eq {κ : Kernel Ω (ℕ → X)}
    [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) {η : Kernel (Ω × (ℕ → X)) X} [IsMarkovKernel η]
    (hη : ∀ w, η w = G w.1) [IsProbabilityMeasure Λ]
    (hΛ : (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ) (h : GhirlandaGuerra Λ) {n k : ℕ}
    {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L)
    {u : Fin k → ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → (Fin n → E) → ℝ}
    (hu : ∀ i, Measurable (uncurry (u i))) {D : ℝ} (hub : ∀ i x y, |u i x y| ≤ D)
    {Φ : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ x, |Φ x| ≤ C) :
    ∫ w, Φ (fun p => K (w.2 p.val.1) (w.2 p.val.2)) * ∏ i, ∫ x, u i
        (fun p => K (w.2 p.val.1) (w.2 p.val.2)) (fun j => K (w.2 j) x) ∂G w.1 ∂(P ⊗ₘ κ) =
      ∫ w, Φ (fun p => K (w.2 p.val.1) (w.2 p.val.2)) * Real.exp ((∑ l ∈ range n, ∑ j : Fin n,
        if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else f j (K (w.2 j) (w.2 l))) -
          n * cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1) *
        ∏ i, ∫ x, u i (fun p => K (w.2 p.val.1) (w.2 p.val.2)) (fun j => K (w.2 j) x)
          ∂(G w.1).tilted fun x => ∑ j : Fin n, f j (K (w.2 j) x) ∂(P ⊗ₘ κ) := by
  let arr : (Fin n → X) → {p : Fin n × Fin n // p.1 ≠ p.2} → E := fun s p =>
    K (s p.val.1) (s p.val.2)
  have harr : Measurable arr := measurable_pi_iff.2 fun p =>
    hK.comp (show Measurable fun s : Fin n → X => (s p.val.1, s p.val.2) by fun_prop)
  let ν : Kernel (Ω × (Fin n → X)) X := ⟨fun q => G q.1, hG.comp measurable_fst⟩
  have hν : IsMarkovKernel ν := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (G q.1))⟩
  let F : Ω × (Fin n → X) → X → ℝ := fun q x => ∑ j : Fin n, f j (K (q.2 j) x)
  have hF : Measurable (uncurry F) := measurable_uncurry_sum_comp hK hf fun j => j
  have hFb (q x) : |F q x| ≤ n * L := by
    simpa using Finset.abs_sum_le_card_mul_of_abs_le _ fun j => hL j (K (q.2 j) x)
  have hFm (q) : AEMeasurable (F q) (G q.1) := (hF.comp measurable_prodMk_left).aemeasurable
  let v : Fin k → Ω × (Fin n → X) → X → ℝ := fun i q x => u i (arr q.2) fun j => K (q.2 j) x
  have hv (i) : Measurable (uncurry (v i)) := (hu i).comp
    (((harr.comp measurable_snd).comp measurable_fst).prodMk (measurable_pi_iff.2 fun j =>
      hK.comp (show Measurable fun p : (Ω × (Fin n → X)) × X => (p.1.2 j, p.2) by fun_prop)))
  have he (j) : |∫ R, f j (R 0 1) ∂Λ| ≤ L := abs_integral_le_of_forall_abs_le Λ fun R => hL j _
  -- add `k` replicas, change the density, and integrate the new replicas out
  refine (integral_compProd_infinitePi_prefix_mul_prod (P := P) hκ hG (H := fun q => Φ (arr q.2))
    (hΦ.comp (harr.comp measurable_snd)) (fun _ _ => hC _) hv fun i _ _ => hub i _ _).symm.trans
      ((h.integral_mul_prod_apply_eq (P := P) hκ hG hK hη hΛ hf hL hu hub hΦ hC).trans ?_)
  simp only [hη, exp_sum_sub_mul_cgf_eq_div hK hf hL]
  refine (integral_compProd_infinitePi_prefix_mul_prod (P := P) hκ hG (H := fun q => Φ (arr q.2) *
      (Real.exp (∑ l, ∑ j, if j = l then ∫ R, f j (R 0 1) ∂Λ else f j (K (q.2 j) (q.2 l))) /
        (∫ x, Real.exp (F q x) ∂G q.1) ^ n)) (C := C * Real.exp (2 * (n * (n * L))))
    ((hΦ.comp (harr.comp measurable_snd)).mul (measurable_exp_sum_div_integral_exp_pow hG hK hf _))
    (fun ω σ => ?_) (v := fun i q x => v i q x * Real.exp (F q x - cgf (F q) (G q.1) 1))
    (D := D * Real.exp (2 * (1 * (n * L)) * |(1 : ℝ)|))
    (fun i => (hv i).mul (Real.measurable_exp.comp (hF.sub
      ((measurable_uncurry_cgf_kernel (κ := ν) hF).of_uncurry_right.comp
        measurable_fst)))) fun i q x => ?_).trans
        (integral_congr_ae (ae_of_all _ fun w => ?_))
  · rw [norm_mul]
    refine mul_le_mul (hC _) ?_ (norm_nonneg _) ((abs_nonneg _).trans (hC (arr fun j => σ j)))
    have := exp_sum_sub_mul_cgf_le (μ := G ω) hK hf hL he σ
    rw [exp_sum_sub_mul_cgf_eq_div hK hf hL] at this
    exact (Real.norm_of_nonneg (by positivity)).trans_le this
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 := exp_mul_sub_mul_cgf_le (hFm q) (hFb q) zero_le_one (s := F q x)
      (by rw [one_mul]; exact hFb q x) 1
    rw [one_mul, one_mul] at h1
    exact mul_le_mul (hub i _ _) h1 (Real.exp_nonneg _) ((abs_nonneg _).trans
      (hub i (arr q.2) fun j => K (q.2 j) x))
  · -- the factor of a new replica is the density of the tilted measure
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    have := integral_tilted_mul_eq_cgf (t := 1) (v i (w.1, fun j => w.2 j))
      (integrable_exp_mul_of_mem_Icc (hFm (w.1, fun j => w.2 j))
        (ae_of_all _ fun x => abs_le.1 (hFb _ x)))
    simp only [one_mul, smul_eq_mul] at this
    exact (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)).trans this.symm

/-- The overlaps of `n` points and the integrals of functions of the overlaps with a further point
depend measurably on the points and on the measure. -/
theorem measurable_prodMk_integral_row {α : Type*} [MeasurableSpace α] {η : Kernel α X}
    [IsSFiniteKernel η] (hK : Measurable (uncurry K)) {n : ℕ} {s : α → Fin n → X}
    (hs : Measurable s) {A : Type*}
    {u : A → ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → (Fin n → E) → ℝ}
    (hu : ∀ a, Measurable (uncurry (u a))) :
    Measurable fun q => ((fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => K (s q p.val.1)
        (s q p.val.2)),
      fun a => ∫ x, u a (fun p => K (s q p.val.1) (s q p.val.2)) (fun j => K (s q j) x) ∂η q) := by
  have harr : Measurable fun q (p : {p : Fin n × Fin n // p.1 ≠ p.2}) =>
      K (s q p.val.1) (s q p.val.2) := measurable_pi_iff.2 fun p =>
    hK.comp (show Measurable fun q => (s q p.val.1, s q p.val.2) by fun_prop)
  refine harr.prodMk (measurable_pi_iff.2 fun a => ?_)
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := η) (f := fun q : α × X =>
    u a (fun p => K (s q.1 p.val.1) (s q.1 p.val.2)) fun j => K (s q.1 j) q.2)
    ((hu a).comp ((harr.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j => hK.comp
      (show Measurable fun q : α × X => (s q.1 j, q.2) by fun_prop)))).stronglyMeasurable)
      |>.measurable

/-- **Theorem 2.19 for an infinite sample, as an equality of laws.**  Let `u a`, `a ∈ A`, be
finitely many bounded functions of the overlaps `R^n` of the first `n` replicas and of the overlaps
of a further point with them.  The joint law of `R^n` and of the integrals of `u a` against `G` is
the law, under the density of Theorem 2.18, of `R^n` and the integrals against the tilted
measure. -/
theorem GhirlandaGuerra.map_prodMk_integral_eq_map_withDensity {κ : Kernel Ω (ℕ → X)}
    [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) {η : Kernel (Ω × (ℕ → X)) X} [IsMarkovKernel η]
    (hη : ∀ w, η w = G w.1) [IsProbabilityMeasure Λ]
    (hΛ : (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ) (h : GhirlandaGuerra Λ) {n : ℕ}
    {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L)
    {A : Type*} [Finite A] {u : A → ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → (Fin n → E) → ℝ}
    (hu : ∀ a, Measurable (uncurry (u a))) {D : ℝ} (hub : ∀ a x y, |u a x y| ≤ D) :
    (P ⊗ₘ κ).map (fun w => ((fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
        K (w.2 p.val.1) (w.2 p.val.2)), fun a => ∫ x, u a
        (fun p => K (w.2 p.val.1) (w.2 p.val.2)) (fun j => K (w.2 j) x) ∂G w.1)) =
      ((P ⊗ₘ κ).withDensity fun w => ENNReal.ofReal (Real.exp ((∑ l ∈ range n, ∑ j : Fin n,
        if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else f j (K (w.2 j) (w.2 l))) -
          n * cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1))).map
      (fun w => ((fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
        K (w.2 p.val.1) (w.2 p.val.2)), fun a => ∫ x, u a
        (fun p => K (w.2 p.val.1) (w.2 p.val.2)) (fun j => K (w.2 j) x)
          ∂(G w.1).tilted fun x => ∑ j : Fin n, f j (K (w.2 j) x))) := by
  let F : Ω × (ℕ → X) → X → ℝ := fun w x => ∑ j : Fin n, f j (K (w.2 j) x)
  have hF : Measurable (uncurry F) := measurable_uncurry_sum_comp hK hf _
  have hρ := measurable_exp_sum_sub_mul_cgf hK (η := η) hf fun j => ∫ R, f j (R 0 1) ∂Λ
  have hfin : IsFiniteMeasure ((P ⊗ₘ κ).withDensity fun w => ENNReal.ofReal (Real.exp
      ((∑ l ∈ range n, ∑ j : Fin n, if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else
        f j (K (w.2 j) (w.2 l))) - n * cgf (F w) (η w) 1))) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hρ.aestronglyMeasurable
      (Real.exp (2 * (n * (n * L)))) (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact exp_sum_sub_mul_cgf_le hK hf hL (fun j =>
          abs_integral_le_of_forall_abs_le Λ fun R => hL j _) w.2)).hasFiniteIntegral
  have hs : Measurable fun (w : Ω × (ℕ → X)) (j : Fin n) => w.2 j := by fun_prop
  let θ : Kernel (Ω × (ℕ → X)) X := ⟨fun w => (η w).tilted (F w), TauCeti.measurable_tilted η hF⟩
  have hθ : IsFiniteKernel θ := ⟨1, ENNReal.one_lt_top, fun w =>
    prob_le_one (μ := (η w).tilted (F w))⟩
  have hm1 := measurable_prodMk_integral_row (η := η) hK hs hu
  have hm2 := measurable_prodMk_integral_row (η := θ) hK hs hu
  simp only [show ∀ w, θ w = (G w.1).tilted (F w) from fun w => by rw [← hη]; rfl] at hm2
  simp only [hη] at hm1
  have hb : ∀ (μ : Measure X) [IsZeroOrProbabilityMeasure μ] (a : A) x (s : Fin n → X),
      |∫ y, u a x (fun j => K (s j) y) ∂μ| ≤ D := fun μ _ a x s =>
    (norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => u a x fun j => K (s j) y) (C := D)
      (ae_of_all _ fun y => hub a _ _)).trans (mul_le_of_le_one_right ((abs_nonneg _).trans
        (hub a x fun j => K (s j) (s j))) measureReal_le_one)
  refine map_prodMk_eq_of_integral_indicator_mul_prod_eq hm1.fst hm2.fst hm1.snd hm2.snd (D := D)
    (fun w a => hb _ _ _ _) (fun w a => hb _ _ _ _) fun s hs k a => ?_
  · rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (ae_of_all _ fun w => ENNReal.ofReal_lt_top)]
    refine (h.integral_mul_prod_integral_eq (P := P) hκ hG hK hη hΛ hf hL
      (fun i => hu (a i)) (fun i => hub (a i)) (measurable_one.indicator hs) (C := 1)
      fun x => ?_).trans (integral_congr_ae (ae_of_all _ fun w => ?_))
    · by_cases hx : x ∈ s <;> simp [hx]
    · beta_reduce
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
      ring

/-- **Theorem 2.19 (Panchenko): the weights of a partition under a change of density.**  Let `σ` be
an i.i.d. sample from the random measure `G`, and suppose that the law `Λ` of the array
`R l l' = K (σ l) (σ l')` satisfies the Ghirlanda–Guerra identities.  Let `F`, `F_l` be as in
Theorem 2.18, let `u a` be finitely many bounded functions of the overlaps `R^n` of `n` points and
of the overlaps of a further point with them, and let `g` be a bounded function.  In the average of
`g (R^n, ∫ u dG)` one can multiply by the density `exp (∑_{l < n} F_l) / (∫ exp F dG) ^ n` and
replace `G` by the tilted measure in the integrals of `u`.

The book has the case in which `u` consists of the indicators of the sets of a partition, so that
the integrals are the measures of these sets. -/
theorem GhirlandaGuerra.integral_comp_prodMk_integral_eq (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {n : ℕ} {f : Fin n → E → ℝ}
    (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L) {A : Type*} [Finite A]
    {u : A → ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → (Fin n → E) → ℝ}
    (hu : ∀ a, Measurable (uncurry (u a))) {D : ℝ} (hub : ∀ a x y, |u a x y| ≤ D)
    {g : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × (A → ℝ) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    ∫ ω, ∫ σ, g (fun p => K (σ p.val.1) (σ p.val.2),
        fun a => ∫ x, u a (fun p => K (σ p.val.1) (σ p.val.2)) (fun j => K (σ j) x) ∂G ω)
          ∂Measure.pi (fun _ : Fin n => G ω) ∂P =
    ∫ ω, ∫ σ, g (fun p => K (σ p.val.1) (σ p.val.2),
        fun a => ∫ x, u a (fun p => K (σ p.val.1) (σ p.val.2)) (fun j => K (σ j) x)
          ∂(G ω).tilted fun x => ∑ j, f j (K (σ j) x)) *
      Real.exp (∑ l, ∑ j, if j = l then ∫ R, f j (R 0 1) ∂Λ else f j (K (σ j) (σ l))) /
        (∫ x, Real.exp (∑ j, f j (K (σ j) x)) ∂G ω) ^ n ∂Measure.pi (fun _ : Fin n => G ω) ∂P := by
  have hΛp := isProbabilityMeasure_of_eq_map_bind hG hΛ
  let κ : Kernel Ω (ℕ → X) :=
    ⟨fun ω => Measure.infinitePi fun _ : ℕ => G ω, Measure.measurable_infinitePi_const hG⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have hη : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w.1))⟩
  let ν : Kernel (Ω × (Fin n → X)) X := ⟨fun q => G q.1, hG.comp measurable_fst⟩
  have hν : IsMarkovKernel ν := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (G q.1))⟩
  have hF := measurable_uncurry_sum_comp (Ω := Ω) hK hf (fun j => j : Fin n → Fin n)
  let θ : Kernel (Ω × (Fin n → X)) X :=
    ⟨fun q => (ν q).tilted fun x => ∑ j, f j (K (q.2 j) x), TauCeti.measurable_tilted ν hF⟩
  have hθ : IsFiniteKernel θ := ⟨1, ENNReal.one_lt_top, fun q =>
    prob_le_one (μ := (ν q).tilted fun x => ∑ j, f j (K (q.2 j) x))⟩
  have hm1 := measurable_prodMk_integral_row (η := ν) hK measurable_snd hu
  have hm2 := measurable_prodMk_integral_row (η := θ) hK measurable_snd hu
  have hpre : Measurable fun w : Ω × (ℕ → X) => (w.1, fun i : Fin n => w.2 i) := by fun_prop
  have he (j) : |∫ R, f j (R 0 1) ∂Λ| ≤ L := abs_integral_le_of_forall_abs_le Λ fun R => hL j _
  have hlaw := congrArg (fun M => ∫ x, g x ∂M) (h.map_prodMk_integral_eq_map_withDensity (P := P)
    (κ := κ) (fun ω => rfl) hG hK (η := η) (fun w => rfl)
    (map_compProd_array_eq (fun ω => rfl) hK hΛ) hf hL hu hub)
  have hm1' := (hm1.comp hpre).aemeasurable (μ := P ⊗ₘ κ)
  have hm2' := (hm2.comp hpre).aemeasurable (μ := (P ⊗ₘ κ).withDensity fun w => ENNReal.ofReal
    (Real.exp ((∑ l ∈ range n, ∑ j : Fin n, if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else
      f j (K (w.2 j) (w.2 l))) - n * cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1)))
  have hρ := measurable_exp_sum_sub_mul_cgf hK (η := η) hf fun j => ∫ R, f j (R 0 1) ∂Λ
  replace hlaw := (integral_map hm1' hg.aestronglyMeasurable).symm.trans
    (hlaw.trans (integral_map hm2' hg.aestronglyMeasurable))
  rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (ae_of_all _ fun w => ENNReal.ofReal_lt_top)] at hlaw
  refine (integral_compProd_infinitePi_prefix (P := P) (κ := κ) (fun ω => rfl)
    (g := fun ω σ => g (fun p => K (σ p.val.1) (σ p.val.2), fun a => ∫ x, u a
      (fun p => K (σ p.val.1) (σ p.val.2)) (fun j => K (σ j) x) ∂G ω))
          (hg.comp hm1).stronglyMeasurable
      (.of_bound ((hg.comp hm1).comp hpre).aestronglyMeasurable C
        (ae_of_all _ fun w => hC _))).symm.trans (hlaw.trans (Eq.trans
      (integral_congr_ae (ae_of_all _ fun w => ?_))
      (integral_compProd_mul_exp_sum_sub_mul_cgf_eq (κ := κ) (fun ω => rfl) hG hK (η := η)
        (fun w => rfl) hf hL he (g := fun ω σ => g (fun p => K (σ p.val.1) (σ p.val.2), fun a =>
          ∫ x, u a (fun p => K (σ p.val.1) (σ p.val.2)) (fun j => K (σ j) x)
            ∂(G ω).tilted fun x => ∑ j, f j (K (σ j) x))) (hg.comp hm2) fun ω σ => hC _)))
  beta_reduce
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]
  rfl

end ProbabilityTheory

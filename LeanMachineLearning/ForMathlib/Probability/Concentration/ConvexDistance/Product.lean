/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Concentration.ConvexDistance
import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Reindex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

/-!
# Talagrand's convex distance inequality on products of arbitrary probability spaces

Let `P` be a product of finitely many probability spaces, which can all be different, and let `A` be
a null measurable set. Then `P (A) * ∫ exp (d (A, x) ^ 2 / 4) ∂P ≤ 1`, where `d` is the convex
distance `TauCeti.convexDistance`. No topology on the factors is needed. The convex distance need
not be measurable; the integral is the lower Lebesgue integral.

The proof reduces the inequality to the uniform distribution on a finite cube
(`ConvexDistance.sum_mul_exp_convexDist_sq_le_of_fintype`). Draw `N` independent points from each
factor. An index vector `x : ι → Fin N` selects a point of the product, and the convex distance does
not increase under this selection. The finite inequality for the `N ^ n` selected points is then
averaged over the draws. Two index vectors without a common coordinate select independent points,
and the proportion of such pairs is `(1 - 1 / N) ^ n`, which tends to `1`.

## Main results

* `ConvexDistance.convexDistance_comp_le`: maps of the factors decrease the convex distance.
* `ConvexDistance.lintegral_exp_convexDistance_sq_mul_measure_le`: Talagrand's inequality.
* `ConvexDistance.measureReal_mul_measureReal_le`: two sets `A` and `B` satisfy
  `P (A) * P (B) ≤ exp (-s ^ 2 / (4 * v))` if every point of `B` has weights with sum of squares at
  most `v`, for which its weighted Hamming distance to every point of `A` is at least `s`.
* `ConvexDistance.measureReal_mul_measureReal_le_add`: the resulting bound for the lower and upper
  tails of a function with `f x ≤ f y + ∑ i with x i ≠ y i, c x i + b`.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. IHÉS 81 (1995), Theorem 4.1.1.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 7.9 and Section 7.6.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ConvexDistance

/-- **The convex distance decreases under maps of the factors.** Points that agree in a
coordinate still agree in it after the map. -/
theorem convexDistance_comp_le {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (f : ∀ i, β i → α i) {A : Set (∀ i, α i)} (x : ∀ i, β i) :
    convexDistance A (fun i ↦ f i (x i)) ≤
      convexDistance ((fun y i ↦ f i (y i)) ⁻¹' A) x := by
  classical
  rw [convexDistance_def, convexDistance_def]
  gcongr with a ha
  refine le_iInf₂ fun y hy ↦ (iInf₂_le (fun i ↦ f i (y i)) hy).trans ?_
  gcongr with i
  split_ifs <;> simp_all

/-- The convex distance inequality for the uniform distribution on a finite cube, without
division. -/
private theorem sum_mul_card_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ]
    (A : Set (ι → κ)) (g : (ι → κ) → ℝ≥0∞)
    (hg : A.Nonempty → ∀ x, g x ≤ ENNReal.ofReal
      (Real.exp ((convexDistance A x).toReal ^ 2 / 4))) :
    (∑ x, g x) * ∑ x, A.indicator 1 x ≤ (Fintype.card (ι → κ) : ℝ≥0∞) ^ 2 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  set c : ℝ := (Fintype.card (ι → κ) : ℝ) with hc
  have hc0 : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have hA0 : (0 : ℝ) < A.toFinset.card := by
    exact_mod_cast Finset.card_pos.2 (by simpa using hA)
  have hpc : ∏ _i : ι, ((Fintype.card κ : ℝ))⁻¹ = c⁻¹ := by simp [hc]
  have hmass : prodMass (fun (_ : ι) (_ : κ) ↦ (Fintype.card κ : ℝ)⁻¹) A.toFinset =
      A.toFinset.card * c⁻¹ := by
    simp only [prodMass, hpc, Finset.sum_const, nsmul_eq_mul]
  have key := sum_mul_exp_convexDist_sq_le_of_fintype
    (fun (_ : ι) (_ : κ) ↦ (Fintype.card κ : ℝ)⁻¹) (fun _ _ ↦ by positivity)
    (fun _ ↦ by simp) A.toFinset (by rw [hmass]; positivity)
  rw [hmass] at key
  simp only [hpc, ← Finset.mul_sum, coe_toFinset] at key
  have hsum : ∑ x, g x ≤ ENNReal.ofReal
      (∑ x, Real.exp (convexDist A x ^ 2 / 4)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    refine Finset.sum_le_sum fun x _ ↦ (hg hA x).trans_eq ?_
    rw [← ofReal_convexDist hA, ENNReal.toReal_ofReal (convexDist_nonneg _ _)]
  have hcard : ∑ x, A.indicator (1 : (ι → κ) → ℝ≥0∞) x = ENNReal.ofReal A.toFinset.card := by
    simp [indicator_apply, Finset.sum_boole, Set.toFinset_card, Fintype.card_subtype]
  rw [hcard, show (Fintype.card (ι → κ) : ℝ≥0∞) ^ 2 = ENNReal.ofReal (c ^ 2) by
    rw [hc, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]]
  refine (mul_le_mul_left hsum _).trans ?_
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hc0, mul_inv, inv_inv] at key
  calc _ ≤ c * ((A.toFinset.card : ℝ)⁻¹ * c) * A.toFinset.card := by gcongr
    _ = c ^ 2 := by field_simp

/-- Two samples along index vectors without a common coordinate are independent, each with the
product law. -/
private theorem lintegral_mul_comp_eval {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g h : (∀ i, α i) → ℝ≥0∞} (hg : Measurable g)
    (hh : Measurable h) {x y : ι → κ} (hxy : ∀ i, x i ≠ y i) :
    ∫⁻ ω : ∀ j : ι × κ, α j.1, g (fun i ↦ ω (i, x i)) * h (fun i ↦ ω (i, y i))
        ∂Measure.pi (fun j ↦ μ j.1) =
      (∫⁻ z, g z ∂Measure.pi μ) * ∫⁻ z, h z ∂Measure.pi μ := by
  classical
  set P := Measure.pi fun j : ι × κ ↦ μ j.1
  have hind : iIndepFun (fun (j : ι × κ) (ω : ∀ j : ι × κ, α j.1) ↦ ω j) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hinj (z : ι → κ) : Function.Injective fun i ↦ (i, z i) := fun i j hij ↦ congrArg Prod.fst hij
  have hlaw (z : ι → κ) :
      HasLaw (fun (ω : ∀ j : ι × κ, α j.1) i ↦ ω (i, z i)) (Measure.pi μ) P :=
    (hind.precomp (hinj z)).hasLaw_pi fun i ↦
      (measurePreserving_eval (fun j : ι × κ ↦ μ j.1) (i, z i)).hasLaw
  have hdisj : Disjoint (Finset.univ.image fun i ↦ (i, x i))
      (Finset.univ.image fun i ↦ (i, y i)) := by
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    obtain ⟨rfl, hj⟩ := Prod.mk.inj hj
    exact hxy _ hj.symm
  have hxyind := (hind.indepFun_finset _ _ hdisj fun j ↦ measurable_pi_apply j).comp
    (φ := fun ω i ↦ ω ⟨(i, x i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    (ψ := fun ω i ↦ ω ⟨(i, y i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    (by fun_prop) (by fun_prop)
  have key := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (μ := P)
    (f := fun ω ↦ g fun i ↦ ω (i, x i)) (g := fun ω ↦ h fun i ↦ ω (i, y i))
    (by fun_prop) (by fun_prop) (hxyind.comp hg hh)
  refine key.trans ?_
  rw [(hlaw x).lintegral_comp hg.aemeasurable, (hlaw y).lintegral_comp hh.aemeasurable]

/-- The bound with the number of pairs of samples without a common coordinate. -/
private theorem offDiag_card_pow_mul_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    {g : (∀ i, α i) → ℝ≥0∞} (hg : Measurable g) (hgA : ∀ x, g x ≤ ENNReal.ofReal
      (Real.exp ((convexDistance A x).toReal ^ 2 / 4))) :
    ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ≥0∞) ^ Fintype.card ι *
      ((∫⁻ z, g z ∂Measure.pi μ) * Measure.pi μ A) ≤ (Fintype.card (ι → κ) : ℝ≥0∞) ^ 2 := by
  classical
  set P := Measure.pi fun j : ι × κ ↦ μ j.1
  have h1 : Measurable (A.indicator (1 : (∀ i, α i) → ℝ≥0∞)) := measurable_one.indicator hA
  set F : (∀ j : ι × κ, α j.1) → (ι → κ) → (ι → κ) → ℝ≥0∞ := fun ω x y ↦
    g (fun i ↦ ω (i, x i)) * A.indicator 1 fun i ↦ ω (i, y i) with hF
  have hFm (x y : ι → κ) : Measurable fun ω ↦ F ω x y := by fun_prop
  set S := Fintype.piFinset fun _ : ι ↦ (Finset.univ : Finset κ).offDiag
  have hS (u : ι → κ × κ) (hu : u ∈ S) :
      ∫⁻ ω, F ω (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∂P =
        (∫⁻ z, g z ∂Measure.pi μ) * Measure.pi μ A := by
    rw [hF, lintegral_mul_comp_eval μ hg h1 fun i ↦ by
      simpa using Fintype.mem_piFinset.1 hu i, lintegral_indicator_one hA]
  calc _ = ∑ u ∈ S, ∫⁻ ω, F ω (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∂P := by
        rw [Finset.sum_congr rfl hS]
        simp [S, Finset.offDiag_card, Nat.mul_sub_one]
    _ = ∫⁻ ω, ∑ u ∈ S, F ω (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∂P :=
        (lintegral_finsetSum _ fun u _ ↦ hFm _ _).symm
    _ ≤ ∫⁻ _, (Fintype.card (ι → κ) : ℝ≥0∞) ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le).trans ?_
        rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ κ) fun _ ↦ κ).symm.sum_comp,
          Fintype.sum_prod_type]
        change ∑ x, ∑ y, F ω x y ≤ _
        simp only [hF, ← Finset.mul_sum, ← Finset.sum_mul]
        refine sum_mul_card_le ((fun (x : ι → κ) i ↦ ω (i, x i)) ⁻¹' A)
          (fun x ↦ g fun i ↦ ω (i, x i)) fun hne x ↦ (hgA _).trans ?_
        gcongr
        · exact (convexDistance_eq_top_iff.not).2 hne.ne_empty
        · exact convexDistance_comp_le (fun i k ↦ ω (i, k)) x
    _ = _ := by simp

/-- **Talagrand's convex distance inequality** on a product of arbitrary probability spaces: for a
null measurable set `A`, `P (A) * ∫ exp (d (A, x) ^ 2 / 4) ≤ 1`. The convex distance need not be
measurable; the integral is then the lower integral. -/
theorem lintegral_exp_convexDistance_sq_mul_measure_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : NullMeasurableSet A (Measure.pi μ)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((convexDistance A x).toReal ^ 2 / 4)) ∂Measure.pi μ) *
      Measure.pi μ A ≤ 1 := by
  classical
  obtain ⟨B, hBA, hB, hBe⟩ := hA.exists_measurable_subset_ae_eq
  rw [← measure_congr hBe]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  obtain ⟨g, hg, hgA, hgi⟩ := exists_measurable_le_lintegral_eq (μ := Measure.pi μ) fun x ↦
    ENNReal.ofReal (Real.exp ((convexDistance A x).toReal ^ 2 / 4))
  rw [hgi]
  set I := (∫⁻ z, g z ∂Measure.pi μ) * Measure.pi μ B
  have hgB (x) : g x ≤ ENNReal.ofReal (Real.exp ((convexDistance B x).toReal ^ 2 / 4)) := by
    refine (hgA x).trans ?_
    dsimp only
    gcongr
    · exact (convexDistance_eq_top_iff.not).2 hBne.ne_empty
    · exact convexDistance_anti hBA x
  -- The bound for `m + 2` samples of each coordinate.
  have key (m : ℕ) : I ≤ ENNReal.ofReal ((1 + 1 / ((m : ℝ) + 1)) ^ Fintype.card ι) := by
    have h := offDiag_card_pow_mul_le (κ := Fin (m + 2)) μ hB hg hgB
    have hc0 : (((m + 2) * (m + 1) : ℕ) : ℝ≥0∞) ^ Fintype.card ι ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (by positivity))
    rw [Fintype.card_fin, Nat.add_sub_cancel (n := m + 1) (m := 1)] at h
    refine (ENNReal.mul_le_mul_iff_right hc0 (by finiteness)).1 (h.trans_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 1
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    push_cast
    rw [← pow_mul, mul_comm (Fintype.card ι), pow_mul]
    congr 1
    field_simp
    ring
  have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((m : ℝ) + 1)) ^ Fintype.card ι))
      atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow (Fintype.card ι))
  exact ge_of_tendsto' hlim key

/-- **Talagrand's inequality for two sets.** Suppose that every point `x` of `B` has weights `c x i`
with `∑ i, c x i ^ 2 ≤ v`, and that for every point `y` of `A` the weights of the coordinates in
which `x` differs from `y` add up to at least `s`. Then `P (A) * P (B) ≤ exp (-s ^ 2 / (4 * v))`. -/
theorem measureReal_mul_measureReal_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {A B : Set (∀ i, α i)}
    (hA : NullMeasurableSet A (Measure.pi μ)) (hB : NullMeasurableSet B (Measure.pi μ))
    {c : (∀ i, α i) → ι → ℝ} {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v)
    (hcv : ∀ x ∈ B, ∑ i, c x i ^ 2 ≤ v)
    (hcs : ∀ x ∈ B, ∀ y ∈ A, s ≤ ∑ i with x i ≠ y i, c x i) :
    (Measure.pi μ).real A * (Measure.pi μ).real B ≤ Real.exp (-s ^ 2 / (4 * v)) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simpa using (Real.exp_pos _).le
  have hd (x) (hx : x ∈ B) : s / √v ≤ (convexDistance A x).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal
      ((convexDistance_eq_top_iff.not).2 hAne.ne_empty)).1 ?_
    refine le_trans (le_iInf₂ fun y hy ↦ ?_)
      (iInf_sum_le_convexDistance A x (a := fun i ↦ (c x i / √v).toNNReal) ?_)
    · calc ENNReal.ofReal (s / √v) ≤ ENNReal.ofReal (∑ i with x i ≠ y i, c x i / √v) := by
            rw [← Finset.sum_div]
            gcongr
            exact hcs x hx y hy
        _ ≤ ∑ i with x i ≠ y i, ENNReal.ofReal (c x i / √v) :=
            Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
              (fun _ _ ↦ ENNReal.ofReal_add_le) _ _
        _ = _ := by simp [Finset.sum_filter, ENNReal.ofReal, ite_not]
    · rw [← NNReal.coe_le_coe]
      push_cast
      calc ∑ i, ((c x i / √v).toNNReal : ℝ) ^ 2 ≤ ∑ i, c x i ^ 2 / v := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.coe_toNNReal', show c x i ^ 2 / v = (c x i / √v) ^ 2 by
              rw [div_pow, Real.sq_sqrt hv.le]]
            exact sq_le_sq.2 (by simpa using abs_max_le_max_abs_abs (a := c x i / √v) (b := 0))
        _ ≤ 1 := by
            rw [← Finset.sum_div]
            exact (div_le_one hv).2 (hcv x hx)
  have hexp (x) (hx : x ∈ B) : ENNReal.ofReal (Real.exp (s ^ 2 / (4 * v))) ≤
      ENNReal.ofReal (Real.exp ((convexDistance A x).toReal ^ 2 / 4)) := by
    have h := pow_le_pow_left₀ (by positivity) (hd x hx) 2
    rw [div_pow, Real.sq_sqrt hv.le] at h
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mul_comm, ← div_div]
    linarith
  have key : ENNReal.ofReal (Real.exp (s ^ 2 / (4 * v))) * Measure.pi μ B * Measure.pi μ A ≤ 1 := by
    refine le_trans ?_ (lintegral_exp_convexDistance_sq_mul_measure_le μ hA)
    rw [← lintegral_indicator_const₀ hB]
    gcongr with x
    exact indicator_le hexp x
  have h := ENNReal.toReal_mono ENNReal.one_ne_top key
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one,
    mul_assoc] at h
  rw [neg_div, Real.exp_neg, ← one_div]
  rw [le_div_iff₀' (Real.exp_pos _), mul_comm (Measure.real _ A)]
  exact h

/-- **Tails of a function with one-sided weights.** Let `f x ≤ f y + ∑ i with x i ≠ y i, c x i + b`
for all `x` and `y` in a set `K` of full measure. Then
`P (f ≤ a) * P (a + b + s ≤ f) ≤ exp (-s ^ 2 / (4 * v)) + P (v < ∑ i, c x i ^ 2)`. With `a` a median
this bounds the upper tail, and with `a + b + s` a median it bounds the lower tail. -/
theorem measureReal_mul_measureReal_le_add {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : AEMeasurable f (Measure.pi μ))
    {c : (∀ i, α i) → ι → ℝ} (hc : ∀ i, AEMeasurable (fun x ↦ c x i) (Measure.pi μ))
    {K : Set (∀ i, α i)} (hK : ∀ᵐ x ∂Measure.pi μ, x ∈ K) {b : ℝ}
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ f y + ∑ i with x i ≠ y i, c x i + b) (a : ℝ) {s v : ℝ}
    (hs : 0 ≤ s) (hv : 0 < v) :
    (Measure.pi μ).real {x | f x ≤ a} * (Measure.pi μ).real {x | a + b + s ≤ f x} ≤
      Real.exp (-s ^ 2 / (4 * v)) + (Measure.pi μ).real {x | v < ∑ i, c x i ^ 2} := by
  set P := Measure.pi μ
  have hKm : NullMeasurableSet K P := NullMeasurableSet.of_compl (NullMeasurableSet.of_null hK)
  have hA : P.real {x | f x ≤ a} = P.real ({x | f x ≤ a} ∩ K) :=
    measureReal_congr (by filter_upwards [hK] with x hx; simp [hx])
  set B := ({x | a + b + s ≤ f x} ∩ {x | ∑ i, c x i ^ 2 ≤ v}) ∩ K
  have hB : P.real {x | a + b + s ≤ f x} ≤ P.real B + P.real {x | v < ∑ i, c x i ^ 2} := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (measureReal_union_le B {x | v < ∑ i, c x i ^ 2})
    filter_upwards [hK] with x hx hfx
    rcases le_or_gt (∑ i, c x i ^ 2) v with h | h
    · exact .inl ⟨⟨hfx, h⟩, hx⟩
    · exact .inr h
  have key := measureReal_mul_measureReal_le μ (A := {x | f x ≤ a} ∩ K) (B := B) (c := c)
    ((nullMeasurableSet_le hf aemeasurable_const).inter hKm)
    (((nullMeasurableSet_le aemeasurable_const hf).inter (nullMeasurableSet_le
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hc i).pow_const 2) aemeasurable_const)).inter hKm)
    hs hv (fun x hx ↦ hx.1.2) fun x hx y hy ↦ by
      linarith [hle x hx.2 y hy.2, show a + b + s ≤ f x from hx.1.1, show f y ≤ a from hy.1]
  calc _ ≤ P.real ({x | f x ≤ a} ∩ K) * (P.real B + P.real {x | v < ∑ i, c x i ^ 2}) := by
        rw [hA]
        gcongr
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add key (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one)

end ConvexDistance

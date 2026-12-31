/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Positivity.Finset
import TauCeti.Data.ENNReal.Holder

/-!
# The third mixed moment of sums of independent centred variables

For independent copies `x_1, …, x_n` and centred `f`, `g`, `h`,
`E (∑ f x_i) (∑ g x_i) (∑ h x_i) = n E f g h`: only the diagonal terms survive. Classical
(additivity of the third cumulant).

## Main results

* `Finset.sum_mul_pow_four_le`
* `MeasureTheory.MemLp.integrable_mul_mul`
* `MeasureTheory.integral_abs_mul_mul_le`
* `MeasureTheory.integral_abs_mul_mul_integral_abs_le`
* `MeasureTheory.integral_pi_sum_mul_sum_mul_sum`
* `MeasureTheory.integral_add_const_mul_add_const_mul_add_const`
* `MeasureTheory.abs_integral_mul_le_of_integral_pow_four_le`
* `MeasureTheory.abs_integral_mul_mul_sub_integral_le`
* `MeasureTheory.abs_integral_sum_mul_sum_mul_sum_le`
-/

public section

open Finset

/-- **Weighted power mean inequality** for the fourth power. -/
theorem Finset.sum_mul_pow_four_le {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (x : ι → ℝ) : (∑ i ∈ s, w i * x i) ^ 4 ≤ (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * x i ^ 4 := by
  have key : ∀ x : ι → ℝ, (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2 :=
    fun x => Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hw
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  have h0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  calc (∑ i ∈ s, w i * x i) ^ 4 = ((∑ i ∈ s, w i * x i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (key x) 2
    _ = (∑ i ∈ s, w i) ^ 2 * (∑ i ∈ s, w i * x i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, w i) ^ 2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (key _) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

namespace MeasureTheory

/-- **Hölder's inequality for three functions**: the product of three functions with finite third
moments is integrable. -/
theorem MemLp.integrable_mul_mul {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedRing 𝕜]
    {x y z : α → 𝕜} (hx : MemLp x 3 μ) (hy : MemLp y 3 μ) (hz : MemLp z 3 μ) :
    Integrable (fun a ↦ x a * y a * z a) μ := by
  have : ENNReal.HolderTriple 3 3 (3 / 2) := .div_two 3
  have : ENNReal.HolderConjugate (3 / 2) 3 := ⟨by
    rw [ENNReal.inv_div (by simp) (by simp), ENNReal.div_eq_inv_mul, inv_one,
      ← ENNReal.mul_inv_cancel (a := 3) (by simp) (by simp)]
    ring⟩
  exact memLp_one_iff_integrable.1 ((hx.fun_mul hy (r := 3 / 2)).fun_mul hz)

/-- The mean of `|x y z|` is at most the arithmetic mean of the third absolute moments. -/
theorem integral_abs_mul_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {x y z : α → ℝ}
    (hx : MemLp x 3 μ) (hy : MemLp y 3 μ) (hz : MemLp z 3 μ) :
    ∫ a, |x a * y a * z a| ∂μ ≤
      (∫ a, |x a| ^ 3 ∂μ + ∫ a, |y a| ^ 3 ∂μ + ∫ a, |z a| ^ 3 ∂μ) / 3 := by
  have h {u : α → ℝ} (hu : MemLp u 3 μ) : Integrable (fun a ↦ |u a| ^ 3) μ := by
    simpa using hu.integrable_norm_pow three_ne_zero
  have h3 := abs_integral_prod_le_sum_integral_pow_div (μ := μ)
    ![fun a ↦ |x a|, fun a ↦ |y a|, fun a ↦ |z a|]
    (by simpa [Fin.forall_fin_succ] using ⟨h hx, h hy, h hz⟩)
  refine (le_abs_self _).trans ?_
  simpa [Fin.prod_univ_three, Fin.sum_univ_three, abs_mul] using h3

/-- The product of the means of `|x y|` and `|z|` is at most the arithmetic mean of the third
absolute moments. -/
theorem integral_abs_mul_mul_integral_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {x y z : α → ℝ} (hx : MemLp x 3 μ) (hy : MemLp y 3 μ)
    (hz : MemLp z 3 μ) : (∫ a, |x a * y a| ∂μ) * ∫ a, |z a| ∂μ ≤
      (∫ a, |x a| ^ 3 ∂μ + ∫ a, |y a| ^ 3 ∂μ + ∫ a, |z a| ^ 3 ∂μ) / 3 := by
  have h := integral_abs_mul_mul_le hx hy (memLp_const (∫ a, |z a| ∂μ))
  have h0 : 0 ≤ ∫ a, |z a| ∂μ := integral_nonneg fun a ↦ abs_nonneg _
  have hJ := norm_integral_rpow_le_integral_norm_rpow (p := 3) (by norm_num) (by norm_num) hz.abs
  norm_num [abs_of_nonneg h0] at hJ
  simp only [abs_mul _ (∫ a, |z a| ∂μ), abs_of_nonneg h0, integral_mul_const, integral_const,
    probReal_univ, one_smul] at h
  linarith

private lemma integrable_mul_mul_eval_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f g h : X → ℝ} (hf : MemLp f 3 μ)
    (hg : MemLp g 3 μ) (hh : MemLp h 3 μ) (i j k : ι) :
    Integrable (fun w : ι → X => f (w i) * g (w j) * h (w k)) (Measure.pi fun _ => μ) := by
  have hw {u : X → ℝ} (hu : MemLp u 3 μ) (l : ι) :
      MemLp (fun w : ι → X => u (w l)) 3 (Measure.pi fun _ => μ) :=
    hu.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) l)
  exact (hw hf i).integrable_mul_mul (hw hg j) (hw hh k)

/-- **Additivity of the third mixed moment** for independent copies of centred variables. -/
theorem integral_pi_sum_mul_sum_mul_sum {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f g h : X → ℝ} (hf : MemLp f 3 μ)
    (hg : MemLp g 3 μ) (hh : MemLp h 3 μ) (hf0 : ∫ x, f x ∂μ = 0) (hg0 : ∫ x, g x ∂μ = 0)
    (hh0 : ∫ x, h x ∂μ = 0) :
    ∫ w : ι → X, (∑ i, f (w i)) * (∑ j, g (w j)) * (∑ k, h (w k)) ∂Measure.pi (fun _ => μ)
      = Fintype.card ι * ∫ x, f x * g x * h x ∂μ := by
  classical
  -- one factor per coordinate
  let F : ι → ι → ι → ι → X → ℝ := fun i j k l x =>
    (if l = i then f x else 1) * (if l = j then g x else 1) * (if l = k then h x else 1)
  have hprod : ∀ (i j k : ι) (w : ι → X), f (w i) * g (w j) * h (w k) = ∏ l, F i j k l (w l) :=
    fun i j k w => by
    simp only [F, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have hzero : ∀ i j k : ι, ¬(i = j ∧ j = k) → ∏ l, ∫ x, F i j k l x ∂μ = 0 := fun i j k hne => by
    refine prod_eq_zero_iff.2 ?_
    by_cases hij : i = j
    · have hki : k ≠ i := fun e => hne ⟨hij, hij.symm.trans e.symm⟩
      refine ⟨k, mem_univ _, ?_⟩
      simpa [F, hki, show k ≠ j from hij ▸ hki] using hh0
    · by_cases hik : i = k
      · have hji : j ≠ i := Ne.symm hij
        refine ⟨j, mem_univ _, ?_⟩
        simpa [F, hji, show j ≠ k from hik ▸ hji] using hg0
      · exact ⟨i, mem_univ _, by simpa [F, hij, hik] using hf0⟩
  have hint := integrable_mul_mul_eval_pi (ι := ι) hf hg hh
  have hterm : ∀ i j k : ι, ∫ w : ι → X, f (w i) * g (w j) * h (w k) ∂Measure.pi (fun _ => μ)
      = if i = j ∧ j = k then ∫ x, f x * g x * h x ∂μ else 0 := fun i j k => by
    split_ifs with he
    · obtain ⟨rfl, rfl⟩ := he
      exact integral_comp_eval (μ := fun _ : ι => μ) (i := i) (f := fun x => f x * g x * h x)
        (by
          have := hf.aestronglyMeasurable
          have := hg.aestronglyMeasurable
          have := hh.aestronglyMeasurable
          fun_prop)
    · simp_rw [hprod i j k]
      rw [integral_fintype_prod_eq_prod]
      exact hzero i j k he
  have hsum : ∀ w : ι → X, (∑ i, f (w i)) * (∑ j, g (w j)) * (∑ k, h (w k))
      = ∑ i, ∑ j, ∑ k, f (w i) * g (w j) * h (w k) := fun w => by
    rw [sum_mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => sum_mul_sum _ _ _ _
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => hint i j k]
  simp_rw [integral_finsetSum _ fun j (_ : j ∈ univ) => integrable_finsetSum _ fun k _ =>
    hint _ j k, integral_finsetSum _ fun k (_ : k ∈ univ) => hint _ _ k, hterm, ite_and]
  simp [sum_ite_eq, mul_comm]


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The third mixed moment of shifts of centred variables. -/
theorem integral_add_const_mul_add_const_mul_add_const {X Y Z : Ω → ℝ} (hX : MemLp X 4 μ)
    (hY : MemLp Y 4 μ) (hZ : MemLp Z 4 μ) (hX0 : ∫ ω, X ω ∂μ = 0) (hY0 : ∫ ω, Y ω ∂μ = 0)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (x y z : ℝ) :
    ∫ ω, (X ω + x) * (Y ω + y) * (Z ω + z) ∂μ
      = ∫ ω, X ω * Y ω * Z ω ∂μ + z * ∫ ω, X ω * Y ω ∂μ + y * ∫ ω, X ω * Z ω ∂μ
        + x * ∫ ω, Y ω * Z ω ∂μ + x * y * z := by
  have h1 : ∀ {U : Ω → ℝ}, MemLp U 4 μ → Integrable U μ := fun hU => hU.integrable (by norm_num)
  have h2 : ∀ {U V : Ω → ℝ}, MemLp U 4 μ → MemLp V 4 μ → Integrable (fun ω => U ω * V ω) μ :=
    fun hU hV => (hU.mono_exponent (p := 2) (by norm_num)).integrable_mul
      (hV.mono_exponent (p := 2) (by norm_num))
  have h3 : Integrable (fun ω => X ω * Y ω * Z ω) μ :=
    (hX.fun_mul (r := 2) hY).integrable_mul (hZ.mono_exponent (p := 2) (by norm_num))
  have hq : Integrable (fun ω => z * (X ω * Y ω) + y * (X ω * Z ω) + x * (Y ω * Z ω)) μ :=
    (((h2 hX hY).const_mul z).add ((h2 hX hZ).const_mul y)).add ((h2 hY hZ).const_mul x)
  have hl : Integrable (fun ω => y * z * X ω + x * z * Y ω + x * y * Z ω) μ :=
    (((h1 hX).const_mul _).add ((h1 hY).const_mul _)).add ((h1 hZ).const_mul _)
  have e : ∀ ω, (X ω + x) * (Y ω + y) * (Z ω + z) = X ω * Y ω * Z ω
      + (z * (X ω * Y ω) + y * (X ω * Z ω) + x * (Y ω * Z ω))
      + (y * z * X ω + x * z * Y ω + x * y * Z ω) + x * y * z := fun ω => by ring
  simp only [e]
  rw [integral_add _ (integrable_const _), integral_add _ hl, integral_add h3 hq,
    integral_add _ ((h2 hY hZ).const_mul x), integral_add ((h2 hX hY).const_mul z)
      ((h2 hX hZ).const_mul y), integral_add _ ((h1 hZ).const_mul _),
    integral_add ((h1 hX).const_mul _) ((h1 hY).const_mul _)]
  rotate_left
  · exact ((h1 hX).const_mul _).add ((h1 hY).const_mul _)
  · exact ((h2 hX hY).const_mul z).add ((h2 hX hZ).const_mul y)
  · exact h3.add hq
  · exact (h3.add hq).add hl
  simp only [integral_const_mul, hX0, hY0, hZ0, integral_const, probReal_univ, one_smul,
    mul_zero, add_zero]
  ring

/-- A product of two variables with fourth moments `B / m²` has mean `O(1/m)`. -/
theorem abs_integral_mul_le_of_integral_pow_four_le {X Y : Ω → ℝ} {B m : ℝ} (hm : 0 < m)
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hXB : ∫ ω, X ω ^ 4 ∂μ ≤ B / m ^ 2)
    (hYB : ∫ ω, Y ω ^ 4 ∂μ ≤ B / m ^ 2) : |∫ ω, X ω * Y ω ∂μ| ≤ (B + 1) / 2 / m := by
  have h : ∀ {U : Ω → ℝ}, MemLp U 4 μ → Integrable (fun ω => U ω ^ 4) μ := fun hU =>
    (hU.integrable_norm_pow four_ne_zero).congr
      (.of_forall fun ω => by simp [Even.pow_abs (show Even 4 by decide)])
  have hpt : ∀ x y : ℝ, |x * y| ≤ (m * (x ^ 4 + y ^ 4) + 2 / m) / 4 := fun x y => by
    have key : ∀ t : ℝ, t ^ 2 ≤ (m * t ^ 4 + 1 / m) / 2 := fun t => by
      have h0 : 0 ≤ (m * t ^ 2 - 1) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
      have e : (m * t ^ 2 - 1) ^ 2 / m = m * t ^ 4 + 1 / m - 2 * t ^ 2 := by field_simp; ring
      linarith
    have hxy : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    refine hxy.trans ?_
    have e : (m * (x ^ 4 + y ^ 4) + 2 / m) / 4
        = ((m * x ^ 4 + 1 / m) / 2 + (m * y ^ 4 + 1 / m) / 2) / 2 := by ring
    linarith [key x, key y]
  have hsum := (((h hX).add (h hY)).const_mul m).add (integrable_const (μ := μ) (2 / m))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hsum.div_const 4)
    (.of_forall fun ω => hpt _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_div, integral_add _ (integrable_const _), integral_const_mul,
    integral_add (h hX) (h hY), integral_const, probReal_univ, one_smul]
  · have h1 := mul_le_mul_of_nonneg_left (add_le_add hXB hYB) hm.le
    have e : (m * (B / m ^ 2 + B / m ^ 2) + 2 / m) / 4 = (B + 1) / 2 / m := by field_simp; ring
    linarith
  · exact ((h hX).add (h hY)).const_mul m

/-- The mean of `U V (W - E W)`, from bounds on the means of `U`, `V` and on the second and third
central moments. -/
theorem abs_integral_mul_mul_sub_integral_le {U V W : Ω → ℝ} (hU : MemLp U 4 μ)
    (hV : MemLp V 4 μ) (hW : MemLp W 4 μ) {M c t : ℝ} (hUM : |∫ ω, U ω ∂μ| ≤ M)
    (hVM : |∫ ω, V ω ∂μ| ≤ M)
    (hUW : |∫ ω, (U ω - ∫ ω, U ω ∂μ) * (W ω - ∫ ω, W ω ∂μ) ∂μ| ≤ c)
    (hVW : |∫ ω, (V ω - ∫ ω, V ω ∂μ) * (W ω - ∫ ω, W ω ∂μ) ∂μ| ≤ c)
    (hUVW : |∫ ω, (U ω - ∫ ω, U ω ∂μ) * (V ω - ∫ ω, V ω ∂μ) * (W ω - ∫ ω, W ω ∂μ) ∂μ| ≤ t) :
    |∫ ω, U ω * V ω * (W ω - ∫ ω, W ω ∂μ) ∂μ| ≤ t + 2 * M * c := by
  have h0 : ∀ {f : Ω → ℝ}, MemLp f 4 μ → ∫ ω, (f ω - ∫ ω, f ω ∂μ) ∂μ = 0 := fun hf => by
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have h := integral_add_const_mul_add_const_mul_add_const (μ := μ)
    (hU.sub (memLp_const (∫ ω, U ω ∂μ))) (hV.sub (memLp_const (∫ ω, V ω ∂μ)))
    (hW.sub (memLp_const (∫ ω, W ω ∂μ))) (h0 hU) (h0 hV) (h0 hW) (∫ ω, U ω ∂μ) (∫ ω, V ω ∂μ) 0
  simp only [Pi.sub_apply, sub_add_cancel, add_zero, zero_mul, mul_zero] at h
  rw [h]
  have hM : ∀ {a b : ℝ}, |a| ≤ M → |b| ≤ c → |a * b| ≤ M * c := fun ha hb =>
    abs_mul_le_mul_of_abs_le ha hb
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add hUVW (hM hVM hUW))
    (hM hUM hVW)).trans_eq ?_)
  ring

omit [IsProbabilityMeasure μ] in
/-- A bound on all third mixed moments passes to nonnegative mixtures. -/
theorem abs_integral_sum_mul_sum_mul_sum_le {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) {f g h : κ → Ω → ℝ} {B : ℝ}
    (hi : ∀ i j k, Integrable (fun ω => f i ω * g j ω * h k ω) μ)
    (hB : ∀ i j k, |∫ ω, f i ω * g j ω * h k ω ∂μ| ≤ B) :
    |∫ ω, (∑ i, w i * f i ω) * (∑ j, w j * g j ω) * (∑ k, w k * h k ω) ∂μ|
      ≤ (∑ i, w i) ^ 3 * B := by
  have key : ∀ {x : κ → ℝ} {M : ℝ}, (∀ i, |x i| ≤ M) → |∑ i, w i * x i| ≤ (∑ i, w i) * M :=
    fun hx => by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hx i) (hw i)
  have hexp : ∀ ω, (∑ i, w i * f i ω) * (∑ j, w j * g j ω) * (∑ k, w k * h k ω)
      = ∑ i, ∑ j, ∑ k, w i * (w j * (w k * (f i ω * g j ω * h k ω))) := fun ω => by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hi' : ∀ i j k, Integrable (fun ω => w i * (w j * (w k * (f i ω * g j ω * h k ω)))) μ :=
    fun i j k => (((hi i j k).const_mul _).const_mul _).const_mul _
  simp only [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => hi' _ _ _]
  simp_rw [integral_finsetSum _ fun j (_ : j ∈ Finset.univ) =>
      integrable_finsetSum _ fun k _ => hi' _ j k,
    integral_finsetSum _ fun k (_ : k ∈ Finset.univ) => hi' _ _ k, integral_const_mul,
    ← Finset.mul_sum]
  refine (key (M := (∑ i, w i) ^ 2 * B) fun i => ?_).trans_eq (by ring)
  exact (key (M := (∑ i, w i) * B) fun j => key fun k => hB i j k).trans_eq (by ring)

end MeasureTheory

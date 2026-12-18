/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.MixedSecondDifference
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The second-order variation of a compound Poisson functional

Let `K ∼ Poisson (r)`, `ω ∼ ρ` and `(u i, u' i)` i.i.d. of a law `π` on `ℝ × ℝ`, the coupling of two
laws `ν = π.map fst` and `ν' = π.map snd`. For `ψ` Lipschitz with bounded mixed second differences,
`𝔼 ψ (f ω + ∑_{i<K} u' i) - 𝔼 ψ (f ω + ∑_{i<K} u i)` equals `r` times the effect of replacing the
independent summand `u K` by `u' K`, up to `(r² / 2) M (𝔼 |u' - u|)²`
(`abs_integral_compound_sub_le`). This is the second-order Taylor bound in the transport distance
which turns stationarity of a Bethe functional into a Lipschitz estimate.

The proof telescopes the replacement one summand at a time
(`abs_sub_sub_sum_le_of_second_difference`), uses that the number of ordered pairs of summands has
mean `r² / 2` (`integral_sum_pairs_compound`), and that the mean of the single replacements is
`r` times the replacement of the `K`-th summand: the Chen–Stein identity
(`integral_sum_range_poissonMeasure`) and the invariance of the i.i.d. measure under swapping two
coordinates (`integral_infinitePi_comp_equiv` at `Equiv.swap`).
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Finset
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The sum of the first `n` coordinates is independent of the coordinate `n`. -/
theorem indepFun_sum_range_infinitePi (n : ℕ) {g : X → ℝ} (hg : Measurable g) :
    IndepFun (fun x : ℕ → X => ∑ i ∈ range n, g (x i)) (fun x : ℕ → X => x n)
      (infinitePi (fun _ : ℕ => μ)) := by
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ ω => ω)
    (fun _ => measurable_id)
  have h := hind.indepFun_finset (range n) {n} (by simp) measurable_pi_apply
  have hm1 : Measurable fun z : ↥(range n) → X => ∑ i, g (z i) :=
    Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)
  have hm2 : Measurable fun z : ↥({n} : Finset ℕ) → X => z ⟨n, by simp⟩ :=
    measurable_pi_apply (⟨n, by simp⟩ : ↥({n} : Finset ℕ))
  have := h.comp hm1 hm2
  convert this using 2
  · rename_i x
    simp only [Function.comp_apply]
    exact (Finset.sum_coe_sort (range n) fun i => g (x i)).symm
  · rfl

/-- **Independence of the next summand**: the mean of a function of the sum of the first `n`
coordinates and of the `n`-th coordinate is the mean of its mean over the `n`-th coordinate. -/
theorem integral_sum_range_infinitePi (n : ℕ) (h : ℝ → X → ℝ)
    (hh : Measurable fun z : ℝ × X => h z.1 z.2) {g : X → ℝ} (hg : Measurable g)
    (hb : ∃ C, ∀ᵐ y ∂μ, ∀ w, |h w y| ≤ C) :
    ∫ x, h (∑ i ∈ range n, g (x i)) (x n) ∂infinitePi (fun _ : ℕ => μ) =
      ∫ x, ∫ y, h (∑ i ∈ range n, g (x i)) y ∂μ ∂infinitePi (fun _ : ℕ => μ) := by
  have hI := indepFun_sum_range_infinitePi (μ := μ) n hg
  have hm1 : Measurable fun x : ℕ → X => ∑ i ∈ range n, g (x i) :=
    Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)
  have hm2 : Measurable fun x : ℕ → X => x n := measurable_pi_apply n
  have := integral_map (μ := infinitePi (fun _ : ℕ => μ))
    (φ := fun x : ℕ → X => (∑ i ∈ range n, g (x i), x n)) (f := fun z : ℝ × X => h z.1 z.2)
    (hm1.prodMk hm2).aemeasurable hh.aestronglyMeasurable
  rw [hI.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    infinitePi_map_eval (fun _ : ℕ => μ) n] at this
  obtain ⟨C, hC⟩ := hb
  have hP : IsProbabilityMeasure ((infinitePi fun _ : ℕ => μ).map
      fun x : ℕ → X => ∑ i ∈ range n, g (x i)) :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  rw [← this, integral_prod]
  · rw [integral_map hm1.aemeasurable (by
      have : Measurable fun w : ℝ => ∫ y, h w y ∂μ := hh.stronglyMeasurable.integral_prod_right'
        |>.measurable
      exact this.aestronglyMeasurable)]
  · refine .of_bound hh.aestronglyMeasurable C ?_
    filter_upwards [(measurePreserving_snd (μ := (infinitePi fun _ : ℕ => μ).map
      fun x : ℕ → X => ∑ i ∈ range n, g (x i)) (ν := μ)).quasiMeasurePreserving.ae hC] with z hz
    exact hz z.1

open scoped NNReal

/-- **Chen–Stein for a symmetric sum**: if the `k`-th term of the `n`-th sum depends only on `n`,
the mean of the sum over a Poisson number of terms is `λ` times the mean of the `(n + 1)`-st
term, evaluated at `n + 1`. -/
theorem integral_sum_range_poissonMeasure {r : ℝ≥0} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hab : ∀ n k, k < n → a n k = b n)
    (hb : Integrable (fun n => b (n + 1)) (poissonMeasure r)) :
    ∫ n, ∑ k ∈ range n, a n k ∂poissonMeasure r = r * ∫ n, b (n + 1) ∂poissonMeasure r := by
  have := integral_smul_poissonMeasure (r := r) (f := b) hb
  simp only [smul_eq_mul] at this
  rw [← this]
  refine integral_congr_ae (.of_forall fun n => ?_)
  simp only
  rw [sum_congr rfl fun k hk => hab n k (mem_range.1 hk), sum_const, card_range, nsmul_eq_mul]

section Compound

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
  {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]

/-- A function of `(n, ω, x)` which is measurable in `(ω, x)` for each `n` is measurable. -/
theorem measurable_of_nat_prod {Y : Type*} [MeasurableSpace Y] {F : (ℕ × Ω) × Y → ℝ}
    (hF : ∀ n : ℕ, Measurable fun p : Ω × Y => F ((n, p.1), p.2)) : Measurable F := by
  have : Measurable fun p : ℕ × (Ω × Y) => F ((p.1, p.2.1), p.2.2) :=
    measurable_from_prod_countable_right fun n => hF n
  exact this.comp MeasurableEquiv.prodAssoc.measurable

omit [IsProbabilityMeasure ρ] in
theorem ae_forall_abs_sub_le_infinitePi {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ => π), ∀ i, |(x i).2 - (x i).1| ≤ B :=
  ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => π) i).quasiMeasurePreserving.ae hπ

/-- The integrand of the second-order remainder is dominated by a polynomial in `K`. -/
theorem integrable_of_ae_le_poly {r : ℝ≥0} {F : (ℕ × Ω) × (ℕ → ℝ × ℝ) → ℝ} {C : ℝ} {m : ℕ}
    (hF : Measurable F) (hle : ∀ᵐ q ∂(((poissonMeasure r).prod ρ).prod
      (infinitePi fun _ : ℕ => π)), |F q| ≤ C * (q.1.1 : ℝ) ^ m) :
    Integrable F (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := by
  refine Integrable.mono' (g := fun q => C * (q.1.1 : ℝ) ^ m) ?_ hF.aestronglyMeasurable
    (hle.mono fun q hq => by simpa using hq)
  have h1 : Integrable (fun n : ℕ => C * (n : ℝ) ^ m) (poissonMeasure r) :=
    (integrable_pow_natCast_poissonMeasure r m).const_mul C
  exact (h1.comp_fst (ν := ρ)).comp_fst (ν := infinitePi fun _ : ℕ => π)


/-- Fubini for the Poisson compound space. -/
theorem integral_compound_eq {r : ℝ≥0} {F : (ℕ × Ω) × (ℕ → ℝ × ℝ) → ℝ}
    (hF : Integrable F (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π))) :
    ∫ q, F q ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) =
      ∫ n, ∫ ω, ∫ x, F ((n, ω), x) ∂infinitePi (fun _ : ℕ => π) ∂ρ ∂poissonMeasure r := by
  rw [integral_prod _ hF]
  exact integral_prod (fun z : ℕ × Ω => ∫ x, F (z, x) ∂infinitePi (fun _ : ℕ => π))
    hF.integral_prod_left


theorem sum_range_natCast_eq (n : ℕ) : ∑ k ∈ range n, (k : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Two distinct coordinates of the coupled sequence have independent increments. -/
theorem integral_abs_mul_abs_infinitePi {i k : ℕ} (hik : i ≠ k) :
    ∫ x, |(x i).2 - (x i).1| * |(x k).2 - (x k).1| ∂infinitePi (fun _ : ℕ => π) =
      (∫ y, |y.2 - y.1| ∂π) ^ 2 := by
  have hm : AEStronglyMeasurable (fun y : ℝ × ℝ => |y.2 - y.1|) π := by fun_prop
  rw [sq]
  exact integral_infinitePi_mul_of_ne π hik hm hm

theorem integrable_sum_pairs_compound {r : ℝ≥0} {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) :
    Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) => ∑ k ∈ range q.1.1, ∑ i ∈ range k,
      |(q.2 i).2 - (q.2 i).1| * |(q.2 k).2 - (q.2 k).1|)
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := by
  have hB := ae_forall_abs_sub_le_infinitePi hπ
  have hmeas : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) => ∑ k ∈ range q.1.1, ∑ i ∈ range k,
      |(q.2 i).2 - (q.2 i).1| * |(q.2 k).2 - (q.2 k).1| :=
    measurable_of_nat_prod fun n => by dsimp only; fun_prop
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hπ.exists.choose_spec
  refine integrable_of_ae_le_poly (C := B ^ 2) (m := 2) hmeas ?_
  have h2 : ∀ᵐ q ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)),
      ∀ i, |(q.2 i).2 - (q.2 i).1| ≤ B :=
    (measurePreserving_snd (μ := (poissonMeasure r).prod ρ)
      (ν := infinitePi fun _ : ℕ => π)).quasiMeasurePreserving.ae hB
  filter_upwards [h2] with q hq
  have hterm : ∀ k i, |(q.2 i).2 - (q.2 i).1| * |(q.2 k).2 - (q.2 k).1| ≤ B ^ 2 := fun k i => by
    rw [sq]
    exact mul_le_mul (hq i) (hq k) (abs_nonneg _) hB0
  rw [abs_of_nonneg (sum_nonneg fun k _ => sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  calc ∑ k ∈ range q.1.1, ∑ i ∈ range k, |(q.2 i).2 - (q.2 i).1| * |(q.2 k).2 - (q.2 k).1|
      ≤ ∑ k ∈ range q.1.1, ∑ i ∈ range q.1.1, B ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        calc _ ≤ ∑ i ∈ range k, B ^ 2 := sum_le_sum fun i _ => hterm k i
          _ ≤ ∑ i ∈ range q.1.1, B ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.1 hk).le)
              fun _ _ _ => sq_nonneg B
    _ = B ^ 2 * (q.1.1 : ℝ) ^ 2 := by simp; ring

/-- **The mean number of ordered pairs** in the second-order remainder. -/
theorem integral_sum_pairs_compound {r : ℝ≥0} {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) :
    ∫ q, ∑ k ∈ range q.1.1, ∑ i ∈ range k, |(q.2 i).2 - (q.2 i).1| * |(q.2 k).2 - (q.2 k).1|
      ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) =
    (r : ℝ) ^ 2 / 2 * (∫ y, |y.2 - y.1| ∂π) ^ 2 := by
  have hB := ae_forall_abs_sub_le_infinitePi hπ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hπ.exists.choose_spec
  have hint := integrable_sum_pairs_compound (ρ := ρ) (r := r) hπ
  rw [integral_compound_eq hint]
  have hI : ∀ i k : ℕ, Integrable (fun x : ℕ → ℝ × ℝ => |(x i).2 - (x i).1| *
      |(x k).2 - (x k).1|) (infinitePi fun _ : ℕ => π) := fun i k => by
    refine .of_bound (by fun_prop) (B ^ 2) ?_
    filter_upwards [hB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), sq]
    exact mul_le_mul (hx i) (hx k) (abs_nonneg _) hB0
  have hin : ∀ n : ℕ, ∫ x, ∑ k ∈ range n, ∑ i ∈ range k, |(x i).2 - (x i).1| *
      |(x k).2 - (x k).1| ∂infinitePi (fun _ : ℕ => π) =
      (n * (n - 1) / 2 : ℝ) * (∫ y, |y.2 - y.1| ∂π) ^ 2 := fun n => by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => hI i k]
    have : ∀ k ∈ range n, ∫ x, ∑ i ∈ range k, |(x i).2 - (x i).1| * |(x k).2 - (x k).1|
        ∂infinitePi (fun _ : ℕ => π) = k * (∫ y, |y.2 - y.1| ∂π) ^ 2 := fun k _ => by
      rw [integral_finsetSum _ fun i _ => hI i k, sum_congr rfl fun i hi =>
        integral_abs_mul_abs_infinitePi (mem_range.1 hi).ne, sum_const, card_range, nsmul_eq_mul]
    rw [sum_congr rfl this, ← sum_mul, sum_range_natCast_eq]
  simp only [hin, integral_const, probReal_univ, one_smul]
  have h2 := integral_descFactorial_two_poissonMeasure r
  rw [integral_mul_const, integral_div, h2]


theorem ae_forall_abs_sub_le_compound {r : ℝ≥0} {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) :
    ∀ᵐ q ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)),
      ∀ i, |(q.2 i).2 - (q.2 i).1| ≤ B :=
  (measurePreserving_snd (μ := (poissonMeasure r).prod ρ)
    (ν := infinitePi fun _ : ℕ => π)).quasiMeasurePreserving.ae
      (ae_forall_abs_sub_le_infinitePi hπ)

variable (f) in
theorem integrable_sum_replace_compound {r : ℝ≥0} {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B)
    (hf : Measurable f) :
    Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) => ∑ k ∈ range q.1.1,
      (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + ((q.2 k).2 - (q.2 k).1)) -
        ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1)))
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := by
  have hψ' : ∀ x y, |ψ x - ψ y| ≤ L * |x - y| := fun x y => by
    simpa [Real.dist_eq] using hψ.dist_le_mul x y
  have hψm := hψ.continuous.measurable
  refine integrable_of_ae_le_poly (C := L * B) (m := 1) (measurable_of_nat_prod fun n => by
    dsimp only; fun_prop) ?_
  filter_upwards [ae_forall_abs_sub_le_compound (ρ := ρ) (r := r) hπ] with q hq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range q.1.1, |ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 +
        ((q.2 k).2 - (q.2 k).1)) - ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1)|
      ≤ ∑ k ∈ range q.1.1, L * B := sum_le_sum fun k _ => by
        refine (hψ' _ _).trans ?_
        simp only [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (hq k) L.2
    _ = L * B * (q.1.1 : ℝ) ^ 1 := by simp; ring

variable (f) in
theorem integrable_replace_last_compound {r : ℝ≥0} {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B)
    (hf : Measurable f) :
    Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) =>
      (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).2) -
        ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).1)))
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := by
  have hψ' : ∀ x y, |ψ x - ψ y| ≤ L * |x - y| := fun x y => by
    simpa [Real.dist_eq] using hψ.dist_le_mul x y
  have hψm := hψ.continuous.measurable
  refine integrable_of_ae_le_poly (C := L * B) (m := 0) (measurable_of_nat_prod fun n => by
    dsimp only; fun_prop) ?_
  filter_upwards [ae_forall_abs_sub_le_compound (ρ := ρ) (r := r) hπ] with q hq
  refine (hψ' _ _).trans ?_
  simp only [add_sub_add_left_eq_sub, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (hq _) L.2

variable (f) in
theorem integrable_sub_compound {r : ℝ≥0} {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B)
    (hf : Measurable f) :
    Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) =>
      ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).2) - ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1))
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := by
  have hψ' : ∀ x y, |ψ x - ψ y| ≤ L * |x - y| := fun x y => by
    simpa [Real.dist_eq] using hψ.dist_le_mul x y
  have hψm := hψ.continuous.measurable
  refine integrable_of_ae_le_poly (C := L * B) (m := 1) (measurable_of_nat_prod fun n => by
    dsimp only; fun_prop) ?_
  filter_upwards [ae_forall_abs_sub_le_compound (ρ := ρ) (r := r) hπ] with q hq
  refine (hψ' _ _).trans ?_
  have : ∑ i ∈ range q.1.1, (q.2 i).2 - ∑ i ∈ range q.1.1, (q.2 i).1 =
      ∑ i ∈ range q.1.1, ((q.2 i).2 - (q.2 i).1) := (sum_sub_distrib _ _).symm
  rw [add_sub_add_left_eq_sub, this, pow_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) L.2
  calc ∑ i ∈ range q.1.1, |(q.2 i).2 - (q.2 i).1| ≤ ∑ i ∈ range q.1.1, B :=
        sum_le_sum fun i _ => hq i
    _ = B * q.1.1 := by simp; ring

/-- **Replacing one term of a Poisson sum**: the mean of the sum over `k < K` of the effect of
replacing the `k`-th summand `u k` by `u' k` is `λ` times the effect of replacing the independent
`K`-th summand (Chen–Stein identity and exchangeability). -/
theorem integral_sum_replace_compound {r : ℝ≥0} (hf : Measurable f) {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) :
    ∫ q, ∑ k ∈ range q.1.1, (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 +
        ((q.2 k).2 - (q.2 k).1)) - ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1))
      ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) =
    r * ∫ q, (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).2) -
        ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).1))
      ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := by
  have hψ' : ∀ x y, |ψ x - ψ y| ≤ L * |x - y| := fun x y => by
    simpa [Real.dist_eq] using hψ.dist_le_mul x y
  have hB := ae_forall_abs_sub_le_infinitePi hπ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hπ.exists.choose_spec
  have hLB : (0 : ℝ) ≤ L * B := mul_nonneg L.2 hB0
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ → Ω × (ℕ → ℝ × ℝ) → ℝ, t = fun n k z =>
      ψ (f z.1 + ∑ i ∈ range n, (z.2 i).1 + ((z.2 k).2 - (z.2 k).1)) -
        ψ (f z.1 + ∑ i ∈ range n, (z.2 i).1) := ⟨_, rfl⟩
  have htm : ∀ n k, Measurable (t n k) := fun n k => by
    rw [ht]
    have := hψ.continuous.measurable
    fun_prop
  have htb : ∀ n k, ∀ᵐ z ∂(ρ.prod (infinitePi fun _ : ℕ => π)), |t n k z| ≤ L * B := fun n k => by
    have : ∀ᵐ z ∂(ρ.prod (infinitePi fun _ : ℕ => π)), ∀ i, |(z.2 i).2 - (z.2 i).1| ≤ B :=
      (measurePreserving_snd (μ := ρ) (ν := infinitePi fun _ : ℕ => π)).quasiMeasurePreserving.ae
        hB
    filter_upwards [this] with z hz
    rw [ht]
    refine (hψ' _ _).trans ?_
    simp only [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (hz k) L.2
  have hti : ∀ n k, Integrable (t n k) (ρ.prod (infinitePi fun _ : ℕ => π)) := fun n k =>
    .of_bound (htm n k).aestronglyMeasurable (L * B) ((htb n k).mono fun z hz => by
      rwa [Real.norm_eq_abs])
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → ℝ, a = fun n k => ∫ z, t n k z ∂(ρ.prod
    (infinitePi fun _ : ℕ => π)) := ⟨_, rfl⟩
  have hab : ∀ n k, |a n k| ≤ L * B := fun n k => by
    rw [ha]
    exact (abs_integral_le_integral_abs).trans (by
      have := integral_mono_ae (hti n k).abs (integrable_const (L * B)) (htb n k)
      simpa using this)
  have hswap : ∀ n k, k < n → a n k = a n (n - 1) := fun n k hk => by
    have hn1 : n - 1 < n := by omega
    simp only [ha]
    rw [integral_prod _ (hti n k), integral_prod _ (hti n (n - 1))]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    have hs := integral_infinitePi_comp_equiv π (Equiv.swap k (n - 1)) (fun x => t n k (ω, x))
    refine hs.trans (integral_congr_ae (.of_forall fun x => ?_))
    have hsum : ∑ i ∈ range n, (x (Equiv.swap k (n - 1) i)).1 = ∑ i ∈ range n, (x i).1 :=
      Equiv.Perm.sum_comp (Equiv.swap k (n - 1)) (range n) (fun i => (x i).1) fun i hi => by
        by_contra hne
        rw [mem_coe, mem_range, not_lt] at hne
        have hi' : Equiv.swap k (n - 1) i ≠ i := hi
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hi'
        exact hi' rfl
    simp only [ht, Function.comp_apply, hsum, Equiv.swap_apply_left]
  have hb : Integrable (fun n => a (n + 1) (n + 1 - 1)) (poissonMeasure r) :=
    .of_bound .of_discrete (L * B) (.of_forall fun n => by
      rw [Real.norm_eq_abs]; exact hab _ _)
  have hCS := integral_sum_range_poissonMeasure hswap (b := fun n => a n (n - 1)) hb
  have hTi := integrable_sum_replace_compound f (ρ := ρ) (r := r) hψ hπ hf
  have hFi := integrable_replace_last_compound f (ρ := ρ) (r := r) hψ hπ hf
  rw [integral_compound_eq hTi, integral_compound_eq hFi]
  have e1 : ∀ n : ℕ, ∫ ω, ∫ x, ∑ k ∈ range n, t n k (ω, x) ∂infinitePi (fun _ : ℕ => π) ∂ρ =
      ∑ k ∈ range n, a n k := fun n => by
    have hint : Integrable (fun z : Ω × (ℕ → ℝ × ℝ) => ∑ k ∈ range n, t n k z)
        (ρ.prod (infinitePi fun _ : ℕ => π)) := integrable_finsetSum _ fun k _ => hti n k
    rw [← integral_prod (fun z : Ω × (ℕ → ℝ × ℝ) => ∑ k ∈ range n, t n k z) hint,
      integral_finsetSum _ fun k _ => hti n k]
    simp only [ha]
  have e1' : ∀ n : ℕ, ∫ ω, ∫ x, ∑ k ∈ range n, (ψ (f ω + ∑ i ∈ range n, (x i).1 +
      ((x k).2 - (x k).1)) - ψ (f ω + ∑ i ∈ range n, (x i).1)) ∂infinitePi (fun _ : ℕ => π) ∂ρ =
      ∑ k ∈ range n, a n k := fun n => by simpa only [ht] using e1 n
  have e2 : ∀ n : ℕ, ∫ ω, ∫ x, (ψ (f ω + ∑ i ∈ range n, (x i).1 + (x n).2) -
      ψ (f ω + ∑ i ∈ range n, (x i).1 + (x n).1)) ∂infinitePi (fun _ : ℕ => π) ∂ρ =
      a (n + 1) n := fun n => by
    rw [ha]
    simp only
    rw [integral_prod _ (hti (n + 1) n)]
    refine integral_congr_ae (.of_forall fun ω => integral_congr_ae (.of_forall fun x => ?_))
    simp only [ht, sum_range_succ]
    congr 2 <;> ring
  simp only [e1', e2]
  rw [hCS]
  simp

/-- **The second-order variation of a compound Poisson functional**: replacing the i.i.d.
summands `u i` by the coupled `u' i` changes `𝔼 ψ (f ω + ∑_{i<K} u i)` by `r` times the change
of replacing the independent summand `u K` by `u' K`, up to `(r² / 2) M (𝔼 |u' - u|)²`, if `ψ` is
Lipschitz with mixed second differences `|ψ (s + a + b) - ψ (s + a) - ψ (s + b) + ψ s| ≤ M |a| |b|`
and `|u' - u|` is bounded. -/
theorem abs_integral_compound_sub_le {r : ℝ≥0} (hf : Measurable f) {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s a b, |ψ (s + a + b) - ψ (s + a) - ψ (s + b) + ψ s| ≤ M * |a| * |b|) {B : ℝ}
    (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) :
    |∫ q, (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).2) -
          ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1))
        ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) -
      r * ∫ q, (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).2) -
          ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).1))
        ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π))| ≤
    (r : ℝ) ^ 2 / 2 * M * (∫ y, |y.2 - y.1| ∂π) ^ 2 := by
  have hTi := integrable_sum_replace_compound f (ρ := ρ) (r := r) hψ hπ hf
  have hDi := integrable_sub_compound f (ρ := ρ) (r := r) hψ hπ hf
  have hQi := integrable_sum_pairs_compound (ρ := ρ) (r := r) hπ
  rw [← integral_sum_replace_compound hf hψ hπ, ← integral_sub hDi hTi]
  have hQ := integral_sum_pairs_compound (ρ := ρ) (r := r) hπ
  calc _ ≤ ∫ q, |(ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).2) -
          ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1)) - ∑ k ∈ range q.1.1,
        (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + ((q.2 k).2 - (q.2 k).1)) -
          ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1))|
        ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q, M * ∑ k ∈ range q.1.1, ∑ i ∈ range k,
        |(q.2 i).2 - (q.2 i).1| * |(q.2 k).2 - (q.2 k).1|
        ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := by
      refine integral_mono_of_nonneg (.of_forall fun q => abs_nonneg _)
        (hQi.const_mul M) (.of_forall fun q => ?_)
      have h := abs_sub_sub_sum_le_of_second_difference hM
        (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1) (fun i => (q.2 i).2 - (q.2 i).1) q.1.1
      have hs : f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 +
          ∑ i ∈ range q.1.1, ((q.2 i).2 - (q.2 i).1) =
          f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).2 := by
        rw [sum_sub_distrib]; ring
      rw [hs] at h
      refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hM0)
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = (r : ℝ) ^ 2 / 2 * M * (∫ y, |y.2 - y.1| ∂π) ^ 2 := by
      rw [integral_const_mul, hQ]; ring

end Compound

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
  {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]

/-- The law of `f ω + ∑_{i<K} u i` for `K ∼ Poisson r`, `ω ∼ ρ` and `u i ∼ ν` i.i.d. -/
noncomputable def compoundLaw {Ω : Type*} [MeasurableSpace Ω] (r : ℝ≥0) (ρ : Measure Ω)
    (f : Ω → ℝ) (ν : Measure ℝ) : Measure ℝ :=
  (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)).map
    fun q => f q.1.2 + ∑ i ∈ range q.1.1, q.2 i

/-- The law of the compound sum is a probability measure. -/
theorem isProbabilityMeasure_compoundLaw {r : ℝ≥0} (hf : Measurable f) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (compoundLaw r ρ f ν) := by
  have hs : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ) => f q.1.2 + ∑ i ∈ range q.1.1, q.2 i :=
    measurable_of_nat_prod fun n => by dsimp only; fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance

omit [IsProbabilityMeasure ρ] in
/-- Mapping the summands of the coupled sequence maps the law of the compound sum. -/
theorem map_compound_eq {r : ℝ≥0} (hf : Measurable f) {e : ℝ × ℝ → ℝ} (he : Measurable e) :
    (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)).map
      (fun q => f q.1.2 + ∑ i ∈ range q.1.1, e (q.2 i)) = compoundLaw r ρ f (π.map e) := by
  have hφ : Measurable fun x : ℕ → ℝ × ℝ => fun i => e (x i) :=
    measurable_pi_iff.2 fun i => he.comp (measurable_pi_apply i)
  have h1 : (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)).map
      (Prod.map id fun x : ℕ → ℝ × ℝ => fun i => e (x i)) =
      ((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π.map e) := by
    rw [← Measure.map_prod_map _ _ measurable_id hφ, Measure.map_id,
      infinitePi_map_pi (f := fun _ => e) (fun _ => π) fun _ => he]
  have hm : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ) => f q.1.2 + ∑ i ∈ range q.1.1, q.2 i :=
    measurable_of_nat_prod fun n => by dsimp only; fun_prop
  rw [compoundLaw, ← h1, Measure.map_map hm (measurable_id.prodMap hφ)]
  rfl

/-- **The independent summand `u K`** of the compound sum has the law `π`, independent of the
sum `f ω + ∑_{i<K} u i`. -/
theorem integral_replace_last_eq {r : ℝ≥0} (hf : Measurable f) {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {B : ℝ} (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) :
    ∫ q, (ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).2) -
        ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + (q.2 q.1.1).1))
      ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) =
    ∫ w, ∫ y, (ψ (w + y.2) - ψ (w + y.1)) ∂π ∂compoundLaw r ρ f (π.map Prod.fst) := by
  have hψ' : ∀ x y, |ψ x - ψ y| ≤ L * |x - y| := fun x y => by
    simpa [Real.dist_eq] using hψ.dist_le_mul x y
  have hψm := hψ.continuous.measurable
  have hHm : Measurable fun z : ℝ × (ℝ × ℝ) => ψ (z.1 + z.2.2) - ψ (z.1 + z.2.1) := by fun_prop
  have hHb : ∀ᵐ y ∂π, ∀ w, |ψ (w + y.2) - ψ (w + y.1)| ≤ L * B := by
    filter_upwards [hπ] with y hy w
    refine (hψ' _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left hy L.2
  have hGm : Measurable fun w : ℝ => ∫ y, (ψ (w + y.2) - ψ (w + y.1)) ∂π :=
    hHm.stronglyMeasurable.integral_prod_right'.measurable
  have hGb : ∀ w, |∫ y, (ψ (w + y.2) - ψ (w + y.1)) ∂π| ≤ L * B := fun w => by
    have := norm_integral_le_of_norm_le_const (μ := π) (C := L * B)
      (f := fun y => ψ (w + y.2) - ψ (w + y.1)) (hHb.mono fun y hy => by
        rw [Real.norm_eq_abs]; exact hy w)
    simpa using this
  rw [← map_compound_eq hf measurable_fst]
  have hs : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) =>
      f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 := measurable_of_nat_prod fun n => by
    dsimp only; fun_prop
  rw [integral_map hs.aemeasurable hGm.aestronglyMeasurable]
  have hGi : Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) => ∫ y, (ψ (f q.1.2 +
      ∑ i ∈ range q.1.1, (q.2 i).1 + y.2) - ψ (f q.1.2 + ∑ i ∈ range q.1.1, (q.2 i).1 + y.1)) ∂π)
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) :=
    .of_bound (hGm.comp hs).aestronglyMeasurable (L * B) (.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hGb _)
  have hFi := integrable_replace_last_compound f (ρ := ρ) (r := r) hψ hπ hf
  rw [integral_compound_eq hFi, integral_compound_eq hGi]
  refine integral_congr_ae (.of_forall fun n => integral_congr_ae (.of_forall fun ω => ?_))
  have hh : Measurable fun z : ℝ × (ℝ × ℝ) =>
      ψ (f ω + z.1 + z.2.2) - ψ (f ω + z.1 + z.2.1) := by fun_prop
  exact integral_sum_range_infinitePi (μ := π) n
    (fun w y => ψ (f ω + w + y.2) - ψ (f ω + w + y.1)) hh measurable_fst
    ⟨L * B, by filter_upwards [hHb] with y hy w using by simpa [add_assoc] using hy (f ω + w)⟩

/-- **The second-order variation of a compound Poisson functional, on the laws**: for `ν` and `ν'`
coupled by `π` with `|u' - u| ≤ B`, `∫ ψ d(law ν') - ∫ ψ d(law ν)` is `r` times the effect of
adding an independent summand of law `ν'` instead of `ν`, up to `(r² / 2) M (𝔼 |u' - u|)²`. -/
theorem abs_integral_compoundLaw_sub_le {r : ℝ≥0} (hf : Measurable f) {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s a b, |ψ (s + a + b) - ψ (s + a) - ψ (s + b) + ψ s| ≤ M * |a| * |b|) {B : ℝ}
    (hπ : ∀ᵐ y ∂π, |y.2 - y.1| ≤ B) (h₁ : Integrable ψ (compoundLaw r ρ f (π.map Prod.fst)))
    (h₂ : Integrable ψ (compoundLaw r ρ f (π.map Prod.snd))) :
    |∫ w, ψ w ∂compoundLaw r ρ f (π.map Prod.snd) -
        ∫ w, ψ w ∂compoundLaw r ρ f (π.map Prod.fst) -
      r * ∫ w, ∫ y, (ψ (w + y.2) - ψ (w + y.1)) ∂π ∂compoundLaw r ρ f (π.map Prod.fst)| ≤
    (r : ℝ) ^ 2 / 2 * M * (∫ y, |y.2 - y.1| ∂π) ^ 2 := by
  have hψm := hψ.continuous.measurable
  have hs : ∀ e : ℝ × ℝ → ℝ, Measurable e → Measurable fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) =>
      f q.1.2 + ∑ i ∈ range q.1.1, e (q.2 i) := fun e he =>
    measurable_of_nat_prod fun n => by dsimp only; fun_prop
  have key : ∀ e : ℝ × ℝ → ℝ, Measurable e → Integrable ψ (compoundLaw r ρ f (π.map e)) →
      ∫ w, ψ w ∂compoundLaw r ρ f (π.map e) = ∫ q, ψ (f q.1.2 + ∑ i ∈ range q.1.1, e (q.2 i))
        ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := fun e he _ => by
    rw [← map_compound_eq hf he, integral_map (hs e he).aemeasurable hψm.aestronglyMeasurable]
  have hi : ∀ e : ℝ × ℝ → ℝ, (he : Measurable e) → Integrable ψ (compoundLaw r ρ f (π.map e)) →
      Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ × ℝ) => ψ (f q.1.2 + ∑ i ∈ range q.1.1, e (q.2 i)))
        (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => π)) := fun e he h => by
    rw [← map_compound_eq hf he] at h
    exact (integrable_map_measure hψm.aestronglyMeasurable (hs e he).aemeasurable).1 h
  rw [key _ measurable_snd h₂, key _ measurable_fst h₁, ← integral_sub (hi _ measurable_snd h₂)
    (hi _ measurable_fst h₁), ← integral_replace_last_eq hf hψ hπ]
  exact abs_integral_compound_sub_le hf hψ hM0 hM hπ


omit [IsProbabilityMeasure ρ] in
/-- Mapping the compound sum by `e` is the compound sum followed by `e`. -/
theorem map_compoundLaw {r : ℝ≥0} (hf : Measurable f) {e : ℝ → ℝ} (he : Measurable e)
    (ν : Measure ℝ) : (compoundLaw r ρ f ν).map e =
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)).map
        fun q => e (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i) := by
  have hs : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ) => f q.1.2 + ∑ i ∈ range q.1.1, q.2 i :=
    measurable_of_nat_prod fun n => by dsimp only; fun_prop
  rw [compoundLaw, Measure.map_map he hs]
  rfl

/-- A Lipschitz function is integrable for the law of the compound sum of bounded summands. -/
theorem integrable_compoundLaw_of_lipschitz {r : ℝ≥0} (hf : Measurable f) (hfi : Integrable f ρ)
    {ψ : ℝ → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {b : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ b) : Integrable ψ (compoundLaw r ρ f ν) := by
  have hψm := hψ.continuous.measurable
  have hs : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ) => f q.1.2 + ∑ i ∈ range q.1.1, q.2 i :=
    measurable_of_nat_prod fun n => by dsimp only; fun_prop
  rw [compoundLaw, integrable_map_measure hψm.aestronglyMeasurable hs.aemeasurable]
  have hae : ∀ᵐ q ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)),
      ∀ i, |q.2 i| ≤ b :=
    (measurePreserving_snd (μ := (poissonMeasure r).prod ρ)
      (ν := infinitePi fun _ : ℕ => ν)).quasiMeasurePreserving.ae
        (ae_all_iff.2 fun i =>
          (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae hν)
  have h1 : Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ) => |ψ 0| + L * (|f q.1.2| + b * q.1.1))
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) := by
    refine (integrable_const _).add (Integrable.const_mul ?_ _)
    refine Integrable.add ?_ (Integrable.const_mul ?_ _)
    · exact (hfi.abs.comp_snd (μ := poissonMeasure r)).comp_fst
        (ν := infinitePi fun _ : ℕ => ν)
    · exact (integrable_id_poissonMeasure r).comp_fst (ν := ρ) |>.comp_fst
        (ν := infinitePi fun _ : ℕ => ν)
  refine h1.mono' (hψm.comp hs).aestronglyMeasurable (hae.mono fun q hq => ?_)
  have hsum : |∑ i ∈ range q.1.1, q.2 i| ≤ b * q.1.1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range q.1.1, |q.2 i| ≤ ∑ i ∈ range q.1.1, b := sum_le_sum fun i _ => hq i
      _ = b * q.1.1 := by simp; ring
  have := hψ.dist_le_mul (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
  rw [Real.norm_eq_abs]
  calc |ψ (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i)|
      ≤ |ψ 0| + |ψ (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i) - ψ 0| := by
        have := abs_add_le (ψ 0) (ψ (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i) - ψ 0)
        rw [add_sub_cancel] at this
        linarith
    _ ≤ |ψ 0| + L * (|f q.1.2| + b * q.1.1) := by
        refine add_le_add le_rfl (this.trans (mul_le_mul_of_nonneg_left ?_ L.2))
        exact (abs_add_le _ _).trans (add_le_add le_rfl hsum)
/-- **A Lipschitz function of the compound sum**: with `K ∼ Poisson r` summands of size at most
`b`, the sum moves `ψ` by at most `L b 𝔼 K = L b r` on average. -/
theorem abs_integral_compoundLaw_sub_le_of_lipschitz {r : ℝ≥0} (hf : Measurable f)
    (hfi : Integrable f ρ) {ψ : ℝ → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {b : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ b) :
    |∫ w, ψ w ∂compoundLaw r ρ f ν - ∫ ω, ψ (f ω) ∂ρ| ≤ L * b * r := by
  have hψm := hψ.continuous.measurable
  have hs : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ) => f q.1.2 + ∑ i ∈ range q.1.1, q.2 i :=
    measurable_of_nat_prod fun n => by dsimp only; fun_prop
  have hfm : Measurable fun q : (ℕ × Ω) × (ℕ → ℝ) => f q.1.2 := by fun_prop
  have hae : ∀ᵐ q ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)),
      ∀ i, |q.2 i| ≤ b :=
    (measurePreserving_snd (μ := (poissonMeasure r).prod ρ)
      (ν := infinitePi fun _ : ℕ => ν)).quasiMeasurePreserving.ae
        (ae_all_iff.2 fun i =>
          (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae hν)
  have hmpΩ : MeasurePreserving (fun q : (ℕ × Ω) × (ℕ → ℝ) => q.1.2)
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) ρ :=
    (measurePreserving_snd (μ := poissonMeasure r) (ν := ρ)).comp
      (measurePreserving_fst (μ := (poissonMeasure r).prod ρ) (ν := infinitePi fun _ : ℕ => ν))
  have hmpK : MeasurePreserving (fun q : (ℕ × Ω) × (ℕ → ℝ) => q.1.1)
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) (poissonMeasure r) :=
    (measurePreserving_fst (μ := poissonMeasure r) (ν := ρ)).comp
      (measurePreserving_fst (μ := (poissonMeasure r).prod ρ) (ν := infinitePi fun _ : ℕ => ν))
  have hK : Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ) => (q.1.1 : ℝ))
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) :=
    (integrable_id_poissonMeasure r).comp_fst (ν := ρ) |>.comp_fst
      (ν := infinitePi fun _ : ℕ => ν)
  have hψf : Integrable (fun ω => ψ (f ω)) ρ := by
    refine ((integrable_const |ψ 0|).add (hfi.abs.const_mul L)).mono'
      (hψm.comp hf).aestronglyMeasurable (.of_forall fun ω => ?_)
    have := hψ.dist_le_mul (f ω) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
    rw [Real.norm_eq_abs]
    have h2 := abs_add_le (ψ 0) (ψ (f ω) - ψ 0)
    rw [add_sub_cancel] at h2
    simp only [Pi.add_apply]
    linarith
  have hψfP : Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ) => ψ (f q.1.2))
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) :=
    (hψf.comp_snd (μ := poissonMeasure r)).comp_fst (ν := infinitePi fun _ : ℕ => ν)
  have hI := integrable_compoundLaw_of_lipschitz (r := r) (ρ := ρ) hf hfi hψ hν
  rw [compoundLaw, integrable_map_measure hψm.aestronglyMeasurable hs.aemeasurable] at hI
  replace hI : Integrable (fun q : (ℕ × Ω) × (ℕ → ℝ) => ψ (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i))
      (((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) := hI
  have hd : ∀ᵐ q ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)),
      ‖ψ (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i) - ψ (f q.1.2)‖ ≤ L * b * q.1.1 := by
    filter_upwards [hae] with q hq
    have hsum : |∑ i ∈ range q.1.1, q.2 i| ≤ b * q.1.1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range q.1.1, |q.2 i| ≤ ∑ i ∈ range q.1.1, b := sum_le_sum fun i _ => hq i
        _ = b * q.1.1 := by simp; ring
    have := hψ.dist_le_mul (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i) (f q.1.2)
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at this
    rw [Real.norm_eq_abs]
    calc _ ≤ L * |∑ i ∈ range q.1.1, q.2 i| := this
      _ ≤ L * (b * q.1.1) := mul_le_mul_of_nonneg_left hsum L.2
      _ = _ := by ring
  have hdi := (hK.const_mul ((L : ℝ) * b)).mono'
    ((hψm.comp hs).sub (hψm.comp hfm)).aestronglyMeasurable hd
  have e1 : ∫ w, ψ w ∂compoundLaw r ρ f ν =
      ∫ q, ψ (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i)
        ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) :=
    integral_map hs.aemeasurable hψm.aestronglyMeasurable
  have e2 : ∫ ω, ψ (f ω) ∂ρ = ∫ q, ψ (f q.1.2)
      ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) := by
    have := integral_map (μ := ((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν))
      hmpΩ.measurable.aemeasurable (hψm.comp hf).aestronglyMeasurable
    rwa [hmpΩ.map_eq] at this
  have e3 : ∫ q, (q.1.1 : ℝ) ∂(((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν)) =
      r := by
    have := integral_map (μ := ((poissonMeasure r).prod ρ).prod (infinitePi fun _ : ℕ => ν))
      hmpK.measurable.aemeasurable (measurable_from_top (f := fun n : ℕ => (n : ℝ))
        ).aestronglyMeasurable
    rw [hmpK.map_eq, integral_id_poissonMeasure] at this
    exact this.symm
  rw [e1, e2, ← integral_sub hI hψfP, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.const_mul ((L : ℝ) * b)) hd).trans_eq ?_
  rw [integral_const_mul, e3]


end Law


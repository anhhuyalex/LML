/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.SampleMeanWeight
public import Mathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.MeanInequalities
public import TauCeti.Probability.Distributions.Gaussian.SmallBall
public import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment

/-!
# Negative moments of a sample mean, and reweighting by a power of it

The expectation of a convex function of the mean of `n` i.i.d. vectors decreases with `n`. In
particular a negative moment of the sample mean of a positive variable which is finite at one
sample size is uniformly bounded at all larger ones. Together with an exponential lower tail this
gives the first order expansion of a mean reweighted by `Ā ^ (-p)`, a weight which is unbounded
near zero.

With `p = m / 2` this is Eq. (J.174) of J. Zavatone-Veth's thesis at zero temperature and zero
targets.

## Main results

* `ProbabilityTheory.lintegral_ofReal_comp_mean_pi_le`: monotonicity in the sample size.
* `ProbabilityTheory.exists_measureReal_mean_pi_le_le_exp`: the lower tail.
* `ProbabilityTheory.tendsto_mul_integral_mean_mul_rpow_mean_div_sub`: the expansion.
* `ProbabilityTheory.tendsto_mul_integral_mean_mul_rpow_mean_div_sub_of_measureReal_le`: the
  expansion under a small ball bound for one variable.

## References

* The monotonicity is classical; the averaging over windows is in the spirit of W. Hoeffding,
  *Probability inequalities for sums of bounded random variables*, JASA 58, 1963, Section 5.
* No source found for the expansion with an unbounded weight.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- The average of the means over the cyclic windows of length `m` is the sample mean. -/
private lemma sum_windows {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ} [NeZero n]
    (hmn : m ≤ n) (v : Fin n → E) :
    ∑ i : Fin n, (n : ℝ)⁻¹ • ((m : ℝ)⁻¹ • ∑ j : Fin m, v (i + Fin.castLE hmn j))
      = ((m : ℝ)⁻¹ * m) • ((n : ℝ)⁻¹ • ∑ i, v i) := by
  have h : ∀ c : Fin n, ∑ i : Fin n, v (i + c) = ∑ i, v i := fun c =>
    Equiv.sum_comp (Equiv.addRight c) v
  rw [← smul_sum, ← smul_sum, sum_comm, sum_congr rfl fun j _ => h (Fin.castLE hmn j), sum_const,
    card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul]
  ring_nf

/-- **The mean of a convex function of a sample mean decreases with the sample size.** -/
theorem lintegral_ofReal_comp_mean_pi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {A : Ω → E}
    (hA : Measurable A) {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) (hfm : Measurable f)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hAs : ∀ᵐ x ∂ν, A x ∈ s) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∫⁻ y : Fin n → Ω, ENNReal.ofReal (f ((n : ℝ)⁻¹ • ∑ i, A (y i))) ∂Measure.pi (fun _ => ν)
      ≤ ∫⁻ z : Fin m → Ω, ENNReal.ofReal (f ((m : ℝ)⁻¹ • ∑ j, A (z j)))
          ∂Measure.pi (fun _ => ν) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set g : (Fin m → Ω) → ℝ≥0∞ := fun z => ENNReal.ofReal (f ((m : ℝ)⁻¹ • ∑ j, A (z j))) with hg
  have hgm : Measurable g := by fun_prop
  let σ : Fin n → Fin m ↪ Fin n := fun i =>
    ⟨fun j => i + Fin.castLE hmn j, (add_right_injective i).comp (Fin.castLE_injective hmn)⟩
  have hσ : ∀ i, MeasurePreserving (fun (y : Fin n → Ω) j => y (σ i j))
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := fun i =>
    MeasureTheory.measurePreserving_pi_comp_injective ν (σ i).injective
  have hmem : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν), ∀ k, A (y k) ∈ s :=
    ae_all_iff.2 fun k => (measurePreserving_eval (fun _ => ν) k).quasiMeasurePreserving.ae hAs
  have hpt : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν),
      ENNReal.ofReal (f ((n : ℝ)⁻¹ • ∑ i, A (y i)))
        ≤ ∑ i, ENNReal.ofReal (n : ℝ)⁻¹ * g (fun j => y (σ i j)) := by
    filter_upwards [hmem] with y hy
    have hW : ∀ i, (m : ℝ)⁻¹ • ∑ j, A (y (σ i j)) ∈ s := fun i => by
      rw [smul_sum]
      exact hf.1.sum_mem (fun _ _ => by positivity) (by simp [hm0]) fun j _ => hy _
    have h := hf.map_sum_le (t := univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
      (fun _ _ => by positivity) (by simp [hn0]) fun i _ => hW i
    have e := sum_windows hmn fun i => A (y i)
    rw [inv_mul_cancel₀ hm0, one_smul] at e
    change f (∑ i : Fin n, (n : ℝ)⁻¹ • ((m : ℝ)⁻¹ • ∑ j, A (y (i + Fin.castLE hmn j)))) ≤ _ at h
    rw [e] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => smul_nonneg (by positivity) (hf0 _ (hW i))]
    exact sum_congr rfl fun i _ => by rw [smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  have hsum : ∑ _i : Fin n, ENNReal.ofReal (n : ℝ)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    simp [hn0]
  refine (lintegral_mono_ae hpt).trans_eq ?_
  have hmi : ∀ i, Measurable fun y : Fin n → Ω => g fun j => y (σ i j) := fun i =>
    hgm.comp (hσ i).measurable
  rw [lintegral_finsetSum _ fun i _ => (hmi i).const_mul _,
    sum_congr rfl fun i _ => by
      rw [lintegral_const_mul _ (hmi i), (hσ i).lintegral_comp hgm],
    ← sum_mul, hsum, one_mul]

/-- A power with a nonpositive exponent is convex on the positive half line. -/
theorem convexOn_Ioi_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ p := by
  refine ⟨convex_Ioi 0, fun x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab => ?_⟩
  have h1 := Real.geom_mean_le_arith_mean2_weighted ha hb hx.le hy.le hab
  have h2 := Real.geom_mean_le_arith_mean2_weighted ha hb (Real.rpow_nonneg hx.le p)
    (Real.rpow_nonneg hy.le p) hab
  have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hp
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le,
    ← Real.rpow_mul hy.le, mul_comm a p, mul_comm b p, Real.rpow_mul hx.le,
    Real.rpow_mul hy.le] at h3
  exact h3.trans h2

omit [IsProbabilityMeasure ν] in
/-- A nonnegative integrable variable is close in mean to its truncations. -/
private lemma tendsto_integral_min_natCast {A : Ω → ℝ} (hA : Measurable A) (hAi : Integrable A ν)
    (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) :
    Tendsto (fun K : ℕ => ∫ x, min (A x) K ∂ν) atTop (𝓝 (∫ x, A x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖A x‖)
    (fun K => (hA.min measurable_const).aestronglyMeasurable) hAi.norm (fun K => ?_) ?_
  · filter_upwards [hA0] with x hx
    rw [Real.norm_of_nonneg (le_min hx (Nat.cast_nonneg K)), Real.norm_of_nonneg hx]
    exact min_le_left _ _
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (A x)] with K hK
    rw [min_eq_left hK]

/-- **The lower tail of a mean of nonnegative i.i.d. variables is exponentially small**, with
only a first moment. -/
theorem exists_measureReal_mean_pi_le_le_exp {A : Ω → ℝ} (hA : Measurable A)
    (hAi : Integrable A ν) (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) (ha : 0 < ∫ x, A x ∂ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (Measure.pi fun _ : Fin n => ν).real
      {y | (n : ℝ)⁻¹ * ∑ i, A (y i) ≤ (∫ x, A x ∂ν) / 2} ≤ Real.exp (-c * n) := by
  set a := ∫ x, A x ∂ν with hadef
  obtain ⟨K, hK, hK0⟩ := ((tendsto_integral_min_natCast hA hAi hA0).eventually_const_lt
    (by linarith : 3 * a / 4 < a) |>.and (eventually_gt_atTop 0)).exists
  set e := ∫ x, min (A x) K ∂ν with he
  set X : Ω → ℝ := fun x => e - min (A x) K with hX
  set σ : ℝ≥0 := (‖e - (e - K)‖₊ / 2) ^ 2 with hσ
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hσ0 : (0 : ℝ) < σ := by
    have : (‖e - (e - K)‖₊ : ℝ) = K := by
      rw [coe_nnNorm, sub_sub_cancel, Real.norm_of_nonneg hK'.le]
    rw [hσ]; push_cast [this]; positivity
  have hXm : Measurable X := by fun_prop
  have hmin : Integrable (fun x => min (A x) K) ν := hAi.inf (integrable_const _)
  have hsub : HasSubgaussianMGF X σ ν := by
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hXm.aemeasurable
      (a := e - K) (b := e) ?_ ?_
    · filter_upwards [hA0] with x hx
      have h1 := min_le_right (A x) K
      have h2 := le_min hx hK'.le
      constructor <;> simp only [hX] <;> linarith
    · rw [integral_sub (integrable_const _) hmin, integral_const, probReal_univ, one_smul, he,
        sub_self]
  refine ⟨a ^ 2 / (32 * σ), by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (μ := Measure.pi fun _ : Fin n => ν) (X := fun i y => X (y i)) (c := fun _ => σ)
    (iIndepFun_pi fun _ => hXm.aemeasurable) (s := univ)
    (fun i _ => (hsub.congr_identDistrib (by
      refine ⟨hXm.aemeasurable, (hXm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
      rw [show (fun y : Fin n → Ω => X (y i)) = X ∘ fun y => y i from rfl,
        ← Measure.map_map hXm (measurable_pi_apply i),
        (measurePreserving_eval (fun _ => ν) i).map_eq]))) (ε := n * (a / 4)) (by positivity)
  refine (measureReal_mono (fun y hy => ?_)).trans (h.trans_eq ?_)
  · rw [Set.mem_ofPred_eq, inv_mul_le_iff₀ hn'] at hy
    have h1 : ∑ i, min (A (y i)) K ≤ ∑ i, A (y i) := sum_le_sum fun i _ => min_le_left _ _
    simp only [Set.mem_ofPred_eq, hX, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    nlinarith
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    push_cast
    field_simp
    ring

/-- A positive sample mean raised to a negative power has all the integrability of its value at
a smaller sample size. -/
private lemma integrable_and_integral_rpow_mean_le {A : Ω → ℝ} (hA : Measurable A)
    (hA0 : ∀ᵐ x ∂ν, 0 < A x) {p : ℝ} (hp : p ≤ 0) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hi : Integrable (fun z : Fin m → Ω => ((m : ℝ)⁻¹ * ∑ j, A (z j)) ^ p)
      (Measure.pi fun _ => ν)) :
    Integrable (fun y : Fin n → Ω => ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ p) (Measure.pi fun _ => ν)
      ∧ ∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ p ∂Measure.pi (fun _ => ν)
        ≤ ∫ z : Fin m → Ω, ((m : ℝ)⁻¹ * ∑ j, A (z j)) ^ p ∂Measure.pi (fun _ => ν) := by
  have h0 : ∀ k : ℕ, ∀ᵐ y ∂Measure.pi (fun _ : Fin k => ν),
      0 ≤ ((k : ℝ)⁻¹ * ∑ i, A (y i)) ^ p := fun k => by
    have : ∀ᵐ y ∂Measure.pi (fun _ : Fin k => ν), ∀ i, 0 < A (y i) :=
      ae_all_iff.2 fun i => (measurePreserving_eval (fun _ => ν) i).quasiMeasurePreserving.ae hA0
    filter_upwards [this] with y hy
    exact Real.rpow_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => (hy i).le)) p
  have h := lintegral_ofReal_comp_mean_pi_le (ν := ν) hA (convexOn_Ioi_rpow_of_nonpos hp)
    (by fun_prop) (fun x hx => Real.rpow_nonneg (le_of_lt hx) p) hA0 hm hmn
  simp only [smul_eq_mul] at h
  have hm' : Measurable fun y : Fin n → Ω => ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ p := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hi (h0 m)] at h
  have hint : Integrable (fun y : Fin n → Ω => ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ p)
      (Measure.pi fun _ => ν) :=
    (lintegral_ofReal_ne_top_iff_integrable hm'.aestronglyMeasurable (h0 n)).1
      (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (h0 n)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (h0 m))).1 h

/-- Cauchy--Schwarz for a function supported on an event of small probability. -/
private lemma abs_integral_mul_indicator_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 4 μ) {t : Set α}
    (ht : MeasurableSet t) :
    |∫ x, f x * t.indicator g x ∂μ|
      ≤ √(∫ x, f x ^ 2 ∂μ) * √(√(∫ x, g x ^ 4 ∂μ) * √(μ.real t)) := by
  have cs : ∀ {u v : α → ℝ}, MemLp u 2 μ → MemLp v 2 μ →
      |∫ x, u x * v x ∂μ| ≤ √(∫ x, u x ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ) := fun {u v} hu hv => by
    have e : ENNReal.ofReal 2 = 2 := by norm_num
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := u) (g := v) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (e ▸ hu) (e ▸ hv)
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
    exact abs_integral_le_integral_abs.trans (by simpa only [abs_mul] using h)
  have hg2 : MemLp g 2 μ := hg.mono_exponent (by norm_num)
  have hsq : MemLp (fun x => g x ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable.pow 2)).2 ?_
    refine (hg.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Pi.pow_apply, ← pow_mul]
    exact Even.pow_abs (by decide) _
  have h1 : MemLp (t.indicator fun _ => (1 : ℝ)) 2 μ := 
    memLp_indicator_const 2 ht.nullMeasurableSet 1 (.inr (measure_ne_top _ _))
  refine (cs hf (hg2.indicator ht.nullMeasurableSet)).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have e1 : (fun x => t.indicator g x ^ 2)
      = fun x => g x ^ 2 * t.indicator (fun _ => (1 : ℝ)) x := by
    funext x; by_cases hx : x ∈ t <;> simp [hx]
  have e2 : (fun x => t.indicator (fun _ => (1 : ℝ)) x ^ 2) = t.indicator fun _ => 1 := by
    funext x; by_cases hx : x ∈ t <;> simp [hx]
  have h := cs hsq h1
  rw [e2, integral_indicator_const _ ht, smul_eq_mul, mul_one] at h
  simp only [← pow_mul, show 2 * 2 = 4 from rfl] at h
  rw [e1]
  exact (le_abs_self _).trans h

/-- A quantity which is exponentially small in `n` is `o (1 / n)`. -/
private lemma tendsto_nat_mul_of_abs_le_exp {u : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) {m : ℕ}
    (h : ∀ n, m ≤ n → |u n| ≤ C * Real.exp (-(c / 4) * n)) :
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 0) := by
  have h0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c / 4) (by positivity)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h0
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs, Function.comp_apply, Real.rpow_one,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h n hn) (Nat.cast_nonneg n)

/-- A first order expansion of a ratio survives `o (1 / n)` changes of numerator and
denominator. -/
private lemma tendsto_mul_div_sub_of_tendsto_mul_sub {N N' Z Z' : ℕ → ℝ} {z b l : ℝ}
    (hz : z ≠ 0) (hr : Tendsto (fun n : ℕ => (n : ℝ) * (N' n / Z' n - b)) atTop (𝓝 l))
    (hZ' : Tendsto Z' atTop (𝓝 z)) (hN : Tendsto (fun n : ℕ => (n : ℝ) * (N n - N' n)) atTop (𝓝 0))
    (hZ : Tendsto (fun n : ℕ => (n : ℝ) * (Z n - Z' n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (N n / Z n - b)) atTop (𝓝 l) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ {u : ℕ → ℝ} {x : ℝ}, Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 x) →
      Tendsto u atTop (𝓝 0) := fun {u x} hu => by
    have h := hinv.mul hu
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  have hZlim : Tendsto Z atTop (𝓝 z) := by
    have h := (hsmall hZ).add hZ'
    simpa using h
  have hratio : Tendsto (fun n => N' n / Z' n) atTop (𝓝 b) := by
    have h := (hsmall hr).add_const b
    simpa using h
  have h := hr.add ((hN.sub (hratio.mul hZ)).div hZlim hz)
  simp only [mul_zero, sub_self, zero_div, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hZlim.eventually_ne hz, hZ'.eventually_ne hz] with n h1 h2
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Truncating a negative power away from zero changes an integral by little if the positive
variable `Y` is rarely small. -/
private lemma abs_integral_mul_rpow_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F Y : α → ℝ} (hF : MemLp F 2 μ) (hY : Measurable Y)
    (hY0 : ∀ᵐ x ∂μ, 0 < Y x) {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b)
    (hi : Integrable (fun x => Y x ^ (-(4 * p))) μ) :
    Integrable (fun x => F x * Y x ^ (-p)) μ ∧
      |∫ x, F x * Y x ^ (-p) ∂μ - ∫ x, F x * max (Y x) b ^ (-p) ∂μ|
        ≤ √(∫ x, F x ^ 2 ∂μ)
          * √(√(∫ x, Y x ^ (-(4 * p)) ∂μ) * √(μ.real {x | Y x ≤ b})) := by
  have e4 : ∀ᵐ x ∂μ, (Y x ^ (-p)) ^ 4 = Y x ^ (-(4 * p)) := hY0.mono fun x hx => by
    rw [← Real.rpow_natCast (Y x ^ (-p)) 4, ← Real.rpow_mul hx.le]
    ring_nf
  have hg : MemLp (fun x => Y x ^ (-p)) 4 μ := by
    refine (integrable_norm_rpow_iff (hY.pow_const (-p)).aestronglyMeasurable (by norm_num)
      (by simp)).1 (hi.congr (e4.mono fun x hx => ?_))
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [Even.pow_abs (by decide), hx]
  have hmax : MemLp (fun x => max (Y x) b ^ (-p)) 4 μ :=
    MemLp.of_bound ((hY.max measurable_const).pow_const (-p)).aestronglyMeasurable (b ^ (-p))
      (.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hb (le_max_right _ _) (neg_nonpos.2 hp))
  have h1 : Integrable (fun x => F x * Y x ^ (-p)) μ :=
    hF.integrable_mul (hg.mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num))
  have h2 : Integrable (fun x => F x * max (Y x) b ^ (-p)) μ :=
    hF.integrable_mul (hmax.mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num))
  refine ⟨h1, ?_⟩
  set d := fun x => Y x ^ (-p) - max (Y x) b ^ (-p) with hd
  have hsupp : (fun x => F x * {x | Y x ≤ b}.indicator d x) = fun x => F x * d x := by
    funext x
    by_cases hx : Y x ≤ b
    · rw [Set.indicator_of_mem (show x ∈ {x | Y x ≤ b} from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | Y x ≤ b} from hx), hd]
      simp [max_eq_left (not_le.1 hx).le]
  have hdm : MemLp d 4 μ := hg.sub hmax
  have ht : MeasurableSet {x | Y x ≤ b} := hY measurableSet_Iic
  have h := abs_integral_mul_indicator_le hF hdm ht
  rw [hsupp] at h
  rw [← integral_sub h1 h2]
  simp only [← mul_sub]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  refine integral_mono_of_nonneg (.of_forall fun x => Even.pow_nonneg (by decide) _) hi ?_
  filter_upwards [e4, hY0] with x hx hx0
  have h3 : max (Y x) b ^ (-p) ≤ Y x ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hx0 (le_max_left _ _) (neg_nonpos.2 hp)
  have h4 : 0 ≤ max (Y x) b ^ (-p) := by positivity
  rw [← hx]
  exact pow_le_pow_left₀ (sub_nonneg.2 h3) (sub_le_self _ h4) 4

/-- The truncated weight satisfies the assumptions of the expansion for a smooth weight. -/
private lemma tendsto_mul_integral_mean_mul_max_rpow {A B : Ω → ℝ} (hA : MemLp A 4 ν)
    (hB : MemLp B 2 ν) (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) (ha : 0 < ∫ x, A x ∂ν) {p : ℝ} (hp : 0 ≤ p) :
    let h := fun k : ℝ => max k ((∫ x, A x ∂ν) / 2) ^ (-p)
    Tendsto (fun n : ℕ => ∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ * ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
        atTop (𝓝 ((∫ x, A x ∂ν) ^ (-p))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * h ((n : ℝ)⁻¹ * ∑ i, A (y i))
              ∂Measure.pi fun _ => ν)
            / (∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ * ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
          - ∫ x, B x ∂ν)) atTop (𝓝 (-(p / ∫ x, A x ∂ν) * cov[A, B; ν])) := by
  intro h
  set a := ∫ x, A x ∂ν with hadef
  have he : h =ᶠ[𝓝 a] fun k => k ^ (-p) := by
    filter_upwards [eventually_gt_nhds (show a / 2 < a by linarith)] with k hk
    change max k (a / 2) ^ (-p) = k ^ (-p)
    rw [max_eq_left hk.le]
  have hha : h a = a ^ (-p) := he.self_of_nhds
  have hderiv : HasDerivAt h (-p * a ^ (-p - 1)) a :=
    (Real.hasDerivAt_rpow_const (Or.inl ha.ne')).congr_of_eventuallyEq he
  have hsmooth : ContDiffAt ℝ 2 h a :=
    (Real.contDiffAt_rpow_const_of_ne ha.ne').congr_of_eventuallyEq he
  have hbound : ∀ k ∈ Set.Ici (0 : ℝ), ‖h k‖ ≤ (a / 2) ^ (-p) := fun k _ => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (neg_nonpos.2 hp)
  obtain ⟨M, hM⟩ := hsmooth.exists_norm_sub_sub_fderiv_le_mul_sq hbound
  have hT : ∀ t ∈ Set.Ici (0 : ℝ), |h t - h a - fderiv ℝ h a (t - a)| ≤ M * ‖t - a‖ ^ 2 :=
    fun t ht => by simpa [Real.norm_eq_abs, sq_abs] using hM t ht
  have hm : Measurable h := by fun_prop
  have h0 : h a ≠ 0 := hha ▸ (Real.rpow_pos_of_pos ha _).ne'
  constructor
  · obtain ⟨C, hC⟩ := exists_abs_integral_comp_mean_sub_le (ν := ν) hA hm (convex_Ici 0) hA0 hT
    rw [← hha]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun n : ℕ => C / √n)
      (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    filter_upwards [eventually_gt_atTop 0] with n hn using hC n hn
  have key := tendsto_mul_integral_mean_mul_comp_mean_div_sub (ν := ν) hA hB hm (convex_Ici 0)
    hA0 hT h0
  have hL : (fun x => fderiv ℝ h a (A x)) = fun x => (-p * a ^ (-p - 1)) * A x := by
    funext x
    rw [hderiv.hasFDerivAt.fderiv]
    simp [mul_comm]
  rw [← hadef, hL, covariance_const_mul_left] at key
  have e : -p * a ^ (-p - 1) * cov[A, B; ν] / h a = -(p / a) * cov[A, B; ν] := by
    rw [hha, Real.rpow_sub_one ha.ne']
    have := (Real.rpow_pos_of_pos ha (-p)).ne'
    field_simp
  rwa [e] at key

private lemma integral_sq_mean_pi_le {B : Ω → ℝ} (hB : MemLp B 2 ν) (n : ℕ) :
    MemLp (fun y : Fin n → Ω => (n : ℝ)⁻¹ * ∑ i, B (y i)) 2 (Measure.pi fun _ => ν) ∧
      ∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) ^ 2 ∂Measure.pi (fun _ => ν)
        ≤ ∫ x, B x ^ 2 ∂ν := by
  have hi : ∀ i : Fin n, MemLp (fun y : Fin n → Ω => B (y i)) 2 (Measure.pi fun _ => ν) :=
    fun i => hB.comp_measurePreserving (measurePreserving_eval (fun _ => ν) i)
  have hm : MemLp (fun y : Fin n → Ω => (n : ℝ)⁻¹ * ∑ i, B (y i)) 2 (Measure.pi fun _ => ν) :=
    (memLp_finsetSum univ fun i _ => hi i).const_mul _
  refine ⟨hm, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using integral_nonneg fun x => sq_nonneg (B x)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hs : ∀ i : Fin n, Integrable (fun y : Fin n → Ω => B (y i) ^ 2) (Measure.pi fun _ => ν) :=
    fun i => (hi i).integrable_sq
  refine (integral_mono hm.integrable_sq ((integrable_finsetSum univ fun i _ => hs i).const_mul
    (n : ℝ)⁻¹) fun y => ?_).trans_eq ?_
  · have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin n => B (y i))
    rw [card_univ, Fintype.card_fin] at h
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  · have e : ∀ i : Fin n, ∫ y : Fin n → Ω, B (y i) ^ 2 ∂Measure.pi (fun _ => ν)
        = ∫ x, B x ^ 2 ∂ν := fun i =>
      integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) (f := fun x => B x ^ 2)
        (hB.aestronglyMeasurable.pow 2)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hs i]
    simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hn0]

/-- **The width expansion of a mean reweighted by a negative power**:
`n (E[B̄ Ā^(-p)] / E[Ā^(-p)] - E B) → -(p / E A) Cov(A, B)`, if `A > 0` and the sample mean has a
finite negative moment of order `4 p` at some sample size. -/
theorem tendsto_mul_integral_mean_mul_rpow_mean_div_sub {A B : Ω → ℝ} (hAm : Measurable A)
    (hA : MemLp A 4 ν) (hB : MemLp B 2 ν) (hA0 : ∀ᵐ x ∂ν, 0 < A x) {p : ℝ} (hp : 0 ≤ p) {m : ℕ}
    (hm : 0 < m) (hneg : Integrable
      (fun z : Fin m → Ω => ((m : ℝ)⁻¹ * ∑ j, A (z j)) ^ (-(4 * p))) (Measure.pi fun _ => ν)) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ (-p)
              ∂Measure.pi fun _ => ν)
            / (∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ (-p) ∂Measure.pi fun _ => ν)
          - ∫ x, B x ∂ν)) atTop
      (𝓝 (-(p / ∫ x, A x ∂ν) * cov[A, B; ν])) := by
  have hAi : Integrable A ν := hA.integrable (by norm_num)
  have ha : 0 < ∫ x, A x ∂ν := by
    refine (integral_pos_iff_support_of_nonneg_ae (hA0.mono fun x hx => hx.le) hAi).2 ?_
    rw [measure_of_measure_compl_eq_zero (s := Function.support A), measure_univ]
    · exact one_pos
    exact measure_mono_null (fun x hx => by simp_all [Function.mem_support]) (ae_iff.1 hA0)
  set a := ∫ x, A x ∂ν with hadef
  obtain ⟨c, hc, htail⟩ := exists_measureReal_mean_pi_le_le_exp (ν := ν) hAm hAi
    (hA0.mono fun x hx => hx.le) ha
  obtain ⟨hZ, hlim⟩ := tendsto_mul_integral_mean_mul_max_rpow hA hB
    (hA0.mono fun x hx => hx.le) ha hp
  rw [← hadef] at hZ hlim htail
  set K := ∫ z : Fin m → Ω, ((m : ℝ)⁻¹ * ∑ j, A (z j)) ^ (-(4 * p)) ∂Measure.pi fun _ => ν
  have herr : ∀ (F : (n : ℕ) → (Fin n → Ω) → ℝ) (V : ℝ),
      (∀ n, MemLp (F n) 2 (Measure.pi fun _ => ν) ∧ ∫ y, F n y ^ 2 ∂Measure.pi (fun _ => ν) ≤ V) →
      Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, F n y * ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ (-p) ∂Measure.pi fun _ => ν)
          - ∫ y : Fin n → Ω, F n y * max ((n : ℝ)⁻¹ * ∑ i, A (y i)) (a / 2) ^ (-p)
              ∂Measure.pi fun _ => ν)) atTop (𝓝 0) := fun F V hF =>
    tendsto_nat_mul_of_abs_le_exp hc (m := m) (C := √V * √(√K)) fun n hn => by
      have hY0 : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν), 0 < (n : ℝ)⁻¹ * ∑ i, A (y i) := by
        have : NeZero n := ⟨by omega⟩
        have : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν), ∀ i, 0 < A (y i) := ae_all_iff.2 fun i =>
          (measurePreserving_eval (fun _ => ν) i).quasiMeasurePreserving.ae hA0
        filter_upwards [this] with y hy
        exact mul_pos (inv_pos.2 (Nat.cast_pos.2 (by omega)))
          (sum_pos (fun i _ => hy i) univ_nonempty)
      obtain ⟨hint, hle⟩ := integrable_and_integral_rpow_mean_le (ν := ν) hAm hA0
        (neg_nonpos.2 (by positivity : 0 ≤ 4 * p)) hm hn hneg
      refine (abs_integral_mul_rpow_sub_le (hF n).1 (by fun_prop) hY0 hp (half_pos ha)
        hint).2.trans ?_
      refine (mul_le_mul (Real.sqrt_le_sqrt (hF n).2) (Real.sqrt_le_sqrt (mul_le_mul
        (Real.sqrt_le_sqrt hle) (Real.sqrt_le_sqrt (htail n)) (by positivity) (by positivity)))
        (by positivity) (by positivity)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), ← Real.exp_half, ← Real.exp_half, mul_assoc]
      congr 3
      ring
  have h1 := herr (fun _ _ => 1) 1 fun n => ⟨memLp_const 1, by simp⟩
  have h2 := herr (fun n y => (n : ℝ)⁻¹ * ∑ i, B (y i)) _ (integral_sq_mean_pi_le hB)
  simp only [one_mul] at h1
  exact tendsto_mul_div_sub_of_tendsto_mul_sub (Real.rpow_pos_of_pos ha _).ne' hlim hZ h2 h1

/-- **A small ball bound for one variable gives negative moments of sample means**: if
`P (A ≤ t) ≤ (t / x₀) ^ β` near zero and `q < m β`, the mean of `m` i.i.d. copies of `A` has a
finite moment of order `-q`. -/
theorem integrable_rpow_neg_mean_pi_of_measureReal_le {A : Ω → ℝ} (hA : Measurable A)
    (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) {x₀ β q : ℝ} (hx₀ : 0 < x₀) (hq : 0 < q)
    (hsmall : ∀ t, 0 < t → t ≤ x₀ → ν.real {x | A x ≤ t} ≤ (t / x₀) ^ β) {m : ℕ}
    (hm : q < m * β) :
    Integrable (fun z : Fin m → Ω => ((m : ℝ)⁻¹ * ∑ j, A (z j)) ^ (-q))
      (Measure.pi fun _ => ν) := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp only [CharP.cast_eq_zero, zero_mul] at hm; exact absurd (hq.trans hm) (lt_irrefl _)
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hA0' : ∀ᵐ z ∂Measure.pi (fun _ : Fin m => ν), ∀ j, 0 ≤ A (z j) :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ => ν) j).quasiMeasurePreserving.ae hA0
  refine (integrable_rpow_neg_of_measureReal_le_le (x₀ := x₀ / m) (c := m * β) (k := q)
    (by fun_prop : Measurable fun z : Fin m → Ω => (m : ℝ)⁻¹ * ∑ j, A (z j)).aemeasurable
    (hA0'.mono fun z hz => mul_nonneg (by positivity) (sum_nonneg fun j _ => hz j))
    (by positivity) hq hm fun t ht htx => ?_).1
  have htm : m * t ≤ x₀ := by rw [mul_comm]; exact (le_div_iff₀ hm').1 htx
  have hsub : (Measure.pi fun _ : Fin m => ν).real {z | (m : ℝ)⁻¹ * ∑ j, A (z j) ≤ t}
      ≤ (Measure.pi fun _ : Fin m => ν).real (Set.univ.pi fun _ => {x | A x ≤ m * t}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hA0'] with z hz h j _
    change (m : ℝ)⁻¹ * ∑ j, A (z j) ≤ t at h
    rw [inv_mul_le_iff₀ hm'] at h
    exact (single_le_sum (fun i _ => hz i) (mem_univ j)).trans h
  refine hsub.trans ?_
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, prod_const, card_univ,
    Fintype.card_fin, ← measureReal_def]
  refine (pow_le_pow_left₀ measureReal_nonneg (hsmall _ (by positivity) htm) m).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm β,
    show m * t / x₀ = t / (x₀ / m) by field_simp]

/-- The expansion of a mean reweighted by `Ā ^ (-p)` under a small ball bound for `A`, which
needs no assumption on the sample means. -/
theorem tendsto_mul_integral_mean_mul_rpow_mean_div_sub_of_measureReal_le {A B : Ω → ℝ}
    (hAm : Measurable A) (hA : MemLp A 4 ν) (hB : MemLp B 2 ν) (hA0 : ∀ᵐ x ∂ν, 0 < A x)
    {p x₀ β : ℝ} (hp : 0 < p) (hx₀ : 0 < x₀) (hβ : 0 < β)
    (hsmall : ∀ t, 0 < t → t ≤ x₀ → ν.real {x | A x ≤ t} ≤ (t / x₀) ^ β) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ (-p)
              ∂Measure.pi fun _ => ν)
            / (∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, A (y i)) ^ (-p) ∂Measure.pi fun _ => ν)
          - ∫ x, B x ∂ν)) atTop
      (𝓝 (-(p / ∫ x, A x ∂ν) * cov[A, B; ν])) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * p / β)
  rw [div_lt_iff₀ hβ] at hm
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp only [CharP.cast_eq_zero, zero_mul] at hm; linarith
    · exact h
  exact tendsto_mul_integral_mean_mul_rpow_mean_div_sub hAm hA hB hA0 hp.le hm0
    (integrable_rpow_neg_mean_pi_of_measureReal_le hAm (hA0.mono fun x hx => hx.le) hx₀
      (by positivity) hsmall hm)

/-- **The square of a centered Gaussian satisfies a small ball bound of exponent `1 / 2`**, as
needed for a linear activation in `integrable_rpow_neg_mean_pi_of_measureReal_le`. -/
theorem measureReal_gaussianReal_sq_le_le_rpow {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | x ^ 2 ≤ t} ≤ (t / v) ^ (1 / 2 : ℝ) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have e : {x : ℝ | x ^ 2 ≤ t} = Set.Icc (-√t) (√t) := by
    ext x
    exact Real.sq_le ht
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.Probability.gaussianReal_Icc_neg_le 0 hv √t)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [e, ← Real.sqrt_eq_rpow, measureReal_def]
  refine h.trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hv']
  have := mul_le_mul_of_nonneg_right (Real.two_le_pi) (mul_nonneg ht hv'.le)
  linear_combination this

end ProbabilityTheory

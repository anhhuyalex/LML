/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.GibbsGramMoments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MomentsUniformInVariance
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.AlmostSureLimit

/-!
# The model-independent core of Theorem 1.7.11

For a Gibbs measure `μ = count.tilted f` on a finite set `α` carrying `±1` observables `ξ_i`, put
`u a i = N^{-1/2} (ξ_i(a) - ⟨ξ_i⟩)`.  For an exponentially tame `V` with `∫ V(v t) dγ = 0` and
`v² = 1 - q`, the Taylor step (`abs_gibbs_fluctuation_le`) bounds
`|𝔼_y (⟨V(u ⬝ y)⟩)^{2k}|` by the Gibbs average of products of `2k` Gram entries.  The
arithmetic-geometric mean inequality and the moment bound `integral_projGram_pow_le` for the Gram
entries turn this into a multiple of the overlap moment `E⟨(R - q)^{2k}⟩`:

`𝔼_y (⟨V(u ⬝ y)⟩)^{2k} ≤ C M · E⟨(R - q)^{2k}⟩`, with `C` depending only on `k` and `M` a bound
on the Gaussian moments of the derivatives of `V` (`exists_gibbs_fluctuation_pow_le_of_moment`).

Nothing here refers to a particular model: the SK model enters only through the overlap moment
bound `E⟨(R - q)^{2k}⟩ ≤ K / N^k` (`sk_overlap_moment_le_of_exp`), see `SKGaussianFluctuation.lean`.

## Main declarations

* `SpinGlasses.sum_integral_abs_pairProd_le`: the Gibbs average of products of `2k` Gram entries
  is bounded by the overlap moment.
* `SpinGlasses.exists_gibbs_fluctuation_pow_le_of_moment`: the model-independent bound above, with
  `C` proportional to a bound on the Gaussian moments of the derivatives of `V`.
* `SpinGlasses.exists_gibbs_fluctuation_pow_le`: the same with explicit exponential bounds on the
  derivatives of `V`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.7.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Topology
open Filter

namespace SpinGlasses

section Ising

attribute [local instance] Fintype.ofFinite

variable {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {N : ℕ} (ξ : Fin N → α → ℝ)

/-- The Gibbs average of the products of `2k` Gram entries is bounded by the overlap moment. -/
theorem sum_integral_abs_pairProd_le (hξ2 : ∀ i a, ξ i a ^ 2 = 1) (hN : 0 < N) (f : α → ℝ)
    (u : α → Fin N → ℝ)
    (hu : ∀ a j, u a j = (Real.sqrt N)⁻¹ * (ξ j a - ∫ b, ξ j b ∂(Measure.count.tilted f)))
    (q v : ℝ) (hv : v ^ 2 = 1 - q) {k : ℕ} (hk : 1 ≤ k) :
    ∑ p : Fin (2 * k) → Fin (2 * k) × Fin (2 * k), ∫ σ : Fin (2 * k) → α,
        |∏ i, (u (σ (p i).1) ⬝ᵥ u (σ (p i).2) - if (p i).1 = (p i).2 then v ^ 2 else 0)|
          ∂(Measure.pi fun _ : Fin (2 * k) => Measure.count.tilted f) ≤
      ((2 * k) * (2 * k) : ℝ) ^ (2 * k) *
        ((2 * k : ℝ) * (4 ^ (2 * k) * overlapMoment ξ f q k)) := by
  have hn : 0 < 2 * k := by omega
  have hone : ∀ p : Fin (2 * k) → Fin (2 * k) × Fin (2 * k),
      ∫ σ : Fin (2 * k) → α,
          |∏ i, (u (σ (p i).1) ⬝ᵥ u (σ (p i).2) - if (p i).1 = (p i).2 then v ^ 2 else 0)|
          ∂(Measure.pi fun _ : Fin (2 * k) => Measure.count.tilted f) ≤
        (2 * k : ℝ) * (4 ^ (2 * k) * overlapMoment ξ f q k) := fun p => by
    calc _ ≤ ∫ σ : Fin (2 * k) → α, ∑ j : Fin (2 * k),
            (u (σ (p j).1) ⬝ᵥ u (σ (p j).2) - if (p j).1 = (p j).2 then v ^ 2 else 0) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin (2 * k) => Measure.count.tilted f) := by
          refine integral_mono Integrable.of_finite Integrable.of_finite fun σ => ?_
          rw [Finset.abs_prod]
          refine (prod_abs_le_sum_pow Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j =>
            u (σ (p j).1) ⬝ᵥ u (σ (p j).2) - if (p j).1 = (p j).2 then v ^ 2 else 0)).trans
            (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_univ, Fintype.card_fin]
          exact Even.pow_abs ⟨k, by ring⟩ _
      _ = ∑ j : Fin (2 * k), ∫ σ : Fin (2 * k) → α,
            (u (σ (p j).1) ⬝ᵥ u (σ (p j).2) - if (p j).1 = (p j).2 then v ^ 2 else 0) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin (2 * k) => Measure.count.tilted f) :=
          integral_finsetSum _ fun j _ => Integrable.of_finite
      _ ≤ ∑ _j : Fin (2 * k), 4 ^ (2 * k) * overlapMoment ξ f q k :=
          Finset.sum_le_sum fun j _ =>
            integral_projGram_pow_le ξ hξ2 hN f u hu q v hv hk _ _
      _ = _ := by simp
  calc _ ≤ ∑ _p : Fin (2 * k) → Fin (2 * k) × Fin (2 * k),
        (2 * k : ℝ) * (4 ^ (2 * k) * overlapMoment ξ f q k) :=
        Finset.sum_le_sum fun p _ => hone p
    _ = _ := by simp [Finset.sum_const, Fintype.card_prod]

omit [Finite α] [MeasurableSingletonClass α] in
/-- Centering inside a Gibbs average: `∫ g dμ - c₀ = ∫ (g - c₀) dμ` (`μ` a probability
measure). -/
theorem sub_integral_count_tilted_eq {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f g : α → ℝ) (c₀ : ℝ) :
    (∫ a, g a ∂(Measure.count.tilted f)) - c₀ = ∫ a, (g a - c₀) ∂(Measure.count.tilted f) := by
  exact (integral_sub_const_of_isProbabilityMeasure _ g c₀ Integrable.of_finite).symm

end Ising

/-- **The model-independent core of Theorem 1.7.11.**  For `k ≥ 1` there is `C ≥ 0`, depending
only on `k`, with the following property.  Let `V` be exponentially tame such that the `2k`-th
absolute moments of its derivatives of order `≤ 4 k` against every centered Gaussian of variance
at most `4` are at most `M`.  Let `q ≥ 0` and `v² = 1 - q` with `∫ V(v t) dγ = 0`.  Then for every
Gibbs measure `μ = count.tilted f` on a finite set `α` and `±1` observables `ξ_i` (`N ≥ 1`), with
`u a i = N^{-1/2} (ξ_i(a) - ⟨ξ_i⟩)`, `𝔼_y (∫ V(u ⬝ y) dμ)^{2k} ≤ C M · E⟨(R - q)^{2k}⟩`. -/
theorem exists_gibbs_fluctuation_pow_le_of_moment {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (V : ℝ → ℝ), ExpTame V →
      (∀ j ≤ 2 * (2 * k), ∀ w : ℝ≥0, (w : ℝ) ≤ 4 →
        Integrable (fun x => |deriv^[j] V x| ^ (2 * k)) (gaussianReal 0 w) ∧
          ∫ x, |deriv^[j] V x| ^ (2 * k) ∂gaussianReal 0 w ≤ M) →
      ∀ q v : ℝ, 0 ≤ q → v ^ 2 = 1 - q → ∫ t, V (v * t) ∂(gaussianReal 0 1) = 0 →
      ∀ (N : ℕ), 0 < N → ∀ (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α] (ξ : Fin N → α → ℝ), (∀ i a, ξ i a ^ 2 = 1) →
      ∀ (f : α → ℝ) (u : α → Fin N → ℝ),
      (∀ a j, u a j = (Real.sqrt N)⁻¹ * (ξ j a - ∫ b, ξ j b ∂(Measure.count.tilted f))) →
      ∫ y : Fin N → ℝ, (∫ a, V (u a ⬝ᵥ y) ∂(Measure.count.tilted f)) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤ C * M * overlapMoment ξ f q k := by
  refine ⟨(((2 * k) * (2 * k) : ℝ) ^ (2 * k) * ((2 * k : ℝ) * 4 ^ (2 * k))) /
    (2 ^ (2 * k) * (Nat.factorial (2 * k) : ℝ)), by positivity, ?_⟩
  intro M V hV hM q v hq hv hV0 N hN α _ _ _ _ ξ hξ2 f u hu
  have hM0 : 0 ≤ M := (integral_nonneg fun x => by positivity).trans
    (hM 0 (Nat.zero_le _) 0 (by norm_num)).2
  have hξ : ∀ i a, |ξ i a| ≤ 1 := fun i a =>
    abs_le.2 ⟨by nlinarith [hξ2 i a], by nlinarith [hξ2 i a]⟩
  have h1 := abs_gibbs_fluctuation_le (by omega) hV hM (v := v) (by nlinarith) hV0 u
    (dotProduct_centered_le u ξ hξ f hu) f (integral_centered_eq_zero u ξ f hu)
  have h2 := sum_integral_abs_pairProd_le ξ hξ2 hN f u hu q v hv hk
  calc _ ≤ _ := le_abs_self _
    _ ≤ _ := h1
    _ ≤ M / (2 ^ (2 * k) * (Nat.factorial (2 * k) : ℝ)) * (((2 * k) * (2 * k) : ℝ) ^ (2 * k) *
          ((2 * k : ℝ) * (4 ^ (2 * k) * overlapMoment ξ f q k))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **The model-independent core of Theorem 1.7.11, exponential form.**  Let `k ≥ 1` and let `Cb`,
`c` be explicit exponential bounds for the derivatives of order `≤ 4 k`.  There is `C ≥ 0`,
depending only on `k`, `Cb`, `c`, such that for every exponentially tame `V` obeying these bounds,
all `q ≥ 0` and `v` with `v² = 1 - q` and `∫ V(v t) dγ = 0`, every Gibbs measure
`μ = count.tilted f` on a finite set `α` and `±1` observables `ξ_i` (`N ≥ 1`), with
`u a i = N^{-1/2} (ξ_i(a) - ⟨ξ_i⟩)`: `𝔼_y (∫ V(u ⬝ y) dμ)^{2k} ≤ C · E⟨(R - q)^{2k}⟩`.  The
exponential bounds give the moment bounds of `exists_gibbs_fluctuation_pow_le_of_moment`. -/
theorem exists_gibbs_fluctuation_pow_le {k : ℕ} (hk : 1 ≤ k) (Cb : ℕ → ℝ) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : ℝ → ℝ), ExpTame V →
      (∀ j ≤ 2 * (2 * k), ∀ x, |deriv^[j] V x| ≤ Cb j * Real.exp (c * |x|)) →
      ∀ q v : ℝ, 0 ≤ q → v ^ 2 = 1 - q → ∫ t, V (v * t) ∂(gaussianReal 0 1) = 0 →
      ∀ (N : ℕ), 0 < N → ∀ (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α] (ξ : Fin N → α → ℝ), (∀ i a, ξ i a ^ 2 = 1) →
      ∀ (f : α → ℝ) (u : α → Fin N → ℝ),
      (∀ a j, u a j = (Real.sqrt N)⁻¹ * (ξ j a - ∫ b, ξ j b ∂(Measure.count.tilted f))) →
      ∫ y : Fin N → ℝ, (∫ a, V (u a ⬝ᵥ y) ∂(Measure.count.tilted f)) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤ C * overlapMoment ξ f q k := by
  obtain ⟨C, hC0, hC⟩ := exists_gibbs_fluctuation_pow_le_of_moment hk
  set E : ℝ := 2 * Real.exp (4 * ((2 * k : ℕ) * c) ^ 2 / 2) with hE
  set M : ℝ := ∑ j ∈ Finset.range (2 * (2 * k) + 1), |Cb j| ^ (2 * k) * E with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨C * M, mul_nonneg hC0 hM0, fun V hV hbd => hC M V hV fun j hj w hw => ?_⟩
  have hCb : 0 ≤ Cb j := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hbd j hj 0))
    (Real.exp_pos _)
  have hcont : Continuous (deriv^[j] V) := by
    rw [← iteratedDeriv_eq_iterate]
    exact hV.contDiff.continuous_iteratedDeriv j (by simp)
  obtain ⟨hi, hle⟩ := integrable_and_integral_pow_le_of_abs_le_exp hcont hCb (hbd j hj) (2 * k) w
  refine ⟨hi, hle.trans ?_⟩
  rw [← abs_of_nonneg hCb]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by norm_num)) (by positivity)).trans (Finset.single_le_sum (f := fun j =>
    |Cb j| ^ (2 * k) * E) (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  gcongr

/-- An exponentially tame function satisfies Talagrand's condition (1.196): every absolute moment of
every derivative is finite against every centered Gaussian. -/
theorem ExpTame.integrable_abs_iterate_deriv_pow {V : ℝ → ℝ} (hV : ExpTame V) (j n : ℕ)
    (w : ℝ≥0) : Integrable (fun x => |deriv^[j] V x| ^ n) (gaussianReal 0 w) := by
  obtain ⟨C, c, hC, -, h⟩ := hV.bound j
  have hcont : Continuous (deriv^[j] V) := by
    rw [← iteratedDeriv_eq_iterate]
    exact hV.contDiff.continuous_iteratedDeriv j (by simp)
  exact (integrable_and_integral_pow_le_of_abs_le_exp hcont hC h n w).1

/-- For a bounded continuous `g`, the powers `(∫ g (u a ⬝ y) dμ)^m` of a finite Gibbs average are
integrable in `y` against every finite measure. -/
theorem integrable_pow_integral_count_tilted_comp_dotProduct {α : Type*} [Finite α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) {g : ℝ → ℝ}
    (hg : Continuous g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) {N : ℕ} (u : α → Fin N → ℝ) (m : ℕ)
    (P : Measure (Fin N → ℝ)) [IsFiniteMeasure P] :
    Integrable (fun y => (∫ a, g (u a ⬝ᵥ y) ∂(Measure.count.tilted f)) ^ m) P := by
  have := Fintype.ofFinite α
  have hcont : Continuous fun y : Fin N → ℝ =>
      ∫ a, g (u a ⬝ᵥ y) ∂(Measure.count.tilted f) := by
    have he : (fun y : Fin N → ℝ => ∫ a, g (u a ⬝ᵥ y) ∂(Measure.count.tilted f)) =
        fun y => ∑ a, (Measure.count.tilted f).real {a} • g (u a ⬝ᵥ y) :=
      funext fun y => integral_fintype Integrable.of_finite
    rw [he]
    simp only [dotProduct]
    fun_prop
  refine Integrable.of_bound (hcont.pow _).aestronglyMeasurable (B ^ m) (ae_of_all _ fun y => ?_)
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa using norm_integral_le_of_norm_le_const (μ := Measure.count.tilted f) (C := B)
    (f := fun a => g (u a ⬝ᵥ y)) (ae_of_all _ fun a => hB _)

/-- Gibbs averages of the cut-offs converge: for a finite Gibbs measure `μ` and points `x a`,
`∫ (χ (x a / (n + 1)) U (x a) - c n) dμ → ∫ U (x a) dμ - c` whenever `c n → c`. -/
theorem tendsto_integral_count_tilted_cutoff_sub {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) {χ : ℝ → ℝ}
    (hχm : Measurable χ) (hχ : ∀ x, |x| ≤ 1 → χ x = 1) {A : ℝ} (hA : ∀ x, |χ x| ≤ A)
    (U : ℝ → ℝ) (x : α → ℝ) {c : ℕ → ℝ} {c' : ℝ} (hc : Tendsto c atTop (𝓝 c')) :
    Tendsto (fun n : ℕ => ∫ a, (χ ((n + 1 : ℝ)⁻¹ * x a) * U (x a) - c n)
      ∂(Measure.count.tilted f)) atTop (𝓝 ((∫ a, U (x a) ∂(Measure.count.tilted f)) - c')) := by
  have h := (tendsto_integral_cutoff_mul (μ := Measure.count.tilted f) hχm hχ hA
    (F := x) (G := fun a => U (x a)) (measurable_of_countable x).aemeasurable
    Integrable.of_finite).sub hc
  refine h.congr fun n => ?_
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
    one_smul]

open scoped ContDiff in
/-- **The model-independent core of Theorem 1.7.11 under the book's condition (1.196).**  Let `U`
be smooth with `𝔼 |U^{(j)}(z)|^n < ∞` for every centered Gaussian `z` and all `j`, `n`, let
`k ≥ 1` and `0 ≤ q ≤ 1`.  There is `C ≥ 0` such that for every Gibbs measure `μ = count.tilted f`
on a finite set `α` and `±1` observables `ξ_i` (`N ≥ 1`), with `u a i = N^{-1/2} (ξ_i(a) - ⟨ξ_i⟩)`,
`𝔼_y (∫ U(u ⬝ y) dμ - 𝔼 U(√(1 - q) t))^{2k} ≤ C · E⟨(R - q)^{2k}⟩`.

The proof applies `exists_gibbs_fluctuation_pow_le_of_moment` to the cut-offs
`χ (x / (n + 1)) U x`, whose Gaussian moments are bounded uniformly in `n`
(`exists_integral_abs_iterate_deriv_cutoff_pow_le`), and passes to the limit with Fatou's lemma. -/
theorem exists_gibbs_fluctuation_pow_le_of_gaussian_moments {k : ℕ} (hk : 1 ≤ k) {U : ℝ → ℝ}
    (hU : ContDiff ℝ ∞ U)
    (hmom : ∀ j n : ℕ, ∀ w : ℝ≥0, Integrable (fun x => |deriv^[j] U x| ^ n) (gaussianReal 0 w))
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α] (ξ : Fin N → α → ℝ), (∀ i a, ξ i a ^ 2 = 1) →
      ∀ (f : α → ℝ) (u : α → Fin N → ℝ),
      (∀ a j, u a j = (Real.sqrt N)⁻¹ * (ξ j a - ∫ b, ξ j b ∂(Measure.count.tilted f))) →
      ∫ y : Fin N → ℝ, ((∫ a, U (u a ⬝ᵥ y) ∂(Measure.count.tilted f)) -
          ∫ t, U (Real.sqrt (1 - q) * t) ∂(gaussianReal 0 1)) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤ C * overlapMoment ξ f q k := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_smooth_cutoff
  choose A hA using fun i : ℕ => hχc.exists_norm_iteratedDeriv_le (j := i) (hχ.of_le (by simp))
  have hA' : ∀ i x, |iteratedDeriv i χ x| ≤ A i := fun i x => hA i x
  have hA0 : ∀ x, |χ x| ≤ A 0 := fun x => by simpa using hA' 0 x
  set v : ℝ := Real.sqrt (1 - q) with hvdef
  have hv : v ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  -- `U (v t)` is integrable against the standard Gaussian, by (1.196)
  have hUv : Integrable (fun t => U (v * t)) (gaussianReal 0 1) :=
    integrable_comp_mul_gaussianReal_of_integrable v
      ((integrable_norm_iff hU.continuous.aestronglyMeasurable).1 (by
        simpa [Real.norm_eq_abs] using hmom 0 1 ⟨v ^ 2, sq_nonneg v⟩))
  set K : ℝ := A 0 * ∫ t, |U (v * t)| ∂(gaussianReal 0 1) with hK
  -- the cut-offs and their centering constants
  set c : ℕ → ℝ := fun n =>
    ∫ t, χ ((n + 1 : ℝ)⁻¹ * (v * t)) * U (v * t) ∂(gaussianReal 0 1) with hcdef
  have hinv : ∀ n : ℕ, |(n + 1 : ℝ)⁻¹| ≤ 1 := fun n => by
    rw [abs_inv, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hcK : ∀ n, |c n| ≤ K := fun n => by
    rw [hK, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun t => abs_nonneg _) (hUv.abs.const_mul _) (ae_of_all _ fun t => ?_))
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA0 _) (abs_nonneg _)
  obtain ⟨M, hM⟩ := exists_integral_abs_iterate_deriv_cutoff_pow_le hU hχ hA' hmom (2 * (2 * k))
    (p := 2 * k) (by omega) 4 K
  obtain ⟨C, hC0, hC⟩ := exists_gibbs_fluctuation_pow_le_of_moment hk
  have hM0 : 0 ≤ M := (integral_nonneg fun x => by positivity).trans
    (hM 0 0 (by simp) ((abs_nonneg _).trans (hcK 0) |>.trans_eq' abs_zero.symm) 0
      (Nat.zero_le _) 0 (by norm_num)).2
  refine ⟨C * M, mul_nonneg hC0 hM0, fun N hN α _ _ _ _ ξ hξ2 f u hu => ?_⟩
  -- the cut-off `U_n = χ (· / (n + 1)) U` is smooth with compact support
  have hUn : ∀ n : ℕ, ExpTame fun x => χ ((n + 1 : ℝ)⁻¹ * x) * U x := fun n =>
    ExpTame.of_hasCompactSupport ((hχ.comp (contDiff_const.mul contDiff_id)).mul hU)
      (hχc.comp_mul_mul (inv_ne_zero (by positivity)) U)
  have hbound : ∀ n : ℕ, ∫ y : Fin N → ℝ, (∫ a, (χ ((n + 1 : ℝ)⁻¹ * (u a ⬝ᵥ y)) *
      U (u a ⬝ᵥ y) - c n) ∂(Measure.count.tilted f)) ^ (2 * k)
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤ C * M * overlapMoment ξ f q k :=
    fun n => hC M _ ((hUn n).sub_const (c n))
      (fun j hj w hw => hM _ (c n) (hinv n) (hcK n) j hj w (by exact_mod_cast hw)) q v hq hv
      ((hUn n).integral_sub_const_mul_gaussianReal v) N hN α ξ hξ2 f u hu
  have hlimc : Tendsto c atTop (𝓝 (∫ t, U (v * t) ∂(gaussianReal 0 1))) :=
    tendsto_integral_cutoff_mul hχ.continuous.measurable hχ1 hA0 (by fun_prop) hUv
  refine integral_le_of_tendsto_of_integral_le (l := atTop) (fun n y => Even.pow_nonneg
    ⟨k, by ring⟩ _) (fun n => ?_) (ae_of_all _ fun y => ((tendsto_integral_count_tilted_cutoff_sub f
      hχ.continuous.measurable hχ1 hA0 U (fun a => u a ⬝ᵥ y) hlimc).pow (2 * k))) hbound
  obtain ⟨B, hB⟩ := (hUn n).contDiff.continuous.bounded_above_of_compact_support
    (hχc.comp_mul_mul (inv_ne_zero (by positivity)) U)
  exact integrable_pow_integral_count_tilted_comp_dotProduct f
    (((hUn n).contDiff.continuous).sub continuous_const)
    (fun x => (abs_sub _ _).trans (add_le_add (hB x) le_rfl)) u _ _

end SpinGlasses

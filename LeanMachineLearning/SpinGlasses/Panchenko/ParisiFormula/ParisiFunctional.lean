/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogCoshShift
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.BolthausenSznitman
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.ParisiRecursion

/-!
# The Parisi functional

Let `0 < ζ 0 < … < ζ (r - 1) < 1` and `0 = q 0 < … < q r = 1` be the jumps and the values of a
discrete order parameter, let `ξ'` be the derivative of the covariance function of a mixed `p`-spin
model, and `θ(x) = x ξ'(x) - ξ(x)`. The Parisi functional is

`𝓟 = 𝔼 X₀ - ½ ∑ p < r, ζ p (θ(q (p + 1)) - θ(q p))`,

where `X r = log 2 cosh (√ξ'(q 0) η₀ + ∑ p < r, √(ξ'(q (p + 1)) - ξ'(q p)) η (p + 1))` with i.i.d.
standard Gaussian variables `η`, and `X l = (1 / ζ l) log 𝔼 exp (ζ l X (l + 1))`, with the mean over
the variable `η (l + 1)`.

The recursion is written for functions of one real variable: one step replaces a function `f` by
`x ↦ (1 / ζ l) log 𝔼 exp (ζ l f(x + δ l η))`. The step preserves the Lipschitz constant of `f`, so
all the means are finite. The recursion computes the free energy of a Ruelle cascade whose leaves
carry the Gaussian field `∑ l, δ l * (label at level l)`; this is Theorem 2.9 of the book, and it
gives the representation of the Parisi functional in Lemma 3.1.

## Main declarations

* `SpinGlasses.parisiRecursion`: the recursion, for any function at the last level.
* `SpinGlasses.lipschitzWith_parisiRecursion`: it preserves Lipschitz constants.
* `SpinGlasses.parisiRecursion_id`: its value for the identity function.
* `SpinGlasses.integral_log_tsum_cascadeWeight_mul_exp`,
  `SpinGlasses.integral_log_tsum_cascadeWeight_mul_exp_sum`: the recursion as a free energy of a
  Ruelle cascade, for one field and for finitely many independent copies.
* `SpinGlasses.parisiFunctional`: the Parisi functional (3.11).
* `SpinGlasses.parisiFunctional_eq_cascade`: Lemma 3.1.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

/-- **The Parisi recursion** with the parameters `ζ 0, …, ζ (r - 1)` and the standard deviations
`δ 0, …, δ (r - 1)`, for a function `f` at the last level. One step replaces a function `g` by
`x ↦ (1 / ζ l) log 𝔼 exp (ζ l g(x + δ l η))` with a standard Gaussian variable `η`; the steps are
applied for `l = r - 1, …, 0`. -/
noncomputable def parisiRecursion (f : ℝ → ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _ => f
  | r + 1, ζ, δ => fun x => (ζ 0)⁻¹ * Real.log (∫ y, Real.exp (ζ 0 *
      parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y))
        ∂gaussianReal 0 1)

/-- The recursion without levels. -/
theorem parisiRecursion_zero (f : ℝ → ℝ) (ζ δ : ℕ → ℝ) : parisiRecursion f 0 ζ δ = f := rfl

/-- The step at the first level, which is applied last. -/
theorem parisiRecursion_succ (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiRecursion f (r + 1) ζ δ x = (ζ 0)⁻¹ * Real.log (∫ y, Real.exp (ζ 0 *
      parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y))
        ∂gaussianReal 0 1) := rfl

/-- **The Parisi recursion preserves Lipschitz constants.** -/
theorem lipschitzWith_parisiRecursion {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 < ζ p) →
      LipschitzWith K (parisiRecursion f r ζ δ)
  | 0, _, _, _ => hf
  | r + 1, ζ, δ, hζ => by
    have ih := lipschitzWith_parisiRecursion hf (r := r) (ζ := fun p => ζ (p + 1))
      (fun p => δ (p + 1)) fun p hp => hζ _ (Nat.succ_lt_succ hp)
    have h0 := hζ 0 r.succ_pos
    refine .of_dist_le_mul fun x y => ?_
    have h := abs_log_integral_exp_sub_le (M := ζ 0 * (K * |x - y|))
      (ih.integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ 0) x (δ 0))
      (ih.integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ 0) y (δ 0))
      (ae_of_all _ fun z => by
        rw [← mul_sub, abs_mul, abs_of_pos h0]
        have := ih.dist_le_mul (x + δ 0 * z) (y + δ 0 * z)
        rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub] at this
        exact mul_le_mul_of_nonneg_left this h0.le)
    rw [Real.dist_eq, Real.dist_eq, parisiRecursion_succ, parisiRecursion_succ, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 h0)]
    exact (mul_le_mul_of_nonneg_left h (inv_pos.2 h0).le).trans_eq (inv_mul_cancel_left₀ h0.ne' _)

/-- **The Parisi recursion for the identity function** adds the constant `½ ∑ p < r, ζ p δ p ^ 2`.
This gives the second term of the Parisi functional. -/
theorem parisiRecursion_id : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 < ζ p) →
    ∀ x, parisiRecursion id r ζ δ x = x + (∑ p ∈ Finset.range r, ζ p * δ p ^ 2) / 2
  | 0, _, _, _, x => by simp [parisiRecursion_zero]
  | r + 1, ζ, δ, hζ, x => by
    have h0 := hζ 0 r.succ_pos
    have ih := parisiRecursion_id (r := r) (ζ := fun p => ζ (p + 1)) (fun p => δ (p + 1))
      fun p hp => hζ _ (Nat.succ_lt_succ hp)
    have e : ∀ y, Real.exp (ζ 0 * (x + δ 0 * y +
        (∑ p ∈ Finset.range r, ζ (p + 1) * δ (p + 1) ^ 2) / 2)) =
        Real.exp (ζ 0 * (x + (∑ p ∈ Finset.range r, ζ (p + 1) * δ (p + 1) ^ 2) / 2)) *
          Real.exp (ζ 0 * δ 0 * y) := fun y => by
      rw [← Real.exp_add]; ring_nf
    simp only [parisiRecursion_succ, ih, e, integral_const_mul,
      integral_exp_mul_gaussianReal_zero_one]
    rw [← Real.exp_add, Real.log_exp, Finset.sum_range_succ']
    field_simp
    ring

/-- The recursion (3.10) along a path: the function at level `l`, as a function of the Gaussian
variables `θ` of the levels below `l`, is obtained from the function at level `l + 1` by averaging
over one more variable. -/
theorem parisiRecursion_path (f : ℝ → ℝ) (ζ δ : ℕ → ℝ) (x : ℝ) {l r : ℕ} (hl : l < r)
    (θ : Fin l → ℝ) :
    parisiRecursion f (r - l) (fun p => ζ (l + p)) (fun p => δ (l + p))
        (x + ∑ i : Fin l, δ i * θ i) =
      (ζ l)⁻¹ * Real.log (∫ ξ, Real.exp (ζ l * parisiRecursion f (r - (l + 1))
        (fun p => ζ (l + 1 + p)) (fun p => δ (l + 1 + p))
          (x + ∑ i : Fin (l + 1), δ i * (Fin.snoc θ ξ : Fin (l + 1) → ℝ) i))
            ∂gaussianReal 0 1) := by
  rw [show r - l = r - (l + 1) + 1 by omega, parisiRecursion_succ]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last, add_zero, add_assoc, add_comm 1]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ} {ζ : ℕ → ℝ}
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}

/-- A cascade average of a nonnegative function, as a series of real numbers. -/
theorem toReal_tsum_cascade_mul_ofReal (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞)
    {b : (Fin r → ℕ) → ℝ} (hb : ∀ α, 0 ≤ b α) :
    (∑' α : Fin r → ℕ, (∏ i, leafLabel v α i) / (∑' β : Fin r → ℕ, ∏ i, leafLabel v β i) *
      ENNReal.ofReal (b α)).toReal = ∑' α, cascadeWeight(r, v; α) * b α := by
  have ha (α : Fin r → ℕ) :
      (∏ i, leafLabel v α i) / (∑' β : Fin r → ℕ, ∏ i, leafLabel v β i) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.div_le_of_le_mul
      ((le_tsum (fun β : Fin r → ℕ => ∏ i, leafLabel v β i) α).trans_eq (one_mul _).symm))
  refine (ENNReal.tsum_toReal_eq fun α =>
    ENNReal.mul_ne_top (ha α) ENNReal.ofReal_ne_top).trans ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb _)]

/-- **The Parisi recursion as the free energy of a Ruelle cascade.**  Let `v α` be the normalized
weights of a cascade with the parameters `ζ`, and let its vertices carry independent standard
Gaussian labels. For a Lipschitz function `f`,
`𝔼 log ∑ α, v α exp f(x + ∑ i, δ i * (label i of α))` is the value at `x` of the recursion that
starts from `f`. -/
theorem integral_log_tsum_cascadeWeight_mul_exp (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ : ℕ → ℝ) {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ}
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)) P)
    (x : ℝ) :
    Integrable (fun ω => Real.log (∑' α, cascadeWeight(r, u ω; α) *
      Real.exp (f (x + ∑ i : Fin r, δ i * leafLabel (η ω) α i)))) P ∧
    ∫ ω, Real.log (∑' α, cascadeWeight(r, u ω; α) *
      Real.exp (f (x + ∑ i : Fin r, δ i * leafLabel (η ω) α i))) ∂P =
        parisiRecursion f r ζ δ x := by
  have hc := hf.continuous
  have key := integral_log_tsum_cascade_exp hζ0 hζ1 hmono
    (X := fun l θ => parisiRecursion f (r - l) (fun p => ζ (l + p)) (fun p => δ (l + p))
      (x + ∑ i : Fin l, δ i * θ i))
    (by simp only [Nat.sub_self, parisiRecursion_zero]; fun_prop)
    (by simpa only [Nat.sub_self, parisiRecursion_zero] using
      hf.integrable_exp_mul_pi_gaussianReal _ x fun i : Fin r => δ i)
    (fun l hl => ae_of_all _ fun θ => parisiRecursion_path f ζ δ x hl θ) h
  simpa only [Nat.sub_self, parisiRecursion_zero, toReal_tsum_cascade_mul_ofReal _ fun _ =>
    (Real.exp_pos _).le, Nat.sub_zero, zero_add, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] using key

/-- **The free energy of a cascade with linear Gaussian energies.** With the increments of variance
`c p` at the depth `p`, `𝔼 log ∑ α, v α exp (∑ i, √(c i) * (label i of α))` is `∑ p, ζ p c p / 2`.
This is the second term of the Parisi functional. -/
theorem integral_log_tsum_cascadeWeight_mul_exp_linear (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {c : ℕ → ℝ}
    (hc : ∀ p < r, 0 ≤ c p) {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ}
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)) P) :
    Integrable (fun ω => Real.log (∑' α, cascadeWeight(r, u ω; α) *
      Real.exp (∑ i : Fin r, √(c i) * leafLabel (η ω) α i))) P ∧
    ∫ ω, Real.log (∑' α, cascadeWeight(r, u ω; α) *
      Real.exp (∑ i : Fin r, √(c i) * leafLabel (η ω) α i)) ∂P =
        (∑ p ∈ Finset.range r, ζ p * c p) / 2 := by
  have h2 := integral_log_tsum_cascadeWeight_mul_exp hζ0 hζ1 hmono LipschitzWith.id
    (fun p => √(c p)) h 0
  simp only [id, zero_add, parisiRecursion_id _ hζ0] at h2
  rwa [Finset.sum_congr rfl fun p hp => by rw [Real.sq_sqrt (hc p (Finset.mem_range.1 hp))]] at h2

/-- **The Parisi recursion for independent copies** (Panchenko, Eq. (2.60)).  Let every label be a
family of independent standard Gaussian variables indexed by a finite set. Then
`𝔼 log ∑ α, v α exp (∑ k, f(x k + ∑ i, δ i * (label i of α) k))` is the sum over `k` of the values
at `x k` of the recursion that starts from `f`. -/
theorem integral_log_tsum_cascadeWeight_mul_exp_sum {ι : Type*} [Fintype ι]
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ : ℕ → ℝ) {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ}
    (h : HasLaw (fun ω => (u ω, η ω))
      (cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1)) P)
    (x : ι → ℝ) :
    Integrable (fun ω => Real.log (∑' α, cascadeWeight(r, u ω; α) *
      Real.exp (∑ k, f (x k + ∑ i : Fin r, δ i * leafLabel (η ω) α i k)))) P ∧
    ∫ ω, Real.log (∑' α, cascadeWeight(r, u ω; α) *
      Real.exp (∑ k, f (x k + ∑ i : Fin r, δ i * leafLabel (η ω) α i k))) ∂P =
        ∑ k, parisiRecursion f r ζ δ (x k) := by
  have hc := hf.continuous
  have key := integral_log_tsum_cascade_exp_sum hζ0 hζ1 hmono
    (τ := fun _ _ => gaussianReal 0 1)
    (X := fun k l θ => parisiRecursion f (r - l) (fun p => ζ (l + p)) (fun p => δ (l + p))
      (x k + ∑ i : Fin l, δ i * θ i))
    (fun k => by simp only [Nat.sub_self, parisiRecursion_zero]; fun_prop)
    (fun k => by simpa only [Nat.sub_self, parisiRecursion_zero] using
      hf.integrable_exp_mul_pi_gaussianReal _ (x k) fun i : Fin r => δ i)
    (fun k l hl => ae_of_all _ fun θ => parisiRecursion_path f ζ δ (x k) hl θ) h
  simpa only [Nat.sub_self, parisiRecursion_zero, toReal_tsum_cascade_mul_ofReal _ fun _ =>
    (Real.exp_pos _).le, Nat.sub_zero, zero_add, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] using key

/-- **The Parisi functional** (Panchenko, Eq. (3.11)) of the discrete order parameter with the jumps
`ζ 0, …, ζ (r - 1)` and the values `q 0, …, q r`, for the functions `ξ'` and `θ` of the model. The
first term is the mean over the Gaussian variable `η₀` of the recursion that starts from
`log 2 cosh`. -/
noncomputable def parisiFunctional (ξ' θ : ℝ → ℝ) (r : ℕ) (ζ q : ℕ → ℝ) : ℝ :=
  ∫ x, parisiRecursion (fun y => Real.log (2 * Real.cosh y)) r ζ
      (fun p => √(ξ' (q (p + 1)) - ξ' (q p))) (√(ξ' (q 0)) * x) ∂gaussianReal 0 1 -
    (∑ p ∈ Finset.range r, ζ p * (θ (q (p + 1)) - θ (q p))) / 2

/-- **The normalized weights of a cascade are a positive probability vector,** almost surely. -/
theorem ae_cascadeWeight_pos_and_hasSum (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (hu : HasLaw u cascadeLaw(ζ) P) :
    ∀ᵐ ω ∂P, (∀ α, 0 < cascadeWeight(r, u ω; α)) ∧
      HasSum (fun α => cascadeWeight(r, u ω; α)) 1 := by
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono hu] with ω ⟨h1, h2⟩
  have h0 : ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ 0 := fun h =>
    h1 _ (tsum_eq_zero_iff.1 h fun _ => 0)
  have hsum : ∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) = 1 := by
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel h0 h2.ne
  have hne (α : Fin r → ℕ) := ne_top_of_tsum_ne_top (hsum ▸ ENNReal.one_ne_top) α
  refine ⟨fun α => ENNReal.toReal_pos (ENNReal.div_pos (h1 α) h2.ne).ne' (hne α), ?_⟩
  have h := (ENNReal.summable_toReal (hsum ▸ ENNReal.one_ne_top)).hasSum
  rwa [← ENNReal.tsum_toReal_eq hne, hsum, ENNReal.toReal_one] at h

section Root

variable {T : Type*} [MeasurableSpace T] {π : Measure T} [IsProbabilityMeasure π]

/-- **Averaging over a root variable.**  Let `F α ℓ y` be nonnegative functions on the leaves that
depend on labels `ℓ` and on a root variable `y`, independent of each other and of the cascade. If
`log ∑ α, v α exp F α ℓ y` has the finite mean `J y` for every `y`, and `J` is integrable, then
it is jointly integrable and its mean is the mean of `J`. -/
theorem integral_log_tsum_cascadeWeight_mul_exp_root {E : Type*} [MeasurableSpace E] {Λ : Measure E}
    [IsProbabilityMeasure Λ] (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {F : (Fin r → ℕ) → E → T → ℝ}
    (hF : ∀ α, Measurable fun z : E × T => F α z.1 z.2) (hF0 : ∀ α ℓ y, 0 ≤ F α ℓ y) {J : T → ℝ}
    (hJ : Integrable J π)
    (h : ∀ y, Integrable (fun v => Real.log (∑' α, cascadeWeight(r, v.1; α) *
        Real.exp (F α v.2 y))) (cascadeLaw(ζ).prod Λ) ∧
      ∫ v, Real.log (∑' α, cascadeWeight(r, v.1; α) * Real.exp (F α v.2 y))
        ∂(cascadeLaw(ζ).prod Λ) = J y) :
    Integrable (fun z => Real.log (∑' α, cascadeWeight(r, z.1.1; α) *
        Real.exp (F α z.1.2 z.2))) ((cascadeLaw(ζ).prod Λ).prod π) ∧
      ∫ z, Real.log (∑' α, cascadeWeight(r, z.1.1; α) * Real.exp (F α z.1.2 z.2))
        ∂((cascadeLaw(ζ).prod Λ).prod π) = ∫ y, J y ∂π := by
  have hm : Measurable fun z : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × E) × T =>
      Real.log (∑' α, cascadeWeight(r, z.1.1; α) * Real.exp (F α z.1.2 z.2)) := by
    refine Real.measurable_log.comp (.tsum fun α => .mul (by fun_prop) ?_)
    exact Real.measurable_exp.comp ((hF α).comp (f := fun z :
      (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × E) × T => (z.1.2, z.2)) (by fun_prop))
  have hpos : ∀ᵐ v : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × E ∂cascadeLaw(ζ).prod Λ,
      ∀ y, 0 ≤ Real.log (∑' α, cascadeWeight(r, v.1; α) * Real.exp (F α v.2 y)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono HasLaw.id)] with v ⟨hv, hv1⟩ y
    by_cases hs : Summable fun α => cascadeWeight(r, v.1; α) * Real.exp (F α v.2 y)
    · exact Real.log_nonneg (hv1.tsum_eq.symm.trans_le (hv1.summable.tsum_le_tsum (fun α =>
        le_mul_of_one_le_right (hv α).le (Real.one_le_exp (hF0 α _ _))) hs))
    · rw [tsum_eq_zero_of_not_summable hs, Real.log_zero]
  have hint := (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun y => (h y).1,
    hJ.congr (ae_of_all _ fun y => (h y).2.symm.trans (integral_congr_ae (hpos.mono fun v hv =>
      (Real.norm_of_nonneg (hv y)).symm)))⟩
  exact ⟨hint, (integral_prod_symm _ hint).trans (integral_congr_ae (ae_of_all _ fun y => (h y).2))⟩

/-- **Lemma 3.1 (Panchenko).**  Let `v α` be the normalized weights of a Ruelle cascade with the
parameters `ζ`, and let `η₀` and the labels of the vertices be independent standard Gaussian
variables. For a function `ψ` that is nondecreasing along `q`, the field
`g_ψ(α) = √ψ(q 0) η₀ + ∑ i, √(ψ(q (i + 1)) - ψ(q i)) (label i of α)` has the covariance
`ψ(q (α ∧ β))`. The Parisi functional is
`𝔼 log ∑ α, v α 2 cosh g_ξ'(α) - 𝔼 log ∑ α, v α exp g_θ(α)`; since `θ(q 0) = 0`, the second field
has no root term. -/
theorem parisiFunctional_eq_cascade (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (ξ' : ℝ → ℝ) {θ : ℝ → ℝ} {q : ℕ → ℝ}
    (hθ : ∀ p < r, θ (q p) ≤ θ (q (p + 1))) :
    parisiFunctional ξ' θ r ζ q =
      ∫ z, Real.log (∑' α, cascadeWeight(r, z.1.1; α) * (2 * Real.cosh (√(ξ' (q 0)) * z.2 +
        ∑ i : Fin r, √(ξ' (q (i + 1)) - ξ' (q i)) * leafLabel z.1.2 α i)))
          ∂((cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)).prod (gaussianReal 0 1)) -
      ∫ v, Real.log (∑' α, cascadeWeight(r, v.1; α) * Real.exp
        (∑ i : Fin r, √(θ (q (i + 1)) - θ (q i)) * leafLabel v.2 α i))
          ∂(cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)) := by
  have hf := Real.lipschitzWith_log_two_mul_cosh
  have hc := hf.continuous
  have h1 := integral_log_tsum_cascadeWeight_mul_exp_root (π := gaussianReal 0 1)
    (Λ := labelLaw(fun _ => gaussianReal 0 1)) hζ0 hζ1 hmono
    (F := fun α ℓ y => Real.log (2 * Real.cosh (√(ξ' (q 0)) * y +
      ∑ i : Fin r, √(ξ' (q (i + 1)) - ξ' (q i)) * leafLabel ℓ α i)))
    (fun α => by simp only [leafLabel_def]; fun_prop)
    (fun α ℓ y => (abs_nonneg _).trans (Real.abs_le_log_two_mul_cosh _))
    ((lipschitzWith_parisiRecursion hf _ hζ0).integrable_comp
      (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul _))
    fun y => integral_log_tsum_cascadeWeight_mul_exp hζ0 hζ1 hmono hf
      (fun p => √(ξ' (q (p + 1)) - ξ' (q p))) HasLaw.id (√(ξ' (q 0)) * y)
  have h2 := integral_log_tsum_cascadeWeight_mul_exp_linear hζ0 hζ1 hmono
    (c := fun p => θ (q (p + 1)) - θ (q p)) (fun p hp => sub_nonneg.2 (hθ p hp))
    (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)))
  simp only [Real.exp_log (mul_pos two_pos (Real.cosh_pos _))] at h1
  exact (congrArg₂ (· - ·) h1.2 h2.2).symm

end Root

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean
public import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPatternImageOverlap
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLabels

/-!
# The free energy of a fresh pattern at a fixed overlap with a teacher

The configurations have the overlap `s` with the teacher `τ`. For a pattern `y`, the field of `σ` is
`s z + √(1 - s²) g(σ)`, where `z` is the field of the teacher and `g(σ)` is a centered Gaussian
field that is independent of `z`. The covariance of `g(σ)` and `g(σ')` is `(R - s²) / (1 - s²)`,
where `R` is the overlap of `σ` and `σ'`. So the mean free energy of one more pattern has a limit
that is given by the image of the quantile path of the overlaps under `x ↦ (x - s²) / (1 - s²)`.

In the application the configurations have the overlap `s` with the teacher only up to a set with a
small Gibbs mass, and `s` depends on `N`.

## Main results

* `SpinGlasses.residualField_dotProduct`: the covariance of `g`.
* `SpinGlasses.tendsto_integral_log_integral_exp_residualField`: the limit for a given field `z`.
* `SpinGlasses.tendsto_integral_log_integral_exp_teacherField`: the limit for a random field `z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The part of the field of `σ` that is orthogonal to the field of the teacher `τ`, with the
variance `1`, if the overlap of `σ` and `τ` is `s`. -/
local notation "residualField[" N ", " τ ", " s ", " σ ", " y "]" =>
  ((√(1 - s ^ 2))⁻¹ • ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) -
    s • fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ))) ⬝ᵥ y

/-- The covariance of the residual fields. -/
theorem residualField_dotProduct {N : ℕ} (hN : N ≠ 0) {τ σ σ' : Fin N → ℤˣ} {s : ℝ}
    (hs : s ^ 2 < 1) (hσ : overlap[N, τ, σ] = s) (hσ' : overlap[N, τ, σ'] = s) :
    residualField[N, τ, s, σ, (√(1 - s ^ 2))⁻¹ • ((fun i : Fin N => (√(N : ℝ))⁻¹ *
      ((σ' i : ℤ) : ℝ)) - s • fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ))] =
      (overlap[N, σ, σ'] - s ^ 2) / (1 - s ^ 2) := by
  have hself : overlap[N, τ, τ] = 1 := inv_mul_units_dotProduct_self (by simp) (by positivity) τ
  have h1 : overlap[N, σ, τ] = s := by rw [dotProduct_comm, hσ]
  have h2 : (√(1 - s ^ 2))⁻¹ * (√(1 - s ^ 2))⁻¹ = (1 - s ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
  simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
    patternField_inv_sqrt_mul, h1, hσ', hself, smul_eq_mul]
  rw [div_eq_mul_inv, ← h2]
  ring

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {s : ι → ℝ} {s₀ : ℝ} {S : ι → Type} {A : ι → Type*}
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)}
  [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
  [∀ i a, IsProbabilityMeasure (G i a)] {spin spin' : ∀ i, S i → Fin (N i) → ℤˣ}

/-- The maps `r ↦ (r - a) / (1 - a)` are close on `[-1, 1]` for close `a`. -/
private theorem abs_sub_div_sub_sub_div_le {R : ℝ} (hR : |R| ≤ 1) (a b : ℝ) :
    |(R - a) / (1 - a) - (R - b) / (1 - b)| ≤
      |(1 - a)⁻¹ - (1 - b)⁻¹| + |a / (1 - a) - b / (1 - b)| := by
  have h : (R - a) / (1 - a) - (R - b) / (1 - b) =
      R * ((1 - a)⁻¹ - (1 - b)⁻¹) - (a / (1 - a) - b / (1 - b)) := by ring
  rw [h]
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hR

private theorem tendsto_abs_inv_add_abs_div_sub {a : ι → ℝ} {b : ℝ} (ha : Tendsto a l (𝓝 b))
    (hb : b ≠ 1) : Tendsto (fun i => |(1 - a i)⁻¹ - (1 - b)⁻¹| +
      |a i / (1 - a i) - b / (1 - b)|) l (𝓝 0) := by
  have hd : 1 - b ≠ 0 := sub_ne_zero.2 hb.symm
  have h := ha.const_sub 1
  simpa using ((h.inv₀ hd).sub_const (1 - b)⁻¹).abs.add ((ha.div h hd).sub_const (b / (1 - b))).abs

/-- **The covariance of the residual fields is asymptotically a function of the overlap.** Here the
spins `spin' i x` are equal to `spin i x` except on a set whose mean mass tends to zero. -/
theorem tendsto_overlap_sub_sq_div_sub (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s l (𝓝 s₀))
    (hG : ∀ i, Measurable (G i)) (hm : ∀ i, MeasurableSet {x | spin' i x ≠ spin i x})
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (k k' : ℕ) : Tendsto (fun x : Σ i, ℕ → S i =>
      (overlap[N x.1, spin' x.1 (x.2 k), spin' x.1 (x.2 k')] - s x.1 ^ 2) / (1 - s x.1 ^ 2) -
        (overlap[N x.1, spin x.1 (x.2 k), spin x.1 (x.2 k')] - s₀ ^ 2) / (1 - s₀ ^ 2))
      (asymptoticallyLikely l fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a)
      (𝓝 0) := by
  have hev := eventually_asymptoticallyLikely_eval_notMem hG hm hmass (T := ℕ)
  have hb := (tendsto_abs_inv_add_abs_div_sub (hlims.pow 2) hs₀.ne).comp
    (tendsto_fst_asymptoticallyLikely
      (P := fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hev k, hev k'] with x h1 h2
  rw [not_not.1 h1, not_not.1 h2]
  exact abs_sub_div_sub_sub_div_le (abs_inv_mul_units_dotProduct_le_one (by simp) _ _) _ _

variable [l.IsCountablyGenerated] [∀ i, Finite (S i)] [∀ i, MeasurableSingletonClass (S i)]
  {τ : ∀ i, Fin (N i) → ℤˣ} {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
  {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}

/-- **A fresh pattern at a fixed overlap with the teacher, for a given field of the teacher.** Let
`G i a` be random probability measures on finite sets of points `x` with spins `spin i x`. Let the
spins `spin' i x` have the overlap `s i` with the teacher `τ i`, and let `spin' i x = spin i x`
except on a set whose mean mass tends to zero. Suppose that `s i → s₀` with `|s₀| < 1`, and that the
laws of the spin overlaps converge to a Ghirlanda–Guerra law with the quantile path `p`. Then the
mean free energy of a fresh pattern with the field `z` of the teacher converges to the value of the
recursion with the terminal function `y ↦ h (s₀ z + √(1 - s₀²) y)` at the path
`max ((p - s₀²) / (1 - s₀²)) 0`. -/
theorem tendsto_integral_log_integral_exp_residualField (hN : ∀ i, N i ≠ 0) (hs : ∀ i, s i ^ 2 < 1)
    (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s l (𝓝 s₀)) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (z : ℝ) (hG : ∀ i, Measurable (G i))
    (hspin' : ∀ i x, overlap[N i, τ i, spin' i x] = s i)
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ y, Real.log (∫ x, Real.exp (h (s i * z +
        (patternField[N i, spin' i x, y] - s i * patternField[N i, τ i, y]))) ∂G i a)
          ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) ∂μ i) l
      (𝓝 (monotonePathRecursion (fun y => h (s₀ * z + √(1 - s₀ ^ 2) * y)) 1
        fun u => max ((p u - s₀ ^ 2) / (1 - s₀ ^ 2)) 0)) := by
  have hd₀ : 0 < 1 - s₀ ^ 2 := by linarith
  let w (i : ι) (x : S i) : Fin (N i) → ℝ := (√(1 - s i ^ 2))⁻¹ •
    ((fun j : Fin (N i) => (√(N i : ℝ))⁻¹ * ((spin' i x j : ℤ) : ℝ)) -
      s i • fun j => (√(N i : ℝ))⁻¹ * ((τ i j : ℤ) : ℝ))
  have hw (i : ι) (x x' : S i) : w i x ⬝ᵥ w i x' =
      (overlap[N i, spin' i x, spin' i x'] - s i ^ 2) / (1 - s i ^ 2) :=
    residualField_dotProduct (hN i) (hs i) (hspin' i x) (hspin' i x')
  have hq1 (i : ι) (x : S i) :
      (overlap[N i, spin' i x, spin' i x] - s i ^ 2) / (1 - s i ^ 2) = 1 := by
    rw [inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 (hN i)),
      div_self (by linarith [hs i])]
  have hgm (i : ι) : Measurable (uncurry fun x y => w i x ⬝ᵥ y) :=
    measurable_from_prod_countable_right fun x => by simp only [uncurry]; fun_prop
  have hlaw (i : ι) (x : S i) : MeasurePreserving (fun y => w i x ⬝ᵥ y)
      (Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, map_dotProduct_pi_gaussianReal_of_dotProduct_self ((hw i x x).trans (hq1 i x))⟩
  have hbase := tendsto_integral_log_integral_exp_monotonePathRecursion_of_tendsto_sub
    (f := fun y => h (s₀ * z + √(1 - s₀ ^ 2) * y)) (hh.comp (by fun_prop))
    (isBigO_one_add_abs_of_forall_abs_le fun _ => hC _) hG
    (R := fun i x x' => overlap[N i, spin i x, spin i x']) (fun _ => measurable_of_finite _)
    (fun _ => measurable_of_finite _) hq1 (κ := fun r => (r - s₀ ^ 2) / (1 - s₀ ^ 2))
    (by fun_prop) (fun r r' hr => div_le_div_of_nonneg_right (sub_le_sub_right hr _) hd₀.le)
    (div_self hd₀.ne') (tendsto_overlap_sub_sq_div_sub hs₀ hlims hG
      (fun i => (Set.toFinite _).measurableSet) hmass) hgm
    (fun i => ⟨fun I => hasGaussianLaw_dotProduct_family fun x : I => w i x⟩)
    (fun i x => integral_dotProduct_pi_gaussianReal _)
    (fun i x x' => (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).trans (hw i x x'))
    hΛ hlim hΓ hp
  refine (tendsto_integral_log_integral_exp_comp_of_tendsto_integral_abs_sub hG hgm hlaw
    (u := fun i y => h (s i * z + √(1 - s i ^ 2) * y)) (fun i => hh.comp (by fun_prop))
    (hh.comp (by fun_prop)) (fun _ _ => hC _) (fun _ => hC _)
    (tendsto_integral_abs_comp_add_mul_sub_gaussianReal (hlims.mul_const z)
      (tendsto_const_nhds.sub (hlims.pow 2)).sqrt (Real.sqrt_pos.2 hd₀).ne' hh hC) hbase).congr
    fun i => ?_
  have hne : √(1 - s i ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hs i])).ne'
  simp only [w, smul_dotProduct, sub_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hne]

/-- **A fresh pattern at a fixed overlap with the teacher** (the mean over the type `θ` and the
field `z` of the teacher). In the situation of `tendsto_integral_log_integral_exp_residualField`,
the mean free energy converges to the mean of the values of the recursion with the terminal
functions `y ↦ f θ z (s₀ z + √(1 - s₀²) y)`. -/
theorem tendsto_integral_log_integral_exp_teacherField {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] (hN : ∀ i, N i ≠ 0) (hs : ∀ i, s i ^ 2 < 1)
    (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s l (𝓝 s₀)) {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun q : Θ × ℝ × ℝ => f q.1 q.2.1 q.2.2) {C : ℝ}
    (hC : ∀ θ z x, |f θ z x| ≤ C) (hG : ∀ i, Measurable (G i))
    (hspin' : ∀ i x, overlap[N i, τ i, spin' i x] = s i)
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ y, Real.log (∫ x, Real.exp (f y.1.1 y.1.2 (s i * y.1.2 +
        (patternField[N i, spin' i x, y.2] - s i * patternField[N i, τ i, y.2]))) ∂G i a)
          ∂typedPatternLaw[ν.prod (gaussianReal 0 1), N i] ∂μ i) l
      (𝓝 (∫ θ, monotonePathRecursion (fun y => f θ.1 θ.2 (s₀ * θ.2 + √(1 - s₀ ^ 2) * y)) 1
        (fun u => max ((p u - s₀ ^ 2) / (1 - s₀ ^ 2)) 0) ∂ν.prod (gaussianReal 0 1))) :=
  tendsto_integral_log_integral_exp_prod hG
    (u := fun i x (y : (Θ × ℝ) × (Fin (N i) → ℝ)) => f y.1.1 y.1.2 (s i * y.1.2 +
      (patternField[N i, spin' i x, y.2] - s i * patternField[N i, τ i, y.2])))
    (fun i => measurable_from_prod_countable_right fun x => hf.comp (by fun_prop :
      Measurable fun y : (Θ × ℝ) × (Fin (N i) → ℝ) => (y.1.1, y.1.2, s i * y.1.2 +
        (patternField[N i, spin' i x, y.2] - s i * patternField[N i, τ i, y.2]))))
    (fun _ _ _ => hC _ _ _) (ae_of_all _ fun θ =>
      tendsto_integral_log_integral_exp_residualField hN hs hs₀ hlims (h := f θ.1 θ.2)
        (hf.comp (by fun_prop : Measurable fun x : ℝ => (θ.1, θ.2, x))) (hC _ _) θ.2 hG hspin'
        hmass hΛ hlim hΓ hp)

end SpinGlasses

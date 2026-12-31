/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.InfinitePiUpdate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeriesLaw
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.GaussianPerturbation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeries
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi

/-!
# The Ghirlanda–Guerra identities for a countable family of perturbations

The perturbation of the Hamiltonian `H` on a finite set `α` is the Gaussian series
`g y a = ∑' q, b q y q (c a q ⬝ᵥ ω q)`, where the `c a q` are unit vectors, the `ω q` are
independent standard Gaussian vectors, and `y q` are parameters. The term with the index `q` has the
covariance `C q a a' = c a q ⬝ᵥ c a' q`. In the book (Panchenko, Eq. (3.18)) `α = {-1, 1}^N`, the
coefficient is `b q = 2^{-q} s`, and `c a q` is the `q`-th tensor power of `N^{-1/2} a`, so that
`C q` is the `q`-th power of the overlap.

If the free energy is concentrated on a scale `v` with `1 + √v ≤ b p`, uniformly over the parameters
in `[0, 3]`, then the defect in the Ghirlanda–Guerra identities for `C p`, averaged over independent
parameters with the uniform distribution on `[1, 2]`, is at most `15 (1 + √v) / b p`. All the
perturbations are present at the same time, so the identities hold together for all `p`.

## Main declarations

* `ProbabilityTheory.identDistrib_perturbation_update`: one term of the series is an independent
  Gaussian field.
* `ProbabilityTheory.intervalIntegral_abs_perturbation_defect_update_le`: the bound for the average
  over one parameter.
* `ProbabilityTheory.integral_abs_perturbation_defect_le`: **Theorem 3.2** of the book, in the form
  of Eq. (3.38).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped Matrix

namespace ProbabilityTheory

variable {α τ Ω₀ : Type*} [Countable τ] {ρ : τ → Type*} [∀ p, Fintype (ρ p)]
  [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {H : Ω₀ → α → ℝ}
  {c : α → ∀ p, ρ p → ℝ} {b : τ → ℝ}

/-- The law `uniformParameters[τ]` of the parameters of the perturbation: independent, with the
uniform distribution on `[1, 2]`. -/
scoped notation "uniformParameters[" τ "]" =>
  Measure.infinitePi fun _ : τ => Measure.restrict volume (Set.Icc (1 : ℝ) 2)

instance isProbabilityMeasure_restrict_Icc_one_two :
    IsProbabilityMeasure (volume.restrict (Set.Icc (1 : ℝ) 2)) := ⟨by norm_num⟩

/-- Almost surely all the parameters of the perturbation are at most `2` in absolute value. -/
theorem ae_forall_abs_le_two_uniformParameters :
    ∀ᵐ y ∂uniformParameters[τ], ∀ p, |y p| ≤ 2 :=
  Measure.ae_forall_infinitePi fun _ => (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], hx.2⟩

omit [Countable τ] in
/-- The coefficient vectors `b p x p c a p` of the perturbation have summable norms. -/
theorem summable_sqrt_smul_dotProduct (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (hc : ∀ a p, c a p ⬝ᵥ c a p = 1) {x : τ → ℝ} {K : ℝ} (hx : ∀ p, |x p| ≤ K) (a : α) :
    Summable fun p => √(((b p * x p) • c a p) ⬝ᵥ ((b p * x p) • c a p)) := by
  have e : ∀ p, √(((b p * x p) • c a p) ⬝ᵥ ((b p * x p) • c a p)) = b p * |x p| := fun p => by
    simp only [smul_dotProduct, dotProduct_smul, hc, smul_eq_mul, mul_one, ← sq,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (hb0 p)]
  simp only [e]
  exact Summable.of_nonneg_of_le (fun p => mul_nonneg (hb0 p) (abs_nonneg _))
    (fun p => mul_le_mul_of_nonneg_left (hx p) (hb0 p)) (hb.mul_right K)

/-- The squares of the weights `s 2^{-(p + 1)}` of the perturbation have the sum `s² / 3`. -/
theorem hasSum_sq_mul_half_pow_succ (s : ℝ) :
    HasSum (fun p : ℕ => (s * (1 / 2) ^ (p + 1)) ^ 2) (s ^ 2 / 3) := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (s ^ 2 / 4)
  convert this using 1
  · funext p
    rw [mul_pow, pow_right_comm, pow_succ]
    norm_num
    ring
  · ring

/-- **One term of the perturbation is an independent Gaussian field.**  The energy with the
parameters `update x p t` has the law of the sum of the energy with the parameters `update x p 0`
and the field `t b p (c a p ⬝ᵥ ω')`, where `ω'` is an independent standard Gaussian vector. -/
theorem identDistrib_perturbation_update [DecidableEq τ] [Finite α]
    (hH : ∀ a, Measurable fun ω => H ω a) (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1) {x : τ → ℝ} {K : ℝ}
    (hx : ∀ p, |x p| ≤ K) (p : τ) (t : ℝ) :
    IdentDistrib
      (fun (ω : (Ω₀ × ∀ p, ρ p → ℝ) × (ρ p → ℝ)) a =>
        (H ω.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.1.2 q) +
          t * (b p * (c a p ⬝ᵥ ω.2)))
      (fun (ω : Ω₀ × ∀ p, ρ p → ℝ) a =>
        H ω.1 a + ∑' q, ((b q * update x p t q) • c a q) ⬝ᵥ ω.2 q)
      ((P₀.prod gaussianField[ρ]).prod (Measure.pi fun _ : ρ p => gaussianReal 0 1))
      (P₀.prod gaussianField[ρ]) := by
  have hT : MeasurePreserving
      (fun ω : (Ω₀ × ∀ p, ρ p → ℝ) × (ρ p → ℝ) => (ω.1.1, update ω.1.2 p ω.2))
      ((P₀.prod gaussianField[ρ]).prod (Measure.pi fun _ : ρ p => gaussianReal 0 1))
      (P₀.prod gaussianField[ρ]) :=
    ((MeasurePreserving.id P₀).prod (measurePreserving_update_infinitePi
      (fun p => Measure.pi fun _ : ρ p => gaussianReal 0 1) p)).comp
        (measurePreserving_prodAssoc _ _ _)
  have hE : ∀ y : τ → ℝ, Measurable fun (ω : Ω₀ × ∀ p, ρ p → ℝ) a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q := fun y =>
    measurable_pi_iff.2 fun a => ((hH a).comp measurable_fst).add
      ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hbd : ∀ q, |update x p t q| ≤ max K |t| := fun q => by
    rcases eq_or_ne q p with rfl | hq
    · simp
    · simpa [hq] using Or.inl (hx q)
  have hsum : ∀ᵐ ω ∂((P₀.prod gaussianField[ρ]).prod (Measure.pi fun _ : ρ p => gaussianReal 0 1)),
      ∀ a, Summable fun q => ((b q * update x p t q) • c a q) ⬝ᵥ (update ω.1.2 p ω.2) q :=
    ae_all_iff.2 fun a => (Measure.quasiMeasurePreserving_snd.comp hT.quasiMeasurePreserving).ae
      (ae_summable_dotProduct (summable_sqrt_smul_dotProduct hb hb0 hc hbd a))
  have hae : (fun (ω : (Ω₀ × ∀ p, ρ p → ℝ) × (ρ p → ℝ)) a =>
        (H ω.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.1.2 q) +
          t * (b p * (c a p ⬝ᵥ ω.2))) =ᵐ[(P₀.prod gaussianField[ρ]).prod
            (Measure.pi fun _ : ρ p => gaussianReal 0 1)]
      (fun (ω : Ω₀ × ∀ p, ρ p → ℝ) a => H ω.1 a +
        ∑' q, ((b q * update x p t q) • c a q) ⬝ᵥ ω.2 q) ∘
        fun ω => (ω.1.1, update ω.1.2 p ω.2) := by
    filter_upwards [hsum] with ω hω
    funext a
    simp only [comp_apply]
    rw [(hω a).tsum_eq_add_tsum_ite p, add_assoc, add_comm (∑' q, _)]
    congr 2
    · simp only [update_self, smul_dotProduct, smul_eq_mul]
      ring
    · refine tsum_congr fun q => ?_
      rcases eq_or_ne q p with rfl | hq
      · simp
      · simp [hq]
  have hmeas := (hE (update x p t)).comp hT.measurable
  refine ⟨hmeas.aemeasurable.congr hae.symm, (hE _).aemeasurable, ?_⟩
  rw [Measure.map_congr hae, ← Measure.map_map (hE _) hT.measurable, hT.map_eq]

section Average

variable [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {R : Type*} [Fintype R] [DecidableEq R]
  {G : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → Measure α} {v : ℝ}

omit [Fintype α] [Nonempty α] in
/-- The replica averages for the parameters `update x p t`, after the term with the index `p` has
been written as an independent Gaussian field. -/
theorem integral_gibbs_perturbation_update [Finite α] [DecidableEq τ]
    (hH : ∀ a, Measurable fun ω => H ω a)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
    {x : τ → ℝ} {K : ℝ} (hx : ∀ p, |x p| ≤ K) (p : τ) (t : ℝ) {S : Type*} [Fintype S]
    (Ψ : (S → α) → ℝ) :
    ∫ ω, ∫ σ, Ψ σ ∂(Measure.pi fun _ : S => G (update x p t) ω) ∂(P₀.prod gaussianField[ρ]) =
      ∫ ω, ∫ σ, Ψ σ ∂(Measure.pi fun _ : S => Measure.count.tilted fun a =>
        (H ω.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.1.2 q) +
          t * (b p * (c a p ⬝ᵥ ω.2))) ∂((P₀.prod gaussianField[ρ]).prod
            (Measure.pi fun _ : ρ p => gaussianReal 0 1)) := by
  simp only [hG]
  exact ((identDistrib_perturbation_update hH hb hb0 hc hx p t).comp
    (u := fun u : α → ℝ => ∫ σ, Ψ σ ∂(Measure.pi fun _ : S => Measure.count.tilted u))
      (measurable_integral_pi_count_tilted (fun a => measurable_pi_apply a)
        fun σ => measurable_const)).integral_eq.symm

/-- **The bound for the average over one parameter** (Panchenko, Eq. (3.37)).  The parameters other
than `x p` are fixed numbers in `[0, 3]`. -/
theorem intervalIntegral_abs_perturbation_defect_update_le [DecidableEq τ]
    (hH : ∀ a, Measurable fun ω => H ω a)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) P₀)
    (hb : Summable b) (hb0 : ∀ p, 0 < b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
    {φ : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → ℝ} (hφ : ∀ y ω, φ y ω =
      Real.log (∑ a, Real.exp (H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)))
    (hv : ∀ y : τ → ℝ, (∀ q, y q ∈ Set.Icc 0 3) →
      ∫ ω, |φ y ω - ∫ ω', φ y ω' ∂(P₀.prod gaussianField[ρ])| ∂(P₀.prod gaussianField[ρ]) ≤ v)
    {p : τ} (hvp : 1 + √v ≤ b p) {x : τ → ℝ} (hx : ∀ q, x q ∈ Set.Icc 0 3)
    (r₀ : R) {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    ∫ t in (1 : ℝ)..2, |(∫ ω, ∫ σ, Φ (fun r => σ (some r)) *
          (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
            Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
              ∂(Measure.pi fun _ : Option R => G (update x p t) ω) ∂(P₀.prod gaussianField[ρ])) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G (update x p t) ω) ∂(P₀.prod gaussianField[ρ])) *
        ∫ ω, ∫ σ, c (σ 0) p ⬝ᵥ c (σ 1) p ∂(Measure.pi fun _ : Fin 2 => G (update x p t) ω)
          ∂(P₀.prod gaussianField[ρ])| ≤
      15 * (1 + √v) / b p := by
  have hx3 : ∀ q, |x q| ≤ 3 := fun q => abs_le.2 ⟨by linarith [(hx q).1], (hx q).2⟩
  have hid := fun t => identDistrib_perturbation_update (P₀ := P₀) hH hb (fun p => (hb0 p).le) hc
    hx3 p t
  have hx0 : ∀ q, |update x p 0 q| ≤ 3 :=
    (forall_update_iff x fun _ y => |y| ≤ 3).2 ⟨by simp, fun q _ => hx3 q⟩
  have hser : ∀ a, Integrable (fun ω : Ω₀ × ∀ p, ρ p → ℝ =>
      ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.2 q) (P₀.prod gaussianField[ρ]) := fun a =>
    (integrable_tsum_dotProduct
      (summable_sqrt_smul_dotProduct hb (fun p => (hb0 p).le) hc hx0 a)).comp_snd P₀
  have hH' : ∀ a, AEMeasurable (fun ω : Ω₀ × ∀ p, ρ p → ℝ => H ω.1 a) (P₀.prod gaussianField[ρ]) :=
    fun a => ((hH a).comp measurable_fst).aemeasurable
  have hXZ := (hasDerivAt_integral_log_sum_exp_add_mul_random hH' hser
    (hZ.comp_fst gaussianField[ρ]) 1).1
  simp only [one_mul] at hXZ
  simp only [integral_gibbs_perturbation_update (P₀ := P₀) hH hb (fun p => (hb0 p).le) hc
    hG hx3 p]
  have hconc : ∀ t ∈ Set.Icc (0 : ℝ) 3, ∫ ω, |Real.log (∑ a, Real.exp
        ((H ω.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.1.2 q) +
          t * (b p * (c a p ⬝ᵥ ω.2)))) - ∫ ω', Real.log (∑ a, Real.exp
        ((H ω'.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω'.1.2 q) +
          t * (b p * (c a p ⬝ᵥ ω'.2)))) ∂((P₀.prod gaussianField[ρ]).prod
            (Measure.pi fun _ : ρ p => gaussianReal 0 1))| ∂((P₀.prod gaussianField[ρ]).prod
            (Measure.pi fun _ : ρ p => gaussianReal 0 1)) ≤ v := fun t ht => by
    have hlog : Measurable fun u : α → ℝ => Real.log (∑ a, Real.exp (u a)) := by fun_prop
    have h1 := ((hid t).comp hlog).integral_eq
    have h2 := ((hid t).comp (u := fun u : α → ℝ => |Real.log (∑ a, Real.exp (u a)) -
      ∫ ω, φ (update x p t) ω ∂(P₀.prod gaussianField[ρ])|) (by fun_prop)).integral_eq
    simp only [comp_def, ← hφ] at h1 h2
    rw [h1, h2]
    exact hv _ ((forall_update_iff x fun _ y => y ∈ Set.Icc 0 3).2 ⟨ht, fun q _ => hx q⟩)
  have hXm : ∀ a, AEMeasurable (fun ω : Ω₀ × ∀ p, ρ p → ℝ =>
      H ω.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.2 q) (P₀.prod gaussianField[ρ]) :=
    fun a => (hH' a).add (hser a).aemeasurable
  exact intervalIntegral_abs_gibbs_replica_defect_le
    (P₀ := P₀.prod gaussianField[ρ]) (P := Measure.pi fun _ : ρ p => gaussianReal 0 1)
    (X := fun ω a => H ω.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.2 q)
    (g := fun a ω => c a p ⬝ᵥ ω) (C := fun a a' => c a p ⬝ᵥ c a' p) (s := b p)
    (φ := fun t ω => Real.log (∑ a, Real.exp
      ((H ω.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.1.2 q) +
        t * (b p * (c a p ⬝ᵥ ω.2)))))
    (G := fun t ω => Measure.count.tilted fun a =>
      (H ω.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.1.2 q) +
        t * (b p * (c a p ⬝ᵥ ω.2)))
    hXm hXZ (hasGaussianLaw_dotProduct_family fun a => c a p)
    (fun a => integral_dotProduct_pi_gaussianReal (c a p)) (fun a a' =>
      (integral_dotProduct_mul_dotProduct_pi_gaussianReal (c a p) (c a' p)).symm)
      (fun a => hc a p) hvp (fun _ _ => rfl) hconc
    (fun _ _ => rfl) r₀ hΦ

omit [IsProbabilityMeasure P₀] in
/-- The annealed replica averages are measurable functions of the parameters. -/
theorem measurable_integral_gibbs_perturbation {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {H : Ω₀ → α → ℝ} {c : α → ∀ p, ρ p → ℝ}
    {G : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → Measure α} [SFinite P₀]
    (hH : ∀ a, AEMeasurable (fun ω => H ω a) P₀)
    (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) {S : Type*} [Fintype S] (Ψ : (S → α) → ℝ) :
    Measurable fun y => ∫ ω, ∫ σ, Ψ σ ∂(Measure.pi fun _ : S => G y ω)
      ∂(P₀.prod gaussianField[ρ]) := by
  have hH' : ∀ᵐ ω₀ ∂P₀, ∀ a, H ω₀ a = (hH a).mk _ ω₀ := ae_all_iff.2 fun a => (hH a).ae_eq_mk
  have hE : ∀ a, Measurable fun q : (τ → ℝ) × (Ω₀ × ∀ p, ρ p → ℝ) =>
      (hH a).mk _ q.2.1 + ∑' r, ((b r * q.1 r) • c a r) ⬝ᵥ q.2.2 r := fun a => by
    refine ((hH a).measurable_mk.comp (by fun_prop)).add
      (Measurable.tsum_dotProduct (by fun_prop) (by fun_prop))
  have key : Measurable fun y : τ → ℝ => ∫ ω, ∫ σ, Ψ σ ∂(Measure.pi fun _ : S =>
      Measure.count.tilted fun a => (hH a).mk _ ω.1 + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
        ∂(P₀.prod gaussianField[ρ]) :=
    ((stronglyMeasurable_integral_pi_count_tilted (R := S) hE (Θ := fun _ => Ψ)
      fun σ => stronglyMeasurable_const).integral_prod_right
        (ν := P₀.prod gaussianField[ρ])).measurable
  convert key using 2 with y
  refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hH').mono fun ω hω => ?_)
  simp only [hG, hω]

/-- The annealed replica averages are bounded measurable functions of the parameters. -/
theorem memLp_top_integral_gibbs_perturbation {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {H : Ω₀ → α → ℝ} {c : α → ∀ p, ρ p → ℝ}
    {G : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → Measure α}
    (hH : ∀ a, AEMeasurable (fun ω => H ω a) P₀)
    (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
    (μ : Measure (τ → ℝ)) {S : Type*} [Fintype S] (Ψ : (S → α) → ℝ) :
    MemLp (fun y => ∫ ω, ∫ σ, Ψ σ ∂(Measure.pi fun _ : S => G y ω) ∂(P₀.prod gaussianField[ρ]))
      ⊤ μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun σ => |Ψ σ|
  refine memLp_top_of_bound (measurable_integral_gibbs_perturbation hH hG Ψ).aestronglyMeasurable C
    (ae_of_all _ fun y => ?_)
  exact norm_integral_le_of_ae_norm_le (μ := P₀.prod gaussianField[ρ]) (C := C)
    (f := fun ω => ∫ σ, Ψ σ ∂(Measure.pi fun _ : S => G y ω)) (ae_of_all _ fun ω => by
      rw [hG]
      exact abs_integral_pi_count_tilted_le _ hC)

/-- The defect in the Ghirlanda–Guerra identities, as a function of the parameters of the
perturbation, is integrable for every finite measure on the space of parameters. No bound on the
fluctuations of the free energy is needed. -/
theorem integrable_perturbation_defect {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {H : Ω₀ → α → ℝ} {c : α → ∀ p, ρ p → ℝ}
    {G : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → Measure α}
    (hH : ∀ a, AEMeasurable (fun ω => H ω a) P₀)
    (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
    (μ : Measure (τ → ℝ)) [IsFiniteMeasure μ] (p : τ) (r₀ : R) (Φ : (R → α) → ℝ) :
    Integrable (fun y => (∫ ω, ∫ σ, Φ (fun r => σ (some r)) *
          (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
            Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
              ∂(Measure.pi fun _ : Option R => G y ω) ∂(P₀.prod gaussianField[ρ])) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G y ω) ∂(P₀.prod gaussianField[ρ])) *
        ∫ ω, ∫ σ, c (σ 0) p ⬝ᵥ c (σ 1) p ∂(Measure.pi fun _ : Fin 2 => G y ω)
          ∂(P₀.prod gaussianField[ρ])) μ := by
  have h := memLp_top_integral_gibbs_perturbation (P₀ := P₀) hH hG μ
    fun σ : Fin 2 → α => c (σ 0) p ⬝ᵥ c (σ 1) p
  have h' := memLp_top_integral_gibbs_perturbation (P₀ := P₀) hH hG μ Φ
  have h'' := memLp_top_integral_gibbs_perturbation (P₀ := P₀) hH hG μ
    fun σ : Option R → α => Φ (fun r => σ (some r)) *
      (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
        Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
  exact (h''.add (h'.mul (r := ⊤) h)).integrable le_top

/-- **The Ghirlanda–Guerra identities on average over the parameters** (Panchenko, Theorem 3.2, in
the form of Eq. (3.38)).  Let `φ y` be the free energy for the parameters `y`, and suppose that
`𝔼|φ y - 𝔼 φ y| ≤ v` if all `y q` are in `[0, 3]`. Let `|Φ| ≤ 1` be a function of `n = |R|`
replicas, and let `D y` be the defect
`𝔼⟨Φ (∑_{r ≠ r₀} C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(σ¹, σ²)⟩` for the covariance
`C a a' = c a p ⬝ᵥ c a' p`. If `1 + √v ≤ b p`, then the average of `|D|` over independent parameters
with the uniform distribution on `[1, 2]` is at most `15 (1 + √v) / b p`. -/
theorem integral_abs_perturbation_defect_le (hH : ∀ a, Measurable fun ω => H ω a)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) P₀)
    (hb : Summable b) (hb0 : ∀ p, 0 < b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
    {φ : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → ℝ} (hφ : ∀ y ω, φ y ω =
      Real.log (∑ a, Real.exp (H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)))
    (hv : ∀ y : τ → ℝ, (∀ q, y q ∈ Set.Icc 0 3) →
      ∫ ω, |φ y ω - ∫ ω', φ y ω' ∂(P₀.prod gaussianField[ρ])| ∂(P₀.prod gaussianField[ρ]) ≤ v)
    {p : τ} (hvp : 1 + √v ≤ b p) (r₀ : R) {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1)
    {D : (τ → ℝ) → ℝ} (hD : ∀ y, D y = (∫ ω, ∫ σ, Φ (fun r => σ (some r)) *
          (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
            Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
              ∂(Measure.pi fun _ : Option R => G y ω) ∂(P₀.prod gaussianField[ρ])) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G y ω) ∂(P₀.prod gaussianField[ρ])) *
        ∫ ω, ∫ σ, c (σ 0) p ⬝ᵥ c (σ 1) p ∂(Measure.pi fun _ : Fin 2 => G y ω)
          ∂(P₀.prod gaussianField[ρ])) :
    ∫ x, |D x| ∂uniformParameters[τ] ≤ 15 * (1 + √v) / b p := by
  classical
  have hDi : Integrable D uniformParameters[τ] := by
    simpa only [← hD] using integrable_perturbation_defect (P₀ := P₀)
      (fun a => (hH a).aemeasurable) hG
      uniformParameters[τ] p r₀ Φ
  have hmp := measurePreserving_update_infinitePi
    (fun _ : τ => Measure.restrict volume (Set.Icc (1 : ℝ) 2)) p
  have hIcc : ∀ᵐ x ∂uniformParameters[τ], ∀ q, x q ∈ Set.Icc (1 : ℝ) 2 :=
    Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
  have hDi' := hmp.integrable_comp_of_integrable hDi.abs
  rw [← hmp.hasLaw.integral_comp hDi.abs.aestronglyMeasurable, integral_prod _ hDi']
  have hconst : 15 * (1 + √v) / b p =
      ∫ _, 15 * (1 + √v) / b p ∂uniformParameters[τ] := by
    simp
  rw [hconst]
  refine integral_mono_ae hDi'.integral_prod_left (integrable_const _) ?_
  filter_upwards [hIcc] with x hx
  have h := intervalIntegral_abs_perturbation_defect_update_le hH hZ hb hb0 hc hG hφ hv hvp
    (x := x) (fun q => ⟨by linarith [(hx q).1], by linarith [(hx q).2]⟩) r₀ hΦ
  simp only [← hD] at h
  rwa [intervalIntegral.integral_of_le one_le_two, ← integral_Icc_eq_integral_Ioc] at h

end Average

end ProbabilityTheory

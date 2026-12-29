/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
import LeanMachineLearning.ForMathlib.Probability.DimensionFreeConcentration
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy
import TauCeti.Probability.Concentration.EntropyMethod.BobkovGotze
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Concentration.Poincare.Herbst
import TauCeti.Probability.Concentration.Poincare.Tensorization
import LeanMachineLearning.ForMathlib.Probability.WassersteinEntropyInequality
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Basic
public import TauCeti.Probability.Concentration.EntropyMethod.T1

/-!
# Logarithmic Sobolev inequalities and the quadratic transportation inequality

The logarithmic Sobolev inequality implies the quadratic transportation inequality `T₂` with the
same constant (Otto and Villani). Here this is a consequence of Gozlan's theorem.

Conversely, `T₂` implies a logarithmic Sobolev inequality for convex functions, and a stronger one
for concave functions. The relative entropy of the law with density proportional to `exp f` is at
most the increment of the mean of `f`, and if `f x - f y ≤ g x d(x, y)`, then this increment is at
most `‖g‖ W₂` by the Cauchy--Schwarz inequality for an arbitrary coupling. This argument needs no
linear structure.

## Main results

* `MeasureTheory.Measure.LogSobolevInequality.satisfiesT1`,
  `MeasureTheory.Measure.LogSobolevInequality.sq_wassersteinEDist_two_le`: the logarithmic Sobolev
  inequality implies `T₁` and `T₂`.
* `TauCeti.ofReal_integral_sub_integral_le_eLpNorm_mul_wassersteinEDist`: the increment of a mean is
  at most `‖g‖_q W_p`.
* `TauCeti.klDiv_tilted_le_of_forall_sub_le_left_mul_dist`,
  `TauCeti.klDiv_tilted_le_of_forall_sub_le_right_mul_dist`: the logarithmic Sobolev inequalities on
  a metric space.
* `TauCeti.hasSubgammaMGF_of_forall_sub_le_right_mul_dist`: the concentration inequality.
* `TauCeti.klDiv_tilted_le_of_hasSubgradientWithinAt`,
  `TauCeti.hasSubgammaMGF_of_hasSubgradientWithinAt_neg`: convex and concave functions on a normed
  space, with subgradients.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.13.
* F. Otto, C. Villani, *Generalization of an inequality by Talagrand and links with the logarithmic
  Sobolev inequality*, J. Funct. Anal. 173 (2000), 361-400.
* N. Gozlan, *A characterization of dimension free concentration in terms of transportation
  inequalities*, Annals of Probability 37 (2009), 2480-2498.
-/

open InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open Real (exp log exp_pos)
open scoped ENNReal NNReal Topology

public section

namespace MeasureTheory.Measure

/-- The logarithmic Sobolev inequality implies the transportation inequality `T₁` with the same
constant: this is Herbst's argument and the Bobkov--Götze theorem. -/
theorem LogSobolevInequality.satisfiesT1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ≥0} (h : μ.LogSobolevInequality C) : SatisfiesT1 μ C := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hm : HasFiniteMoment 1 μ := hasFiniteMoment_def.2 ⟨0, memLp_dist_iff_memLp_edist.1
    (h.memLp_of_lipschitzWith (LipschitzWith.dist_left 0) 1)⟩
  exact (satisfiesT1_iff hm _).2 fun f hf ↦ by simpa using h.hasSubgaussianMGF_of_lipschitzWith hf

/-- **The Otto--Villani theorem** (van Handel, Problem 4.13(a)): the logarithmic Sobolev inequality
with the constant `C` implies the quadratic transportation inequality
`W₂(ν, μ)² ≤ 2 C D(ν ‖ μ)`. The proof uses Gozlan's theorem: the logarithmic Sobolev inequality
holds for all powers of `μ` with the same constant, and it implies Gaussian concentration. -/
theorem LogSobolevInequality.sq_wassersteinEDist_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ≥0} (h : μ.LogSobolevInequality C)
    (hC : C ≠ 0) (ν : Measure E) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hC' : NNReal.sqrt C ^ 2 = C := NNReal.sq_sqrt C
  have key := (tfae_quadratic_transport_dimension_free_concentration μ
    (σ := NNReal.sqrt C) (by positivity)).out 2 1
  rw [← ENNReal.coe_pow, hC'] at key
  refine key.1 (fun n ↦ ?_) ν inferInstance
  have hP : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ μ).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2 inferInstance
  exact (LogSobolevInequality.piLp (fun _ : Fin n ↦ μ) C fun _ ↦ h).satisfiesT1

end MeasureTheory.Measure

namespace TauCeti

section Jensen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}

/-- The relative entropy of an exponential tilt is at most the increment of the mean of `f`
(van Handel, Problem 4.13, part (a) of the second list). -/
theorem klDiv_tilted_le_ofReal_integral_sub_integral (hf : Integrable f μ)
    (hef : Integrable (fun x ↦ exp (f x)) μ) (hfν : Integrable f (μ.tilted f)) :
    klDiv (μ.tilted f) μ ≤ ENNReal.ofReal (∫ x, f x ∂μ.tilted f - ∫ x, f x ∂μ) := by
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  have hfin := klDiv_tilted_left_ne_top hfν
  have hKL := toReal_klDiv_tilted_right hfν hef hfin
  rw [klDiv_self, ENNReal.toReal_zero] at hKL
  have hJ : exp (∫ x, f x ∂μ) ≤ ∫ x, exp (f x) ∂μ :=
    convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ (by simp) hf hef
  have hJ' := (Real.le_log_iff_exp_le (integral_exp_pos hef)).2 hJ
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Jensen

section Coupling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {μ ν : Measure X}

/-- If the increments of `f` satisfy `f x - f y ≤ g x d(x, y)`, then
`∫ f dν - ∫ f dμ ≤ ‖g‖_{L^q(ν)} W_p(ν, μ)` for conjugate exponents. For a convex `f`, one can take
`g x = ‖∇f(x)‖`. -/
theorem ofReal_integral_sub_integral_le_eLpNorm_mul_wassersteinEDist [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {p q : ℝ≥0∞} [q.HolderTriple p 1] {f g : X → ℝ} (hfν : Integrable f ν)
    (hfμ : Integrable f μ) (hg : MemLp g q ν) (h : ∀ x y, f x - f y ≤ g x * dist x y) :
    ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, f x ∂μ) ≤ eLpNorm g q ν * wassersteinEDist p ν μ := by
  have hρ (ρ : Measure (X × X)) (hc : IsCoupling ρ ν μ) :
      ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, f x ∂μ) ≤
        eLpNorm g q ν * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p ρ := by
    have hgρ : MemLp (fun z : X × X ↦ g z.1) q ρ :=
      hg.comp_measurePreserving hc.measurePreserving_fst
    have hd : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 z.2) ρ :=
      measurable_dist.aestronglyMeasurable
    have hH := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1)
      hgρ.aestronglyMeasurable hd
    have h1 : eLpNorm (fun z : X × X ↦ g z.1) q ρ = eLpNorm g q ν :=
      eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hc.measurePreserving_fst
    have h2 : eLpNorm (fun z : X × X ↦ dist z.1 z.2) p ρ =
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p ρ :=
      eLpNorm_congr_eNorm_ae hd measurable_edist.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.eNorm_of_nonneg dist_nonneg, ← edist_dist, eNorm_eq_self])
    rw [h1, h2] at hH
    refine le_trans ?_ hH
    rw [← hc.integral_comp_fst hfν.aestronglyMeasurable,
      ← hc.integral_comp_snd hfμ.aestronglyMeasurable,
      ← integral_sub (hc.integrable_comp_fst hfν) (hc.integrable_comp_snd hfμ),
      eLpNorm_one_eq_lintegral_eNorm (hgρ.aestronglyMeasurable.smul hd)]
    have hi : Integrable (fun z : X × X ↦ f z.1 - f z.2) ρ :=
      (hc.integrable_comp_fst hfν).sub (hc.integrable_comp_snd hfμ)
    calc _ ≤ ENNReal.ofReal (∫ z, max (f z.1 - f z.2) 0 ∂ρ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun z ↦ le_max_left _ _)
      _ = ∫⁻ z, ENNReal.ofReal (max (f z.1 - f z.2) 0) ∂ρ :=
          ofReal_integral_eq_lintegral_ofReal hi.pos_part (ae_of_all _ fun z ↦ le_max_right _ _)
      _ ≤ _ := lintegral_mono fun z ↦ by
          rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
          exact (ENNReal.ofReal_le_ofReal (h z.1 z.2)).trans (Real.ofReal_le_eNorm _)
  rcases eq_or_ne (eLpNorm g q ν) 0 with h0 | h0
  · simpa [h0] using hρ _ (isCoupling_prod ν μ)
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl h0) (.inl hg.eLpNorm_ne_top)]
    exact le_wassersteinEDist fun ρ hc ↦ ENNReal.div_le_of_le_mul' (hρ ρ hc)

end Coupling

section Tilted

/-- The quadratic inequality which concludes the proofs below. -/
private theorem le_mul_sq_of_le_mul_of_sq_le_mul {L a w c : ℝ≥0∞} (hL : L ≠ ∞) (h1 : L ≤ a * w)
    (h2 : w ^ 2 ≤ c * L) : L ≤ c * a ^ 2 := by
  rcases eq_or_ne L 0 with rfl | h0
  · exact zero_le
  refine (ENNReal.mul_le_mul_iff_left h0 hL).1 ?_
  calc L * L ≤ (a * w) * (a * w) := mul_le_mul' h1 h1
    _ = a ^ 2 * w ^ 2 := by ring
    _ ≤ a ^ 2 * (c * L) := by gcongr
    _ = _ := by ring

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {C : ℝ≥0} (hT : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
    wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ) {f g : X → ℝ}

include hT

private theorem memLp_two_dist (x₀ : X) : MemLp (fun y ↦ dist x₀ y) 2 μ := by
  have hm : HasFiniteMoment 2 μ := hasFiniteMoment_of_forall_wassersteinEDist_ne_top one_le_two
    fun ν hν hfin htop ↦ by
      have := hT ν hν hfin
      rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff] at this
      exact ENNReal.mul_ne_top (by finiteness) hfin this
  simpa only [dist_comm] using memLp_dist_iff_memLp_edist.2
    (hm.memLp (x := x₀) (by fun_prop : Measurable fun y ↦ edist x₀ y).aestronglyMeasurable)

/-- **`T₂` implies a logarithmic Sobolev inequality for convex functions** (van Handel, Problem
4.13(c)), on metric spaces: if `f x - f y ≤ g x d(x, y)` for all `x` and `y`, then
`D(μ_f ‖ μ) ≤ 2 C ∫ g² dμ_f`, where `μ_f` has density proportional to `exp f`. -/
theorem klDiv_tilted_le_of_forall_sub_le_left_mul_dist (hef : Integrable (fun x ↦ exp (f x)) μ)
    (hfν : Integrable f (μ.tilted f)) (hg : MemLp g 2 (μ.tilted f))
    (h : ∀ x y, f x - f y ≤ g x * dist x y) :
    klDiv (μ.tilted f) μ ≤ 2 * C * eLpNorm g 2 (μ.tilted f) ^ 2 := by
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  have hfin := klDiv_tilted_left_ne_top hfν
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hfμ : Integrable f μ := by
    refine (hef.add ((integrable_const |f x₀|).add
      (((memLp_two_dist hT x₀).integrable one_le_two).const_mul |g x₀|))).mono'
      (hfν.aestronglyMeasurable.mono_ac (absolutelyContinuous_tilted hef)) (ae_of_all _ fun y ↦ ?_)
    have h1 := h x₀ y
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (g x₀)) (dist_nonneg (x := x₀) (y := y))
    have h3 : 0 ≤ |g x₀| * dist x₀ y := by positivity
    simp only [Pi.add_apply]
    exact abs_le.2 ⟨by linarith [neg_abs_le (f x₀), exp_pos (f y)],
      by linarith [Real.add_one_le_exp (f y), abs_nonneg (f x₀)]⟩
  exact le_mul_sq_of_le_mul_of_sq_le_mul hfin
    ((klDiv_tilted_le_ofReal_integral_sub_integral hfμ hef hfν).trans
      (ofReal_integral_sub_integral_le_eLpNorm_mul_wassersteinEDist hfν hfμ hg h)) (hT _ hν hfin)

/-- `T₂` implies the finiteness of all exponential moments of a function of linear growth. -/
private theorem integrable_exp_mul_of_le_add_mul_dist (hf : AEMeasurable f μ) {a b : ℝ} {x₀ : X}
    (h : ∀ x, f x ≤ a + b * dist x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ exp (t * f x)) μ := by
  have hd := (((satisfiesT1_of_forall_sq_wassersteinEDist_two_le hT).hasSubgaussianMGF
    (LipschitzWith.dist_right x₀) ((memLp_two_dist hT x₀).integrable one_le_two)).integrable_exp_mul
      (t * b)).const_mul (exp (t * a + t * b * ∫ y, dist x₀ y ∂μ))
  refine hd.mono' (hf.const_mul t).exp.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (h x) ht])

/-- A function whose increments are controlled at the second point is integrable, with all
exponential moments. -/
private theorem integrable_and_forall_integrable_exp_mul (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g 2 μ) (h : ∀ x y, f x - f y ≤ g y * dist x y) :
    Integrable f μ ∧ (∀ t : ℝ, 0 ≤ t → Integrable (fun x ↦ exp (t * f x)) μ) ∧
      ∀ t : ℝ, 0 < t → Integrable (fun x ↦ f x * exp (t * f x)) μ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hd := memLp_two_dist hT x₀
  have hle (x : X) : f x ≤ f x₀ + g x₀ * dist x₀ x := by
    have := h x x₀
    rw [dist_comm] at this
    linarith
  have hexp (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x ↦ exp (t * f x)) μ :=
    integrable_exp_mul_of_le_add_mul_dist hT hf.aemeasurable hle ht
  have hmul (t : ℝ) (ht : 0 < t) : Integrable (fun x ↦ f x * exp (t * f x)) μ := by
    have hI : t ∈ interior (integrableExpSet f μ) :=
      interior_mono (s := Ici 0) (fun s hs ↦ hexp s hs) (by simpa using ht)
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hI 1
  refine ⟨?_, hexp, hmul⟩
  refine integrable_of_le_of_le (g₁ := fun y ↦ f x₀ - g y * dist x₀ y)
    (g₂ := fun y ↦ f x₀ + g x₀ * dist x₀ y) hf (ae_of_all _ fun y ↦ ?_) (ae_of_all _ hle)
    ((integrable_const _).sub (hg.integrable_mul hd))
    ((integrable_const _).add ((hd.integrable one_le_two).const_mul _))
  have := h x₀ y
  linarith

/-- **`T₂` implies an improved logarithmic Sobolev inequality for concave functions** (van Handel,
Problem 4.13(c)), on metric spaces: if `f x - f y ≤ g y d(x, y)` for all `x` and `y`, then
`D(μ_f ‖ μ) ≤ 2 C ∫ g² dμ`, where `μ_f` has density proportional to `exp f`. The integral on the
right does not contain `exp f`. -/
theorem klDiv_tilted_le_of_forall_sub_le_right_mul_dist (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g 2 μ) (h : ∀ x y, f x - f y ≤ g y * dist x y) :
    klDiv (μ.tilted f) μ ≠ ∞ ∧ klDiv (μ.tilted f) μ ≤ 2 * C * eLpNorm g 2 μ ^ 2 := by
  obtain ⟨hfμ, hexp, hmul⟩ := integrable_and_forall_integrable_exp_mul hT hf hg h
  have hef : Integrable (fun x ↦ exp (f x)) μ := by simpa using hexp 1 zero_le_one
  have hfν : Integrable f (μ.tilted f) := by
    rw [integrable_tilted_iff hef]
    simpa [mul_comm] using hmul 1 one_pos
  have hν : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hef
  have hfin := klDiv_tilted_left_ne_top hfν
  refine ⟨hfin, le_mul_sq_of_le_mul_of_sq_le_mul hfin
    ((klDiv_tilted_le_ofReal_integral_sub_integral hfμ hef hfν).trans ?_) (hT _ hν hfin)⟩
  have key := ofReal_integral_sub_integral_le_eLpNorm_mul_wassersteinEDist (p := 2) (q := 2)
    (f := fun x ↦ -f x) hfμ.neg hfν.neg hg fun x y ↦ by
      rw [dist_comm]
      linarith [h y x]
  rw [wassersteinEDist_comm measurable_edist] at key
  simpa only [integral_neg, neg_sub_neg] using key

/-- **Concentration for concave functions with an improved variance proxy** (van Handel, Problem
4.13(d)): under `T₂`, if `f x - f y ≤ g y d(x, y)` for all `x` and `y`, then the upper tail of `f`
is sub-Gaussian with the variance proxy `4 C ∫ g² dμ`, instead of `C (sup g)²`. -/
theorem hasSubgammaMGF_of_forall_sub_le_right_mul_dist (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g 2 μ) (h : ∀ x y, f x - f y ≤ g y * dist x y) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂μ) (4 * C * (eLpNorm g 2 μ).toNNReal ^ 2) 0 μ := by
  obtain ⟨hfμ, hexp, hmul⟩ := integrable_and_forall_integrable_exp_mul hT hf hg h
  refine hasSubgammaMGF_zero_of_entropy_le hfμ (fun t ht ↦ hexp t ht.le) fun t ht ↦ ?_
  obtain ⟨hfin, hle⟩ := klDiv_tilted_le_of_forall_sub_le_right_mul_dist hT (hf.const_mul t)
    (hg.const_mul t) fun x y ↦ by
      have := mul_le_mul_of_nonneg_left (h x y) ht.le
      linarith
  have hent := Measure.entropy_eq_mul_toReal_klDiv μ (g := fun x ↦ exp (t * f x))
    (ae_of_all _ fun x ↦ (exp_pos _).le) (hexp t ht.le) (((hmul t ht).const_mul t).congr
      (ae_of_all _ fun x ↦ by simp only [Real.log_exp]; ring))
  have hdef : (μ.withDensity fun x ↦ ENNReal.ofReal (exp (t * f x) / ∫ y, exp (t * f y) ∂μ)) =
      μ.tilted fun x ↦ t * f x := rfl
  rw [hent, hdef, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x ↦ (exp_pos _).le)
  have hN := hg.eLpNorm_ne_top
  rw [show (fun x ↦ t * g x) = t • g from rfl, eLpNorm_const_smul] at hle
  refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm, Real.norm_eq_abs, mul_pow,
    sq_abs]
  push_cast
  simp
  ring

end Tilted

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ≥0}
  {f : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The subgradient inequality in terms of the norm of the subgradient. -/
theorem _root_.HasSubgradientWithinAt.sub_le_norm_mul_dist {s : Set E} {x y : E} {L : E →L[ℝ] ℝ}
    (h : HasSubgradientWithinAt f L s x) (hy : y ∈ s) : f x - f y ≤ ‖L‖ * dist x y := by
  have h1 := hasSubgradientWithinAt_iff_le.1 h y hy
  have h2 := (le_abs_self _).trans (L.le_opNorm (x - y))
  rw [← neg_sub y x, map_neg, norm_neg] at h2
  rw [← dist_eq_norm, dist_comm] at h2
  linarith

variable (hT : ∀ ν : Measure E, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
  wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ)

include hT

/-- **`T₂` implies the logarithmic Sobolev inequality for convex functions** (van Handel, Problem
4.13(c)): `D(μ_f ‖ μ) ≤ 2 C ∫ ‖∇f‖² dμ_f`, where `μ_f` has density proportional to `exp f`. The
function `f` need not be differentiable: `L x` is any subgradient of `f` at `x`. -/
theorem klDiv_tilted_le_of_hasSubgradientWithinAt {L : E → E →L[ℝ] ℝ}
    (hL : ∀ x, HasSubgradientWithinAt f (L x) univ x) (hef : Integrable (fun x ↦ exp (f x)) μ)
    (hfν : Integrable f (μ.tilted f)) (hg : MemLp (fun x ↦ ‖L x‖) 2 (μ.tilted f)) :
    klDiv (μ.tilted f) μ ≤ 2 * C * eLpNorm (fun x ↦ ‖L x‖) 2 (μ.tilted f) ^ 2 :=
  have : ProperSpace E := FiniteDimensional.proper_real E
  klDiv_tilted_le_of_forall_sub_le_left_mul_dist hT hef hfν hg fun x y ↦
    (hL x).sub_le_norm_mul_dist (mem_univ y)

/-- **Concentration for concave functions** (van Handel, Problem 4.13(d)): under `T₂` a concave
function `f` with a square integrable gradient has a sub-Gaussian upper tail with the variance proxy
`4 C ∫ ‖∇f‖² dμ`. Here `L x` is any subgradient of `-f` at `x`. -/
theorem hasSubgammaMGF_of_hasSubgradientWithinAt_neg {L : E → E →L[ℝ] ℝ}
    (hf : AEStronglyMeasurable f μ) (hL : ∀ x, HasSubgradientWithinAt (fun y ↦ -f y) (L x) univ x)
    (hg : MemLp (fun x ↦ ‖L x‖) 2 μ) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂μ)
      (4 * C * (eLpNorm (fun x ↦ ‖L x‖) 2 μ).toNNReal ^ 2) 0 μ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hasSubgammaMGF_of_forall_sub_le_right_mul_dist hT hf hg fun x y ↦ ?_
  have h := (hL y).sub_le_norm_mul_dist (mem_univ x)
  rw [dist_comm] at h
  linarith

/-- The previous theorem for a differentiable concave function. -/
theorem _root_.ConcaveOn.hasSubgammaMGF_of_forall_sq_wassersteinEDist_two_le
    (hf : ConcaveOn ℝ univ f) (hd : Differentiable ℝ f)
    (hg : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂μ)
      (4 * C * (eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 μ).toNNReal ^ 2) 0 μ := by
  simpa only [norm_neg] using hasSubgammaMGF_of_hasSubgradientWithinAt_neg hT
    (L := fun x ↦ -fderiv ℝ f x) hd.continuous.measurable.aestronglyMeasurable
    (fun x ↦ (hd x).hasFDerivAt.neg.hasSubgradientWithinAt hf.neg (mem_univ x))
    (by simpa only [norm_neg] using hg)

end Convex

end TauCeti

end

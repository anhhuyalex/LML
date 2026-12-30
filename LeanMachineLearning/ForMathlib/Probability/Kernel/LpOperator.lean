/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Invariance

/-!
# The operator of a Markov kernel on `L^p`

Let `κ` be a Markov kernel from `α` to `β`, let `μ` be a finite measure on `α` and let `ν = κ ∘ₘ μ`
be its image under the kernel. Then `f ↦ (x ↦ ∫ f dκ(x))` is a well-defined linear operator from
`L^p(ν)` to `L^p(μ)` for every `1 ≤ p ≤ ∞`, with values in any normed space, and its norm is at most
one. It maps constants to constants, and the operator of a composition of kernels is the composition
of the operators in the opposite order. If `μ` is invariant under `κ`, this is an operator on
`L^p(μ)`, and it is symmetric on `L²(μ)` if `κ` is reversible.

## Main definitions

* `ProbabilityTheory.Kernel.lpOperator`: the operator.

## Main results

* `ProbabilityTheory.Kernel.coeFn_lpOperator`: its values.
* `ProbabilityTheory.Kernel.norm_lpOperator_le_one`: it is a contraction.
* `ProbabilityTheory.Kernel.lpOperator_comp`: composition of kernels.
* `ProbabilityTheory.Kernel.IsReversible.inner_lpOperator_left`: symmetry for reversible kernels.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 2.7.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory.Kernel

variable {α β γ E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [NormedAddCommGroup E] {κ : Kernel α β} {η : Kernel β γ} {μ : Measure α} {ν : Measure β}
  {ρ : Measure γ} {p : ℝ≥0∞}

/-- A function that is integrable for the image of a measure under a kernel is integrable for almost
every row of the kernel. -/
theorem ae_integrable_of_comp_eq (h : κ ∘ₘ μ = ν) {f : β → E} (hf : Integrable f ν) :
    ∀ᵐ x ∂μ, Integrable f (κ x) :=
  Measure.ae_integrable_of_integrable_comp (by rwa [h])

variable [NormedSpace ℝ E]

/-- Functions that are equal almost everywhere for the image of a measure under a kernel have equal
averages against almost every row of the kernel. -/
theorem ae_integral_congr_of_comp_eq (h : κ ∘ₘ μ = ν) {f g : β → E} (hfg : f =ᵐ[ν] g) :
    (fun x => ∫ y, f y ∂κ x) =ᵐ[μ] fun x => ∫ y, g y ∂κ x := by
  have hae : ∀ᵐ x ∂μ, f =ᵐ[κ x] g := Measure.ae_ae_of_ae_bind κ.aemeasurable (by rwa [h])
  exact hae.mono fun x hx => integral_congr_ae hx

variable [IsMarkovKernel κ] [IsMarkovKernel η]

/-- Averages against a Markov kernel do not increase the `L^p` norm. -/
theorem eLpNorm_integral_le_of_comp_eq (h : κ ∘ₘ μ = ν) (hp : 1 ≤ p) (f : β → E) :
    eLpNorm (fun x => ∫ y, f y ∂κ x) p μ ≤ eLpNorm f p ν := by
  simpa [h] using Measure.eLpNorm_integral_bind_le (f := f) hp (c := 1) κ.aemeasurable
    (.of_forall fun x => by simp : ∀ᵐ x ∂μ, κ x Set.univ ≤ (1 : NNReal))

/-- Averages of an `L^p` function against a Markov kernel are in `L^p`. -/
theorem memLp_integral_of_comp_eq (h : κ ∘ₘ μ = ν) (hp : 1 ≤ p) {f : β → E} (hf : MemLp f p ν) :
    MemLp (fun x => ∫ y, f y ∂κ x) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp).ne').2
    ((eLpNorm_integral_le_of_comp_eq h hp f).trans_lt hf.eLpNorm_lt_top)

variable [IsFiniteMeasure μ] [Fact (1 ≤ p)]

omit [NormedSpace ℝ E] in
private lemma ae_integrable_coeFn (h : κ ∘ₘ μ = ν) (f : Lp E p ν) :
    ∀ᵐ x ∂μ, Integrable f (κ x) := by
  have : IsFiniteMeasure ν := h ▸ inferInstance
  exact ae_integrable_of_comp_eq h ((Lp.memLp f).integrable Fact.out)

/-- The operator `f ↦ (x ↦ ∫ f dκ(x))` of a Markov kernel `κ`, from `L^p(κ ∘ₘ μ)` to `L^p(μ)`. The
target measure is a variable `ν`, so that an invariant measure gives an operator on `L^p(μ)`. -/
noncomputable def lpOperator (h : κ ∘ₘ μ = ν) : Lp E p ν →L[ℝ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_integral_of_comp_eq h Fact.out (Lp.memLp f)).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [ae_integral_congr_of_comp_eq h (Lp.coeFn_add f g), ae_integrable_coeFn h f,
          ae_integrable_coeFn h g] with x hx hf hg
        rw [hx]
        exact integral_add hf hg
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [ae_integral_congr_of_comp_eq h (Lp.coeFn_smul c f)] with x hx
        rw [hx]
        exact integral_smul c _ } 1 fun f => by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_integral_le_of_comp_eq h Fact.out f)

/-- The values of the operator of a Markov kernel. -/
theorem coeFn_lpOperator (h : κ ∘ₘ μ = ν) (f : Lp E p ν) :
    lpOperator h f =ᵐ[μ] fun x => ∫ y, f y ∂κ x := by
  rw [lpOperator]
  exact MemLp.coeFn_toLp (memLp_integral_of_comp_eq h Fact.out (Lp.memLp f))

/-- The values of the operator of a Markov kernel on the class of a function. -/
theorem lpOperator_toLp (h : κ ∘ₘ μ = ν) {f : β → E} (hf : MemLp f p ν) :
    lpOperator h (hf.toLp f) = (memLp_integral_of_comp_eq h Fact.out hf).toLp _ :=
  Lp.ext <| (coeFn_lpOperator h _).trans <|
    (ae_integral_congr_of_comp_eq h hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm

/-- The operator of a Markov kernel is a contraction on `L^p`. -/
theorem norm_lpOperator_le_one (h : κ ∘ₘ μ = ν) :
    ‖(lpOperator h : Lp E p ν →L[ℝ] Lp E p μ)‖ ≤ 1 := by
  rw [lpOperator]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The operator of a Markov kernel maps constants to constants. -/
@[simp]
theorem lpOperator_const [CompleteSpace E] [IsFiniteMeasure ν] (h : κ ∘ₘ μ = ν) (c : E) :
    lpOperator h (Lp.const p ν c) = Lp.const p μ c := by
  refine Lp.ext <| (coeFn_lpOperator h _).trans <|
    (ae_integral_congr_of_comp_eq h (Lp.coeFn_const p ν c)).trans ?_
  filter_upwards [Lp.coeFn_const p μ c] with x hx
  rw [hx]
  simp

/-- **Semigroup property**: the operator of a composition of kernels is the composition of the
operators, in the opposite order. -/
theorem lpOperator_comp [IsFiniteMeasure ν] (hκ : κ ∘ₘ μ = ν) (hη : η ∘ₘ ν = ρ)
    (h : (η ∘ₖ κ) ∘ₘ μ = ρ) :
    (lpOperator h : Lp E p ρ →L[ℝ] Lp E p μ) = lpOperator hκ ∘L lpOperator hη := by
  refine ContinuousLinearMap.ext fun f => Lp.ext <| (coeFn_lpOperator h f).trans ?_
  refine .trans ?_ ((coeFn_lpOperator hκ _).trans
    (ae_integral_congr_of_comp_eq hκ (coeFn_lpOperator hη f))).symm
  filter_upwards [ae_integrable_coeFn h f] with x hx
  exact Kernel.integral_comp hx

/-- The operator on `L²(μ)` of a reversible Markov kernel is symmetric. -/
theorem IsReversible.inner_lpOperator_left {κ : Kernel α α} [IsMarkovKernel κ]
    (h : κ.IsReversible μ) (f g : Lp ℝ 2 μ) :
    ⟪lpOperator h.invariant.def f, g⟫ = ⟪f, lpOperator h.invariant.def g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  have key := h.integral_mul_integral_comm (Lp.memLp g) (Lp.memLp f)
  refine Eq.trans ?_ (key.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_lpOperator h.invariant.def f] with x hx
    rw [hx]
    rfl
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_lpOperator h.invariant.def g] with x hx
    rw [hx, real_inner_comm]
    rfl

end ProbabilityTheory.Kernel

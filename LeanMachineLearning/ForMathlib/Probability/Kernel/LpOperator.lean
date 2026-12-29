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
import TauCeti.Probability.Kernel.Invariance

/-!
# The operator of a Markov kernel on `L^p`

Let `μ` be a finite measure that is invariant under the Markov kernel `κ`. Then
`f ↦ (x ↦ ∫ f dκ(x))` is a well-defined linear operator on `L^p(μ)` for every `1 ≤ p ≤ ∞`, with
values in any normed space, and its norm is at most one. It fixes the constants. The operator of a
composition of kernels is the composition of the operators, and the operator on `L²(μ)` is symmetric
if `κ` is reversible.

## Main definitions

* `ProbabilityTheory.Kernel.Invariant.lpOperator`: the operator.

## Main results

* `ProbabilityTheory.Kernel.Invariant.coeFn_lpOperator`: its values.
* `ProbabilityTheory.Kernel.Invariant.norm_lpOperator_le_one`: it is a contraction.
* `ProbabilityTheory.Kernel.Invariant.lpOperator_comp`: composition of kernels.
* `ProbabilityTheory.Kernel.IsReversible.inner_lpOperator_left`: symmetry for reversible kernels.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 2.7.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory.Kernel

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ η : Kernel α α} [IsMarkovKernel κ] [IsMarkovKernel η] {μ : Measure α} {p : ℝ≥0∞}

/-- Averages of an `L^p` function against an invariant Markov kernel are in `L^p`. -/
theorem Invariant.memLp_integral (h : κ.Invariant μ) (hp : 1 ≤ p) {f : α → E} (hf : MemLp f p μ) :
    MemLp (fun x => ∫ y, f y ∂κ x) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp).ne').2
    ((h.eLpNorm_integral_le_eLpNorm hp).trans_lt hf.eLpNorm_lt_top)

omit [NormedSpace ℝ E] in
/-- An integrable function is integrable for almost every row of an invariant kernel. -/
theorem Invariant.ae_integrable {κ : Kernel α α} (h : κ.Invariant μ) {f : α → E}
    (hf : Integrable f μ) : ∀ᵐ x ∂μ, Integrable f (κ x) :=
  Measure.ae_integrable_of_integrable_comp (by rwa [h.def])

/-- Functions that are equal almost everywhere have equal averages against almost every row of an
invariant kernel. -/
theorem Invariant.integral_congr_ae {κ : Kernel α α} (h : κ.Invariant μ) {f g : α → E}
    (hfg : f =ᵐ[μ] g) : (fun x => ∫ y, f y ∂κ x) =ᵐ[μ] fun x => ∫ y, g y ∂κ x := by
  have hae : ∀ᵐ x ∂μ, f =ᵐ[κ x] g := Measure.ae_ae_of_ae_bind κ.aemeasurable (by rwa [h.def])
  exact hae.mono fun x hx => MeasureTheory.integral_congr_ae hx

variable [IsFiniteMeasure μ] [Fact (1 ≤ p)]

/-- The operator `f ↦ (x ↦ ∫ f dκ(x))` on `L^p(μ)` of a Markov kernel `κ` with invariant measure
`μ`. -/
noncomputable def Invariant.lpOperator (h : κ.Invariant μ) : Lp E p μ →L[ℝ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun f := (h.memLp_integral Fact.out (Lp.memLp f)).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        have hf := h.ae_integrable ((Lp.memLp f).integrable Fact.out)
        have hg := h.ae_integrable ((Lp.memLp g).integrable Fact.out)
        filter_upwards [h.integral_congr_ae (Lp.coeFn_add f g), hf, hg] with x hx hf hg
        rw [hx]
        exact integral_add hf hg
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [h.integral_congr_ae (Lp.coeFn_smul c f)] with x hx
        rw [hx]
        exact integral_smul c _ } 1 fun f => by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (h.eLpNorm_integral_le_eLpNorm Fact.out)

/-- The values of the operator of a Markov kernel. -/
theorem Invariant.coeFn_lpOperator (h : κ.Invariant μ) (f : Lp E p μ) :
    h.lpOperator f =ᵐ[μ] fun x => ∫ y, f y ∂κ x := by
  rw [Invariant.lpOperator]
  exact MemLp.coeFn_toLp (h.memLp_integral Fact.out (Lp.memLp f))

/-- The values of the operator of a Markov kernel on the class of a function. -/
theorem Invariant.lpOperator_toLp (h : κ.Invariant μ) {f : α → E} (hf : MemLp f p μ) :
    h.lpOperator (hf.toLp f) = (h.memLp_integral Fact.out hf).toLp _ :=
  Lp.ext <| (h.coeFn_lpOperator _).trans <|
    (h.integral_congr_ae hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm

/-- The operator of a Markov kernel is a contraction on `L^p`. -/
theorem Invariant.norm_lpOperator_le_one (h : κ.Invariant μ) :
    ‖(h.lpOperator : Lp E p μ →L[ℝ] Lp E p μ)‖ ≤ 1 := by
  rw [Invariant.lpOperator]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The operator of a Markov kernel fixes the constants. -/
@[simp]
theorem Invariant.lpOperator_const [CompleteSpace E] (h : κ.Invariant μ) (c : E) :
    h.lpOperator (Lp.const p μ c) = Lp.const p μ c := by
  refine Lp.ext <| (h.coeFn_lpOperator _).trans <|
    (h.integral_congr_ae (Lp.coeFn_const p μ c)).trans ?_
  filter_upwards [Lp.coeFn_const p μ c] with x hx
  rw [hx]
  simp

/-- **Semigroup property**: the operator of a composition of kernels is the composition of the
operators, in the opposite order. -/
theorem Invariant.lpOperator_comp (hκ : κ.Invariant μ) (hη : η.Invariant μ)
    (h : (η ∘ₖ κ).Invariant μ) :
    (h.lpOperator : Lp E p μ →L[ℝ] Lp E p μ) = hκ.lpOperator ∘L hη.lpOperator := by
  refine ContinuousLinearMap.ext fun f => Lp.ext <| (h.coeFn_lpOperator f).trans ?_
  refine .trans ?_ ((hκ.coeFn_lpOperator _).trans
    (hκ.integral_congr_ae (hη.coeFn_lpOperator f))).symm
  filter_upwards [h.ae_integrable ((Lp.memLp f).integrable Fact.out)] with x hx
  exact Kernel.integral_comp hx

/-- The operator on `L²(μ)` of a reversible Markov kernel is symmetric. -/
theorem IsReversible.inner_lpOperator_left (h : κ.IsReversible μ) (f g : Lp ℝ 2 μ) :
    ⟪h.invariant.lpOperator f, g⟫ = ⟪f, h.invariant.lpOperator g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  have key := h.integral_mul_integral_comm (Lp.memLp g) (Lp.memLp f)
  refine Eq.trans ?_ (key.trans ?_)
  · refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [h.invariant.coeFn_lpOperator f] with x hx
    rw [hx]
    rfl
  · refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [h.invariant.coeFn_lpOperator g] with x hx
    rw [hx, real_inner_comm]
    rfl

end ProbabilityTheory.Kernel

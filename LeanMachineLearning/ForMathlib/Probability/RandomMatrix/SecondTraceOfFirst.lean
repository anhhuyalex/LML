/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TwoPointSlope

/-!
# The second resolvent trace from the first

Let `M` be random positive semidefinite matrices and `p > 0` normalisations. Suppose that
`tr (M (M + t)⁻¹) / p → g t` in probability for every ridge `t` near `λ > 0`, and that `g` is
differentiable at `λ`. Then `tr ((M (M + λ)⁻¹)²) / p → g λ + λ g' λ` in probability. No assumption
is made on the law of `M`: the second trace is `F λ + λ F' λ` for `F` the first trace, and it lies
between difference quotients of `F` because `F` is convex.

## Main results

* `ProbabilityTheory.tendsto_measureReal_secondTrace_of_trace`

## References

* The device of differentiating a deterministic equivalent in the ridge is standard; the
  finite-difference argument used here is an elementary consequence of the monotonicity of the
  resolvent and is not taken from a particular source.
-/

public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- If the normalised first traces at five ridges are close to `g`, and the difference quotients of
`g` are close to `v`, then the normalised second trace is close to `v`. -/
private lemma abs_trace_sq_div_sub_lt_of_stencil {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosSemidef) {g : ℝ → ℝ} {p lam δ τ v ε : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (hδ : 0 < δ) (hδlam : 2 * δ < lam) (hτ : τ = ε / 2 / (2 + 2 * (lam / δ)))
    (e0 : |(M * (M + lam • 1)⁻¹).trace / p - g lam| < τ)
    (e2 : |(M * (M + (lam + -2 * δ) • 1)⁻¹).trace / p - g (lam + -2 * δ)| < τ)
    (e1 : |(M * (M + (lam + -1 * δ) • 1)⁻¹).trace / p - g (lam + -1 * δ)| < τ)
    (e1' : |(M * (M + (lam + 1 * δ) • 1)⁻¹).trace / p - g (lam + 1 * δ)| < τ)
    (e2' : |(M * (M + (lam + 2 * δ) • 1)⁻¹).trace / p - g (lam + 2 * δ)| < τ)
    (hlo : |g lam - lam * (δ⁻¹ * (g (lam + -2 * δ) - g (lam + -1 * δ))) - v| < ε / 2)
    (hhi : |g lam - lam * (δ⁻¹ * (g (lam + 1 * δ) - g (lam + 2 * δ))) - v| < ε / 2) :
    |((M * (M + lam • 1)⁻¹) ^ 2).trace / p - v| < ε := by
  have hmem := hM.trace_sq_mul_inv_add_smul_one_mem (a0 := lam + -2 * δ) (a1 := lam + -1 * δ)
    (t := lam) (b0 := lam + 1 * δ) (b1 := lam + 2 * δ) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show lam + -1 * δ - (lam + -2 * δ) = δ by ring,
    show lam + 2 * δ - (lam + 1 * δ) = δ by ring] at hmem
  have hτ2 : τ * (2 + 2 * (lam / δ)) = ε / 2 := by
    rw [hτ, div_mul_cancel₀]
    positivity
  have hq (x y x' y' : ℝ) (hx : |x / p - x'| < τ) (hy : |y / p - y'| < τ) {z w : ℝ}
      (hz : |z / p - w| < τ) : |(z - lam * ((x - y) / δ)) / p -
        (w - lam * (δ⁻¹ * (x' - y')))| < ε / 2 := by
    have hld : 0 < lam / δ := div_pos hlam hδ
    have e : (z - lam * ((x - y) / δ)) / p - (w - lam * (δ⁻¹ * (x' - y'))) =
        (z / p - w) - lam / δ * ((x / p - x') - (y / p - y')) := by
      field_simp
      ring
    have hxy : |(x / p - x') - (y / p - y')| ≤ τ + τ :=
      (abs_sub _ _).trans (add_le_add hx.le hy.le)
    rw [e, ← hτ2]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos hld]
    have := mul_le_mul_of_nonneg_left hxy hld.le
    have := (abs_nonneg _).trans_lt hz
    linarith [mul_le_mul_of_nonneg_left hxy hld.le]
  have h1 := abs_lt.1 (hq _ _ _ _ e2 e1 e0)
  have h2 := abs_lt.1 (hq _ _ _ _ e1' e2' e0)
  have h3 := abs_lt.1 hlo
  have h4 := abs_lt.1 hhi
  have h5 := div_le_div_of_nonneg_right hmem.1 hp.le
  have h6 := div_le_div_of_nonneg_right hmem.2 hp.le
  rw [abs_lt]
  constructor <;> linarith [h1.1, h2.2, h3.1, h4.2]

/-- A step `δ` at which both difference quotients of `g` approximate the limit of the second trace
and at which the four side ridges keep the properties `P`. -/
private lemma exists_stencil {g : ℝ → ℝ} {g' lam v ε : ℝ} {P : ℝ → Prop} (hg : HasDerivAt g g' lam)
    (htarget : g lam + lam * g' = v) (hlam : 0 < lam) (hsol : ∀ᶠ t in 𝓝 lam, P t) (hε : 0 < ε) :
    ∃ δ : ℝ, |g lam - lam * (δ⁻¹ * (g (lam + -2 * δ) - g (lam + -1 * δ))) - v| < ε ∧
      |g lam - lam * (δ⁻¹ * (g (lam + 1 * δ) - g (lam + 2 * δ))) - v| < ε ∧
      P (lam + -2 * δ) ∧ P (lam + -1 * δ) ∧ P (lam + 1 * δ) ∧ P (lam + 2 * δ) ∧
      0 < δ ∧ 2 * δ < lam := by
  have hlim (s r : ℝ) (hsr : s - r = -1) :
      Tendsto (fun δ => g lam - lam * (δ⁻¹ * (g (lam + s * δ) - g (lam + r * δ)))) (𝓝[>] 0)
        (𝓝 (v)) := by
    have h := hg.tendsto_inv_smul_sub_two_points s r (nhdsGT_le_nhdsNE 0)
    simp only [smul_eq_mul, hsr, neg_one_mul] at h
    have h' := (h.const_mul lam).const_sub (g lam)
    rwa [mul_neg, sub_neg_eq_add, htarget] at h'
  have hnear (s : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (lam + s * δ) := by
    have h : Tendsto (fun δ : ℝ => lam + s * δ) (𝓝[>] 0) (𝓝 lam) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using ((continuous_const_mul s).tendsto (0 : ℝ)).const_add lam
    exact h.eventually hsol
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < lam :=
    (((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hlam
  obtain ⟨δ, H⟩ := ((Metric.tendsto_nhds.1 (hlim (-2) (-1) (by norm_num)) _ hε).and
    ((Metric.tendsto_nhds.1 (hlim 1 2 (by norm_num)) _ hε).and
      ((hnear (-2)).and ((hnear (-1)).and ((hnear 1).and ((hnear 2).and
        (eventually_mem_nhdsWithin.and hsmall))))))).exists
  obtain ⟨hlo, hhi, h2, h1, h1', h2', hδ, hδlam⟩ := H
  rw [Real.dist_eq] at hlo hhi
  rw [Set.mem_Ioi] at hδ
  exact ⟨δ, hlo, hhi, h2, h1, h1', h2', hδ, hδlam⟩

/-- **The second resolvent trace from the first**: if the normalised first traces of random
positive semidefinite matrices tend in probability to `g t` at every ridge `t` near `λ > 0`, and `g`
has derivative `g'` at `λ`, then the normalised second trace at `λ` tends in probability to
`g λ + λ g'`. -/
theorem tendsto_measureReal_secondTrace_of_trace {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {M : ∀ i, Ω i → Matrix (d i) (d i) ℝ} (hM : ∀ i ω, (M i ω).PosSemidef)
    {p : ι → ℝ} (hp : ∀ᶠ i in l, 0 < p i) {g : ℝ → ℝ} {g' lam ε : ℝ} (hlam : 0 < lam)
    (hg : HasDerivAt g g' lam)
    (hfirst : ∀ᶠ t in 𝓝 lam, ∀ τ, 0 < τ → Tendsto (fun i => (μ i).real
      {ω | τ ≤ |(M i ω * (M i ω + t • 1)⁻¹).trace / p i - g t|}) l (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun i => (μ i).real {ω | ε ≤
      |((M i ω * (M i ω + lam • 1)⁻¹) ^ 2).trace / p i - (g lam + lam * g')|}) l (𝓝 0) := by
  obtain ⟨δ, hlo, hhi, h2, h1, h1', h2', hδ, hδlam⟩ :=
    exists_stencil hg rfl hlam hfirst (half_pos hε)
  set τ := ε / 2 / (2 + 2 * (lam / δ)) with hτdef
  have hτ : 0 < τ := div_pos (half_pos hε) (by positivity)
  have hsum := ((((hfirst.self_of_nhds τ hτ).add (h2 τ hτ)).add (h1 τ hτ)).add (h1' τ hτ)).add
    (h2' τ hτ)
  simp only [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hp] with i hi
  refine (measureReal_mono ?_).trans <| (measureReal_union_le _ _).trans <| add_le_add_left
    ((measureReal_union_le _ _).trans <| add_le_add_left ((measureReal_union_le _ _).trans <|
      add_le_add_left (measureReal_union_le _ _) _) _) _
  intro ω hfar
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hcon
  obtain ⟨⟨⟨⟨e0, e2⟩, e1⟩, e1'⟩, e2'⟩ := hcon
  exact hfar.not_gt (abs_trace_sq_div_sub_lt_of_stencil (hM i ω) hi hlam hδ hδlam
    hτdef e0 e2 e1 e1' e2' hlo hhi)

end ProbabilityTheory

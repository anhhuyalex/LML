/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensing

/-!
# State evolution under truncation of the signal and noise

The state evolution of approximate message passing in compressed sensing depends continuously on
the signal law and the noise variance, along maps of the signal which are dominated by the
identity. This covers truncation, which reduces signals with a finite second moment to bounded
ones.

## Main results

* `ProbabilityTheory.tendsto_csStateEvolution_map`: convergence of the state evolution variances.

## References

This is the dominated convergence step of the reduction to bounded signals; M. Bayati and
A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans. Inform. Theory 57
(2011), work directly with finite moments, and this statement is in none of the source texts of
this library.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ProbabilityTheory

/-- The bound which dominates the integrand of state evolution. -/
private theorem abs_comp_add_mul_sub_le {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {a x s S : ℝ} (ha : |a| ≤ |x|) (hs : |s| ≤ S) (z : ℝ) :
    |f (a + s * z) - a| ≤ |f 0| + (L + 1) * |x| + L * S * |z| := by
  have h1 := hf.dist_le_mul (a + s * z) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
  have h2 : |a + s * z| ≤ |x| + S * |z| := by
    refine (abs_add_le _ _).trans (add_le_add ha ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  have h4 := abs_sub_abs_le_abs_sub (f (a + s * z)) (f 0)
  refine (abs_sub _ _).trans ?_
  linarith

/-- **State evolution is continuous in the laws.** Let `μ` have a finite second moment, let maps
`X i`, dominated by the identity, converge pointwise to it, and let the noise variances `v i`
converge to `v₀`. Then the state evolution of the signal laws `μ.map (X i)` converges to that of
`μ`, at each time, for Lipschitz denoisers. -/
theorem tendsto_csStateEvolution_map {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {X : ι → ℝ → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i x, |X i x| ≤ |x|)
    (hXt : ∀ x, Tendsto (fun i => X i x) l (𝓝 x)) {v : ι → ℝ} {v₀ α : ℝ}
    (hv : Tendsto v l (𝓝 v₀)) {η : ℕ → ℝ → ℝ} {L : ℕ → ℝ≥0} (hη : ∀ t, LipschitzWith (L t) (η t))
    (t : ℕ) :
    Tendsto (fun i => csStateEvolution (μ.map (X i)) (v i) α η t) l
      (𝓝 (csStateEvolution μ v₀ α η t)) := by
  induction t with
  | zero =>
    simp only [csStateEvolution_zero]
    refine hv.add (Tendsto.const_mul α ?_)
    simp only [fun i => integral_map (μ := μ) (hXm i).aemeasurable
      (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ 2)
      (.of_forall fun i => ((hXm i).pow_const 2).aestronglyMeasurable)
      (.of_forall fun i => .of_forall fun x => ?_) hμ.integrable_sq
      (.of_forall fun x => (hXt x).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hX i x) 2).trans_eq (sq_abs x)
  | succ t ih =>
    set σ := √(csStateEvolution μ v₀ α η t) with hσ
    set σ' := fun i => √(csStateEvolution (μ.map (X i)) (v i) α η t) with hσ'
    have hσt : Tendsto σ' l (𝓝 σ) := ih.sqrt
    have hηc := (hη t).continuous
    have hmap (i : ι) : (μ.map (X i)).prod (gaussianReal 0 1) =
        (μ.prod (gaussianReal 0 1)).map (Prod.map (X i) id) := by
      rw [← Measure.map_prod_map μ (gaussianReal 0 1) (hXm i) measurable_id, Measure.map_id]
    have he (i : ι) : ∫ q, (η t (q.1 + σ' i * q.2) - q.1) ^ 2
          ∂(μ.map (X i)).prod (gaussianReal 0 1) =
        ∫ q, (η t (X i q.1 + σ' i * q.2) - X i q.1) ^ 2 ∂μ.prod (gaussianReal 0 1) := by
      rw [hmap, integral_map ((hXm i).prodMap measurable_id).aemeasurable (by fun_prop)]
      rfl
    simp only [csStateEvolution_succ]
    refine hv.add (Tendsto.const_mul α ?_)
    refine Tendsto.congr (fun i => (he i).symm) ?_
    set S := |σ| + 1 with hS
    have hb : MemLp (fun q : ℝ × ℝ => |η t 0| + (L t + 1) * |q.1| + L t * S * |q.2|) 2
        (μ.prod (gaussianReal 0 1)) := by
      have h1 : MemLp (fun q : ℝ × ℝ => |q.1|) 2 (μ.prod (gaussianReal 0 1)) :=
        (hμ.comp_fst (gaussianReal 0 1)).abs
      have h2 : MemLp (fun q : ℝ × ℝ => |q.2|) 2 (μ.prod (gaussianReal 0 1)) :=
        ((memLp_id_gaussianReal 2).comp_snd μ).abs
      exact ((memLp_const _).add (h1.const_mul _)).add (h2.const_mul _)
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun i => by
        have := hXm i
        exact (by fun_prop : Measurable _).aestronglyMeasurable) ?_ hb.integrable_sq
      (.of_forall fun q => ((hηc.tendsto _).comp
        ((hXt q.1).add (hσt.mul_const q.2)) |>.sub (hXt q.1)).pow 2)
    filter_upwards [hσt.abs.eventually_le_const (lt_add_one |σ|)] with i hi
    refine .of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact abs_comp_add_mul_sub_le (hη t) (hX i _) hi q.2

end ProbabilityTheory

/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinTelescope
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.UltrametricEmbed
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture

/-!
# The points of a Ruelle cascade in a Hilbert space

Let `e v` be orthonormal vectors, one for each vertex `v` of the tree of depth `r` other than the
root, and let `0 = q 0 ≤ … ≤ q r`. The leaf `α` is represented by the point `h α`, the sum of the
vectors `√(q (p + 1) - q p) e v` over the vertices `v` on the path to `α`
(`SpinGlasses.cascadePoint`, Eq. (2.61) of Panchenko's book). The scalar product of `h α` and `h β`
is `q m`, where `m` is the number of common vertices of `α` and `β`. So the support of the random
measure of the cascade is an ultrametric subset of a sphere, and the scalar products of a sample
satisfy the Ghirlanda–Guerra identities.

## Main results

* `SpinGlasses.inner_cascadePoint`: the scalar products, Eq. (2.63).
* `SpinGlasses.norm_sub_cascadePoint_le_max`: the points form an ultrametric set.
* `SpinGlasses.ghirlandaGuerra_cascade_inner`: the identities for the scalar products of a sample
  from the random measure (2.62).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SpinGlasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V : Type*} {r : ℕ}

/-- The point of the leaf `α`: the sum of the vectors `√(q (p + 1) - q p) e v` over the vertices `v`
on the path to `α`. -/
noncomputable def cascadePoint (e : (Σ p : Fin r, Fin (p.val + 1) → V) → H)
    (q : Fin (r + 1) → ℝ) (α : Fin r → V) : H :=
  ∑ p : Fin r, √(q p.succ - q p.castSucc) • e ⟨p, Fin.take (p.val + 1) p.isLt α⟩

/-- The defining formula of `cascadePoint`, for rewriting. -/
theorem cascadePoint_def (e : (Σ p : Fin r, Fin (p.val + 1) → V) → H) (q : Fin (r + 1) → ℝ)
    (α : Fin r → V) : cascadePoint e q α =
      ∑ p : Fin r, √(q p.succ - q p.castSucc) • e ⟨p, Fin.take (p.val + 1) p.isLt α⟩ := rfl

variable [DecidableEq V] {e : (Σ p : Fin r, Fin (p.val + 1) → V) → H} (he : Orthonormal ℝ e)
  {q : Fin (r + 1) → ℝ} (hq : Monotone q)

include he hq

/-- **The scalar product of the points of two leaves** (Panchenko, Eq. (2.63)) depends only on the
number of common vertices. -/
theorem inner_cascadePoint (α β : Fin r → V) :
    ⟪cascadePoint e q α, cascadePoint e q β⟫ = q (Fin.prefixOverlap α β) - q 0 := by
  have hterm (p t : Fin r) : ⟪e ⟨p, Fin.take (p.val + 1) p.isLt α⟩,
      e ⟨t, Fin.take (t.val + 1) t.isLt β⟩⟫ =
        if p = t ∧ p.val < (Fin.prefixOverlap α β).val then 1 else 0 := by
    rw [orthonormal_iff_ite.1 he]
    refine if_congr ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
    · obtain rfl := congrArg Sigma.fst h
      exact ⟨rfl, (Fin.take_eq_take_iff_le_prefixOverlap p.isLt α β).1 (by simpa using h)⟩
    · subst h1
      rw [(Fin.take_eq_take_iff_le_prefixOverlap p.isLt α β).2 h2]
  simp only [cascadePoint_def, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    hterm, ← Fin.sum_ite_lt_succ_sub_castSucc]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p (fun t _ ht => by simp [ht]) (by simp)]
  split_ifs with h1 h2 h2
  · rw [mul_one, Real.mul_self_sqrt (sub_nonneg.2 (hq (Fin.castSucc_lt_succ).le))]
  · exact absurd h1.2 h2
  · exact absurd ⟨rfl, h2⟩ h1
  · simp

omit [DecidableEq V] in
/-- The points lie on the sphere with the squared radius `q r - q 0`. -/
theorem norm_cascadePoint_sq (α : Fin r → V) :
    ‖cascadePoint e q α‖ ^ 2 = q (Fin.last r) - q 0 := by
  classical rw [← real_inner_self_eq_norm_sq, inner_cascadePoint he hq, Fin.prefixOverlap_self]

/-- The squared distance of two points depends only on the number of common vertices. -/
theorem norm_sub_cascadePoint_sq (α β : Fin r → V) :
    ‖cascadePoint e q α - cascadePoint e q β‖ ^ 2 =
      2 * (q (Fin.last r) - q (Fin.prefixOverlap α β)) := by
  rw [norm_sub_sq_real, norm_cascadePoint_sq he hq, norm_cascadePoint_sq he hq,
    inner_cascadePoint he hq]
  ring

omit [DecidableEq V] in
/-- The scalar products of the points satisfy the ultrametric inequality. -/
theorem min_inner_cascadePoint_le (α β γ : Fin r → V) :
    min ⟪cascadePoint e q α, cascadePoint e q β⟫ ⟪cascadePoint e q α, cascadePoint e q γ⟫ ≤
      ⟪cascadePoint e q β, cascadePoint e q γ⟫ := by
  classical
  simp only [inner_cascadePoint he hq]
  have h := Fin.prefixOverlap_min_le β γ α
  rw [Fin.prefixOverlap_comm β α, Fin.prefixOverlap_comm γ α] at h
  rw [min_sub_sub_right, ← hq.map_min]
  exact sub_le_sub_right (hq h) _

omit [DecidableEq V] in
/-- **The points of a cascade form an ultrametric set.** -/
theorem norm_sub_cascadePoint_le_max (α β γ : Fin r → V) :
    ‖cascadePoint e q β - cascadePoint e q γ‖ ≤
      max ‖cascadePoint e q α - cascadePoint e q β‖ ‖cascadePoint e q α - cascadePoint e q γ‖ :=
  norm_sub_le_max_of_inner_min_le (cascadePoint e q) _ (norm_cascadePoint_sq he hq)
    (min_inner_cascadePoint_le he hq) α β γ

omit [DecidableEq V] he in
/-- **The random measure (2.62) satisfies the Ghirlanda–Guerra identities.** Let `G ω` be the random
measure on the leaves that gives each leaf its normalized weight. Its image under `cascadePoint` is
the random measure `∑ α, v α δ_{h α}` on the Hilbert space. The law `Λ` of the scalar products of a
sample from the image satisfies the identities. -/
theorem ghirlandaGuerra_cascade_inner [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℕ → ℝ} {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    {e : (Σ p : Fin r, Fin (p.val + 1) → ℕ) → H} (he : Orthonormal ℝ e)
    {G : Ω → Measure (Fin r → ℕ)} [∀ ω, IsProbabilityMeasure (G ω)] (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂P, ∀ α, G ω {α} = (∏ i, leafLabel (u ω) α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel (u ω) β i)
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hu : HasLaw u cascadeLaw(ζ) P) {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => (G ω).map (cascadePoint e q)).map
      fun σ l l' => ⟪σ l, σ l'⟫) : GhirlandaGuerra Λ := by
  have := hu.isProbabilityMeasure
  have hh : Measurable (cascadePoint e q) := measurable_of_countable _
  have := isProbabilityMeasure_of_eq_map_bind (P := P) hGm
    (K := fun α β : Fin r → ℕ => Fin.prefixOverlap α β) rfl
  have h := (ghirlandaGuerra_cascade r hGm hG rfl hζ0 hζ1 hmono hu).map
    (measurable_of_countable fun m : Fin (r + 1) => q m - q 0)
  rw [Measure.map_map (by fun_prop)
    (measurable_array_of_uncurry (measurable_of_countable _))] at h
  rw [hΛ, Measure.bind_infinitePi_map hGm hh, Measure.map_map (by fun_prop) (by fun_prop)]
  convert h using 3
  exact funext fun σ => funext fun l => funext fun l' => inner_cascadePoint he hq _ _

end SpinGlasses

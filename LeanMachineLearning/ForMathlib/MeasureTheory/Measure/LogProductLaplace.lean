/-
Copyright (c) 2027 Anh H. Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh H. Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedLaplaceConcave
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Laplace's method for a tilted product of variables

For `t : κ → ℝ`, think of `exp (t ℓ)` as positive variables and of `R = exp (∑ ℓ, t ℓ)` as their
product. The exponent `∑ ℓ, a ℓ (t ℓ - exp (t ℓ)) - ∑ ℓ, t ℓ - s / R` is concave, and its
maximiser is given by the root of `R = ∏ ℓ, (1 + (s / R - 1) / a ℓ)`.

## Main results

* `MeasureTheory.existsUnique_eq_prod_one_add_div_sub_one`: the fixed point equation has exactly one
  solution with positive factors.
* `MeasureTheory.tendsto_integral_exp_sum_tilted_logProduct`: under the tilt by `p / 2` times the
  exponent, with `p → ∞` and converging parameters, the mean of the product tends to that solution.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural
  networks*, PhD thesis, Harvard University, 2024, equation (13.2) of Proposition 13.1.1, derived
  there with the replica method.
-/

@[expose] public section

open Filter Topology Set MeasureTheory Finset

variable {κ : Type*} [Fintype κ]

private lemma one_add_div_sub_one_div_le {a s x y : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hx : 0 < x)
    (hxy : x ≤ y) : 1 + (s / y - 1) / a ≤ 1 + (s / x - 1) / a := by
  gcongr

/-- For `s < 1` there is a point of `[s, 1]` up to which the factors stay nonnegative and at which
the product is below the identity: the first point where a factor vanishes, or `1`. -/
private lemma exists_prod_one_add_div_sub_one_le {a : κ → ℝ} (ha : ∀ ℓ, 0 < a ℓ) {s : ℝ}
    (hs : 0 < s) (h1 : s < 1) :
    ∃ m ∈ Icc s 1, (∀ ℓ, 0 ≤ 1 + (s / m - 1) / a ℓ) ∧ ∏ ℓ, (1 + (s / m - 1) / a ℓ) ≤ m := by
  set P : ℝ → ℝ := fun R => ∏ ℓ, (1 + (s / R - 1) / a ℓ) with hP
  set S : Set ℝ := {R | R ∈ Icc s 1 ∧ ∀ ℓ, 0 ≤ 1 + (s / R - 1) / a ℓ} with hS
  have hsS : s ∈ S := ⟨left_mem_Icc.2 h1.le, fun ℓ => by simp [div_self hs.ne']⟩
  have hSc : IsClosed S := by
    have e1 : S = Icc s 1 ∩ ⋂ ℓ, (Icc s 1 ∩ (fun R => 1 + (s / R - 1) / a ℓ) ⁻¹' Ici 0) := by
      ext R
      simp only [hS, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun h => ⟨h.1, fun ℓ => ⟨h.1, h.2 ℓ⟩⟩, fun h => ⟨h.1, fun ℓ => (h.2 ℓ).2⟩⟩
    rw [e1]
    refine isClosed_Icc.inter (isClosed_iInter fun ℓ => ?_)
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_Ici
    exact continuousOn_const.add (((continuousOn_const.div continuousOn_id
      fun x (hx : x ∈ Icc s 1) => (hs.trans_le hx.1).ne').sub continuousOn_const).div_const _)
  have hSb : BddAbove S := ⟨1, fun x hx => hx.1.2⟩
  set m := sSup S with hm
  have hmS : m ∈ S := hSc.csSup_mem ⟨s, hsS⟩ hSb
  have hm0 : 0 < m := hs.trans_le hmS.1.1
  have hend : P m - m ≤ 0 := by
    by_cases hz : ∃ ℓ, 1 + (s / m - 1) / a ℓ = 0
    · obtain ⟨ℓ, hℓ⟩ := hz
      have : P m = 0 := Finset.prod_eq_zero (Finset.mem_univ ℓ) hℓ
      linarith
    push Not at hz
    have hm1 : m = 1 := by
      refine le_antisymm hmS.1.2 (not_lt.1 fun hlt => ?_)
      have hev : ∀ᶠ x in 𝓝 m, x < 1 ∧ ∀ ℓ, 0 < 1 + (s / x - 1) / a ℓ := by
        refine (eventually_lt_nhds hlt).and (eventually_all.2 fun ℓ => ?_)
        have hc : ContinuousAt (fun x => 1 + (s / x - 1) / a ℓ) m :=
          continuousAt_const.add (((continuousAt_const.div continuousAt_id hm0.ne').sub
            continuousAt_const).div_const _)
        exact hc.eventually_const_lt ((hmS.2 ℓ).lt_of_ne' (hz ℓ))
      obtain ⟨x, hx, hxm⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi m ∈ 𝓝[>] m)).exists
      have hxS : x ∈ S := ⟨⟨hmS.1.1.trans (le_of_lt hxm), hx.1.le⟩, fun ℓ => (hx.2 ℓ).le⟩
      exact (le_csSup hSb hxS).not_gt hxm
    have : P m ≤ 1 := Finset.prod_le_one₀ (fun ℓ _ => hmS.2 ℓ) fun ℓ _ => by
      have := one_add_div_sub_one_div_le (ha ℓ).le hs.le hs hmS.1.1
      rw [div_self hs.ne', sub_self, zero_div, add_zero] at this
      rw [hm1] at this ⊢
      exact this
    linarith
  exact ⟨m, hmS.1, hmS.2, sub_nonpos.1 hend⟩

/-- The fixed point equation `R = ∏ ℓ, (1 + (s / R - 1) / a ℓ)` of a product of variables has a
positive solution with positive factors, for all `a ℓ > 0` and `s > 0`. -/
theorem Real.exists_eq_prod_one_add_div_sub_one {a : κ → ℝ} (ha : ∀ ℓ, 0 < a ℓ) {s : ℝ}
    (hs : 0 < s) :
    ∃ R, 0 < R ∧ (∀ ℓ, 0 < 1 + (s / R - 1) / a ℓ) ∧ R = ∏ ℓ, (1 + (s / R - 1) / a ℓ) := by
  set P : ℝ → ℝ := fun R => ∏ ℓ, (1 + (s / R - 1) / a ℓ) with hP
  have hcont : ContinuousOn (fun R => P R - R) (Ioi 0) := by
    refine ContinuousOn.sub (continuousOn_finsetProd _ fun ℓ _ => ?_) continuousOn_id
    exact continuousOn_const.add (((continuousOn_const.div continuousOn_id
      fun x hx => ne_of_gt hx).sub continuousOn_const).div_const _)
  suffices h : ∃ R, 0 < R ∧ (∀ ℓ, 0 ≤ 1 + (s / R - 1) / a ℓ) ∧ P R = R by
    obtain ⟨R, hR, hnn, hfix⟩ := h
    refine ⟨R, hR, fun ℓ => (hnn ℓ).lt_of_ne' fun h0 => ?_, hfix.symm⟩
    exact hR.ne' (hfix ▸ Finset.prod_eq_zero (Finset.mem_univ ℓ) h0)
  have hPs : P s = 1 := by simp [hP, div_self hs.ne']
  have hge {R : ℝ} (hR : 0 < R) (hRs : R ≤ s) (ℓ : κ) : 1 ≤ 1 + (s / R - 1) / a ℓ :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 ((one_le_div hR).2 hRs)) (ha ℓ).le)
  rcases le_or_gt 1 s with h1 | h1
  · have hP1 : 1 ≤ P 1 := Finset.one_le_prod₀ fun ℓ _ => hge one_pos h1 ℓ
    have hsub : Icc 1 s ⊆ Ioi (0 : ℝ) := fun x hx => one_pos.trans_le hx.1
    obtain ⟨R, hR, h0⟩ := intermediate_value_Icc' h1 (hcont.mono hsub)
      (show (0 : ℝ) ∈ Icc (P s - s) (P 1 - 1) from ⟨by linarith, by linarith⟩)
    exact ⟨R, hsub hR, fun ℓ => zero_le_one.trans (hge (hsub hR) hR.2 ℓ), sub_eq_zero.1 h0⟩
  · obtain ⟨m, hm, hmnn, hmle⟩ := exists_prod_one_add_div_sub_one_le ha hs h1
    have hsub : Icc s m ⊆ Ioi (0 : ℝ) := fun x hx => hs.trans_le hx.1
    obtain ⟨R, hR, h0⟩ := intermediate_value_Icc' hm.1 (hcont.mono hsub)
      (show (0 : ℝ) ∈ Icc (P m - m) (P s - s) from ⟨sub_nonpos.2 hmle, by linarith⟩)
    refine ⟨R, hsub hR, fun ℓ => (hmnn ℓ).trans ?_, sub_eq_zero.1 h0⟩
    exact one_add_div_sub_one_div_le (ha ℓ).le hs.le (hsub hR) hR.2

namespace MeasureTheory

/-- The exponent of the tilted product. -/
local notation "Φ[" a ", " s ", " t "]" => ((∑ ℓ, a ℓ * (t ℓ - Real.exp (t ℓ))) - (∑ ℓ, t ℓ) -
  s * Real.exp (-∑ ℓ, t ℓ))

private lemma concaveOn_logProductExponent {a : κ → ℝ} (ha : ∀ ℓ, 0 ≤ a ℓ) {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ univ fun t : κ → ℝ => Φ[a, s, t] := by
  have hproj (ℓ : κ) : ConcaveOn ℝ univ fun t : κ → ℝ => a ℓ * (t ℓ - Real.exp (t ℓ)) := by
    have h := (convexOn_exp.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) ℓ))
    exact (((LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) ℓ).concaveOn convex_univ).sub h).smul
      (ha ℓ)
  set L : (κ → ℝ) →ₗ[ℝ] ℝ := ∑ ℓ, LinearMap.proj ℓ with hL
  have hLt (t : κ → ℝ) : L t = ∑ ℓ, t ℓ := by simp [hL]
  have hsum : ConcaveOn ℝ univ fun t : κ → ℝ => ∑ ℓ, a ℓ * (t ℓ - Real.exp (t ℓ)) := by
    have h := Finset.sum_induction (fun ℓ (t : κ → ℝ) => a ℓ * (t ℓ - Real.exp (t ℓ)))
      (ConcaveOn ℝ univ) (fun _ _ => ConcaveOn.add) (concaveOn_const 0 convex_univ)
      (s := Finset.univ) fun ℓ _ => hproj ℓ
    exact h.congr fun t _ => Finset.sum_apply t _ _
  have hexp : ConvexOn ℝ univ fun t : κ → ℝ => s * Real.exp (-∑ ℓ, t ℓ) := by
    have h := (convexOn_exp.comp_linearMap (-L)).smul hs
    exact h.congr fun t _ => by simp [hLt]
  refine ((hsum.sub (L.convexOn convex_univ)).sub hexp).congr fun t _ => ?_
  simp [hLt]

/-- The point given by the fixed point equation is the strict maximiser. -/
private lemma logProductExponent_lt {a : κ → ℝ} (ha : ∀ ℓ, 0 < a ℓ) {s R : ℝ} (hs : 0 ≤ s)
    {x t : κ → ℝ} (hx : ∀ ℓ, Real.exp (x ℓ) = 1 + (s / R - 1) / a ℓ)
    (hR : Real.exp (∑ ℓ, x ℓ) = R) (ht : t ≠ x) : Φ[a, s, t] < Φ[a, s, x] := by
  have hR0 : 0 < R := hR ▸ Real.exp_pos _
  set δ : κ → ℝ := fun ℓ => t ℓ - x ℓ with hδ
  have htx (ℓ : κ) : t ℓ = x ℓ + δ ℓ := by simp [hδ]
  have hax (ℓ : κ) : a ℓ * Real.exp (x ℓ) = a ℓ + s / R - 1 := by
    have := (ha ℓ).ne'
    rw [hx]
    field_simp
    ring
  have hsx : s * Real.exp (-∑ ℓ, x ℓ) = s / R := by rw [Real.exp_neg, hR, div_eq_mul_inv]
  obtain ⟨j, hj⟩ : ∃ j, δ j ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ht
    exact ⟨j, sub_ne_zero.2 hj⟩
  have hgap : 0 < ∑ ℓ, (a ℓ + s / R - 1) * (Real.exp (δ ℓ) - 1 - δ ℓ) := by
    have hw (ℓ : κ) : 0 < a ℓ + s / R - 1 := by
      rw [← hax]
      exact mul_pos (ha ℓ) (Real.exp_pos _)
    refine Finset.sum_pos' (fun ℓ _ => mul_nonneg (hw ℓ).le ?_) ⟨j, Finset.mem_univ j,
      mul_pos (hw j) ?_⟩
    · linarith [Real.add_one_le_exp (δ ℓ)]
    · linarith [Real.add_one_lt_exp hj]
  have htail : 0 ≤ s / R * (Real.exp (-∑ ℓ, δ ℓ) - 1 + ∑ ℓ, δ ℓ) :=
    mul_nonneg (div_nonneg hs hR0.le) (by linarith [Real.add_one_le_exp (-∑ ℓ, δ ℓ)])
  have e1 : s * Real.exp (-∑ ℓ, t ℓ) = s / R * Real.exp (-∑ ℓ, δ ℓ) := by
    rw [← hsx, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [htx, Finset.sum_add_distrib, neg_add]
  have e2 : ∑ ℓ, a ℓ * (t ℓ - Real.exp (t ℓ)) = (∑ ℓ, a ℓ * (x ℓ - Real.exp (x ℓ))) +
      (∑ ℓ, δ ℓ) - (s / R) * (∑ ℓ, δ ℓ) -
        ∑ ℓ, (a ℓ + s / R - 1) * (Real.exp (δ ℓ) - 1 - δ ℓ) + 0 := by
    rw [add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [htx, Real.exp_add]
    linear_combination (1 - Real.exp (δ ℓ)) * hax ℓ
  have e3 : ∑ ℓ, t ℓ = (∑ ℓ, x ℓ) + ∑ ℓ, δ ℓ := by simp only [htx, Finset.sum_add_distrib]
  rw [e1, e2, e3, hsx]
  linear_combination hgap + htail

/-- The solution with positive factors of `R = ∏ ℓ, (1 + (s / R - 1) / a ℓ)` is unique: each one is
the strict maximiser of the same concave exponent. -/
theorem existsUnique_eq_prod_one_add_div_sub_one {a : κ → ℝ} (ha : ∀ ℓ, 0 < a ℓ) {s : ℝ}
    (hs : 0 < s) :
    ∃! R, 0 < R ∧ (∀ ℓ, 0 < 1 + (s / R - 1) / a ℓ) ∧ R = ∏ ℓ, (1 + (s / R - 1) / a ℓ) := by
  refine existsUnique_of_exists_of_unique (Real.exists_eq_prod_one_add_div_sub_one ha hs)
    fun R R' ⟨_, hpos, hR⟩ ⟨_, hpos', hR'⟩ => ?_
  have key {r : ℝ} (hp : ∀ ℓ, 0 < 1 + (s / r - 1) / a ℓ) (hr : r = ∏ ℓ, (1 + (s / r - 1) / a ℓ)) :
      (∀ ℓ, Real.exp (Real.log (1 + (s / r - 1) / a ℓ)) = 1 + (s / r - 1) / a ℓ) ∧
        Real.exp (∑ ℓ, Real.log (1 + (s / r - 1) / a ℓ)) = r := by
    refine ⟨fun ℓ => Real.exp_log (hp ℓ), ?_⟩
    rw [Real.exp_sum]
    simp only [Real.exp_log (hp _)]
    exact hr.symm
  obtain ⟨hx, hxR⟩ := key hpos hR
  obtain ⟨hy, hyR⟩ := key hpos' hR'
  by_cases h : (fun ℓ => Real.log (1 + (s / R - 1) / a ℓ)) =
      fun ℓ => Real.log (1 + (s / R' - 1) / a ℓ)
  · rw [← hxR, ← hyR]
    exact congrArg (fun x : κ → ℝ => Real.exp (∑ ℓ, x ℓ)) h
  exact absurd (logProductExponent_lt ha hs.le hx hxR (Ne.symm h))
    (logProductExponent_lt ha hs.le hy hyR h).not_gt

/-- **The mean of a tilted product.** Let `R = exp (∑ ℓ, t ℓ)` under the measure on `κ → ℝ` with
density proportional to `exp (p / 2 * Φ)`, with `p → ∞`, `a ℓ → α ℓ > 0` and `s → σ > 0`. Then the
mean of `R` tends to the solution of `R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)`. -/
theorem tendsto_integral_exp_sum_tilted_logProduct {ι : Type*} {l : Filter ι} {p s : ι → ℝ}
    {a : ι → κ → ℝ} {α : κ → ℝ} {σ R : ℝ} (hp : Tendsto p l atTop) (ha0 : ∀ i ℓ, 0 ≤ a i ℓ)
    (hs0 : ∀ i, 0 ≤ s i) (ha : Tendsto a l (𝓝 α)) (hs : Tendsto s l (𝓝 σ)) (hα : ∀ ℓ, 0 < α ℓ)
    (hσ : 0 ≤ σ) (hpos : ∀ ℓ, 0 < 1 + (σ / R - 1) / α ℓ)
    (hR : R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)) :
    Tendsto (fun i => ∫ t : κ → ℝ, Real.exp (∑ ℓ, t ℓ)
      ∂(volume.tilted fun t => p i / 2 * Φ[a i, s i, t])) l (𝓝 R) := by
  set x : κ → ℝ := fun ℓ => Real.log (1 + (σ / R - 1) / α ℓ) with hx
  have hex (ℓ : κ) : Real.exp (x ℓ) = 1 + (σ / R - 1) / α ℓ := Real.exp_log (hpos ℓ)
  have hRx : Real.exp (∑ ℓ, x ℓ) = R := by
    rw [Real.exp_sum]
    simp only [hex]
    exact hR.symm
  set Ψ : C(((κ → ℝ) × ℝ) × (κ → ℝ), ℝ) :=
    ⟨fun z => Φ[z.1.1, z.1.2, z.2], by fun_prop⟩ with hΨ
  have hlim : TendstoLocallyUniformly (fun i (t : κ → ℝ) => Φ[a i, s i, t])
      (fun t : κ → ℝ => Φ[α, σ, t]) l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      ((Ψ.curry.continuous.tendsto (α, σ)).comp (ha.prodMk_nhds hs))
  have h := tendsto_integral_tilted_mul_of_concaveOn (μ := (volume : Measure (κ → ℝ)))
    (g := fun t => Real.exp (∑ ℓ, t ℓ)) (x₀ := x) (hp.atTop_div_const two_pos)
    (fun i => concaveOn_logProductExponent (ha0 i) (hs0 i)) hlim (by fun_prop)
    (fun t ht => logProductExponent_lt hα hσ hex hRx ht) (by fun_prop)
    (C := R) (c := Fintype.card κ) (Nat.cast_nonneg _) fun t => ?_
  · rwa [hRx] at h
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← hRx, ← Real.exp_add, Real.exp_le_exp]
  have h1 : ∑ ℓ, (t ℓ - x ℓ) ≤ Fintype.card κ * ‖t - x‖ := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun ℓ _ => ?_
    exact (Real.le_norm_self _).trans (norm_le_pi_norm (t - x) ℓ)
  rw [Finset.sum_sub_distrib] at h1
  linarith

end MeasureTheory

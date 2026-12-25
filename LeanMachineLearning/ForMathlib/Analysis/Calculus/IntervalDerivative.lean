/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Derivatives on closed intervals: extension, Taylor remainder and Lipschitz bounds

* `hasDerivWithinAt_Icc_of_continuous_derivative`: extends an interior derivative formula with a
  continuous derivative to `[a, b]`.
* `norm_sub_sub_deriv_zero_le_half_of_Ioo`: second-order Taylor remainder
  `‖φ 1 - φ 0 - φ' 0‖ ≤ C / 2` from continuity of `φ, φ'` on `[0, 1]` and an interior bound
  `‖φ''‖ ≤ C` on `(0, 1)`, for `φ` valued in a real normed space.
* `norm_sub_sub_smul_le_of_weighted_hasDerivAt`: Taylor remainder with a bound on
  `(b - x) * ‖f''(x)‖`, allowing a singular second derivative at the right endpoint.
* `norm_sub_sub_le_of_tendsto_deriv_of_weighted_iteratedDeriv_two`: the same with the
  derivative at the left end given as a limit from the interior.
* `norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo`: mean-value Lipschitz bound on `[a, b]`
  from continuity on `[a, b]` and a bounded derivative on `(a, b)`, for a function valued in a
  real normed space.
* `Convex.norm_sub_le_of_forall_hasDerivAt_line`: the analogue for a vector-valued function on a
  convex set, from bounds on directional derivatives.
* `norm_le_norm_zero_add_of_norm_deriv_le`: `‖f x‖ ≤ ‖f 0‖ + D ‖x‖` when `‖f'‖ ≤ D`.
* `ConcaveOn.deriv_nonneg_of_forall_ge_eq`: a concave function which is constant on a half-line
  `[τ, ∞)` has a nonnegative derivative.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- A differentiable function with derivative bounded by `D` grows at most linearly. -/
theorem norm_le_norm_zero_add_of_norm_deriv_le {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {f : 𝕜 → G} {D : ℝ} (hf : Differentiable 𝕜 f) (hD : ∀ x, ‖deriv f x‖ ≤ D)
    (x : 𝕜) : ‖f x‖ ≤ ‖f 0‖ + D * ‖x‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hf z) (fun z _ => hD z)
    (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero] at h
  exact (norm_le_norm_add_norm_sub' (f x) (f 0)).trans (add_le_add_right h _)

/-- A continuous interior derivative formula extends to both ends of a closed interval. Only
continuity on `[a, b]` of `F` and of the derivative `G` is used. -/
theorem hasDerivWithinAt_Icc_of_continuous_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (F G : ℝ → E)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (G x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt F (G x) (Icc a b) x := by
  have hdiff : DifferentiableOn ℝ F (Ioo a b) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hax
  · have heq : deriv F =ᶠ[𝓝[>] a] G := by
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact (hd t ht).deriv
    have hlim : Tendsto (deriv F) (𝓝[>] a) (𝓝 (G a)) :=
      ((hG a hx).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)).tendsto.congr' heq.symm
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff ((hF a hx).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hab) hlim).mono Icc_subset_Ici_self
  · rcases hx.2.eq_or_lt with rfl | hxb
    · have heq : deriv F =ᶠ[𝓝[<] x] G := by
        filter_upwards [Ioo_mem_nhdsLT hab] with t ht
        exact (hd t ht).deriv
      have hlim : Tendsto (deriv F) (𝓝[<] x) (𝓝 (G x)) :=
        ((hG x hx).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hab)).tendsto.congr' heq.symm
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff ((hF x hx).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsLT hab) hlim).mono Icc_subset_Iic_self
    · exact (hd x ⟨hax, hxb⟩).hasDerivWithinAt

/-- If `f : ℝ → E` (valued in any real normed space) is continuous on `[a, b]` and has
derivative of norm at most `C` on `(a, b)`, then `‖f y - f x‖ ≤ C * |y - x|` for all
`x, y ∈ [a, b]`. -/
theorem norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b C : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f y - f x‖ ≤ C * |y - x| := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
  · have h1 : x = a := le_antisymm (hab ▸ hx.2) hx.1
    have h2 : y = a := le_antisymm (hab ▸ hy.2) hy.1
    simp [h1, h2]
  choose! f' hf' hfb using hfd
  have hin : ∀ p ∈ Ioo a b ×ˢ Ioo a b, ‖f p.2 - f p.1‖ ≤ C * |p.2 - p.1| := fun p hp => by
    have := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
      (fun t ht => (hf' t ht).hasDerivWithinAt) (fun t ht => hfb t ht) hp.1 hp.2
    rwa [Real.norm_eq_abs] at this
  have hcl : closure (Ioo a b ×ˢ Ioo a b) = Icc a b ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => f p.2 - f p.1) (Icc a b ×ˢ Icc a b) :=
    (hfc.comp continuousOn_snd fun p (hp : p ∈ Icc a b ×ˢ Icc a b) => hp.2).sub
      (hfc.comp continuousOn_fst fun p (hp : p ∈ Icc a b ×ˢ Icc a b) => hp.1)
  have hxy : (x, y) ∈ closure (Ioo a b ×ˢ Ioo a b) := by rw [hcl]; exact ⟨hx, hy⟩
  refine le_on_closure hin ?_ ?_ hxy
  · rw [hcl]; exact hcont.norm
  · rw [hcl]; exact (continuous_const.mul (continuous_snd.sub continuous_fst).abs).continuousOn

/-- **Second-order Taylor remainder on `[0, 1]` from an interior second-derivative bound**,
for `φ` valued in any real normed space: if `φ` and `φ'` are continuous on `[0, 1]`,
`HasDerivAt φ (φ' v) v` on `(0, 1)`, and `φ'` has derivative of norm at most `C` at every
`v ∈ (0, 1)`, then `‖φ 1 - φ 0 - φ' 0‖ ≤ C / 2`. -/
theorem norm_sub_sub_deriv_zero_le_half_of_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ φ' : ℝ → E} {C : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hφ'_cont : ContinuousOn φ' (Icc 0 1))
    (hφ_der : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' v) v)
    (hφ'_der : ∀ v ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt φ' d v ∧ ‖d‖ ≤ C) :
    ‖φ 1 - φ 0 - φ' 0‖ ≤ C / 2 := by
  let g (v : ℝ) : E := φ v - φ 0 - v • φ' 0
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hφ_cont.sub continuousOn_const).sub (continuousOn_id.smul continuousOn_const)
  have hg_der : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (φ' v - φ' 0) (Icc 0 1) v :=
    hasDerivWithinAt_Icc_of_continuous_derivative zero_lt_one g _ hg_cont
      (hφ'_cont.sub continuousOn_const) fun v hv => by
        have h := ((hφ_der v hv).sub_const (φ 0)).sub ((hasDerivAt_id v).smul_const (φ' 0))
        exact h.congr_deriv (by rw [one_smul])
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := g) (a := 0) (b := 1)
    (B := fun v => C * v ^ 2 / 2)
    (B' := fun v => C * v)
    hg_cont (fun v hv => (hg_der v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hv)) (by simp [g])
    (fun v => by
      have h := ((hasDerivAt_pow 2 v).const_mul C).div_const 2
      exact h.congr_deriv (by push_cast; ring))
    (fun v hv => by
      have h := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hφ'_cont hφ'_der
        (left_mem_Icc.2 zero_le_one) (Ico_subset_Icc_self hv)
      rwa [sub_zero, abs_of_nonneg hv.1] at h) (x := 1) ⟨zero_le_one, le_rfl⟩
  dsimp only [g] at hbound
  simpa using hbound

/-- A weighted bound on the second derivative controls the remainder based at the left end.
The second derivative may grow as the reciprocal of the distance to the right end. -/
theorem norm_sub_sub_smul_le_of_weighted_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f d : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ContinuousWithinAt d (Ico a b) a)
    (hder : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hsecond : ∀ x ∈ Ioo a b, ∃ e, HasDerivAt d e x ∧ (b - x) * ‖e‖ ≤ C) :
    ∀ y ∈ Icc a b, ‖f y - (f a + (y - a) • d a)‖ ≤ C * (y - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · intro y hy
    rw [Icc_self, mem_singleton_iff] at hy
    subst y
    simp
  have hd' : ContinuousOn d (Ico a b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx'
    · exact hd
    · obtain ⟨e, he, _⟩ := hsecond x ⟨hx', hx.2⟩
      exact he.continuousAt.continuousWithinAt
  have hlocal (y : ℝ) (hy : y ∈ Ico a b) :
      ‖f y - (f a + (y - a) • d a)‖ ≤ C * (y - a) := by
    rcases hy.1.eq_or_lt with rfl | hay
    · simp
    let H (x : ℝ) := f x + (y - x) • d x
    have hH : ContinuousOn H (Icc a y) :=
      (hf.mono (Icc_subset_Icc le_rfl hy.2.le)).add
        ((continuous_const.sub continuous_id).continuousOn.smul
          (hd'.mono (fun x hx => ⟨hx.1, hx.2.trans_lt hy.2⟩)))
    have hD (z : ℝ) (hz : z ∈ Ioo a y) : ∃ e, HasDerivAt H e z ∧ ‖e‖ ≤ C := by
      have hz' : z ∈ Ioo a b := ⟨hz.1, hz.2.trans hy.2⟩
      obtain ⟨e, he, hb⟩ := hsecond z hz'
      refine ⟨(y - z) • e, ?_, ?_⟩
      · refine ((hder z hz').add (((hasDerivAt_id z).const_sub y).smul he)).congr_deriv ?_
        simp only [id, neg_smul, one_smul]
        abel
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hz.2.le)]
        exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hy.2.le _) (norm_nonneg e)).trans hb
    have h := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hH hD (left_mem_Icc.2 hay.le)
      (right_mem_Icc.2 hay.le)
    simpa only [H, sub_self, zero_smul, add_zero, abs_of_pos (sub_pos.2 hay)] using h
  intro y hy
  have hy' : y ∈ closure (Ico a b) := by rwa [closure_Ico hab.ne]
  have hc : ContinuousOn (fun y => ‖f y - (f a + (y - a) • d a)‖) (closure (Ico a b)) := by
    rw [closure_Ico hab.ne]
    exact (hf.sub (continuousOn_const.add
      ((continuous_id.sub continuous_const).continuousOn.smul continuousOn_const))).norm
  exact le_on_closure hlocal hc
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn) hy'

/-- The weighted Taylor remainder on `[a, b]` when the derivative at the left end is the limit
of the derivative from the interior. -/
theorem norm_sub_sub_le_of_tendsto_deriv_of_weighted_iteratedDeriv_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {d₀ : E} {a b C : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hlim : Tendsto (deriv f) (𝓝[>] a) (𝓝 d₀))
    (h : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      (b - x) * ‖iteratedDeriv 2 f x‖ ≤ C) :
    ‖f b - f a - (b - a) • d₀‖ ≤ C * (b - a) := by
  let d := Function.update (deriv f) a d₀
  have hd {x : ℝ} (hx : x ≠ a) : d x = deriv f x := Function.update_of_ne hx _ _
  have hda : d a = d₀ := Function.update_self _ _ _
  have hcont : ContinuousWithinAt d (Ico a b) a := by
    refine continuousWithinAt_update_same.2 (hlim.mono_left (nhdsWithin_mono _ ?_))
    exact fun x hx => lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
  have hmain := norm_sub_sub_smul_le_of_weighted_hasDerivAt (f := f) (d := d) (C := C)
    hab.le hf hcont
    (fun x hx => by rw [hd hx.1.ne']; exact (h x hx).1.hasDerivAt)
    (fun x hx => by
      refine ⟨iteratedDeriv 2 f x, ?_, (h x hx).2.2⟩
      have h2 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (h x hx).2.1.hasDerivAt
      exact h2.congr_of_eventuallyEq
        ((eventually_ne_nhds hx.1.ne').mono fun y hy => hd hy))
    b (right_mem_Icc.2 hab.le)
  simpa only [hda, sub_sub] using hmain

/-- A function on a convex set satisfies `‖g y - g x‖ ≤ B` if at every point `z` of the set its
derivative along `y - x` exists and has norm at most `B`. No topology on the domain is needed. -/
theorem Convex.norm_sub_le_of_forall_hasDerivAt_line {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set E} (hC : Convex ℝ C) {g : E → F} {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) {B : ℝ}
    (h : ∀ z ∈ C, ∃ d, HasDerivAt (fun t : ℝ => g (z + t • (y - x))) d 0 ∧ ‖d‖ ≤ B) :
    ‖g y - g x‖ ≤ B := by
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d,
      HasDerivAt (fun t : ℝ => g (x + t • (y - x))) d t ∧ ‖d‖ ≤ B := fun t ht => by
    obtain ⟨d, hd, hdb⟩ := h _ (hC.add_smul_sub_mem hx hy ht)
    refine ⟨d, ?_, hdb⟩
    have h1 : HasDerivAt (fun s : ℝ => g (x + t • (y - x) + s • (y - x))) d (t - t) := by
      rwa [sub_self]
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [add_assoc, ← add_smul, add_sub_cancel]
  choose! d hd hdb using hder
  have h01 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => g (x + t • (y - x))) (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => hdb t (Ico_subset_Icc_self ht))
  simpa using h01

/-- A concave function on a linearly ordered field `𝕜` which is constant on a half-line
`[τ, ∞)` is nondecreasing. -/
theorem ConcaveOn.monotone_of_forall_ge_eq {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {u : 𝕜 → 𝕜} (huc : ConcaveOn 𝕜 univ u) {τ b : 𝕜}
    (h : ∀ x, τ ≤ x → u x = b) : Monotone u := by
  refine monotone_iff_forall_lt.2 fun x y hxy => ?_
  set z : 𝕜 := max y τ + 1 with hz
  have hyz : y < z := (le_max_left y τ).trans_lt (lt_add_one _)
  have hτz : τ ≤ z := (le_max_right y τ).trans (le_add_of_nonneg_right zero_le_one)
  -- the slope vanishes far to the right and slopes decrease
  have h1 := huc.slope_anti_adjacent (mem_univ x) (mem_univ z) hxy hyz
  have h2 := huc.slope_anti_adjacent (mem_univ y) (mem_univ (z + 1)) hyz (lt_add_one z)
  rw [h _ (hτz.trans (le_add_of_nonneg_right zero_le_one)), h z hτz, sub_self, zero_div] at h2
  rw [h z hτz] at h1
  have h3 := (le_div_iff₀ (sub_pos.2 hxy)).1 (h2.trans h1)
  linarith

/-- A concave function which is constant on a half-line is at most that constant. -/
theorem ConcaveOn.le_of_forall_ge_eq {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    [Module 𝕜 β] [PosSMulStrictMono 𝕜 β] {f : 𝕜 → β} (hf : ConcaveOn 𝕜 univ f) {τ : 𝕜}
    {b : β} (h : ∀ x, τ ≤ x → f x = b) (x : 𝕜) : f x ≤ b := by
  rcases le_or_gt τ x with hx | hx
  · exact (h x hx).le
  · have h' := hf.left_le_of_le_right'' (mem_univ x) (mem_univ (τ + 1)) hx.le (lt_add_one τ)
      (by rw [h τ le_rfl, h (τ + 1) (le_add_of_nonneg_right zero_le_one)])
    rwa [h τ le_rfl] at h'

/-- A concave function on `ℝ` which is constant on a half-line `[τ, ∞)` has a nonnegative
derivative. No differentiability is needed: the function is monotone, and where it is not
differentiable `deriv` takes the junk value `0`. -/
theorem ConcaveOn.deriv_nonneg_of_forall_ge_eq {u : ℝ → ℝ} (huc : ConcaveOn ℝ univ u)
    {τ b : ℝ} (h : ∀ x, τ ≤ x → u x = b) (x : ℝ) : 0 ≤ deriv u x :=
  (huc.monotone_of_forall_ge_eq h).deriv_nonneg

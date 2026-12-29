/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.Conformal.Vitali
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Vitali's theorem in several complex variables

A uniformly bounded family of holomorphic functions on a ball of a complex normed space which
converges pointwise converges locally uniformly. On a polydisc, pointwise convergence at the
points with positive real coordinates already implies convergence everywhere. The one variable
theorems are Tau Ceti's `TauCeti.vitali` and
`TauCeti.tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto`.

## Main results

* `Complex.tendstoLocallyUniformlyOn_ball_of_norm_le`
* `Complex.exists_tendsto_of_forall_tendsto_pos_real`
* `Complex.exists_analyticOnNhd_tendstoLocallyUniformlyOn_polydisc`: the two combined, with an
  analytic limit.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The Schwarz lemma for a bounded holomorphic function on a ball. -/
theorem dist_le_of_norm_le_on_ball {f : E → F} {c z : E} {r M : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) (hM : ∀ w ∈ ball c r, ‖f w‖ ≤ M) (hz : z ∈ ball c r) :
    dist (f z) (f c) ≤ (2 * M + 1) / r * dist z c := by
  have hc : c ∈ ball c r := mem_ball_self (pos_of_mem_ball hz)
  refine dist_le_div_mul_dist_of_mapsTo_ball hf (fun w hw ↦ ?_) hz
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hM w hw, hM c hc])

/-- **Vitali's theorem on a ball**, when the limit is known at every point: a uniformly bounded
family of holomorphic functions converges locally uniformly. -/
theorem tendstoLocallyUniformlyOn_ball_of_norm_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → E → F} {g : E → F} {c : E} {R M : ℝ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) (ball c R)) (hM : ∀ i, ∀ w ∈ ball c R, ‖f i w‖ ≤ M)
    (hg : ∀ w ∈ ball c R, Tendsto (fun i ↦ f i w) l (𝓝 (g w))) :
    TendstoLocallyUniformlyOn f g l (ball c R) := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx ↦ ?_
  set r := (R - dist x c) / 2 with hr
  have hr0 : 0 < r := by
    rw [mem_ball] at hx
    positivity [sub_pos.2 hx]
  have hsub : ball x r ⊆ ball c R := by
    refine ball_subset_ball' ?_
    rw [mem_ball] at hx
    linarith
  set L := (2 * M + 1) / r with hL
  have hxx : x ∈ ball x r := mem_ball_self hr0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (l.nonempty_of_neBot).some x hx)
  have hL0 : 0 < L := by positivity
  have hlip (i : ι) (y : E) (hy : y ∈ ball x r) : dist (f i y) (f i x) ≤ L * dist y x :=
    dist_le_of_norm_le_on_ball ((hf i).mono hsub) (fun w hw ↦ hM i w (hsub hw)) hy
  set δ := min r (ε / (4 * L)) with hδ
  have hδ0 : 0 < δ := lt_min hr0 (by positivity)
  refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ0), ?_⟩
  filter_upwards [(hg x hx).eventually (ball_mem_nhds _ (show 0 < ε / 4 by positivity))] with i hi
  intro y hy
  have hyr : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
  have hyε : L * dist y x ≤ ε / 4 := by
    have := (mem_ball.1 hy).le.trans (min_le_right r _)
    calc L * dist y x ≤ L * (ε / (4 * L)) := by gcongr
      _ = ε / 4 := by field_simp
  have hgxy : dist (g y) (g x) ≤ L * dist y x :=
    le_of_tendsto' ((hg y (hsub hyr)).dist (hg x hx)) fun i ↦ hlip i y hyr
  have h1 := dist_triangle4 (g y) (g x) (f i x) (f i y)
  have h2 : dist (g x) (f i x) < ε / 4 := by rwa [dist_comm]
  have h3 : dist (f i x) (f i y) ≤ ε / 4 := by
    rw [dist_comm]
    exact (hlip i y hyr).trans hyε
  linarith

/-- Vitali's theorem along one coordinate of a polydisc. -/
private lemma exists_tendsto_of_slice {κ : Type*} [Fintype κ] [DecidableEq κ]
    [ProperSpace F] {f : ℕ → (κ → ℂ) → F} {R M : ℝ} (hR : 0 < R)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R)) (hM : ∀ n, ∀ w ∈ ball 0 R, ‖f n w‖ ≤ M)
    {y : κ → ℂ} {i : κ} (hupd : ∀ z ∈ ball (0 : ℂ) R, Function.update y i z ∈ ball (0 : κ → ℂ) R)
    (hreal : ∀ t : ℝ, 0 < t → t < R →
      ∃ a, Tendsto (fun n ↦ f n (Function.update y i t)) atTop (𝓝 a))
    (hy : ‖y i‖ < R) : ∃ a, Tendsto (fun n ↦ f n y) atTop (𝓝 a) := by
  set A : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Ioo 0 R with hA
  have hmem (t : ℝ) (ht : t ∈ Ioo 0 R) : (t : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hacc : AccPt ((R / 2 : ℝ) : ℂ) (𝓟 A) := by
    rw [accPt_iff_frequently_nhdsNE]
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (R / 2)) (𝓝[≠] ((R / 2 : ℝ) : ℂ)) :=
      continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht ↦ ofReal_injective.ne ht
    have h : ∀ᶠ t : ℝ in 𝓝[≠] (R / 2), (t : ℂ) ∈ A :=
      (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hR2.1 hR2.2)).mono fun t ht ↦
        mem_image_of_mem _ ht
    exact ht.frequently h.frequently
  have hslice (n : ℕ) : DifferentiableOn ℂ (fun z ↦ f n (Function.update y i z)) (ball 0 R) :=
    (hf n).comp (fun z _ ↦ (hasFDerivAt_update y z).differentiableAt.differentiableWithinAt) hupd
  obtain ⟨g, -, hg⟩ := TauCeti.vitali (F := fun n z ↦ f n (Function.update y i z)) (A := A)
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hslice
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n z hz ↦ hM n _ (hupd z hz))
    (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht) (hmem _ hR2) hacc
    (by rintro _ ⟨t, ht, rfl⟩; exact hreal t ht.1 ht.2)
  refine ⟨g (y i), ?_⟩
  simpa using hg.tendsto_at (mem_ball_zero_iff.2 hy)

/-- **From positive real points to the polydisc.** A uniformly bounded sequence of holomorphic
functions on a polydisc which converges at every point with positive real coordinates converges at
every point. The proof applies Vitali's theorem in one coordinate after the other. -/
theorem exists_tendsto_of_forall_tendsto_pos_real {κ : Type*} [Fintype κ]
    [ProperSpace F] {f : ℕ → (κ → ℂ) → F} {R M : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R)) (hM : ∀ n, ∀ w ∈ ball 0 R, ‖f n w‖ ≤ M)
    (hreal : ∀ x : κ → ℝ, (∀ k, 0 < x k ∧ x k < R) →
      ∃ a, Tendsto (fun n ↦ f n fun k ↦ (x k : ℂ)) atTop (𝓝 a))
    {w : κ → ℂ} (hw : w ∈ ball (0 : κ → ℂ) R) : ∃ a, Tendsto (fun n ↦ f n w) atTop (𝓝 a) := by
  classical
  have hR : 0 < R := pos_of_mem_ball hw
  have hcoord (y : κ → ℂ) : y ∈ ball (0 : κ → ℂ) R ↔ ∀ k, ‖y k‖ < R := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
  suffices ∀ S : Finset κ, ∀ y ∈ ball (0 : κ → ℂ) R,
      (∀ k ∉ S, ∃ t : ℝ, 0 < t ∧ y k = t) → ∃ a, Tendsto (fun n ↦ f n y) atTop (𝓝 a) from
    this Finset.univ w hw fun k hk ↦ (hk (Finset.mem_univ k)).elim
  intro S
  induction S using Finset.induction with
  | empty =>
    intro y hy h
    choose t ht htk using fun k ↦ h k (Finset.notMem_empty k)
    have hy' : y = fun k ↦ (t k : ℂ) := funext htk
    refine hy' ▸ hreal t fun k ↦ ⟨ht k, ?_⟩
    have := (hcoord y).1 hy k
    rwa [htk, norm_real, Real.norm_of_nonneg (ht k).le] at this
  | insert i S hi ih =>
    intro y hy h
    have hupd (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : Function.update y i z ∈ ball (0 : κ → ℂ) R := by
      refine (hcoord _).2 fun k ↦ ?_
      rcases eq_or_ne k i with rfl | hk
      · simpa using hz
      · rw [Function.update_of_ne hk]
        exact (hcoord y).1 hy k
    refine exists_tendsto_of_slice hR hf hM hupd (fun t ht htR ↦ ?_) ((hcoord y).1 hy i)
    refine ih _ (hupd _ (by simpa [abs_of_pos ht] using htR)) fun k hk ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · exact ⟨t, ht, Function.update_self _ _ _⟩
    · rw [Function.update_of_ne hki]
      exact h k (by simp [hki, hk])

/-- **Vitali's theorem on a polydisc from positive real points.** A uniformly bounded sequence of
holomorphic functions on a polydisc which converges at every point with positive real coordinates
converges locally uniformly on the polydisc, to an analytic function. -/
theorem exists_analyticOnNhd_tendstoLocallyUniformlyOn_polydisc {κ : Type*} [Fintype κ]
    [ProperSpace F] {f : ℕ → (κ → ℂ) → F} {R M : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R)) (hM : ∀ n, ∀ w ∈ ball 0 R, ‖f n w‖ ≤ M)
    (hreal : ∀ x : κ → ℝ, (∀ k, 0 < x k ∧ x k < R) →
      ∃ a, Tendsto (fun n ↦ f n fun k ↦ (x k : ℂ)) atTop (𝓝 a)) :
    ∃ g : (κ → ℂ) → F, AnalyticOnNhd ℂ g (ball 0 R) ∧
      TendstoLocallyUniformlyOn f g atTop (ball 0 R) := by
  classical
  have hex : ∀ w : κ → ℂ, ∃ a, w ∈ ball (0 : κ → ℂ) R → Tendsto (fun n ↦ f n w) atTop (𝓝 a) := by
    intro w
    by_cases hw : w ∈ ball (0 : κ → ℂ) R
    · obtain ⟨a, ha⟩ := exists_tendsto_of_forall_tendsto_pos_real hf hM hreal hw
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose g hg using hex
  have hlu := tendstoLocallyUniformlyOn_ball_of_norm_le hf hM hg
  refine ⟨g, ?_, hlu⟩
  have hc : ContinuousOn g (ball 0 R) :=
    hlu.continuousOn (Frequently.of_forall fun n ↦ (hf n).continuousOn)
  refine hc.analyticOnNhd_of_differentiableAt_update isOpen_ball fun y hy i ↦ ?_
  have hupd : Continuous (Function.update y i) :=
    continuous_pi fun k ↦ by
      rcases eq_or_ne k i with rfl | hk
      · simpa only [Function.update_self] using continuous_id'
      · simpa only [Function.update_of_ne hk] using continuous_const
  have hU : IsOpen (Function.update y i ⁻¹' ball (0 : κ → ℂ) R) := isOpen_ball.preimage hupd
  have hmaps : MapsTo (Function.update y i) (Function.update y i ⁻¹' ball (0 : κ → ℂ) R)
      (ball 0 R) := mapsTo_preimage _ _
  have hslice := hlu.comp (Function.update y i) hmaps hupd.continuousOn
  refine (hslice.differentiableOn (Eventually.of_forall fun n ↦ (hf n).comp
    (fun z _ ↦ (hasFDerivAt_update y z).differentiableAt.differentiableWithinAt) hmaps)
    hU).differentiableAt (hU.mem_nhds ?_)
  rwa [mem_preimage, Function.update_eq_self]

/-- **Borel-Carathéodory in several variables**, along complex lines through the origin. -/
theorem norm_le_of_re_le_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {M R : ℝ} (hM : 0 < M) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hre : ∀ w ∈ ball (0 : E) R, (f w).re ≤ M) (h0 : f 0 = 0) {w : E} (hw : w ∈ ball (0 : E) R) :
    ‖f w‖ ≤ 2 * M * ‖w‖ / (R - ‖w‖) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [h0]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwR : ‖w‖ < R := mem_ball_zero_iff.1 hw
  have hmaps : MapsTo (fun z : ℂ ↦ z • w) (ball 0 (R / ‖w‖)) (ball 0 R) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_smul]
    exact (lt_div_iff₀ hw').1 (mem_ball_zero_iff.1 hz)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (R / ‖w‖) := by
    rw [mem_ball_zero_iff, norm_one, one_lt_div hw']
    exact hwR
  have h := borelCaratheodory_zero (f := fun z : ℂ ↦ f (z • w)) hM
    (hf.comp (by fun_prop) hmaps) (fun z hz ↦ hre _ (hmaps hz))
    (div_pos (hw'.trans hwR) hw') h1 (by simpa using h0)
  have hne : R - ‖w‖ ≠ 0 := (sub_pos.2 hwR).ne'
  rw [one_smul, norm_one] at h
  refine h.trans_eq ?_
  rw [div_sub_one hw'.ne']
  field_simp

/-- **Convergence of holomorphic logarithms.** Holomorphic functions on a polydisc which vanish at
the origin, have real parts bounded above and converge at the points with positive real coordinates
converge locally uniformly to an analytic function. -/
theorem exists_analyticOnNhd_tendstoLocallyUniformlyOn_of_re_le {κ : Type*} [Fintype κ]
    {f : ℕ → (κ → ℂ) → ℂ} {R M : ℝ} (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R))
    (h0 : ∀ n, f n 0 = 0) (hre : ∀ n, ∀ w ∈ ball 0 R, (f n w).re ≤ M)
    (hreal : ∀ x : κ → ℝ, (∀ k, 0 < x k ∧ x k < R) →
      ∃ a, Tendsto (fun n ↦ f n fun k ↦ (x k : ℂ)) atTop (𝓝 a)) :
    ∃ g : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ g (ball 0 R) ∧
      TendstoLocallyUniformlyOn f g atTop (ball 0 R) := by
  set g : (κ → ℂ) → ℂ := fun w ↦ limUnder atTop fun n ↦ f n w with hg
  have key (r : ℝ) (hr0 : 0 < r) (hr : r < R) :
      AnalyticOnNhd ℂ g (ball 0 r) ∧ TendstoLocallyUniformlyOn f g atTop (ball 0 r) := by
    have hsub : ball (0 : κ → ℂ) r ⊆ ball 0 R := ball_subset_ball hr.le
    have hbd (n : ℕ) (w : κ → ℂ) (hw : w ∈ ball (0 : κ → ℂ) r) :
        ‖f n w‖ ≤ 2 * max M 1 * r / (R - r) := by
      have hwr := mem_ball_zero_iff.1 hw
      refine (norm_le_of_re_le_on_ball (lt_max_of_lt_right one_pos) (hf n)
        (fun w hw ↦ (hre n w hw).trans (le_max_left ..)) (h0 n) (hsub hw)).trans ?_
      exact div_le_div₀ (by positivity) (by gcongr) (sub_pos.2 hr) (by linarith)
    obtain ⟨g', hg', h⟩ := exists_analyticOnNhd_tendstoLocallyUniformlyOn_polydisc
      (fun n ↦ (hf n).mono hsub) hbd
      (fun x hx ↦ hreal x fun k ↦ ⟨(hx k).1, (hx k).2.trans hr⟩)
    have heq : EqOn g' g (ball 0 r) := fun w hw ↦ (h.tendsto_at hw).limUnder_eq.symm
    exact ⟨hg'.congr isOpen_ball heq, h.congr_right heq⟩
  have hex (w : κ → ℂ) (hw : w ∈ ball (0 : κ → ℂ) R) :
      ∃ r, 0 < r ∧ r < R ∧ w ∈ ball (0 : κ → ℂ) r := by
    have hwR := mem_ball_zero_iff.1 hw
    refine ⟨(‖w‖ + R) / 2, ?_, by linarith, mem_ball_zero_iff.2 (by linarith)⟩
    linarith [norm_nonneg w]
  refine ⟨g, fun w hw ↦ ?_, (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
    fun K hK hKc ↦ ?_⟩
  · obtain ⟨r, hr0, hr, h⟩ := hex w hw
    exact (key r hr0 hr).1 w h
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · exact tendstoUniformlyOn_empty
    obtain ⟨w, hwK, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨r, hr0, hr, h⟩ := hex w (hK hwK)
    have hKr : K ⊆ ball 0 r := fun v hv ↦
      mem_ball_zero_iff.2 ((isMaxOn_iff.1 hmax v hv).trans_lt (mem_ball_zero_iff.1 h))
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 (key r hr0 hr).2 K hKr hKc

end Complex

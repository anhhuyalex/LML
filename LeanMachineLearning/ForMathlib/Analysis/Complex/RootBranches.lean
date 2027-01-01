/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TauCeti.Analysis.Complex.Schwarz
public import TauCeti.Analysis.Complex.RemovableSingularity
public import LeanMachineLearning.ForMathlib.Analysis.Complex.TwoConstants
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Polynomial.SimpleRoots.Covering

/-!
# Branches of the roots of a separable family of complex polynomials

Let `F z` be a family of polynomials of degree `d` whose coefficients are holomorphic on an open set
`Ω ⊆ ℂ` and which is separable at every point of `Ω`. Its *root space* is the set of pairs `(z, w)`
with `z ∈ Ω` and `F z w = 0`.

* `Polynomial.exists_ball_differentiableOn_roots`: near every point of `Ω` the roots are given by
  `d` distinct holomorphic branches (from Tau Ceti's continuous branches).
-/

@[expose] public section

open Filter Metric Set Topology Polynomial

namespace Complex

/-- A function analytic at `0` which is `O(‖z‖ ^ t)` there vanishes to order at least `t`. -/
theorem natCast_le_analyticOrderAt_of_norm_le_pow {g : ℂ → ℂ} (han : AnalyticAt ℂ g 0) {C : ℝ}
    {t : ℕ} (ht : ∀ᶠ z in 𝓝[≠] 0, ‖g z‖ ≤ C * ‖z‖ ^ t) : (t : ℕ∞) ≤ analyticOrderAt g 0 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hk, Nat.cast_lt] at hlt
  obtain ⟨v, hv, hv0, hgv⟩ := han.analyticOrderAt_eq_natCast.1 hk.symm
  have hle : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖v w‖ ≤ C * ‖w‖ ^ (t - k) := by
    filter_upwards [ht, nhdsWithin_le_nhds hgv, self_mem_nhdsWithin] with w h1 h2 h3
    have hw : 0 < ‖w‖ ^ k := pow_pos (norm_pos_iff.2 h3) _
    rw [h2, sub_zero, norm_smul, norm_pow, ← pow_mul_pow_sub _ hlt.le] at h1
    exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hw
  have hlim : Tendsto (fun w : ℂ => C * ‖w‖ ^ (t - k)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun w : ℂ => C * ‖w‖ ^ (t - k) := by fun_prop
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
      (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hv0 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto
    (hv.continuousAt.norm.mono_left nhdsWithin_le_nhds) hlim hle))

end Complex

namespace Polynomial

variable {Ω : Set ℂ} {F : ℂ → ℂ[X]} {d : ℕ}

/-- The root space of a family of polynomials over the set `Ω`. -/
def rootSpace (Ω : Set ℂ) (F : ℂ → ℂ[X]) : Set (ℂ × ℂ) := {p | p.1 ∈ Ω ∧ (F p.1).IsRoot p.2}

/-- A **holomorphic family of separable polynomials** of degree `d` on an open set `Ω`. -/
structure IsSeparableFamily (Ω : Set ℂ) (F : ℂ → ℂ[X]) (d : ℕ) : Prop where
  isOpen : IsOpen Ω
  differentiableOn : ∀ i, DifferentiableOn ℂ (fun z => (F z).coeff i) Ω
  natDegree_eq : ∀ z ∈ Ω, (F z).natDegree = d
  separable : ∀ z ∈ Ω, (F z).Separable

/-- The branches of the root space over a disk: `d` holomorphic functions with distinct values which
exhaust the roots. -/
structure IsRootBranches (F : ℂ → ℂ[X]) (c : ℂ) (r : ℝ) (σ : Fin d → ℂ → ℂ) : Prop where
  differentiableOn : ∀ i, DifferentiableOn ℂ (σ i) (ball c r)
  injective : ∀ z ∈ ball c r, Function.Injective fun i => σ i z
  isRoot_iff : ∀ z ∈ ball c r, ∀ w, (F z).IsRoot w ↔ ∃ i, σ i z = w

/-- Near every point of `Ω`, the roots of a separable holomorphic family are given by holomorphic
branches. -/
theorem IsSeparableFamily.exists_ball_isRootBranches (hF : IsSeparableFamily Ω F d) {c : ℂ}
    (hc : c ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r ≤ δ ∧ closedBall c r ⊆ Ω ∧ ∃ σ : Fin d → ℂ → ℂ, IsRootBranches F c r σ := by
  obtain ⟨U, hU, hcU, σ, hσc, hσ⟩ := TauCeti.Polynomial.exists_continuousOn_isRoot_iff
    (B := Ω) (F := fun z : Ω => F z) (d := d)
    (fun i _ => (hF.differentiableOn i).continuousOn.domRestrict)
    (fun z => hF.natDegree_eq z z.property) (b₀ := ⟨c, hc⟩) (hF.separable c hc)
  have hV : Subtype.val '' U ∈ 𝓝 c :=
    (hF.isOpen.isOpenMap_subtypeVal U hU).mem_nhds ⟨_, hcU, rfl⟩
  obtain ⟨s, hs, hsV⟩ := nhds_basis_closedBall.mem_iff.1 hV
  have hsub : closedBall c (min s δ) ⊆ Subtype.val '' U :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsV
  have hΩ : closedBall c (min s δ) ⊆ Ω := hsub.trans (Subtype.coe_image_subset _ _)
  have hmem (z : ℂ) (hz : z ∈ ball c (min s δ)) : ∃ h : z ∈ Ω, (⟨z, h⟩ : Ω) ∈ U := by
    obtain ⟨y, hy, rfl⟩ := hsub (ball_subset_closedBall hz)
    exact ⟨y.property, hy⟩
  classical
  set τ : Fin d → ℂ → ℂ := fun i z => if h : z ∈ Ω then σ i ⟨z, h⟩ else 0 with hτ
  have hτeq (i : Fin d) (z : ℂ) (h : z ∈ Ω) : τ i z = σ i ⟨z, h⟩ := dite_eq_left h
  refine ⟨min s δ, lt_min hs hδ, min_le_right _ _, hΩ, τ, ?_, ?_, ?_⟩
  · intro i
    have hcont : ContinuousOn (τ i) (ball c (min s δ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous fun z : ball c (min s δ) =>
          (⟨z.val, (hmem z.val z.property).1⟩ : Ω) := by fun_prop
      refine ((hσc i).comp_continuous hg fun z => (hmem z.val z.property).2).congr fun z => ?_
      exact (hτeq i z.val (hmem z.val z.property).1).symm
    refine (TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot (F := F) (d := d) isOpen_ball
      (fun j _ => ((hF.differentiableOn j).mono (ball_subset_closedBall.trans hΩ)).analyticOnNhd
        isOpen_ball)
      (fun z hz => (hF.natDegree_eq z (hmem z hz).1).le) hcont (fun z hz => ?_)
      (fun z hz => ?_)).differentiableOn
    · obtain ⟨h, hU'⟩ := hmem z hz
      rw [hτeq i z h]
      exact ((hσ _ hU').2 _).2 ⟨i, rfl⟩
    · obtain ⟨h, hU'⟩ := hmem z hz
      rw [hτeq i z h]
      have hroot : (F z).eval (σ i ⟨z, h⟩) = 0 := ((hσ _ hU').2 _).2 ⟨i, rfl⟩
      obtain ⟨a, b, hab⟩ := hF.separable z h
      intro hder
      have := congrArg (eval (σ i ⟨z, h⟩)) hab
      simp [hroot, hder] at this
  · intro z hz i j hij
    obtain ⟨h, hU'⟩ := hmem z hz
    simp only [hτeq _ z h] at hij
    exact (hσ _ hU').1 hij
  · intro z hz w
    obtain ⟨h, hU'⟩ := hmem z hz
    simp only [hτeq _ z h]
    exact (hσ _ hU').2 w

/-! ### Transfer of smallness between points of the root space -/

/-- `SmallnessTransfers Ω F x y`: every neighbourhood `U` of `x` has a neighbourhood `V` of `y` such
that, for entire functions `g` bounded by `1` on the root space over a compact set, `‖g‖ ≤ m` on the
root space in `U` gives `‖g‖ ≤ m ^ κ` on the root space in `V`. -/
def SmallnessTransfers (Ω : Set ℂ) (F : ℂ → ℂ[X]) (x y : ℂ × ℂ) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ K ⊆ Ω, IsCompact K ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ V ∈ 𝓝 y,
    ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g → (∀ p ∈ rootSpace Ω F, p.1 ∈ K → ‖g p‖ ≤ 1) →
      ∀ m : ℝ, 0 < m → m ≤ 1 → (∀ p ∈ rootSpace Ω F ∩ U, ‖g p‖ ≤ m) →
        ∀ p ∈ rootSpace Ω F ∩ V, ‖g p‖ ≤ m ^ κ

theorem SmallnessTransfers.refl (x : ℂ × ℂ) : SmallnessTransfers Ω F x x := fun U hU =>
  ⟨∅, empty_subset _, isCompact_empty, 1, one_pos, U, hU, fun _ _ _ m _ _ h p hp => by
    rw [Real.rpow_one]; exact h p hp⟩

theorem SmallnessTransfers.trans {x y z : ℂ × ℂ} (h₁ : SmallnessTransfers Ω F x y)
    (h₂ : SmallnessTransfers Ω F y z) : SmallnessTransfers Ω F x z := fun U hU => by
  obtain ⟨K₁, hK₁, hc₁, κ₁, hκ₁, V₁, hV₁, H₁⟩ := h₁ U hU
  obtain ⟨K₂, hK₂, hc₂, κ₂, hκ₂, V₂, hV₂, H₂⟩ := h₂ V₁ hV₁
  refine ⟨K₁ ∪ K₂, union_subset hK₁ hK₂, hc₁.union hc₂, κ₁ * κ₂, mul_pos hκ₁ hκ₂, V₂, hV₂,
    fun g hg hb m hm hm1 hsmall p hp => ?_⟩
  rw [Real.rpow_mul hm.le]
  exact H₂ g hg (fun q hq hqK => hb q hq (Or.inr hqK)) _ (Real.rpow_pos_of_pos hm _)
    (Real.rpow_le_one hm.le hm1 hκ₁.le)
    (H₁ g hg (fun q hq hqK => hb q hq (Or.inl hqK)) m hm hm1 hsmall) p hp

/-- Iterating the three-circle inequality: smallness on an arbitrarily small disk about `c` spreads
to
the disk of radius `R / 8`, with a positive exponent. -/
theorem exists_rpow_bound_of_small_disk {c : ℂ} {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c (R / 2)) →
      (∀ w ∈ ball c (R / 2), ‖g w‖ ≤ 1) → ∀ m : ℝ, 0 < m → m ≤ 1 →
        (∀ w ∈ closedBall c s, ‖g w‖ ≤ m) → ∀ w ∈ closedBall c (R / 8), ‖g w‖ ≤ m ^ κ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, R / 8 ≤ 2 ^ k * s := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / 8 / s) (one_lt_two (α := ℝ))
    exact ⟨k, ((div_lt_iff₀ hs).1 hk).le⟩
  -- One step doubles the radius and halves the exponent.
  have step (k : ℕ) : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c (R / 2)) →
      (∀ w ∈ ball c (R / 2), ‖g w‖ ≤ 1) → ∀ m : ℝ, 0 < m → m ≤ 1 →
        (∀ w ∈ closedBall c s, ‖g w‖ ≤ m) →
          ∀ w ∈ closedBall c (min (2 ^ k * s) (R / 8)), ‖g w‖ ≤ m ^ ((1 / 2 : ℝ) ^ k) := by
    intro g hg h1 m hm hm1 hsmall
    induction k with
    | zero =>
      intro w hw
      rw [pow_zero, Real.rpow_one]
      exact hsmall w (closedBall_subset_closedBall (by simp) hw)
    | succ k ih =>
      intro w hw
      set t : ℝ := min (2 ^ (k + 1) * s) (R / 8) with ht
      have ht0 : 0 < t := lt_min (by positivity) (by positivity)
      have htR : 4 * t ≤ R / 2 := by linarith [min_le_right (2 ^ (k + 1) * s) (R / 8)]
      have htk : 4 * t / 8 ≤ min (2 ^ k * s) (R / 8) := by
        refine le_min ?_ (by linarith)
        have := min_le_left (2 ^ (k + 1) * s) (R / 8)
        rw [← ht, pow_succ] at this
        linarith
      have h := Complex.norm_le_sqrt_of_norm_le_on_small_disk (c := c) (z := w) (R := 4 * t)
        (m := m ^ ((1 / 2 : ℝ) ^ k)) (by positivity) (hg.mono (ball_subset_ball htR))
        (fun z hz => h1 z (ball_subset_ball htR hz)) (Real.rpow_pos_of_pos hm _)
        (Real.rpow_le_one hm.le hm1 (by positivity))
        (fun z hz => ih z (closedBall_subset_closedBall htk hz))
        (by rwa [mul_div_cancel_left₀ _ (four_ne_zero' ℝ)])
      rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le, ← pow_succ] at h
  refine ⟨(1 / 2 : ℝ) ^ k, by positivity, fun g hg h1 m hm hm1 hsmall w hw => ?_⟩
  exact step k g hg h1 m hm hm1 hsmall w (by rwa [min_eq_right hk])

/-- The part of the root space over the disk on which it follows one branch is open in the sense
needed here: near a point of the graph of a branch, all roots lie on that branch. -/
theorem IsRootBranches.eventually_eq_branch {c : ℂ} {r : ℝ} {σ : Fin d → ℂ → ℂ}
    (hσ : IsRootBranches F c r σ) (i : Fin d) {z : ℂ} (hz : z ∈ ball c r) :
    ∀ᶠ p in 𝓝 (z, σ i z), (F p.1).IsRoot p.2 → p.2 = σ i p.1 := by
  have hcont (j : Fin d) : ContinuousAt (fun p : ℂ × ℂ => σ j p.1) (z, σ i z) :=
    ((hσ.differentiableOn j).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).comp
      (x := (z, σ i z)) continuousAt_fst
  have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, σ i z), ∀ j, j ≠ i → p.2 ≠ σ j p.1 := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    have h0 : σ i z - σ j z ≠ 0 := sub_ne_zero.2 fun h => hj (hσ.injective z hz h.symm)
    filter_upwards [(continuousAt_snd.sub (hcont j)).eventually_ne h0] with p hp _
    exact sub_ne_zero.1 hp
  have hball : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, σ i z), p.1 ∈ ball c r :=
    continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
  filter_upwards [hne, hball] with p hp hpz hroot
  obtain ⟨j, hj⟩ := (hσ.isRoot_iff p.1 hpz p.2).1 hroot
  by_cases hji : j = i
  · rw [← hj, hji]
  · exact absurd hj.symm (hp j hji)

/-- Smallness transfers between any two points of the root space over a small disk which lie on the
same branch. -/
theorem IsRootBranches.smallnessTransfers {c : ℂ} {R : ℝ} {σ : Fin d → ℂ → ℂ}
    (hσ : IsRootBranches F c R σ) (hR : 0 < R) (hΩ : closedBall c R ⊆ Ω) (i : Fin d) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ ball c (R / 32)) (h₂ : z₂ ∈ ball c (R / 32)) :
    SmallnessTransfers Ω F (z₁, σ i z₁) (z₂, σ i z₂) := by
  intro U hU
  have hz₁ : z₁ ∈ ball c R := ball_subset_ball (by linarith) h₁
  have hz₂ : z₂ ∈ ball c R := ball_subset_ball (by linarith) h₂
  have hball : ball z₁ (R / 2) ⊆ ball c R := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 h₁
    linarith
  -- The branch stays in `U` over a small disk about `z₁`.
  have hpre : (fun z => (z, σ i z)) ⁻¹' U ∈ 𝓝 z₁ :=
    (continuousAt_id.prodMk
      ((hσ.differentiableOn i).continuousOn.continuousAt (isOpen_ball.mem_nhds hz₁))
      ).preimage_mem_nhds hU
  obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hpre (isOpen_ball.mem_nhds hz₁))
  obtain ⟨κ, hκ, hspread⟩ := exists_rpow_bound_of_small_disk (c := z₁) hR hs
  have h12 : z₂ ∈ ball z₁ (R / 8) := by
    rw [mem_ball]
    have := dist_triangle_right z₂ z₁ c
    have := mem_ball.1 h₁
    have := mem_ball.1 h₂
    linarith
  refine ⟨closedBall c R, hΩ, isCompact_closedBall _ _, κ, hκ,
    {p | p.1 ∈ ball z₁ (R / 8) ∧ ((F p.1).IsRoot p.2 → p.2 = σ i p.1)}, ?_, ?_⟩
  · exact Eventually.and (continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds h12))
      (hσ.eventually_eq_branch i hz₂)
  intro g hg hb m hm hm1 hsmall p hp
  have hroot (z : ℂ) (hz : z ∈ ball c R) : (z, σ i z) ∈ rootSpace Ω F :=
    ⟨hΩ (ball_subset_closedBall hz), (hσ.isRoot_iff z hz _).2 ⟨i, rfl⟩⟩
  have hcomp : DifferentiableOn ℂ (fun z => g (z, σ i z)) (ball z₁ (R / 2)) :=
    hg.comp_differentiableOn
      (differentiableOn_id.prodMk ((hσ.differentiableOn i).mono hball))
  have := hspread _ hcomp
    (fun w hw => hb _ (hroot w (hball hw)) (ball_subset_closedBall (hball hw))) m hm hm1
    (fun w hw => hsmall _ ⟨hroot w (hsU hw).2, (hsU hw).1⟩) p.1
    (ball_subset_closedBall hp.2.1)
  rwa [show p = (p.1, σ i p.1) from Prod.ext rfl (hp.2.2 hp.1.2)]

/-- Smallness transfers between any two points of the same connected component of the root space. -/
theorem IsSeparableFamily.smallnessTransfers (hF : IsSeparableFamily Ω F d) {x y : ℂ × ℂ}
    (hx : x ∈ rootSpace Ω F) (hy : y ∈ connectedComponentIn (rootSpace Ω F) x) :
    SmallnessTransfers Ω F x y := by
  -- Around each point of the root space, smallness transfers in both directions.
  have hloc (a : ℂ × ℂ) (ha : a ∈ rootSpace Ω F) : ∃ W ∈ 𝓝 a, ∀ b ∈ W, b ∈ rootSpace Ω F →
      SmallnessTransfers Ω F a b ∧ SmallnessTransfers Ω F b a := by
    obtain ⟨R, hR, -, hΩ, σ, hσ⟩ := hF.exists_ball_isRootBranches ha.1 one_pos
    have haR : a.1 ∈ ball a.1 R := mem_ball_self hR
    have ha32 : a.1 ∈ ball a.1 (R / 32) := mem_ball_self (by positivity)
    obtain ⟨i, hi⟩ := (hσ.isRoot_iff a.1 haR a.2).1 ha.2
    have hae : (a.1, σ i a.1) = a := by rw [hi]
    refine ⟨{b | b.1 ∈ ball a.1 (R / 32) ∧ ((F b.1).IsRoot b.2 → b.2 = σ i b.1)},
      Eventually.and (continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds ha32)) ?_,
      fun b hbW hb => ?_⟩
    · rw [← hae]; exact hσ.eventually_eq_branch i haR
    have hbe : (b.1, σ i b.1) = b := by rw [← hbW.2 hb.2]
    have h1 := hσ.smallnessTransfers hR hΩ i ha32 hbW.1
    have h2 := hσ.smallnessTransfers hR hΩ i hbW.1 ha32
    rw [hae, hbe] at h1 h2
    exact ⟨h1, h2⟩
  -- A transitive relation which holds locally in both directions holds on a connected set.
  refine isPreconnected_connectedComponentIn.induction₂' (SmallnessTransfers Ω F)
    (fun a ha => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (mem_connectedComponentIn hx) hy
  have hE := connectedComponentIn_subset (rootSpace Ω F) x
  obtain ⟨W, hW, h⟩ := hloc a (hE ha)
  filter_upwards [nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with b hbW hb
  exact h b hbW (hE hb)

/-- Smallness transfers from `x` to a whole compact set of points to which it transfers. -/
theorem SmallnessTransfers.exists_bound_of_isCompact {x : ℂ × ℂ} {L U : Set (ℂ × ℂ)}
    (hL : IsCompact L) (h : ∀ y ∈ L, SmallnessTransfers Ω F x y) (hU : U ∈ 𝓝 x) :
    ∃ K ⊆ Ω, IsCompact K ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g → (∀ p ∈ rootSpace Ω F, p.1 ∈ K → ‖g p‖ ≤ 1) →
        ∀ m : ℝ, 0 < m → m ≤ 1 → (∀ p ∈ rootSpace Ω F ∩ U, ‖g p‖ ≤ m) →
          ∀ p ∈ rootSpace Ω F ∩ L, ‖g p‖ ≤ m ^ κ := by
  refine hL.induction_on (p := fun L => ∃ K ⊆ Ω, IsCompact K ∧ ∃ κ : ℝ, 0 < κ ∧
    ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g → (∀ p ∈ rootSpace Ω F, p.1 ∈ K → ‖g p‖ ≤ 1) →
      ∀ m : ℝ, 0 < m → m ≤ 1 → (∀ p ∈ rootSpace Ω F ∩ U, ‖g p‖ ≤ m) →
        ∀ p ∈ rootSpace Ω F ∩ L, ‖g p‖ ≤ m ^ κ)
    ⟨∅, empty_subset _, isCompact_empty, 1, one_pos, fun _ _ _ _ _ _ _ p hp => hp.2.elim⟩
    (fun s t hst ⟨K, hK, hc, κ, hκ, H⟩ => ⟨K, hK, hc, κ, hκ,
      fun g hg hb m hm hm1 hsmall p hp => H g hg hb m hm hm1 hsmall p ⟨hp.1, hst hp.2⟩⟩)
    (fun s t ⟨K₁, hK₁, hc₁, κ₁, hκ₁, H₁⟩ ⟨K₂, hK₂, hc₂, κ₂, hκ₂, H₂⟩ => ?_)
    fun y hy => ?_
  · refine ⟨K₁ ∪ K₂, union_subset hK₁ hK₂, hc₁.union hc₂, min κ₁ κ₂, lt_min hκ₁ hκ₂,
      fun g hg hb m hm hm1 hsmall p hp => ?_⟩
    rcases hp.2 with hs | ht
    · exact (H₁ g hg (fun q hq hqK => hb q hq (Or.inl hqK)) m hm hm1 hsmall p ⟨hp.1, hs⟩).trans
        (Real.rpow_le_rpow_of_exponent_ge hm hm1 (min_le_left _ _))
    · exact (H₂ g hg (fun q hq hqK => hb q hq (Or.inr hqK)) m hm hm1 hsmall p ⟨hp.1, ht⟩).trans
        (Real.rpow_le_rpow_of_exponent_ge hm hm1 (min_le_right _ _))
  · obtain ⟨K, hK, hc, κ, hκ, V, hV, H⟩ := h y hy U hU
    exact ⟨V, nhdsWithin_le_nhds hV, K, hK, hc, κ, hκ, H⟩

/-! ### The product over a connected component of the root space -/

open scoped Classical in
/-- The roots of `F z` which lie in the connected component of `x` in the root space. -/
noncomputable def componentRoots (Ω : Set ℂ) (F : ℂ → ℂ[X]) (x : ℂ × ℂ) (z : ℂ) : Finset ℂ :=
  (F z).roots.toFinset.filter fun w => (z, w) ∈ connectedComponentIn (rootSpace Ω F) x

open scoped Classical in
/-- Over a disk with holomorphic branches, the roots in a component are those of a fixed set of
branches. -/
theorem IsRootBranches.componentRoots_eq {c : ℂ} {r : ℝ} {σ : Fin d → ℂ → ℂ}
    (hF : IsSeparableFamily Ω F d) (hσ : IsRootBranches F c r σ) (hr : 0 < r)
    (hΩ : closedBall c r ⊆ Ω) (x : ℂ × ℂ) {z : ℂ} (hz : z ∈ ball c r) :
    componentRoots Ω F x z = (Finset.univ.filter fun i =>
      (c, σ i c) ∈ connectedComponentIn (rootSpace Ω F) x).image fun i => σ i z := by
  have hsub : ball c r ⊆ Ω := ball_subset_closedBall.trans hΩ
  have hne : F z ≠ 0 := (hF.separable z (hsub hz)).ne_zero
  -- The graph of a branch is connected, so it lies in the component or misses it.
  have hgraph (i : Fin d) {a b : ℂ} (ha : a ∈ ball c r) (hb : b ∈ ball c r)
      (h : (a, σ i a) ∈ connectedComponentIn (rootSpace Ω F) x) :
      (b, σ i b) ∈ connectedComponentIn (rootSpace Ω F) x := by
    have hpre : IsPreconnected ((fun z => (z, σ i z)) '' ball c r) :=
      (convex_ball c r).isPreconnected.image _
        (continuousOn_id.prodMk (hσ.differentiableOn i).continuousOn)
    have hE : (fun z => (z, σ i z)) '' ball c r ⊆ rootSpace Ω F := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hsub hy, (hσ.isRoot_iff y hy _).2 ⟨i, rfl⟩⟩
    rw [connectedComponentIn_eq h]
    exact hpre.subset_connectedComponentIn (mem_image_of_mem _ ha) hE (mem_image_of_mem _ hb)
  ext w
  simp only [componentRoots, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hne,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hroot, hC⟩
    obtain ⟨i, rfl⟩ := (hσ.isRoot_iff z hz w).1 hroot
    exact ⟨i, hgraph i hz (mem_ball_self hr) hC, rfl⟩
  · rintro ⟨i, hC, rfl⟩
    exact ⟨(hσ.isRoot_iff z hz _).2 ⟨i, rfl⟩, hgraph i (mem_ball_self hr) hz hC⟩

/-- The product of an entire function over the roots in a component is holomorphic on `Ω`. -/
theorem IsSeparableFamily.differentiableOn_prod_componentRoots (hF : IsSeparableFamily Ω F d)
    (x : ℂ × ℂ) {g : ℂ × ℂ → ℂ} (hg : Differentiable ℂ g) :
    DifferentiableOn ℂ (fun z => ∏ w ∈ componentRoots Ω F x z, g (z, w)) Ω := by
  classical
  intro c hc
  obtain ⟨r, hr, -, hΩ, σ, hσ⟩ := hF.exists_ball_isRootBranches hc one_pos
  set I := Finset.univ.filter fun i => (c, σ i c) ∈ connectedComponentIn (rootSpace Ω F) x
  have heq : EqOn (fun z => ∏ w ∈ componentRoots Ω F x z, g (z, w))
      (fun z => ∏ i ∈ I, g (z, σ i z)) (ball c r) := fun z hz => by
    simp only [hσ.componentRoots_eq hF hr hΩ x hz]
    exact Finset.prod_image fun i _ j _ h => hσ.injective z hz h
  have hd : DifferentiableOn ℂ (fun z => ∏ i ∈ I, g (z, σ i z)) (ball c r) :=
    DifferentiableOn.fun_finsetProd fun i _ =>
      hg.comp_differentiableOn (differentiableOn_id.prodMk (hσ.differentiableOn i))
  exact ((hd.congr heq).differentiableAt (ball_mem_nhds c hr)).differentiableWithinAt

/-- Smallness near a branch lying in the component of `x` spreads to compact subsets of the
component. -/
theorem IsSeparableFamily.exists_norm_le_rpow_of_branch (hF : IsSeparableFamily Ω F d) {c : ℂ}
    {r : ℝ} {σ : Fin d → ℂ → ℂ} (hr : 0 < r)
    (hσ : IsRootBranches F c r σ) {x : ℂ × ℂ} {i : Fin d}
    (hi : (c, σ i c) ∈ connectedComponentIn (rootSpace Ω F) x) {ρ : ℝ} (hρ : 0 < ρ)
    {L : Set (ℂ × ℂ)} (hL : IsCompact L) (hLC : L ⊆ connectedComponentIn (rootSpace Ω F) x) :
    ∃ K ⊆ Ω, IsCompact K ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g → (∀ p ∈ rootSpace Ω F, p.1 ∈ K → ‖g p‖ ≤ 1) →
        ∀ m : ℝ, 0 < m → m ≤ 1 →
          (∀ p ∈ rootSpace Ω F ∩ {q | q.1 ∈ ball c (ρ / 2) ∧
              ((F q.1).IsRoot q.2 → q.2 = σ i q.1)}, ‖g p‖ ≤ m) →
            ∀ p ∈ rootSpace Ω F ∩ L, ‖g p‖ ≤ m ^ κ := by
  have hcr : c ∈ ball c r := mem_ball_self hr
  refine SmallnessTransfers.exists_bound_of_isCompact (x := (c, σ i c)) hL (fun y hy => ?_)
    (Eventually.and (continuousAt_fst.preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hρ)))) (hσ.eventually_eq_branch i hcr))
  refine hF.smallnessTransfers (connectedComponentIn_subset _ _ hi) ?_
  rw [← connectedComponentIn_eq hi]
  exact hLC hy

/-- **Smallness of the product spreads to every branch.** If the product of `g` over the roots in
the component of `x` is at most `ε` on a small circle about `x.1`, then `‖g‖ ≤ ε ^ κ` on a
given
subset of the component, with `κ > 0` independent of `g` and `ε`. -/
theorem IsSeparableFamily.exists_norm_le_rpow_of_norm_prod_le (hF : IsSeparableFamily Ω F d)
    {x : ℂ × ℂ} (hx : x ∈ rootSpace Ω F) {δ : ℝ} (hδ : 0 < δ) {L : Set (ℂ × ℂ)} (hL : IsCompact L)
    (hLC : L ⊆ connectedComponentIn (rootSpace Ω F) x) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ K ⊆ Ω, IsCompact K ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g → (∀ p ∈ rootSpace Ω F, p.1 ∈ K → ‖g p‖ ≤ 1) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (∀ z ∈ sphere x.1 ρ, ‖∏ w ∈ componentRoots Ω F x z, g (z, w)‖ ≤ ε) →
            ∀ p ∈ L, ‖g p‖ ≤ ε ^ κ := by
  classical
  obtain ⟨r, hr, hrδ, hΩ, σ, hσ⟩ := hF.exists_ball_isRootBranches hx.1 hδ
  set c := x.1 with hc
  set I := Finset.univ.filter fun i => (c, σ i c) ∈ connectedComponentIn (rootSpace Ω F) x with hI
  have hIne : I.Nonempty := by
    obtain ⟨i, hi⟩ := (hσ.isRoot_iff c (mem_ball_self hr) x.2).1 hx.2
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [show (c, σ i c) = x from Prod.ext hc hi]
    exact mem_connectedComponentIn hx
  have := hIne.to_subtype
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r / 64 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρr : closedBall c ρ ⊆ ball c r := closedBall_subset_ball (by linarith)
  have htr (i : I) :=
    hF.exists_norm_le_rpow_of_branch hr hσ (Finset.mem_filter.1 i.property).2 hρ0 hL hLC
  choose K hK hKc κ hκ H using htr
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ κ Finset.univ_nonempty
  have hn : (0 : ℝ) < 3 * Fintype.card I := by
    have := Fintype.card_pos (α := I)
    positivity
  refine ⟨ρ, hρ0, (by linarith : ρ ≤ r).trans hrδ, closedBall c ρ ∪ ⋃ i, K i,
    union_subset ((hρr.trans ball_subset_closedBall).trans hΩ) (iUnion_subset hK),
    (isCompact_closedBall _ _).union (isCompact_iUnion hKc),
    1 / (3 * Fintype.card I) * κ i₀, mul_pos (one_div_pos.2 hn) (hκ _), ?_⟩
  intro g hg hb ε hε hε1 hprod p hp
  have hroot (i : Fin d) (z : ℂ) (hz : z ∈ ball c r) : (z, σ i z) ∈ rootSpace Ω F :=
    ⟨hΩ (ball_subset_closedBall hz), (hσ.isRoot_iff z hz _).2 ⟨i, rfl⟩⟩
  -- One branch of the component is small on the half disk.
  obtain ⟨i, hi⟩ := Complex.exists_forall_norm_le_of_norm_prod_le (ι := I)
    (g := fun i z => g (z, σ i z)) (c := c) (R := ρ) (ε := ε) hρ0 hε
    (fun i => ((hg.comp_differentiableOn (differentiableOn_id.prodMk
      (hσ.differentiableOn i))).analyticOnNhd isOpen_ball).mono hρr)
    (fun i z hz => hb _ (hroot i z (hρr hz)) (Or.inl hz))
    (fun z hz => by
      have hzr : z ∈ ball c r := hρr (sphere_subset_closedBall hz)
      have := hprod z hz
      rw [hσ.componentRoots_eq hF hr hΩ x hzr, Finset.prod_image
        fun i _ j _ h => hσ.injective z hzr h] at this
      rwa [Finset.prod_coe_sort I fun i => g (z, σ i z)])
  have hm1 : ε ^ (1 / (3 * Fintype.card I : ℝ)) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have hsmall := H i g hg (fun q hq hqK => hb q hq (Or.inr (mem_iUnion.2 ⟨i, hqK⟩)))
    _ (Real.rpow_pos_of_pos hε _) hm1 (fun q hq => by
      have hqr : q.1 ∈ ball c r :=
        hρr (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hq.2.1))
      rw [show q = (q.1, σ i q.1) from Prod.ext rfl (hq.2.2 hq.1.2)]
      exact hi q.1 (ball_subset_closedBall hq.2.1)) p ⟨connectedComponentIn_subset _ _ (hLC hp), hp⟩
  refine hsmall.trans ?_
  rw [← Real.rpow_mul hε.le]
  exact Real.rpow_le_rpow_of_exponent_ge hε hε1
    (mul_le_mul_of_nonneg_left (hmin i (Finset.mem_univ _)) (one_div_pos.2 hn).le)

/-- A continuous graph over a punctured disk which lies in the root space lies in one connected
component of it. -/
theorem mem_connectedComponentIn_rootSpace_graph {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : ContinuousOn φ (ball 0 r))
    (hE : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → (z, φ z) ∈ rootSpace Ω F) {z₀ z : ℂ}
    (h₀ : z₀ ∈ ball (0 : ℂ) r) (h₀0 : z₀ ≠ 0) (hz : z ∈ ball (0 : ℂ) r) (hz0 : z ≠ 0) :
    (z, φ z) ∈ connectedComponentIn (rootSpace Ω F) (z₀, φ z₀) := by
  set U : Set ℂ := Complex.exp '' {s | s.re < Real.log r} with hU
  have hmem (w : ℂ) : w ∈ U ↔ w ∈ ball (0 : ℂ) r ∧ w ≠ 0 := by
    rw [mem_ball_zero_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hr).1 hs,
        Complex.exp_ne_zero s⟩
    · rintro ⟨hw, hw0⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log hw0⟩
      rw [mem_ofPred_eq, Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.2 hw0) hw
  have hUp : IsPreconnected U :=
    (convex_halfSpace_re_lt _).isPreconnected.image _ Complex.continuous_exp.continuousOn
  have hpre : IsPreconnected ((fun z => (z, φ z)) '' U) :=
    hUp.image _ (continuousOn_id.prodMk (hφ.mono fun w hw => ((hmem w).1 hw).1))
  refine hpre.subset_connectedComponentIn (x := (z₀, φ z₀))
    ⟨z₀, (hmem _).2 ⟨h₀, h₀0⟩, rfl⟩ ?_ ⟨z, (hmem z).2 ⟨hz, hz0⟩, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hE w ((hmem w).1 hw).1 ((hmem w).1 hw).2

/-- **Schwarz lemma for the product of the branches.** If `‖g‖ ≤ 1` on the root space over the disk
of radius `R`, and `g` vanishes to order `t` along one branch at `0`, then the product of `g` over
the roots in the component is at most `(‖z‖ / R) ^ t`. -/
theorem IsSeparableFamily.norm_prod_componentRoots_le {S : Set ℂ}
    (hF : IsSeparableFamily Sᶜ F d) (hS : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S) (hF0 : ∀ z, F z ≠ 0)
    (x₀ : ℂ × ℂ) {g : ℂ × ℂ → ℂ} (hg : Differentiable ℂ g) {R C : ℝ} {t : ℕ} (hR : 0 < R)
    (hg1 : ∀ x ∈ rootSpace Sᶜ F, x.1 ∈ ball 0 R → ‖g x‖ ≤ 1)
    (h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ w, (z, w) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀ ∧
      ‖g (z, w)‖ ≤ C * ‖z‖ ^ t)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (hzS : z ∉ S) :
    ‖∏ w ∈ componentRoots Sᶜ F x₀ z, g (z, w)‖ ≤ (‖z‖ / R) ^ t := by
  classical
  set N : ℂ → ℂ := fun z => ∏ w ∈ componentRoots Sᶜ F x₀ z, g (z, w) with hN
  have hmem (z w : ℂ) (hw : w ∈ componentRoots Sᶜ F x₀ z) : (z, w) ∈ rootSpace Sᶜ F :=
    connectedComponentIn_subset _ _ (Finset.mem_filter.1 hw).2
  have hN1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : ‖N z‖ ≤ 1 := by
    rw [hN]
    dsimp only
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w hw => hg1 _ (hmem z w hw) hz
  have hScod : Sᶜ ∈ codiscreteWithin (ball (0 : ℂ) R) := by
    refine Filter.codiscreteWithin_mono (subset_univ _) (mem_codiscrete.2 fun x => ?_)
    rw [compl_compl, disjoint_principal_right]
    exact hS x
  obtain ⟨N', hN'd, hN'eqOn⟩ := TauCeti.exists_differentiableOn_eqOn_sdiff_of_bddAbove
    (f := N) (s := ball 0 R) (S := S) isOpen_ball hScod
    ((hF.differentiableOn_prod_componentRoots x₀ hg).mono fun z hz => hz.2)
    (fun z hz => ⟨ball 0 R, isOpen_ball.mem_nhds hz.1,
      1, by rintro _ ⟨w, hw, rfl⟩; exact hN1 w hw.1⟩)
  have hN'eq (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) (hzS : z ∉ S) : N' z = N z := hN'eqOn ⟨hz, hzS⟩
  have hN'1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : ‖N' z‖ ≤ 1 := by
    have hc : ContinuousAt N' z := (hN'd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
    refine le_of_tendsto (hc.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
    filter_upwards [hS z, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with y hy hyR
    rw [hN'eq y hyR hy]
    exact hN1 y hyR
  have hNord : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖N' z‖ ≤ C * ‖z‖ ^ t := by
    filter_upwards [h0, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hR), hS 0] with z hz hzR hzS
    obtain ⟨w, hw, hgw⟩ := hz
    have hwR : w ∈ componentRoots Sᶜ F x₀ z := by
      rw [componentRoots, Finset.mem_filter, Multiset.mem_toFinset, mem_roots (hF0 z)]
      exact ⟨(connectedComponentIn_subset _ _ hw).2, hw⟩
    rw [hN'eq z hzR hzS, hN]
    dsimp only
    rw [norm_prod, ← Finset.mul_prod_erase _ _ hwR]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun v hv => hg1 _ (hmem z v (Finset.mem_of_mem_erase hv)) hzR)).trans hgw
  have h := Complex.norm_le_mul_div_pow_of_le_analyticOrderAt hN'd hN'1
    (Complex.natCast_le_analyticOrderAt_of_norm_le_pow
      (hN'd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))) hNord) hz
  rwa [hN'eq z hz hzS, one_mul, sub_zero] at h

end Polynomial

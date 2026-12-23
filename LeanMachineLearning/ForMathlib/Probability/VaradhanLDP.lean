/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Semicontinuity.Basic
public import LeanMachineLearning.ForMathlib.Algebra.Order.Group.BddAboveImageSub

/-!
# Varadhan's lemma from a large deviation principle on a compact set

Let `(X, μₙ)` be a sequence (or filter) of finite measures concentrated on a nonempty compact
subset `K` of a regular Hausdorff space with `[OpensMeasurableSpace X]`, satisfying a large
deviation principle at speed `aₙ → ∞` with lower semicontinuous rate function `I : X → ℝ`:

* `ProbabilityTheory.LDPUpperBound`: for every closed `F` and every `b < inf_{F ∩ K} I`
  (`∀ x ∈ F ∩ K, b < I x`), eventually `μₙ F ≤ exp (-aₙ b)`.
* `ProbabilityTheory.LDPLowerBound`: for every open `G`, every `x ∈ G ∩ K`, and every `ε > 0`,
  eventually `exp (-aₙ (I x + ε)) ≤ μₙ G`.

Then for every function `ψ : X → ℝ` continuous on `K`,
`aₙ⁻¹ log ∫ exp (aₙ ψ) ∂μₙ → sup_{x ∈ K} (ψ x - I x)` (Varadhan's lemma). In particular,
evaluating at a continuous linear functional `l : E →L[ℝ] ℝ` expresses the limiting cumulant
generating function as the Legendre--Fenchel transform of `I` on `K`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ProbabilityTheory

section Bounds

variable {κ X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- **Large deviation upper bound on `K`** with rate function `I` at speed `a`: a closed set `F`
with `b < I` on `F ∩ K` eventually has measure at most `exp (-(a n * b))`. For the principle on the
whole space, stated with `limsup` of logarithms, see `TauCeti.Probability.HasLDP`. -/
def LDPUpperBound (l : Filter κ) (μ : κ → Measure X) (a : κ → ℝ) (K : Set X) (I : X → ℝ) : Prop :=
  ∀ F : Set X, IsClosed F → ∀ b : ℝ, (∀ x ∈ F ∩ K, b < I x) →
    ∀ᶠ n in l, μ n F ≤ ENNReal.ofReal (Real.exp (-(a n * b)))

/-- **Large deviation lower bound on `K`** with rate function `I` at speed `a`: an open set `G`
eventually has measure at least `exp (-(a n * (I x + ε)))`, for every `x ∈ G ∩ K` and `ε > 0`. -/
def LDPLowerBound (l : Filter κ) (μ : κ → Measure X) (a : κ → ℝ) (K : Set X) (I : X → ℝ) : Prop :=
  ∀ G : Set X, IsOpen G → ∀ x ∈ G ∩ K, ∀ ε > 0,
    ∀ᶠ n in l, ENNReal.ofReal (Real.exp (-(a n * (I x + ε)))) ≤ μ n G

variable {l : Filter κ} {μ : κ → Measure X} {a : κ → ℝ} {K : Set X} {I : X → ℝ}

/-- Unfolding of `LDPUpperBound`. -/
theorem ldpUpperBound_iff : LDPUpperBound l μ a K I ↔
    ∀ F : Set X, IsClosed F → ∀ b : ℝ, (∀ x ∈ F ∩ K, b < I x) →
      ∀ᶠ n in l, μ n F ≤ ENNReal.ofReal (Real.exp (-(a n * b))) :=
  Iff.rfl

/-- Unfolding of `LDPLowerBound`. -/
theorem ldpLowerBound_iff : LDPLowerBound l μ a K I ↔
    ∀ G : Set X, IsOpen G → ∀ x ∈ G ∩ K, ∀ ε > 0,
      ∀ᶠ n in l, ENNReal.ofReal (Real.exp (-(a n * (I x + ε)))) ≤ μ n G :=
  Iff.rfl

end Bounds

section Varadhan

/-- On a nonempty compact set `K`, if `ψ` is continuous on `K` and `I` is lower semicontinuous on
`K`, then `ψ - I` is bounded above on `K`. -/
theorem bddAbove_sub_of_isCompact_continuousOn_lowerSemicontinuousOn
    {X : Type*} [TopologicalSpace X] {K : Set X} {I ψ : X → ℝ}
    (hK : IsCompact K) (hψ : ContinuousOn ψ K) (hI : LowerSemicontinuousOn I K) :
    BddAbove ((fun x => ψ x - I x) '' K) :=
  (hK.image_of_continuousOn hψ).bddAbove.image_sub_of_bddBelow (hI.bddBelow_of_isCompact hK)

variable {κ : Type*} {l : Filter κ}
  {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [RegularSpace X]
  [OpensMeasurableSpace X]
  {μ : κ → Measure X} {a : κ → ℝ} {K : Set X} {I ψ : X → ℝ}

/-- **Varadhan's lemma on a compact set:** if `μₙ` are finite measures concentrated on a nonempty
compact set `K` satisfying the LDP upper bound on closed sets and LDP lower bound on open sets
with lower semicontinuous rate `I` at speed `aₙ → ∞`, then for every `ψ` continuous on `K`,
`aₙ⁻¹ log ∫ exp (aₙ ψ) ∂μₙ → sup_{x ∈ K} (ψ x - I x)`. -/
theorem tendsto_inv_mul_log_integral_exp_of_ldp
    (ha : Tendsto a l atTop) (hK : IsCompact K) (hKne : K.Nonempty)
    (hμ_fin : ∀ᶠ n in l, IsFiniteMeasure (μ n)) (hμK : ∀ᶠ n in l, μ n Kᶜ = 0)
    (hI : LowerSemicontinuousOn I K) (hψ : ContinuousOn ψ K)
    (hupper : LDPUpperBound l μ a K I) (hlower : LDPLowerBound l μ a K I) :
    Tendsto (fun n => (a n)⁻¹ * Real.log (∫ x, Real.exp (a n * ψ x) ∂(μ n))) l
      (𝓝 (sSup ((fun x => ψ x - I x) '' K))) := by
  set S : ℝ := sSup ((fun x => ψ x - I x) '' K) with hS
  change Tendsto (fun n => (a n)⁻¹ * Real.log (∫ x, Real.exp (a n * ψ x) ∂(μ n))) l (𝓝 S)
  have hS_bdd : BddAbove ((fun x => ψ x - I x) '' K) :=
    bddAbove_sub_of_isCompact_continuousOn_lowerSemicontinuousOn hK hψ hI
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hψ_bdd : ∃ C : ℝ, ∀ x ∈ K, ψ x ≤ C := by
    obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hψ).bddAbove
    exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
  obtain ⟨Cψ, hCψ⟩ := hψ_bdd
  have hint_exp : ∀ᶠ n in l, ∀ c : ℝ, Integrable (fun x => Real.exp (c * ψ x)) (μ n) := by
    filter_upwards [hμ_fin, hμK] with n hfin hnK c
    have hae : ∀ᵐ x ∂(μ n), x ∈ K := ae_iff.2 hnK
    have hcont : ContinuousOn (fun x => Real.exp (c * ψ x)) K :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ)
    have hm : AEStronglyMeasurable (fun x => Real.exp (c * ψ x)) ((μ n).restrict K) :=
      hcont.aestronglyMeasurable hK_meas
    have hm' : AEStronglyMeasurable (fun x => Real.exp (c * ψ x)) (μ n) := by
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at hm
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
    refine Integrable.of_bound hm' (max M 0) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · -- Lower bound
    obtain ⟨_, ⟨x, hxK, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup (hKne.image _) hr
    set ε : ℝ := (ψ x - I x - r) / 3 with hε_def
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hψx : ∀ᶠ y in 𝓝[K] x, ψ x - ε < ψ y :=
      (hψ x hxK).eventually (lt_mem_nhds (by linarith : ψ x - ε < ψ x))
    rw [eventually_nhdsWithin_iff] at hψx
    obtain ⟨G, hGK, hG_open, hxG⟩ := mem_nhds_iff.1 hψx
    have hG_meas : MeasurableSet G := hG_open.measurableSet
    have hlow := hlower G hG_open x ⟨hxG, hxK⟩ ε hε
    filter_upwards [hlow, hμ_fin, hμK, hint_exp, ha.eventually (eventually_gt_atTop (0 : ℝ))] with
      n hn hfin hnK h_int ha_pos
    have hG_eq : μ n (G ∩ K) = μ n G := by
      have hdiff : μ n (G \ K) = 0 := measure_mono_null (fun _ hy => hy.2) hnK
      have hsum := measure_inter_add_sdiff (μ := μ n) G hK_meas
      rw [← hsum, hdiff, add_zero]
    have hint_n := h_int (a n)
    have hge : Real.exp (a n * (ψ x - ε)) * (μ n).real (G ∩ K) ≤
        ∫ y, Real.exp (a n * ψ y) ∂(μ n) := by
      calc Real.exp (a n * (ψ x - ε)) * (μ n).real (G ∩ K)
          = ∫ _ in G ∩ K, Real.exp (a n * (ψ x - ε)) ∂(μ n) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in G ∩ K, Real.exp (a n * ψ y) ∂(μ n) := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hint_n.integrableOn (hG_meas.inter hK_meas) fun y hy => ?_
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hGK hy.1 hy.2).le ha_pos.le)
        _ ≤ ∫ y, Real.exp (a n * ψ y) ∂(μ n) :=
            setIntegral_le_integral hint_n (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have hμG_ge : Real.exp (-(a n * (I x + ε))) ≤ (μ n).real (G ∩ K) := by
      rw [Measure.real, hG_eq]
      exact (ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)).2 hn |>.trans_eq'
        (by rw [ENNReal.toReal_ofReal (Real.exp_pos _).le])
    have hprod : Real.exp (a n * (ψ x - I x - 2 * ε)) ≤ ∫ y, Real.exp (a n * ψ y) ∂(μ n) := by
      have h1 : Real.exp (a n * (ψ x - I x - 2 * ε)) =
          Real.exp (a n * (ψ x - ε)) * Real.exp (-(a n * (I x + ε))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hμG_ge (Real.exp_pos _).le).trans hge
    have hlog := Real.log_le_log (Real.exp_pos _) hprod
    rw [Real.log_exp] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 ha_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at hdiv
    dsimp only [ε] at hdiv
    linarith
  · -- Upper bound
    set ε : ℝ := (r - S) / 4 with hε_def
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hcov : ∀ x ∈ K, ∃ F : Set X, IsClosed F ∧ F ∈ 𝓝 x ∧
        (∀ y ∈ F ∩ K, ψ y ≤ ψ x + ε ∧ I x - ε < I y) := by
      intro x hxK
      have h1 : ∀ᶠ y in 𝓝 x, y ∈ K → ψ y ≤ ψ x + ε := by
        have := (hψ x hxK).eventually (gt_mem_nhds (by linarith : ψ x < ψ x + ε))
        rw [eventually_nhdsWithin_iff] at this
        exact this.mono fun y hy hK' => (hy hK').le
      have h2 : ∀ᶠ y in 𝓝 x, y ∈ K → I x - ε < I y := by
        have := hI x hxK (I x - ε) (by linarith)
        rw [eventually_nhdsWithin_iff] at this
        exact this
      obtain ⟨F, ⟨hF_mem, hF_closed⟩, hF_sub⟩ :=
        (closed_nhds_basis x).mem_iff.1 (h1.and h2)
      exact ⟨F, hF_closed, hF_mem, fun y hy => ⟨(hF_sub hy.1).1 hy.2, (hF_sub hy.1).2 hy.2⟩⟩
    choose! F hF_closed hF_mem hF_prop using hcov
    obtain ⟨t, ht_sub, ht_cov⟩ := hK.elim_nhds_subcover_nhdsSet (fun x hx => by
      exact interior_mem_nhds.2 (hF_mem x hx))
    have ht_cov' : K ⊆ ⋃ x ∈ t, F x :=
      (subset_of_mem_nhdsSet ht_cov).trans (iUnion₂_mono fun x _ => interior_subset)
    have ht_ne : t.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      obtain ⟨x₀, hx₀⟩ := hKne
      have := ht_cov' hx₀
      simp [hmt] at this
    have hup_all : ∀ᶠ n in l, ∀ x ∈ t,
        μ n (F x) ≤ ENNReal.ofReal (Real.exp (-(a n * (I x - ε)))) :=
      (Finset.eventually_all (I := t)).2 fun x hx =>
        hupper (F x) (hF_closed x (ht_sub x hx)) (I x - ε)
          fun y hy => (hF_prop x (ht_sub x hx) y hy).2
    have hlog_card : Tendsto (fun n => (a n)⁻¹ * Real.log (t.card : ℝ)) l (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp ha).mul_const (Real.log (t.card : ℝ))
    obtain ⟨mψ, hmψ⟩ := (hK.image_of_continuousOn hψ).bddBelow
    obtain ⟨x₀, hx₀K⟩ := hKne
    have hlow_univ := hlower Set.univ isOpen_univ x₀ ⟨Set.mem_univ _, hx₀K⟩ 1 one_pos
    filter_upwards [hup_all, hμ_fin, hμK, hint_exp, ha.eventually (eventually_gt_atTop (0 : ℝ)),
      hlog_card.eventually (gt_mem_nhds hε), hlow_univ] with
      n hn hfin hnK h_int ha_pos hcard_small hμ_univ
    have hint_n := h_int (a n)
    have hle_sum : ∫ y, Real.exp (a n * ψ y) ∂(μ n) ≤
        ∑ x ∈ t, Real.exp (a n * (ψ x + ε)) * (μ n).real (F x) := by
      have hae : ∀ᵐ y ∂(μ n), y ∈ K := ae_iff.2 hnK
      have hsum_int : Integrable (fun y => ∑ x ∈ t, Set.indicator (F x)
          (fun _ => Real.exp (a n * (ψ x + ε))) y) (μ n) :=
        integrable_finsetSum t fun x hx =>
          (integrable_const _).indicator (hF_closed x (ht_sub x hx)).measurableSet
      calc ∫ y, Real.exp (a n * ψ y) ∂(μ n)
          ≤ ∫ y, ∑ x ∈ t, Set.indicator (F x) (fun _ => Real.exp (a n * (ψ x + ε))) y ∂(μ n) := by
            refine integral_mono_ae hint_n hsum_int ?_
            filter_upwards [hae] with y hyK
            have hy_mem := ht_cov' hyK
            simp only [Set.mem_iUnion, exists_prop] at hy_mem
            obtain ⟨x, hxt, hyF⟩ := hy_mem
            have hle_x : Real.exp (a n * ψ y) ≤
                Set.indicator (F x) (fun _ => Real.exp (a n * (ψ x + ε))) y := by
              rw [Set.indicator_of_mem hyF]
              exact Real.exp_le_exp.2
                (mul_le_mul_of_nonneg_left (hF_prop x (ht_sub x hxt) y ⟨hyF, hyK⟩).1 ha_pos.le)
            exact hle_x.trans (Finset.single_le_sum
              (f := fun x => Set.indicator (F x) (fun _ => Real.exp (a n * (ψ x + ε))) y)
              (fun x _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) hxt)
        _ = ∑ x ∈ t, ∫ y, Set.indicator (F x) (fun _ => Real.exp (a n * (ψ x + ε))) y ∂(μ n) :=
            integral_finsetSum t fun x hx =>
              (integrable_const _).indicator (hF_closed x (ht_sub x hx)).measurableSet
        _ = ∑ x ∈ t, Real.exp (a n * (ψ x + ε)) * (μ n).real (F x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [integral_indicator (hF_closed x (ht_sub x hx)).measurableSet, setIntegral_const,
              smul_eq_mul, mul_comm]
    have hle_card : ∫ y, Real.exp (a n * ψ y) ∂(μ n) ≤
        (t.card : ℝ) * Real.exp (a n * (S + 2 * ε)) := by
      refine hle_sum.trans ?_
      have hterm : ∀ x ∈ t, Real.exp (a n * (ψ x + ε)) * (μ n).real (F x) ≤
          Real.exp (a n * (S + 2 * ε)) := fun x hx => by
        have hμ_le : (μ n).real (F x) ≤ Real.exp (-(a n * (I x - ε))) := by
          rw [Measure.real]
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).2 (hn x hx) |>.trans_eq
            (ENNReal.toReal_ofReal (Real.exp_pos _).le)
        have hS_ge : ψ x - I x ≤ S := le_csSup hS_bdd ⟨x, ht_sub x hx, rfl⟩
        calc Real.exp (a n * (ψ x + ε)) * (μ n).real (F x)
            ≤ Real.exp (a n * (ψ x + ε)) * Real.exp (-(a n * (I x - ε))) :=
              mul_le_mul_of_nonneg_left hμ_le (Real.exp_pos _).le
          _ = Real.exp (a n * (ψ x - I x + 2 * ε)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (a n * (S + 2 * ε)) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) ha_pos.le)
      calc ∑ x ∈ t, Real.exp (a n * (ψ x + ε)) * (μ n).real (F x)
          ≤ ∑ _x ∈ t, Real.exp (a n * (S + 2 * ε)) := Finset.sum_le_sum hterm
        _ = (t.card : ℝ) * Real.exp (a n * (S + 2 * ε)) := by simp
    have hμK_pos : 0 < (μ n).real K := by
      have hK_eq : μ n K = μ n Set.univ := by
        have hdiff : μ n (Set.univ \ K) = 0 := measure_mono_null (fun _ hy => hy.2) hnK
        have hsum := measure_inter_add_sdiff (μ := μ n) Set.univ hK_meas
        rw [Set.univ_inter] at hsum
        rw [← hsum, hdiff, add_zero]
      rw [Measure.real, hK_eq]
      exact ENNReal.toReal_pos (lt_of_lt_of_le (by simp [Real.exp_pos]) hμ_univ).ne'
        (measure_ne_top _ _)
    have hpos_int : 0 < ∫ y, Real.exp (a n * ψ y) ∂(μ n) := by
      have h1 : Real.exp (a n * mψ) * (μ n).real K ≤ ∫ y, Real.exp (a n * ψ y) ∂(μ n) := by
        calc Real.exp (a n * mψ) * (μ n).real K
            = ∫ _ in K, Real.exp (a n * mψ) ∂(μ n) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in K, Real.exp (a n * ψ y) ∂(μ n) :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_n.integrableOn
                hK_meas fun y hy => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                  (hmψ ⟨y, hy, rfl⟩) ha_pos.le)
          _ ≤ ∫ y, Real.exp (a n * ψ y) ∂(μ n) :=
              setIntegral_le_integral hint_n (ae_of_all _ fun _ => (Real.exp_pos _).le)
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hμK_pos) h1
    have hlog := Real.log_le_log hpos_int hle_card
    have hcard_pos : (0 : ℝ) < t.card := Nat.cast_pos.2 ht_ne.card_pos
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 ha_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at hdiv
    dsimp only [ε] at hdiv hcard_small
    linarith

end Varadhan

end ProbabilityTheory

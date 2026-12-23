/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Semicontinuity.Basic
public import LeanMachineLearning.ForMathlib.Algebra.Order.Group.BddAboveImageSub
public import TauCeti.Probability.LargeDeviations.Varadhan
public import TauCeti.Data.EReal.Operations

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

The proof reduces to Tau Ceti's `HasLDP.laplacePrinciple`. Tau Ceti's principles have a
nonnegative rate on the whole space, so we restrict to the subtype `K` and replace `I` by `I - m`,
where `m` is a lower bound of `I` on `K`, and `μₙ` by `exp (aₙ m) • μₙ`
(`ProbabilityTheory.hasLDP_comap_of_ldpBounds`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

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
  {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  {μ : κ → Measure X} {a : κ → ℝ} {K : Set X} {I ψ : X → ℝ}

/-- `ν ≤ exp (-(a c))` gives `a⁻¹ log ν ≤ -c` in `EReal`, and likewise for `≥`. -/
private lemma inv_mul_coe_neg_mul {a c : ℝ} (ha : a ≠ 0) :
    ((a⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (-(a * c)))) =
      ((-c : ℝ) : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul, mul_neg,
    inv_mul_cancel_left₀ ha]

/-- The mass of a subset of `K` under the shifted, restricted measure. -/
private lemma smul_comap_apply (hK : IsCompact K) (ν : Measure X) (b : ℝ) (s : Set K) :
    (ENNReal.ofReal (Real.exp b) • ν.comap ((↑) : K → X)) s =
      ENNReal.ofReal (Real.exp b) * ν ((↑) '' s) := by
  rw [smul_apply, (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet).comap_apply,
    smul_eq_mul]

private lemma ofReal_exp_mul_ofReal_exp_neg (a c m : ℝ) : ENNReal.ofReal (Real.exp (a * m)) *
    ENNReal.ofReal (Real.exp (-(a * (c + m)))) = ENNReal.ofReal (Real.exp (-(a * c))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private lemma coe_ofReal_sub_of_le {m t : ℝ} (h : m ≤ t) :
    ((ENNReal.ofReal (t - m) : ℝ≥0∞) : EReal) = ((t - m : ℝ) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.2 h)]

/-- The lower bound of `hasLDP_comap_of_ldpBounds`. -/
private lemma neg_iInf_le_liminf_of_ldpLowerBound (hK : IsCompact K) (hμK : ∀ᶠ n in l, μ n Kᶜ = 0)
    {m : ℝ} (hm : ∀ x ∈ K, m ≤ I x) (hlower : LDPLowerBound l μ a K I) {ε : κ → ℝ≥0}
    (hpos : ∀ᶠ n in l, 0 < a n ∧ (ε n : ℝ) = (a n)⁻¹) {G : Set K} (hG : IsOpen G) :
    -((⨅ x ∈ G, ENNReal.ofReal (I x - m) : ℝ≥0∞) : EReal) ≤
      liminf (fun n => ((ε n : ℝ) : EReal) * ENNReal.log
        ((ENNReal.ofReal (Real.exp (a n * m)) • (μ n).comap ((↑) : K → X)) G)) l := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hG
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  refine le_iInf fun x => ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hx => ?_
  rw [EReal.neg_le, coe_ofReal_sub_of_le (hm x x.property), ← EReal.coe_neg]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => le_liminf_of_le (by isBoundedDefault) ?_
  have hz' : z < -(I x - m) := EReal.coe_lt_coe_iff.1 hz
  filter_upwards [hlower U hU x ⟨hx, x.property⟩ (-(I x - m) - z) (by linarith), hμK, hpos] with
    n hn hnK ⟨ha, hεn⟩
  have hmass : μ n U ≤ μ n ((↑) '' (((↑) : K → X) ⁻¹' U)) := by
    rw [Subtype.image_preimage_coe, Set.inter_comm, measure_inter_conull hnK]
  have hge : ENNReal.ofReal (Real.exp (-(a n * -z))) ≤
      ENNReal.ofReal (Real.exp (a n * m)) * μ n ((↑) '' (((↑) : K → X) ⁻¹' U)) := by
    rw [← ofReal_exp_mul_ofReal_exp_neg]
    refine mul_le_mul_right (le_trans (le_of_eq ?_) (hn.trans hmass)) _
    congr 3
    ring
  rw [smul_comap_apply hK, hεn, ← neg_neg z, ← inv_mul_coe_neg_mul ha.ne']
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hge)
    (EReal.coe_nonneg.2 (inv_nonneg.2 ha.le))

/-- The upper bound of `hasLDP_comap_of_ldpBounds`. -/
private lemma limsup_le_neg_iInf_of_ldpUpperBound (hK : IsCompact K) {m : ℝ}
    (hm : ∀ x ∈ K, m ≤ I x) (hupper : LDPUpperBound l μ a K I) {ε : κ → ℝ≥0}
    (hpos : ∀ᶠ n in l, 0 < a n ∧ (ε n : ℝ) = (a n)⁻¹) {F : Set K} (hF : IsClosed F) :
    limsup (fun n => ((ε n : ℝ) : EReal) * ENNReal.log
        ((ENNReal.ofReal (Real.exp (a n * m)) • (μ n).comap ((↑) : K → X)) F)) l ≤
      -((⨅ x ∈ F, ENNReal.ofReal (I x - m) : ℝ≥0∞) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => limsup_le_of_le (by isBoundedDefault) ?_
  have hbelow (x : K) (hx : x ∈ F) : -z + m < I x := by
    have h : ((-z : ℝ) : EReal) < ((I x - m : ℝ) : EReal) := by
      rw [← coe_ofReal_sub_of_le (hm x x.property), EReal.coe_neg]
      refine (EReal.neg_lt_comm.1 hz).trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
      exact iInf₂_le x hx
    linarith [EReal.coe_lt_coe_iff.1 h]
  filter_upwards [hupper ((↑) '' F) (hK.isClosed.isClosedMap_subtypeVal F hF) (-z + m)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy.1
      exact hbelow x hx), hpos] with n hn ⟨ha, hεn⟩
  have hle := mul_le_mul_right hn (ENNReal.ofReal (Real.exp (a n * m)))
  rw [ofReal_exp_mul_ofReal_exp_neg] at hle
  rw [smul_comap_apply hK, hεn]
  refine (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle)
    (EReal.coe_nonneg.2 (inv_nonneg.2 ha.le))).trans_eq ?_
  rw [inv_mul_coe_neg_mul ha.ne', neg_neg]

/-- **The bounds on a compact set as a Tau Ceti large deviation principle:** restricted to the
subtype `K`, the measures `exp (a n * m) • μ n` satisfy the principle with the nonnegative rate
`I - m` at inverse speed `a⁻¹`. -/
theorem hasLDP_comap_of_ldpBounds (hK : IsCompact K) (hμK : ∀ᶠ n in l, μ n Kᶜ = 0)
    (hI : LowerSemicontinuousOn I K) {m : ℝ} (hm : ∀ x ∈ K, m ≤ I x)
    (hupper : LDPUpperBound l μ a K I) (hlower : LDPLowerBound l μ a K I)
    {ε : κ → ℝ≥0} (hε : ∀ᶠ n in l, 0 < ε n) (hεa : ∀ᶠ n in l, (ε n : ℝ) = (a n)⁻¹) :
    TauCeti.Probability.HasLDP l ε
      (fun n => ENNReal.ofReal (Real.exp (a n * m)) • (μ n).comap ((↑) : K → X))
      (fun x => ENNReal.ofReal (I x - m)) := by
  have hpos : ∀ᶠ n in l, 0 < a n ∧ (ε n : ℝ) = (a n)⁻¹ := by
    filter_upwards [hε, hεa] with n h0 ha
    exact ⟨inv_pos.1 (ha ▸ NNReal.coe_pos.2 h0), ha⟩
  exact ⟨(ENNReal.continuous_ofReal.comp (continuous_sub_right m)).comp_lowerSemicontinuous
      (lowerSemicontinuous_restrict_iff.2 hI)
      fun _ _ h => ENNReal.ofReal_le_ofReal (sub_le_sub_right h m),
    fun _ hG => neg_iInf_le_liminf_of_ldpLowerBound hK hμK hm hlower hpos hG,
    fun _ hF => limsup_le_neg_iInf_of_ldpUpperBound hK hm hupper hpos hF⟩

private lemma integrable_exp_mul_of_isCompact {ν : Measure X} [IsFiniteMeasure ν]
    (hK : IsCompact K) (hνK : ν Kᶜ = 0) (hψ : ContinuousOn ψ K) (c : ℝ) :
    Integrable (fun x => Real.exp (c * ψ x)) ν := by
  have hae : ∀ᵐ x ∂ν, x ∈ K := ae_iff.2 hνK
  have hcont : ContinuousOn (fun x => Real.exp (c * ψ x)) K :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ)
  have hm := hcont.aestronglyMeasurable (μ := ν) hK.isClosed.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hm
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
  refine Integrable.of_bound hm M ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hM ⟨x, hx, rfl⟩

/-- The exponential moment of the shifted, restricted measure in terms of that of `μ`. -/
private lemma lintegral_smul_comap_exp {ν : Measure X} [IsFiniteMeasure ν] (hK : IsCompact K)
    (hνK : ν Kᶜ = 0) (hψ : ContinuousOn ψ K) (c b : ℝ) :
    ∫⁻ x : K, ENNReal.ofReal (Real.exp (c * ψ x)) ∂(ENNReal.ofReal (Real.exp b) • ν.comap (↑)) =
      ENNReal.ofReal (Real.exp b * ∫ x, Real.exp (c * ψ x) ∂ν) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hae : ∀ᵐ x ∂ν, x ∈ K := ae_iff.2 hνK
  have hint := integrable_exp_mul_of_isCompact hK hνK hψ c
  rw [lintegral_smul_measure, lintegral_subtype_comap hKm
    (fun x => ENNReal.ofReal (Real.exp (c * ψ x))), Measure.restrict_eq_self_of_ae_mem hae,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
    smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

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
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hKne.to_subtype
  obtain ⟨m, hm⟩ := hI.bddBelow_of_isCompact hK
  have hm' : ∀ x ∈ K, m ≤ I x := fun x hx => hm ⟨x, hx, rfl⟩
  obtain ⟨ε, hε0, hεpos, hεa⟩ := TauCeti.Probability.exists_inverseSpeed_of_tendsto_atTop ha
  have hlp := (hasLDP_comap_of_ldpBounds hK hμK hI hm' hupper hlower hεpos
    hεa).laplacePrinciple hε0
  set f : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨K.domRestrict ψ, hψ.domRestrict⟩
  have hf (x : K) : f x = ψ x := rfl
  have h := hlp.tendsto f
  simp only [hf] at h
  have hsup : (⨆ x : K, ((ψ x : ℝ) : EReal) - ((ENNReal.ofReal (I x - m) : ℝ≥0∞) : EReal)) =
      ((sSup ((fun x => ψ x - I x) '' K) + m : ℝ) : EReal) := by
    have hbdd : BddAbove (Set.range fun x : K => ψ x - I x) := by
      simpa only [Set.image_eq_range] using
        bddAbove_sub_of_isCompact_continuousOn_lowerSemicontinuousOn hK hψ hI
    have hterm (x : K) : ((ψ x : ℝ) : EReal) - ((ENNReal.ofReal (I x - m) : ℝ≥0∞) : EReal) =
        ((ψ x - I x + m : ℝ) : EReal) := by
      rw [coe_ofReal_sub_of_le (hm' x x.property), ← EReal.coe_sub]
      congr 1
      ring
    rw [iSup_congr hterm, sSup_image']
    change _ = (((OrderIso.addRight m) (⨆ x : K, (ψ x - I x)) : ℝ) : EReal)
    rw [(OrderIso.addRight m).map_ciSup hbdd]
    refine (EReal.coe_strictMono.monotone.map_ciSup_of_continuousAt
      continuous_coe_real_ereal.continuousAt ?_).symm
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M + m, Set.forall_mem_range.2 fun x => add_le_add_left (hM ⟨x, rfl⟩) m⟩
  have hlim : Tendsto (fun n => (a n)⁻¹ * Real.log (∫ x, Real.exp (a n * ψ x) ∂(μ n)) + m) l
      (𝓝 (sSup ((fun x => ψ x - I x) '' K) + m)) := by
    refine EReal.tendsto_coe.1 ((h.congr' ?_).trans_eq (congrArg 𝓝 hsup))
    obtain ⟨x₀, hx₀⟩ := hKne
    filter_upwards [hμ_fin, hμK, hεpos, hεa,
      hlower Set.univ isOpen_univ x₀ ⟨trivial, hx₀⟩ 1 one_pos] with n hfin hnK h0 hεn hmass
    have han : 0 < a n := inv_pos.1 (hεn ▸ NNReal.coe_pos.2 h0)
    have : NeZero (μ n) := ⟨fun h0 => by
      simp [h0, (Real.exp_pos _).not_ge] at hmass⟩
    have hJ : 0 < ∫ x, Real.exp (a n * ψ x) ∂(μ n) :=
      integral_exp_pos (integrable_exp_mul_of_isCompact hK hnK hψ _)
    simp only [div_eq_inv_mul, hεn, inv_inv]
    rw [lintegral_smul_comap_exp hK hnK hψ, ENNReal.log_ofReal_of_pos (mul_pos (Real.exp_pos _) hJ),
      Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp, ← EReal.coe_mul, mul_add,
      inv_mul_cancel_left₀ han.ne', add_comm]
  simpa using hlim.sub_const m

end Varadhan

end ProbabilityTheory

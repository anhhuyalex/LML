/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.LogSum
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Parisi.CascadeParisiLaw

/-!
# Theorem 2.9 for the Ruelle probability cascade

From the distributional identity: `E log ∑_α v_α exp X_r(Ω_α) = X_0`, where `v_α` are the normalized
cascade weights. Integrability of `log S_r`, `S_r = ∑_α w_α`, comes from
`S_{r+1} =_d c ∑ uₙ` (Theorem 2.6 applied to the subtree totals).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The root-level law of the unmarked partition sum: `S_{r+1} =_d c ∑ uₙ` for
`c = (E (S_r)^{ζ₀})^{1/ζ₀}`, where `∑ uₙ` is the total mass of the root's Poisson process. -/
theorem identDistrib_cascadeMarkedSum_succ_root {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℕ) (ζ : ℕ → ℝ) (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ) (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
    (rate : (p : ℕ) → ℕ → ℝ≥0)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)))
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ))
    (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) (hDm : ∀ v, Measurable (D v))
    (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (g : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) → ℝ≥0∞) (hg : Measurable g)
    (hg0 : ∀ᵐ x ∂𝔡 (r + 1), g x ≠ 0) (hgf : ∀ᵐ x ∂𝔡 (r + 1), g x ≠ ∞)
    (hgm : ∫⁻ x, g x ^ ζ r ∂𝔡 (r + 1) < ∞) :
    ∃ c : ℝ, 0 < c ∧ IdentDistrib (fun ω => cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) g
      (fun v => D v ω))
      (fun ω => ENNReal.ofReal c * ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
        (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l))) P P := by
  have h𝔡p : ∀ p, IsProbabilityMeasure (𝔡 p) := fun p => by rw [h𝔡 p]; infer_instance
  obtain ⟨hfin, hpos, hmom⟩ := ae_cascadeMarkedSum_lt_top_ne_zero_and_lintegral_rpow_lt_top r ζ hζ0
    hζ1 hmono nu rate hmu ρ 𝔡 h𝔡 D hDm hD hDlaw g hg hg0 hgf hgm
  have hF := measurable_cascadeMarkedSum r (X := fun _ : Fin r → Ξ => (0 : ℝ)) measurable_const hg
  -- the ranked atoms of the root, marked by the totals of the subtrees
  have hlaw := hasLaw_cascadeRoot_subtreeMap D hDm hD 𝔡 hDlaw measurable_fst hF
  rw [h𝔡 0, Measure.map_fst_prod, measure_univ, one_smul] at hlaw
  have hprob := (Measure.isProbabilityMeasure_map_iff (μ := Measure.infinitePi
    fun v : Σ p : ℕ, Fin p → ℕ => 𝔡 (v.1 + 1)) hF.aemeasurable).2 inferInstance
  have hτ := (ae_map_iff (p := fun t => 0 < t.toReal) hF.aemeasurable
    (measurableSet_lt measurable_const ENNReal.measurable_toReal)).2 <| by
      filter_upwards [hfin, hpos] with s h1 h2 using ENNReal.toReal_pos h2 h1.ne
  have hmom' : ∫⁻ t, ENNReal.ofReal t.toReal ^ ζ 0 ∂(Measure.infinitePi
      fun v : Σ p : ℕ, Fin p → ℕ => 𝔡 (v.1 + 1)).map
        (fun d => cascadeMarkedSum r (fun _ => (0 : ℝ)) g d) < ∞ := by
    refine (lintegral_mono fun t => ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le
      (hζ0 0).le).trans_lt ?_
    rwa [lintegral_map (by fun_prop) hF]
  have hid := identDistrib_ranked_marked_sum (hζ0 0) (hζ1 0) (hmu 0) hlaw
    ENNReal.measurable_toReal hτ hmom'
  refine ⟨_, Real.rpow_pos_of_pos (ENNReal.toReal_pos (lintegral_ofReal_rpow_pos
    ENNReal.measurable_toReal.aemeasurable hτ (ζ 0)).ne' hmom'.ne) _,
    (IdentDistrib.of_ae_eq ((measurable_cascadeMarkedSum (r + 1) measurable_const hg).comp
      (measurable_pi_iff.2 hDm)).aemeasurable ?_).trans hid⟩
  have hfinP : ∀ᵐ ω ∂P, ∀ n, cascadeMarkedSum r (fun _ => (0 : ℝ)) g
      (fun v => D ⟨v.1 + 1, Fin.cons n v.2⟩ ω) < ∞ := ae_all_iff.2 fun n => by
    have h := hasLaw_cascadeSubtreeData D hDm hD 𝔡 hDlaw n
    exact ae_of_ae_map h.aemeasurable (by rw [h.map_eq]; exact hfin)
  filter_upwards [hfinP] with ω hω
  rw [Function.comp_apply, cascadeMarkedSum_succ]
  simp only [ENNReal.ofReal_toReal (hω _).ne]

/-- Integrability of the logarithm and almost sure positivity and finiteness of the unmarked
partition sum at depth `r + 1`. -/
theorem integrable_log_cascadeMarkedSum_succ_and_ae_pos_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℕ) (ζ : ℕ → ℝ) (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ) (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
    (rate : (p : ℕ) → ℕ → ℝ≥0)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)))
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ))
    (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) (hDm : ∀ v, Measurable (D v))
    (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (g : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) → ℝ≥0∞) (hg : Measurable g)
    (hg0 : ∀ᵐ x ∂𝔡 (r + 1), g x ≠ 0) (hgf : ∀ᵐ x ∂𝔡 (r + 1), g x ≠ ∞)
    (hgm : ∫⁻ x, g x ^ ζ r ∂𝔡 (r + 1) < ∞) :
    Integrable (fun ω => Real.log (cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) g
      (fun v => D v ω)).toReal) P ∧
    (∀ᵐ ω ∂P, 0 < cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) g (fun v => D v ω)) ∧
    (∀ᵐ ω ∂P, cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) g (fun v => D v ω) < ∞) := by
  obtain ⟨c, hc, hid⟩ := identDistrib_cascadeMarkedSum_succ_root r ζ hζ0 hζ1 hmono nu rate hmu ρ
    𝔡 h𝔡 D hDm hD hDlaw g hg hg0 hgf hgm
  have h𝔡p : ∀ p, IsProbabilityMeasure (𝔡 p) := fun p => by rw [h𝔡 p]; infer_instance
  obtain ⟨hB, hBlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi_prod
    (h𝔡 0 ▸ hDlaw ⟨0, fun i => i.elim0⟩)
  have hlogU := integrable_log_lintegral_of_blocks (M := fun ω =>
      poissonCountingMeasure (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
        (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l))
    (nu 0) (rate 0) (hζ0 0) (hζ1 0) hB hBlaw (hmu 0) fun _ => rfl
  simp only [← tsum_nthLargestAtom_poissonCountingMeasure] at hlogU
  have hUpos : ∀ᵐ ω ∂P, 0 < ∑' n, nthLargestAtom n (poissonCountingMeasure
      (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
      (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l)) ∧ ∑' n, nthLargestAtom n
      (poissonCountingMeasure (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
      (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l)) < ∞ := by
    have h := ae_poissonDirichletWeight (M := fun ω =>
        poissonCountingMeasure (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
          (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l))
      (nu 0) (rate 0) (hζ0 0) (hζ1 0) hB hBlaw (hmu 0) fun _ => rfl
    filter_upwards [h] with ω hω
    exact ⟨lt_of_lt_of_le (hω.1 0) (le_tsum (f := fun n => nthLargestAtom n
      (poissonCountingMeasure (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
        (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l))) 0), hω.2.1⟩
  have hlogm : Measurable fun x : ℝ≥0∞ => Real.log x.toReal :=
    Real.measurable_log.comp ENNReal.measurable_toReal
  have hlogC : Integrable (fun ω => Real.log (ENNReal.ofReal c * ∑' n, nthLargestAtom n
      (poissonCountingMeasure (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
        (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l))).toReal) P := by
    refine ((integrable_const (Real.log c)).add hlogU).congr ?_
    filter_upwards [hUpos] with ω hω
    simp only [Pi.add_apply]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, Real.log_mul hc.ne']
    exact (ENNReal.toReal_pos hω.1.ne' hω.2.ne).ne'
  have hint := (hid.comp hlogm).integrable_iff.2 hlogC
  have hCpos : ∀ᵐ ω ∂P, 0 < ENNReal.ofReal c * ∑' n, nthLargestAtom n (poissonCountingMeasure
      (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
      (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l)) := by
    filter_upwards [hUpos] with ω hω
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' hω.1.ne'
  have hCfin : ∀ᵐ ω ∂P, ENNReal.ofReal c * ∑' n, nthLargestAtom n (poissonCountingMeasure
      (fun k => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).1)
      (fun k l => ((D ⟨0, fun i => i.elim0⟩ ω).1 k).2 l)) < ∞ := by
    filter_upwards [hUpos] with ω hω
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω.2
  refine ⟨hint, ?_, ?_⟩
  · exact hid.symm.ae_snd (p := fun x => 0 < x) (measurableSet_lt measurable_const measurable_id)
      hCpos
  · exact hid.symm.ae_snd (p := fun x => x < ∞) (measurableSet_lt measurable_id measurable_const)
      hCfin

/-- **Theorem 2.9 (Panchenko) for the Ruelle probability cascade.** Let `X_r` be a measurable
function of the labels along a path, and let `X_l` for `l < r` satisfy the Parisi recursion
`E exp (ζ_l X_{l+1}) = exp (ζ_l X_l)`. Then
`X₀ = E log ∑_α v_α exp X_r(Ω_α)`, where `v_α = w_α / ∑_β w_β` are the normalized cascade weights
(the ratio is written as a quotient of the two partition sums). Depth `r + 1 ≥ 1`. -/
theorem integral_log_cascade_ratio_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℕ) (ζ : ℕ → ℝ) (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ) (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
    (rate : (p : ℕ) → ℕ → ℝ≥0)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)))
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ))
    (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) (hDm : ∀ v, Measurable (D v))
    (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (Xf : (l : ℕ) → (Fin l → Ξ) → ℝ) (hXm : ∀ l, Measurable (Xf l))
    (hXint : ∀ l, l < r + 1 → ∀ θ : Fin l → Ξ,
      Integrable (fun ξ => Real.exp (ζ l * Xf (l + 1) (Fin.snoc θ ξ))) ρ)
    (hXrec : ∀ l, l < r + 1 → ∀ θ : Fin l → Ξ,
      ∫ ξ, Real.exp (ζ l * Xf (l + 1) (Fin.snoc θ ξ)) ∂ρ = Real.exp (ζ l * Xf l θ)) :
    ∫ ω, Real.log ((cascadeMarkedSum (r + 1) (Xf (r + 1)) (fun _ => 1) (fun v => D v ω) /
      cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1) (fun v => D v ω)).toReal) ∂P =
      Xf 0 fun i => i.elim0 := by
  have h𝔡p : ∀ p, IsProbabilityMeasure (𝔡 p) := fun p => by rw [h𝔡 p]; infer_instance
  have hg0 : ∀ᵐ x ∂𝔡 (r + 1), (fun _ : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) => (1 : ℝ≥0∞)) x ≠ 0 :=
    Filter.Eventually.of_forall fun _ => one_ne_zero
  have hgf : ∀ᵐ x ∂𝔡 (r + 1), (fun _ : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) => (1 : ℝ≥0∞)) x ≠ ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.one_ne_top
  have hgm : ∫⁻ x, (fun _ : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) => (1 : ℝ≥0∞)) x ^ ζ r ∂𝔡 (r + 1) < ∞ := by
    simp
  have hdistr := identDistrib_cascadeMarkedSum_parisi (Ξ := Ξ) (P := P) (r + 1) ζ hζ0 hζ1 hmono
    nu rate hmu ρ 𝔡 h𝔡 D hDm hD hDlaw (fun _ => 1) measurable_const hg0 hgf
    (fun k hk => by have : k = r := by omega
                    subst this; exact hgm) Xf hXm hXint hXrec
  obtain ⟨hlogS, hSpos, hSfin⟩ := integrable_log_cascadeMarkedSum_succ_and_ae_pos_lt_top r ζ hζ0 hζ1
    hmono nu rate hmu ρ 𝔡 h𝔡 D hDm hD hDlaw (fun _ => 1) measurable_const hg0 hgf hgm
  have hlogm : Measurable fun x : ℝ≥0∞ => Real.log x.toReal :=
    Real.measurable_log.comp ENNReal.measurable_toReal
  set X₀ := Xf 0 fun i => i.elim0 with hX₀
  -- the logarithm of the scaled sum
  have hlogY : Integrable (fun ω => Real.log (ENNReal.ofReal (Real.exp X₀) *
      cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1) (fun v => D v ω)).toReal) P := by
    refine ((integrable_const X₀).add hlogS).congr ?_
    filter_upwards [hSpos, hSfin] with ω h1 h2
    simp only [Pi.add_apply]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos h1.ne' h2.ne).ne', Real.log_exp]
  have hint := (hdistr.comp hlogm).integrable_iff.2 hlogY
  have hSXpos : ∀ᵐ ω ∂P, 0 < cascadeMarkedSum (r + 1) (Xf (r + 1)) (fun _ => 1)
      (fun v => D v ω) := by
    refine hdistr.symm.ae_snd (p := fun x => 0 < x) (measurableSet_lt measurable_const
      measurable_id) ?_
    filter_upwards [hSpos] with ω h1
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h1.ne'
  have hSXfin : ∀ᵐ ω ∂P, cascadeMarkedSum (r + 1) (Xf (r + 1)) (fun _ => 1)
      (fun v => D v ω) < ∞ := by
    refine hdistr.symm.ae_snd (p := fun x => x < ∞) (measurableSet_lt measurable_id
      measurable_const) ?_
    filter_upwards [hSfin] with ω h1
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1
  have hint_eq := (hdistr.comp hlogm).integral_eq
  have hintY : ∫ ω, Real.log (ENNReal.ofReal (Real.exp X₀) *
      cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1) (fun v => D v ω)).toReal ∂P =
      X₀ + ∫ ω, Real.log (cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1)
        (fun v => D v ω)).toReal ∂P := by
    have hae : (fun ω => Real.log (ENNReal.ofReal (Real.exp X₀) *
        cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1) (fun v => D v ω)).toReal) =ᵐ[P]
        fun ω => X₀ + Real.log (cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1)
          (fun v => D v ω)).toReal := by
      filter_upwards [hSpos, hSfin] with ω h1 h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos h1.ne' h2.ne).ne', Real.log_exp]
    rw [integral_congr_ae hae, integral_add (integrable_const _) hlogS, integral_const]
    simp
  have hae : (fun ω => Real.log ((cascadeMarkedSum (r + 1) (Xf (r + 1)) (fun _ => 1)
      (fun v => D v ω) / cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1)
        (fun v => D v ω)).toReal)) =ᵐ[P] fun ω =>
      Real.log (cascadeMarkedSum (r + 1) (Xf (r + 1)) (fun _ => 1) (fun v => D v ω)).toReal -
      Real.log (cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1)
        (fun v => D v ω)).toReal := by
    filter_upwards [hSpos, hSfin, hSXpos, hSXfin] with ω h1 h2 h3 h4
    rw [ENNReal.toReal_div, Real.log_div (ENNReal.toReal_pos h3.ne' h4.ne).ne'
      (ENNReal.toReal_pos h1.ne' h2.ne).ne']
  have hint' : Integrable (fun ω => Real.log (cascadeMarkedSum (r + 1) (Xf (r + 1))
      (fun _ => 1) (fun v => D v ω)).toReal) P := hint
  have hint_eq' : ∫ ω, Real.log (cascadeMarkedSum (r + 1) (Xf (r + 1)) (fun _ => 1)
      (fun v => D v ω)).toReal ∂P = ∫ ω, Real.log (ENNReal.ofReal (Real.exp X₀) *
      cascadeMarkedSum (r + 1) (fun _ => (0 : ℝ)) (fun _ => 1) (fun v => D v ω)).toReal ∂P :=
    hint_eq
  rw [integral_congr_ae hae, integral_sub hint' hlogS, hint_eq', hintY]
  ring

end SpinGlasses

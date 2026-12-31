/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NormMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapFluctuation
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedTransfer
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Probability.Moments.ConditionalTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# Overlap moments under the smoothed Gibbs measure (Talagrand, Proposition 4.5.10)

Talagrand, *Spin Glasses*, Section 4.5, Proposition 4.5.10, (4.154)–(4.155). The moments of
`U_{1,1} = ∑_{j ≠ k₀} z_j²` and of the coordinates `z_j`, centered at their means, are of order
`√(K k / N)^k` under the smoothed Gibbs measure `Ḡ`, as they are under the restricted law `G*`
(Propositions 4.5.4–4.5.5).

* `integral_integral_pivot_array_sub_pow_le_of_transfer`: the scheme of the proof for any
  measurable `g` and any probability measures that depend on the sign array. The moments under `G*`
  and the transfer (4.146) give the moments under `Ḡ`
  (`MeasureTheory.integral_integral_sub_pow_le_of_transfer`); the moments of order `4 j`
  under `Ḡ` that the transfer needs come from Lemma 4.5.9.
* The centers `E ⟨g⟩*` are bounded uniformly (`MeasureTheory.norm_integral_tilted_restrict_le`).
* `exists_const_integral_smoothedGibbs_overlap_sub_pow_le`: (4.154) and (4.155).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- **The scheme of Proposition 4.5.10.** Let `ν b` be probability measures on any measurable space,
indexed by the sign arrays, and take the pivot pattern array `ζ`. For random measures `G ω`, a
measurable `g` and a center `a` with `|a| ≤ A`, assume
* the transfer (4.146) from `G` to `ν ζ` with constant `D ≥ 1`,
* the moments `E ⟨(g - a)^(2j)⟩_G ≤ √(K j / N)^j` for every `j ≥ 1`, and
* the crude moments `E ⟨(g - a)^(4j)⟩_ν ≤ (1536 (c₀ + |a|))^(4j)` for `j ≤ N`.
Then for `1 ≤ k ≤ N`, `E ⟨(g - E ⟨g⟩_ν)^(2k)⟩_ν ≤ √(64 (K + (1536 (c₀ + A))⁴ D³) k / N)^k`. The
smoothed Gibbs measure `Ḡ` and its square `Ḡ ⊗ Ḡ` are the two examples. -/
theorem integral_integral_pivot_array_sub_pow_le_of_transfer {Ω ι κ F : Type*} [Fintype ι]
    [Finite κ] [MeasurableSpace Ω] [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hζ : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    (ν : (ι × κ → ℤˣ) → Measure F) [∀ b, IsProbabilityMeasure (ν b)] (G : Ω → Measure F)
    {g : F → ℝ} (hgm : Measurable g) {a A c₀ K D : ℝ} (hc₀ : 0 ≤ c₀) (ha : |a| ≤ A)
    (hint : ∀ b n, Integrable (fun z => (g z - a) ^ n) (ν b)) (hK : 0 ≤ K) (hD : 1 ≤ D)
    (hmom : ∀ j ≤ Fintype.card ι, ∫ ω, ∫ z, (g z - a) ^ (4 * j) ∂ν (fun p => ζ p ω) ∂P ≤
      (1536 * (c₀ + |a|)) ^ (4 * j))
    (htrans : ∀ f : F → ℝ, (∀ z, 0 ≤ f z) → (∀ ω, MemLp f 2 (ν fun p => ζ p ω)) →
      ∫ ω, ∫ z, f z ∂ν (fun p => ζ p ω) ∂P ≤ ∫ ω, ∫ z, f z ∂G ω ∂P +
        D * Real.exp (-(Fintype.card ι / D)) * √(∫ ω, ∫ z, f z ^ 2 ∂ν (fun p => ζ p ω) ∂P))
    (hstar : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂G ω ∂P ≤ √(K * j / Fintype.card ι) ^ j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂ν (fun p => ζ p ω') ∂P) ^ (2 * k)
        ∂ν (fun p => ζ p ω) ∂P ≤
      √(64 * (K + (1536 * (c₀ + A)) ^ 4 * D ^ 3) * k / Fintype.card ι) ^ k := by
  have hN : 0 < Fintype.card ι := by omega
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv hζ
  have hsq : ∀ j (z : F), ((g z - a) ^ (2 * j)) ^ 2 = (g z - a) ^ (4 * j) :=
    fun j z => by rw [← pow_mul]; ring_nf
  refine integral_integral_sub_pow_le_of_transfer (b := 1536 * (c₀ + A)) _ G hK hD
    (Nat.cast_pos.2 hN) hk (fun ω => hgm.aestronglyMeasurable) (fun ω j _ => hint _ (2 * j))
    (fun j _ => hfin fun b => ∫ z, (g z - a) ^ (2 * j) ∂ν b) (hfin fun b => ∫ z, g z ∂ν b)
    (fun j hj _ => hstar j hj) (fun j _ _ => ?_) (fun j _ hjk => ?_)
  · refine htrans _ (fun z => (even_two_mul j).pow_nonneg _) fun ω => ?_
    refine (memLp_two_iff_integrable_sq
      ((hgm.sub_const a).pow_const (2 * j)).aestronglyMeasurable).2 ?_
    simpa only [hsq] using hint _ (4 * j)
  · simp only [hsq]
    refine (hmom j (hjk.trans hkN)).trans ?_
    rw [← pow_mul, ← pow_mul, show 2 * (j * 2) = 4 * j by ring]
    gcongr

/-- The scheme for the smoothed Gibbs measure and one function `g` of quadratic growth. -/
private theorem integral_integral_smoothedGibbs_sub_pow_le_of_transfer {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hζ : IsPivotSignArray k₀ ζ P)
    (hMN : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ℝ)
    {G : Ω → Measure (EuclideanSpace ℝ κ)} {g : EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g)
    (hg : ∀ z, |g z| ≤ 1 * (1 + ‖z‖ ^ 2)) {a K D : ℝ} (ha : |a| ≤ 5) (hK : 0 ≤ K) (hD : 1 ≤ D)
    (htrans : ∀ f : EuclideanSpace ℝ κ → ℝ, (∀ z, 0 ≤ f z) →
      (∀ ω, MemLp f 2 (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω])) →
      ∫ ω, ∫ z, f z ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω] ∂P ≤
        ∫ ω, ∫ z, f z ∂G ω ∂P + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, f z ^ 2 ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω] ∂P))
    (hstar : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂G ω ∂P ≤ √(K * j / Fintype.card ι) ^ j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω'] ∂P) ^
        (2 * k) ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω] ∂P ≤
      √(64 * (K + (1536 * (1 + 5)) ^ 4 * D ^ 3) * k / Fintype.card ι) ^ k :=
  have : Nonempty κ := ⟨k₀⟩
  integral_integral_pivot_array_sub_pow_le_of_transfer k₀ hζ.apply_pivot
    hζ.aemeasurable (fun b => hopfieldSmoothedGibbs β (fun _ => h)
      fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) G hgm zero_le_one
    ha (fun _ n => integrable_sub_pow_hopfieldSmoothedGibbs _ (one_pos.trans_le hβ) hN _
      hgm hg _ n)
    hK hD (fun _ hi => (integral_integral_sub_pow_hopfieldSmoothedGibbs_le k₀ hN hζ hMN
      ContinuousLinearMap.norm_id_le hβ _ hgm hg _ hi).2) htrans hstar hk hkN

/-- **Talagrand, Proposition 4.5.10 (4.154)–(4.155).** There is `L ≥ 1` such that for `β > 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following property. Let
the pivot column `k₀` be `1` and the other pattern entries independent uniform signs (measurable),
`N ≥ 1` and `M ≤ m⁴ N / (L β)`, and let `Ḡ` be the smoothed Gibbs measure. For `1 ≤ k ≤ N`,
`E ⟨(U_{1,1} - E ⟨U_{1,1}⟩⁻)^(2k)⟩⁻ ≤ √(K k / N)^k` with `U_{1,1}(z) = ∑_{j ≠ k₀} z_j²` (4.154),
and `E ⟨(z_j - E ⟨z_j⟩⁻)^(2k)⟩⁻ ≤ √(K k / N)^k` for every coordinate `j` (4.155). -/
theorem exists_const_integral_smoothedGibbs_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ∫ ω, ∫ z, (∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 -
          ∫ ω', ∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2
            ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω'] ∂P) ^ (2 * k)
          ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω] ∂P ≤ √(K * k / Fintype.card ι) ^ k
              ∧
      ∀ j : κ, ∫ ω, ∫ z, (z j -
          ∫ ω', ∫ z, z j ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω'] ∂P) ^ (2 * k)
          ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω] ∂P ≤ √(K * k / Fintype.card ι) ^ k
              := by
  obtain ⟨L₀, hL₀, htr⟩ := exists_const_integral_smoothedGibbs_le_integral_restricted_add.{u, v, w}
  obtain ⟨L₁, hL₁, hU⟩ := exists_const_integral_tiltedMean_offPivotSq_sub_pow_le.{w, u, v}
  obtain ⟨L₂, hL₂, hZ⟩ := exists_const_integral_tiltedMean_coord_sub_pow_le.{w, u, v}
  set L₃ : ℝ := max L₁ L₂ with hL₃
  have hL : 1 ≤ L₀ * L₃ ^ 2 :=
    one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ (hL₁.trans (le_max_left _ _)))
  refine ⟨L₀ * L₃ ^ 2, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, hU⟩ := hU β hβ h m hh.le hm hroot
  obtain ⟨K₂, hK₂, hZ⟩ := hZ β hβ h m hh.le hm hroot
  obtain ⟨D₁, hD₁, htr₁⟩ := htr hL₁ hβ.le hh hm hroot
  obtain ⟨D₂, hD₂, htr₂⟩ := htr hL₂ hβ.le hh hm hroot
  refine ⟨max (64 * (K₁ + (1536 * (1 + 5)) ^ 4 * D₁ ^ 3))
    (64 * (K₂ + (1536 * (1 + 5)) ^ 4 * D₂ ^ 3)), lt_max_of_lt_left (by positivity), ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload k hk hkN
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hMN : Fintype.card κ ≤ Fintype.card ι := Nat.cast_le.1
    (le_of_hopfield_load hL hβ.le hm.le hm1.le (Nat.cast_nonneg _) hload)
  -- the loads needed by Propositions 4.5.4–4.5.5 and by (4.146)
  obtain ⟨hl₁, hl₁'⟩ := hopfield_load_of_sq hL₀ le_rfl hL₁ (le_max_left _ _) (one_pos.trans hβ)
    (Nat.cast_nonneg _) hload
  have htr₁ := htr₁ k₀ hζ hN hl₁' zero_le_one le_rfl rfl
  obtain ⟨hl₂, hl₂'⟩ := hopfield_load_of_sq hL₀ le_rfl hL₂ (le_max_right _ _) (one_pos.trans hβ)
    (Nat.cast_nonneg _) hload
  have htr₂ := htr₂ k₀ hζ hN hl₂' zero_le_one le_rfl rfl
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply,
    localizedGibbs_def] at htr₁ htr₂
  -- the bound `1 + ‖z‖²` is at most `5` on the balls of (4.125)
  have hB (L : ℝ) (hL : 1 ≤ L) (g : EuclideanSpace ℝ κ → ℝ) (hg : ∀ z, |g z| ≤ 1 * (1 + ‖z‖ ^ 2)) :
      ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖g z‖ ≤ 5 := fun z hz =>
    (hg z).trans (by nlinarith only [norm_nonneg z,
      norm_le_two_of_mem_hopfieldBall hL hβ.le hm.le hm1.le hz])
  have hg1 : ∀ z : EuclideanSpace ℝ κ, |∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2| ≤
      1 * (1 + ‖z‖ ^ 2) := fun z =>
    (abs_sum_filter_ne_sq_le_norm_sq k₀ z).trans (by linarith)
  have hg2 (j : κ) (z : EuclideanSpace ℝ κ) : |z j| ≤ 1 * (1 + ‖z‖ ^ 2) :=
    (abs_apply_le_one_add_norm_sq j z).trans_eq (one_mul _).symm
  refine ⟨?_, fun j => ?_⟩ -- (4.154) and (4.155), from Propositions 4.5.4 and 4.5.5
  · exact (integral_integral_smoothedGibbs_sub_pow_le_of_transfer k₀ hN hζ hMN hβ.le h
      (Continuous.measurable (by fun_prop)) hg1
      (norm_integral_integral_tilted_restrict_le measurableSet_closedBall _ (by norm_num)
        (hB L₁ hL₁ _ hg1)) hK₁.le hD₁ (fun f hf0 => htr₁ _ fun _ => hf0)
      (fun j hj => (hU Ω P ι κ k₀ ζ hN hζ hl₁ j hj).2) hk hkN).trans
      (by gcongr; exact le_max_left _ _)
  · exact (integral_integral_smoothedGibbs_sub_pow_le_of_transfer k₀ hN hζ hMN hβ.le h
      (Continuous.measurable (by fun_prop)) (hg2 j)
      (norm_integral_integral_tilted_restrict_le measurableSet_closedBall _ (by norm_num)
        (hB L₂ hL₂ _ (hg2 j))) hK₂.le hD₂ (fun f hf0 => htr₂ _ fun _ => hf0)
      (fun i hi => (hZ Ω P ι κ k₀ ζ hN hζ hl₂ j i hi).2) hk hkN).trans
      (by gcongr; exact le_max_right _ _)

end SpinGlasses

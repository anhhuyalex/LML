/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NormMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapFluctuation
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedTransfer

/-!
# Overlap moments under the smoothed Gibbs measure (Talagrand, Proposition 4.5.10)

Talagrand, *Spin Glasses*, Section 4.5, Proposition 4.5.10, (4.154)–(4.155). The moments of
`U_{1,1} = ∑_{j ≠ k₀} z_j²` and of the coordinates `z_j`, centered at their means, are of order
`√(K k / N)^k` under the smoothed Gibbs measure `Ḡ`, as they are under the restricted law `G*`
(Propositions 4.5.4–4.5.5).

* `integral_integral_smoothedGibbs_sub_pow_le_of_transfer`: the scheme of the proof for any
  measurable `g` of quadratic growth. The moments under `G*` and the transfer (4.146) give the
  moments under `Ḡ` (`MeasureTheory.integral_integral_sub_pow_le_of_transfer`); the moments of order
  `4 j` under `Ḡ` that the transfer needs come from Lemma 4.5.9.
* `norm_integral_tilted_restrict_le`: a mean under a tilt of a restriction to `B` is bounded by the
  supremum on `B`, so the centers `E ⟨g⟩*` are bounded uniformly.
* `exists_const_integral_smoothedGibbs_overlap_sub_pow_le`: (4.154) and (4.155).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- **A mean under a tilted restriction is bounded by the supremum on the set.** If `‖g‖ ≤ C` on a
measurable set `B`, for `g` with values in any normed space, then `‖∫ g d(μ|_B)^ψ‖ ≤ C` for every
tilt `ψ`. -/
theorem norm_integral_tilted_restrict_le {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    {B : Set E} (hB : MeasurableSet B) (ψ : E → ℝ) {g : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ B, ‖g z‖ ≤ C) : ‖∫ z, g z ∂(μ.restrict B).tilted ψ‖ ≤ C := by
  have hae : ∀ᵐ z ∂(μ.restrict B).tilted ψ, ‖g z‖ ≤ C :=
    (tilted_absolutelyContinuous _ _).ae_le ((ae_restrict_mem hB).mono fun z hz => hg z hz)
  refine (norm_integral_le_of_norm_le_const hae).trans (mul_le_of_le_one_right hC ?_)
  rcases eq_zero_or_isProbabilityMeasure ((μ.restrict B).tilted ψ) with h0 | h1
  · simp [h0]
  · simp

/-- **An averaged mean under tilted restrictions is bounded by the supremum on the set.** If
`‖g‖ ≤ C` on a measurable set `B`, then `‖E ∫ g d(μ|_B)^{ψ_ω}‖ ≤ C` for all random tilts `ψ_ω`. -/
theorem norm_integral_integral_tilted_restrict_le {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure E} {B : Set E} (hB : MeasurableSet B) (ψ : Ω → E → ℝ)
    {g : E → F} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ z ∈ B, ‖g z‖ ≤ C) :
    ‖∫ ω, ∫ z, g z ∂(μ.restrict B).tilted (ψ ω) ∂P‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω =>
    norm_integral_tilted_restrict_le hB (ψ ω) hC hg)).trans_eq (by simp)

/-- **The scheme of Proposition 4.5.10.** For the pivot pattern array, `M ≤ N`, `β ≥ 1`, random
measures `G ω` (the restricted law `G*`), a measurable `g` with `|g z| ≤ c₀ (1 + ‖z‖²)` and a
center `a` with `|a| ≤ A`, assume
* the transfer (4.146) from `G` to the smoothed Gibbs measure `Ḡ` with constant `D ≥ 1`, and
* the moments `E ⟨(g - a)^(2j)⟩* ≤ √(K j / N)^j` for every `j ≥ 1` (Propositions 4.5.4–4.5.5).
Then for `1 ≤ k ≤ N`, `E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻ ≤ √(64 (K + (1536 (c₀ + A))⁴ D³) k / N)^k`. -/
theorem integral_integral_smoothedGibbs_sub_pow_le_of_transfer {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    (G : Ω → Measure (EuclideanSpace ℝ κ)) {g : EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g)
    {c₀ : ℝ} (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) {a A : ℝ} (ha : |a| ≤ A)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 1 ≤ D)
    (htrans : ∀ f : EuclideanSpace ℝ κ → ℝ, (∀ z, 0 ≤ f z) →
      (∀ ω, MemLp f 2 (hopfieldSmoothedGibbs β h
        patternRows[ζ, ω])) →
      ∫ ω, ∫ z, f z ∂hopfieldSmoothedGibbs β h
        patternRows[ζ, ω] ∂P ≤
        ∫ ω, ∫ z, f z ∂G ω ∂P + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, f z ^ 2 ∂hopfieldSmoothedGibbs β h
            patternRows[ζ, ω] ∂P))
    (hstar : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂G ω ∂P ≤ √(K * j / Fintype.card ι) ^ j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂hopfieldSmoothedGibbs β h
        patternRows[ζ, ω'] ∂P) ^
        (2 * k) ∂hopfieldSmoothedGibbs β h
        patternRows[ζ, ω] ∂P ≤
      √(64 * (K + (1536 * (c₀ + A)) ^ 4 * D ^ 3) * k / Fintype.card ι) ^ k := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  have hc₀ : 0 ≤ c₀ := by simpa using (abs_nonneg _).trans (hg 0)
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hint : ∀ ω n, Integrable (fun z => (g z - a) ^ n) (hopfieldSmoothedGibbs β h
      patternRows[ζ, ω]) :=
    fun ω n => integrable_sub_pow_hopfieldSmoothedGibbs _ hβ0 hN h hgm hg a n
  have hsq : ∀ j (z : EuclideanSpace ℝ κ), ((g z - a) ^ (2 * j)) ^ 2 = (g z - a) ^ (4 * j) :=
    fun j z => by rw [← pow_mul]; ring_nf
  refine integral_integral_sub_pow_le_of_transfer (b := 1536 * (c₀ + A)) _ G hK hD hNpos hk
    (fun ω => hgm.aestronglyMeasurable) (fun ω j _ => hint ω (2 * j))
    (fun j _ => integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun b =>
      ∫ z, (g z - a) ^ (2 * j) ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)))
    (integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun b =>
      ∫ z, g z ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)))
    (fun j hj _ => hstar j hj) (fun j _ _ => ?_) (fun j _ hjk => ?_)
  · refine htrans _ (fun z => (even_two_mul j).pow_nonneg _) fun ω => ?_
    refine (memLp_two_iff_integrable_sq
      ((hgm.sub_const a).pow_const (2 * j)).aestronglyMeasurable).2 ?_
    simpa only [hsq] using hint ω (4 * j)
  · simp only [hsq]
    refine (integral_integral_sub_pow_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw hM hβ h hgm
      hg a (hjk.trans hkN)).2.trans ?_
    rw [← pow_mul, ← pow_mul, show 2 * (j * 2) = 4 * j by ring]
    gcongr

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
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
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
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload k hk hkN
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hMN : Fintype.card κ ≤ Fintype.card ι := Nat.cast_le.1
    (le_of_hopfield_load hL hβ.le hm.le hm1.le (Nat.cast_nonneg _) hload)
  -- the loads needed by Propositions 4.5.4–4.5.5 and by (4.146)
  obtain ⟨hl₁, hl₁'⟩ := hopfield_load_of_sq hL₀ le_rfl hL₁ (le_max_left _ _) (one_pos.trans hβ)
    (Nat.cast_nonneg _) hload
  obtain ⟨hl₂, hl₂'⟩ := hopfield_load_of_sq hL₀ le_rfl hL₂ (le_max_right _ _) (one_pos.trans hβ)
    (Nat.cast_nonneg _) hload
  -- the bound `1 + ‖z‖²` is at most `5` on the balls of (4.125)
  have hB (L : ℝ) (hL : 1 ≤ L) (g : EuclideanSpace ℝ κ → ℝ) (hg : ∀ z, |g z| ≤ 1 * (1 + ‖z‖ ^ 2)) :
      ∀ z ∈ hopfieldBall[L, β, m; k₀], ‖g z‖ ≤ 5 := fun z hz => by
    have := norm_le_two_of_mem_hopfieldBall hL hβ.le hm.le hm1.le hz
    exact (hg z).trans (by nlinarith [norm_nonneg z])
  have hg1 : ∀ z : EuclideanSpace ℝ κ, |∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2| ≤
      1 * (1 + ‖z‖ ^ 2) := fun z =>
    (abs_sum_filter_ne_sq_le_norm_sq k₀ z).trans (by linarith)
  have hg2 (j : κ) (z : EuclideanSpace ℝ κ) : |z j| ≤ 1 * (1 + ‖z‖ ^ 2) :=
    (abs_apply_le_one_add_norm_sq j z).trans_eq (one_mul _).symm
  refine ⟨?_, fun j => ?_⟩
  · -- (4.154), from Proposition 4.5.4
    refine (integral_integral_smoothedGibbs_sub_pow_le_of_transfer k₀ hN hpiv hind hlaw hMN hβ.le
      (fun _ => h) _ (Continuous.measurable (by fun_prop)) hg1
      (norm_integral_integral_tilted_restrict_le measurableSet_closedBall _ (by norm_num)
        (hB L₁ hL₁ _ hg1)) hK₁.le hD₁ (fun f hf0 => htr₁ k₀ hpiv hind hlaw hN hl₁' _ fun _ => hf0)
      (fun j hj => (hU Ω P ι κ k₀ ζ hN hpiv hind hlaw hl₁ j hj).2) hk hkN).trans ?_
    gcongr
    exact le_max_left _ _
  · -- (4.155), from Proposition 4.5.5
    refine (integral_integral_smoothedGibbs_sub_pow_le_of_transfer k₀ hN hpiv hind hlaw hMN hβ.le
      (fun _ => h) _ (Continuous.measurable (by fun_prop)) (hg2 j)
      (norm_integral_integral_tilted_restrict_le measurableSet_closedBall _ (by norm_num)
        (hB L₂ hL₂ _ (hg2 j))) hK₂.le hD₂ (fun f hf0 => htr₂ k₀ hpiv hind hlaw hN hl₂' _ fun _ =>
            hf0)
      (fun i hi => (hZ Ω P ι κ k₀ ζ hN hpiv hind hlaw hl₂ j i hi).2) hk hkN).trans ?_
    gcongr
    exact le_max_right _ _

end SpinGlasses

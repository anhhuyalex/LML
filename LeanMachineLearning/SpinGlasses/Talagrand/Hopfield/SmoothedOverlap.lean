/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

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
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)))) →
      ∫ ω, ∫ z, f z ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P ≤
        ∫ ω, ∫ z, f z ∂G ω ∂P + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, f z ^ 2 ∂hopfieldSmoothedGibbs β h
            (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P))
    (hstar : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂G ω ∂P ≤ √(K * j / Fintype.card ι) ^ j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P) ^
        (2 * k) ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P ≤
      √(64 * (K + (1536 * (c₀ + A)) ^ 4 * D ^ 3) * k / Fintype.card ι) ^ k := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  have hc₀ : 0 ≤ c₀ := by simpa using (abs_nonneg _).trans (hg 0)
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hint : ∀ ω n, Integrable (fun z => (g z - a) ^ n) (hopfieldSmoothedGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) :=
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
      let G : Ω → Measure (EuclideanSpace ℝ κ) := fun ω => hopfieldSmoothedGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
      ∫ ω, ∫ z, (∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 -
          ∫ ω', ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2 ∂G ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤
        √(K * k / Fintype.card ι) ^ k ∧
      ∀ j : κ, ∫ ω, ∫ z, (z j - ∫ ω', ∫ y, y j ∂G ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L₀, hL₀, htr⟩ := exists_const_integral_smoothedGibbs_le_integral_restricted_add.{u, v, w}
  obtain ⟨L₁, hL₁, hU⟩ := exists_const_integral_tiltedMean_offPivotSq_sub_pow_le.{w, u, v}
  obtain ⟨L₂, hL₂, hZ⟩ := exists_const_integral_tiltedMean_coord_sub_pow_le.{w, u, v}
  set L₃ : ℝ := max L₁ L₂ with hL₃
  have hL₃1 : 1 ≤ L₃ := hL₁.trans (le_max_left _ _)
  refine ⟨L₀ * L₃ ^ 3, one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL₃1),
    fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, hU'⟩ := hU β hβ h m hh.le hm hroot
  obtain ⟨K₂, hK₂, hZ'⟩ := hZ β hβ h m hh.le hm hroot
  obtain ⟨D₁, hD₁, htr₁⟩ := htr hL₁ hβ.le hh hm hroot
  obtain ⟨D₂, hD₂, htr₂⟩ := htr hL₂ hβ.le hh hm hroot
  set K : ℝ := max (64 * (K₁ + (1536 * (1 + 5)) ^ 4 * D₁ ^ 3))
    (64 * (K₂ + (1536 * (1 + 5)) ^ 4 * D₂ ^ 3)) with hK
  refine ⟨K, lt_max_of_lt_left (by positivity), ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload k hk hkN G
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hm4 : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1.le
  -- the loads needed by Propositions 4.5.4–4.5.5 and by (4.146)
  have hload_le : ∀ L' : ℝ, 0 < L' → L' ≤ L₀ * L₃ ^ 3 →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L' * β) * Fintype.card ι := fun L' hL' hle =>
    hload.trans (by gcongr)
  have hL₁₃ : L₁ ≤ L₃ := le_max_left _ _
  have hL₂₃ : L₂ ≤ L₃ := le_max_right _ _
  have hcube : ∀ L', 1 ≤ L' → L' ≤ L₃ → L' ≤ L₀ * L₃ ^ 3 ∧ L₀ * L' ^ 2 ≤ L₀ * L₃ ^ 3 :=
    fun L' h1 h2 => by
      have h3 : L₃ ≤ L₃ ^ 3 := le_self_pow₀ hL₃1 (by norm_num)
      constructor
      · nlinarith
      · gcongr; exact (pow_le_pow_left₀ (by linarith) h2 2).trans (pow_le_pow_right₀ hL₃1
          (by norm_num))
  have hloadT : ∀ L', 1 ≤ L' → L' ≤ L₃ →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L' ^ 2 * β) := fun L' h1 h2 => by
    exact (hload_le (L₀ * L' ^ 2) (by positivity) (hcube L' h1 h2).2).trans_eq (by ring)
  have hMN : Fintype.card κ ≤ Fintype.card ι := by
    have : (Fintype.card κ : ℝ) ≤ Fintype.card ι := hload.trans (by
      calc m ^ 4 / (L₀ * L₃ ^ 3 * β) * Fintype.card ι ≤ 1 * Fintype.card ι := by
            gcongr
            rw [div_le_one (by positivity)]
            nlinarith [one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL₃1 (n := 3))]
        _ = Fintype.card ι := one_mul _)
    exact_mod_cast this
  -- the balls of (4.125) lie in `closedBall 0 2`
  have hBsub : ∀ L', 1 ≤ L' →
      ∀ z ∈ closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L' * Real.sqrt β)),
      ‖z‖ ≤ 2 := fun L' hL' z hz => by
    have h1 := closedBall_smul_single_subset_closedBall_zero k₀ m (m / (L' * Real.sqrt β)) hz
    rw [mem_closedBall_zero_iff, abs_of_pos hm] at h1
    have h2 : m / (L' * Real.sqrt β) ≤ m := div_le_self hm.le
      (one_le_mul_of_one_le_of_one_le hL' (Real.one_le_sqrt.2 hβ.le))
    linarith
  -- a mean of a function bounded by `5` on the ball is bounded by `5`
  have hcenter : ∀ L', 1 ≤ L' → ∀ g : EuclideanSpace ℝ κ → ℝ,
      (∀ z, ‖z‖ ≤ 2 → |g z| ≤ 5) →
      |∫ ω', ∫ z, g z ∂(volume.restrict
        (closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L' * Real.sqrt β)))).tilted
        (fun z => ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun l =>
          ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2) ∂P| ≤ 5 := fun L' hL' g hg => by
    have hb : ∀ ω', ‖∫ z, g z ∂(volume.restrict
        (closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L' * Real.sqrt β)))).tilted
        (fun z => ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun l =>
          ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2)‖ ≤ 5 := fun ω' => by
      exact norm_integral_tilted_restrict_le measurableSet_closedBall _ (by norm_num)
        fun z hz => (Real.norm_eq_abs _).trans_le (hg z (hBsub L' hL' z hz))
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hb)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
    exact this
  have hgrow : ∀ z : EuclideanSpace ℝ κ, ‖z‖ ≤ 1 * (1 + ‖z‖ ^ 2) := fun z => by
    linarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  refine ⟨?_, fun j => ?_⟩
  · -- (4.154), from Proposition 4.5.4
    have hl := hload_le L₁ (by linarith) (hcube L₁ hL₁ hL₁₃).1
    refine (integral_integral_smoothedGibbs_sub_pow_le_of_transfer k₀ hN hpiv hind hlaw hMN
      hβ.le (fun _ => h) _ (g := fun z => ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2)
      (Continuous.measurable (by fun_prop)) (c₀ := 1) (fun z => ?_) (A := 5)
      (hcenter L₁ hL₁ _ fun z hz => ?_)
      hK₁.le hD₁ (fun f hf0 hf2 => htr₁ k₀ hpiv hind hlaw hN (hloadT L₁ hL₁ hL₁₃)
        (fun _ => f) (fun _ => hf0) hf2)
      (fun j hj => by
        have hUj := hU' Ω P ι κ k₀ ζ hN hpiv hind hlaw hl j hj
        dsimp only at hUj
        exact hUj.2) hk hkN).trans ?_
    · rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact (sum_filter_ne_sq_le_norm_sq k₀ z).trans (by linarith [norm_nonneg z])
    · rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact (sum_filter_ne_sq_le_norm_sq k₀ z).trans (by nlinarith [norm_nonneg z])
    · gcongr; exact le_max_left _ _
  · -- (4.155), from Proposition 4.5.5
    have hl := hload_le L₂ (by linarith) (hcube L₂ hL₂ hL₂₃).1
    refine (integral_integral_smoothedGibbs_sub_pow_le_of_transfer k₀ hN hpiv hind hlaw hMN
      hβ.le (fun _ => h) _ (g := fun z => z j) (Continuous.measurable (by fun_prop))
      (c₀ := 1)
      (fun z => (PiLp.norm_apply_le z j).trans (hgrow z)) (A := 5)
      (hcenter L₂ hL₂ _ fun z hz => ((PiLp.norm_apply_le z j).trans hz).trans (by norm_num))
      hK₂.le hD₂ (fun f hf0 hf2 => htr₂ k₀ hpiv hind hlaw hN (hloadT L₂ hL₂ hL₂₃)
        (fun _ => f) (fun _ => hf0) hf2)
      (fun i hi => by
        have hZj := hZ' Ω P ι κ k₀ ζ hN hpiv hind hlaw hl j i hi
        dsimp only at hZj
        exact hZj.2) hk hkN).trans ?_
    gcongr; exact le_max_right _ _

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.TwoReplicaOverlap

/-!
# Two replicas under the smoothed Gibbs measure (Talagrand (4.156))

Talagrand, *Spin Glasses*, Section 4.5, Proposition 4.5.10, (4.156). For two replicas the
average `⟨·⟩⁻` is the product `Ḡ ⊗ Ḡ`, and the overlap is `U_{1,2}(z¹, z²) = ∑_{j ≠ k₀} z¹_j z²_j`.

* `integral_tilted_restrict_replicaProj_eq_integral_prod`: the two-replica law of Proposition 4.5.6,
  written on `EuclideanSpace ℝ (Fin 2 × κ)`, is the product `G* ⊗ G*` (through the volume-preserving
  `EuclideanSpace.finTwoProdMeasurableEquiv`).
* `integral_integral_smoothedGibbs_prod_sub_pow_le_of_transfer`: the scheme of Proposition 4.5.10
  for `Ḡ ⊗ Ḡ`. With the sup norm on pairs, `|U_{1,2}(z¹, z²)| ≤ ‖z¹‖ ‖z²‖ ≤ ‖(z¹, z²)‖²` has
  quadratic growth, so the crude moments come from Lemma 4.5.9 through
  `integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le`.
* `exists_const_integral_smoothedGibbs_prod_overlap_sub_pow_le`: (4.156), from Proposition 4.5.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- The two replicas of a point of `EuclideanSpace ℝ (Fin 2 × κ)`. -/
theorem finTwoProdMeasurableEquiv_eq_replicaProj {κ : Type*} (z : EuclideanSpace ℝ (Fin 2 × κ)) :
    EuclideanSpace.finTwoProdMeasurableEquiv κ z = (replicaProj 0 z, replicaProj 1 z) := by
  rw [EuclideanSpace.finTwoProdMeasurableEquiv_apply]
  rfl

/-- **The two-replica law is the product of the one-replica laws.** For a measurable set `B` and
any `ψ`, the law on `{z | ∀ r, replicaProj r z ∈ B}` with density proportional to
`exp (ψ(z¹) + ψ(z²))` (the two-replica law of Proposition 4.5.6) has the integrals of the product
`G* ⊗ G*`, where `G* = (volume|_B)^ψ`. -/
theorem integral_tilted_restrict_replicaProj_eq_integral_prod {κ : Type*} [Fintype κ]
    {B : Set (EuclideanSpace ℝ κ)} (hB : MeasurableSet B) {ψ : EuclideanSpace ℝ κ → ℝ}
    (Φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ) :
    ∫ z, Φ (replicaProj 0 z, replicaProj 1 z) ∂(volume.restrict
      {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B}).tilted
        (fun z => ψ (replicaProj 0 z) + ψ (replicaProj 1 z)) =
      ∫ p, Φ p ∂((volume.restrict B).tilted ψ).prod ((volume.restrict B).tilted ψ) := by
  set e := EuclideanSpace.finTwoProdMeasurableEquiv κ
  have he : MeasurePreserving e volume (volume.prod volume) :=
    EuclideanSpace.volume_preserving_finTwoProdMeasurableEquiv κ
  have hpre : e ⁻¹' (B ×ˢ B) = {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B} := by
    ext z
    simp only [mem_preimage, finTwoProdMeasurableEquiv_eq_replicaProj, e, mem_prod,
      mem_ofPred_eq, Fin.forall_fin_two]
  have hre := he.restrict_preimage (hB.prod hB)
  rw [hpre] at hre
  rw [Measure.tilted_prod_tilted, Measure.prod_restrict]
  have := hre.integral_tilted_comp (fun p => ψ p.1 + ψ p.2) Φ
  simp only [e, finTwoProdMeasurableEquiv_eq_replicaProj] at this
  exact this

/-- The two-replica law of Proposition 4.5.6 on `B × B` is the product `G* ⊗ G*` of the restricted
one-replica laws. -/
theorem integral_hopfieldRestrictedGibbsTwo_eq_integral_prod {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (β h L m : ℝ) (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ) (ω : Ω)
    (Φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ) :
    ∫ z, Φ (replicaProj 0 z, replicaProj 1 z) ∂hopfieldRestrictedGibbsTwo[ι, β, h, L, m, k₀; ζ, ω] =
      ∫ p, Φ p ∂(hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω]).prod
        hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω] := by
  rw [← integral_tilted_restrict_replicaProj_eq_integral_prod measurableSet_closedBall Φ]
  congr 2
  funext z
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, norm_sq_eq_sum_norm_sq_replicaProj z]
  ring

/-- **The scheme of Proposition 4.5.10 for two replicas.** For the pivot pattern array, `M ≤ N`,
`β ≥ 1`, random measures `G ω` on pairs (the restricted law `G* ⊗ G*`), a measurable `g` on pairs
with `|g p| ≤ c₀ (1 + ‖p‖²)` (sup norm) and a center `a` with `|a| ≤ A`, assume
* the two-replica transfer (4.146) from `G` to `Ḡ ⊗ Ḡ` with constant `D ≥ 1`, and
* the moments `E ⟨(g - a)^(2j)⟩* ≤ √(K j / N)^j` for every `j ≥ 1` (Proposition 4.5.6).
Then for `1 ≤ k ≤ N`, `E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻ ≤ √(64 (K + (1536 (c₀ + A))⁴ D³) k / N)^k`, the
averages `⟨·⟩⁻` being over `Ḡ ⊗ Ḡ`. -/
theorem integral_integral_smoothedGibbs_prod_sub_pow_le_of_transfer {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    (G : Ω → Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ))
    {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g)
    {c₀ : ℝ} (hg : ∀ p, |g p| ≤ c₀ * (1 + ‖p‖ ^ 2)) {a A : ℝ} (ha : |a| ≤ A)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 1 ≤ D)
    (htrans : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ, (∀ p, 0 ≤ f p) →
      (∀ ω, MemLp f 2 ((hopfieldSmoothedGibbs β h
        patternRows[ζ, ω]).prod
        (hopfieldSmoothedGibbs β h
        patternRows[ζ, ω]))) →
      ∫ ω, ∫ p, f p ∂(hopfieldSmoothedGibbs β h
        patternRows[ζ, ω]).prod
        (hopfieldSmoothedGibbs β h
        patternRows[ζ, ω]) ∂P ≤
        ∫ ω, ∫ p, f p ∂G ω ∂P + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ p, f p ^ 2 ∂(hopfieldSmoothedGibbs β h
            patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β h
            patternRows[ζ, ω]) ∂P))
    (hstar : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, ∫ p, (g p - a) ^ (2 * j) ∂G ω ∂P ≤ √(K * j / Fintype.card ι) ^ j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    ∫ ω, ∫ p, (g p - ∫ ω', ∫ q, g q ∂(hopfieldSmoothedGibbs β h
        patternRows[ζ, ω']).prod
        (hopfieldSmoothedGibbs β h
        patternRows[ζ, ω']) ∂P) ^
        (2 * k) ∂(hopfieldSmoothedGibbs β h
        patternRows[ζ, ω]).prod
        (hopfieldSmoothedGibbs β h
        patternRows[ζ, ω]) ∂P ≤
      √(64 * (K + (1536 * (c₀ + A)) ^ 4 * D ^ 3) * k / Fintype.card ι) ^ k := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  have hc₀ : 0 ≤ c₀ := by simpa using (abs_nonneg _).trans (hg 0)
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  let Gb : (ι × κ → ℤˣ) → Measure (EuclideanSpace ℝ κ) := fun b => hopfieldSmoothedGibbs β h
    (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have hint : ∀ ω n, Integrable (fun p => (g p - a) ^ n)
      ((Gb fun p => ζ p ω).prod (Gb fun p => ζ p ω)) :=
    fun ω n => integrable_sub_pow_prod_hopfieldSmoothedGibbs _ hβ0 hN h hgm hg a n
  have hsq : ∀ j (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ),
      ((g p - a) ^ (2 * j)) ^ 2 = (g p - a) ^ (4 * j) :=
    fun j p => by rw [← pow_mul]; ring_nf
  refine integral_integral_sub_pow_le_of_transfer (b := 1536 * (c₀ + A))
    (fun ω => (Gb fun p => ζ p ω).prod (Gb fun p => ζ p ω)) G hK hD hNpos hk
    (fun ω => hgm.aestronglyMeasurable) (fun ω j _ => hint ω (2 * j))
    (fun j _ => hfin fun b => ∫ p, (g p - a) ^ (2 * j) ∂(Gb b).prod (Gb b))
    (hfin fun b => ∫ p, g p ∂(Gb b).prod (Gb b))
    (fun j hj _ => hstar j hj) (fun j _ _ => ?_) (fun j _ hjk => ?_)
  · refine htrans _ (fun p => (even_two_mul j).pow_nonneg _) fun ω => ?_
    refine (memLp_two_iff_integrable_sq
      ((hgm.sub_const a).pow_const (2 * j)).aestronglyMeasurable).2 ?_
    simpa only [hsq] using hint ω (4 * j)
  · simp only [hsq]
    refine (integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw hM hβ h
      hgm hg a (hjk.trans hkN)).2.trans ?_
    rw [← pow_mul, ← pow_mul, show 2 * (j * 2) = 4 * j by ring]
    gcongr

/-- **Talagrand, Proposition 4.5.10 (4.156).** There is `L ≥ 1` such that for `β > 1`, `h > 0` and
the positive root `m = tanh (β m + h)` there is `K` with the following property. Let the pivot
column `k₀` be `1` and the other pattern entries independent uniform signs (measurable), `N ≥ 1`
and `M ≤ m⁴ N / (L β)`, and let `Ḡ` be the smoothed Gibbs measure. For `1 ≤ k ≤ N`,
`E ⟨(U_{1,2} - E ⟨U_{1,2}⟩⁻)^(2k)⟩⁻ ≤ √(K k / N)^k`, where `U_{1,2}(z¹, z²) = ∑_{j ≠ k₀} z¹_j z²_j`
and `⟨·⟩⁻` is the average over two independent replicas, `Ḡ ⊗ Ḡ`. -/
theorem exists_const_integral_smoothedGibbs_prod_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ∫ ω, ∫ p, (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j -
          ∫ ω', ∫ p, ∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j
            ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω']).prod
              (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω']) ∂P) ^ (2 * k)
          ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤ √(K * k / Fintype.card ι)
                ^ k := by
  obtain ⟨L₀, hL₀, htr⟩ :=
    exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add.{u, v, w}
  obtain ⟨L, hL, hP⟩ := exists_const_integral_twoReplica_overlap_sub_pow_le.{w, u, v}
  refine ⟨L₀ * L ^ 2, one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL),
    fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, hP⟩ := hP β hβ h m hh.le hm hroot
  obtain ⟨D, hD, htr⟩ := htr hL hβ.le hh hm hroot
  refine ⟨64 * (K + (1536 * (1 + 4)) ^ 4 * D ^ 3), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload k hk hkN
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  obtain ⟨hl, hl'⟩ := hopfield_load_of_sq hL₀ le_rfl hL le_rfl (one_pos.trans hβ)
    (Nat.cast_nonneg _) hload
  have hMN : Fintype.card κ ≤ Fintype.card ι := Nat.cast_le.1
    (le_of_hopfield_load hL hβ.le hm.le hm1.le (Nat.cast_nonneg _) hl)
  -- the overlap is at most `4` on `B × B` and at most `1 + ‖p‖²` everywhere
  have hB2 (z : EuclideanSpace ℝ (Fin 2 × κ)) (hz : z ∈ hopfieldBallTwo[L, β, m; k₀]) :
      ‖∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j)‖ ≤ 4 := by
    have h1 := abs_sum_filter_ne_mul_le k₀ (replicaProj 0 z) (replicaProj 1 z)
    simp only [replicaProj_apply] at h1
    have h2 (r) := norm_le_two_of_mem_hopfieldBall hL hβ.le hm.le hm1.le (hz r)
    exact h1.trans ((mul_le_mul (h2 0) (h2 1) (norm_nonneg _) zero_le_two).trans_eq (by norm_num))
  have hgrow (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) :
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j| ≤ 1 * (1 + ‖p‖ ^ 2) := by
    refine (abs_sum_filter_ne_mul_le k₀ p.1 p.2).trans ?_
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p, norm_fst_le p, norm_snd_le p]
  have hcenter := norm_integral_integral_tilted_restrict_le (P := P) (μ := volume)
    (isClosed_setOf_forall_replicaProj_mem isClosed_closedBall).measurableSet
    (fun ω z => hopfieldReplicaEnergy[ι, β, h, replicaProj; ζ, ω, z]) (by norm_num) hB2
  refine integral_integral_smoothedGibbs_prod_sub_pow_le_of_transfer k₀ hN hpiv hind hlaw hMN hβ.le
    (fun _ => h) _ (Continuous.measurable (by fun_prop)) hgrow
    hcenter
    hK.le hD (fun f hf0 => htr k₀ hpiv hind hlaw hN hl' _ fun _ => hf0) (fun j hj => ?_) hk hkN
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_)))
    (hP Ω P ι κ k₀ ζ hN hpiv hind hlaw hl j hj).2
  exact (integral_hopfieldRestrictedGibbsTwo_eq_integral_prod β h L m k₀ ζ ω fun p =>
    (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j - _) ^ (2 * j)).symm

end SpinGlasses

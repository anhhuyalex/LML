/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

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
* `exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add`: (4.146) for two
  replicas: `(Ḡ ⊗ Ḡ)[|B × B] = G* ⊗ G*` and `(Ḡ ⊗ Ḡ)((B × B)ᶜ) ≤ 2 Ḡ(Bᶜ)`.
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

/-- **The two-replica law is the product of the one-replica laws.** For a measurable set `B` and a
measurable `ψ`, the law on `{z | ∀ r, replicaProj r z ∈ B}` with density proportional to
`exp (ψ(z¹) + ψ(z²))` (the two-replica law of Proposition 4.5.6) has the integrals of the product
`G* ⊗ G*`, where `G* = (volume|_B)^ψ`. -/
theorem integral_tilted_restrict_replicaProj_eq_integral_prod {κ : Type*} [Fintype κ]
    {B : Set (EuclideanSpace ℝ κ)} (hB : MeasurableSet B) {ψ : EuclideanSpace ℝ κ → ℝ}
    (hψ : Measurable ψ) (Φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ) :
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
  rw [Measure.tilted_prod_tilted hψ hψ, Measure.prod_restrict]
  have := hre.integral_tilted_comp (fun p => ψ p.1 + ψ p.2) Φ
  simp only [e, finTwoProdMeasurableEquiv_eq_replicaProj] at this
  exact this

/-- **Talagrand (4.146) for two replicas.** With `L₀` from (4.125), for every `L ≥ 1`, `β ≥ 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K ≥ 1` with the following property.
For the pivot pattern array, `N ≥ 1` and the load `M ≤ N m⁴ / (L₀ L² β)`, let `B` be the ball of
radius `m / (L √β)` about `m e_{k₀}`, `Ḡ` the smoothed Gibbs measure and `G* = Ḡ[|B]`. For every
`f ≥ 0` on pairs of configurations with `f ∈ L²(Ḡ ⊗ Ḡ)`,
`E ⟨f⟩⁻ ≤ E ⟨f⟩* + K e^{-N/K} (E ⟨f²⟩⁻)^{1/2}`, the averages being over `Ḡ ⊗ Ḡ` and `G* ⊗ G*`. -/
theorem exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 1 ≤ K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ, (∀ z, 0 ≤ f z) →
      let η : Ω → ι → EuclideanSpace ℝ κ := fun ω i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)
      let B : Set (EuclideanSpace ℝ κ) :=
        closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * Real.sqrt β))
      let G : Ω → Measure (EuclideanSpace ℝ κ) := fun ω => (volume.restrict B).tilted fun z =>
        ∑ i, Real.log (Real.cosh (β * ⟪η ω i, z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2
      (∀ ω, MemLp f 2 ((hopfieldSmoothedGibbs β (fun _ => h) (η ω)).prod
        (hopfieldSmoothedGibbs β (fun _ => h) (η ω)))) →
      ∫ ω, ∫ z, f z ∂(hopfieldSmoothedGibbs β (fun _ => h) (η ω)).prod
          (hopfieldSmoothedGibbs β (fun _ => h) (η ω)) ∂P ≤
        ∫ ω, ∫ z, f z ∂(G ω).prod (G ω) ∂P +
        K * Real.exp (-(Fintype.card ι / K)) *
          √(∫ ω, ∫ z, f z ^ 2 ∂(hopfieldSmoothedGibbs β (fun _ => h) (η ω)).prod
            (hopfieldSmoothedGibbs β (fun _ => h) (η ω)) ∂P) := by
  obtain ⟨L₀, hL₀, hloc⟩ :=
    exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₀, hK₀, hK⟩ := hloc hL hβ hh hm hroot
  refine ⟨2 * K₀ + 2, by linarith, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hmeas hpiv hind hlaw hN hload f hf0 η B G hf2
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set c : EuclideanSpace ℝ κ := m • EuclideanSpace.single k₀ (1 : ℝ)
  set r : ℝ := m / (L * Real.sqrt β)
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  -- every disorder function is a function of the finite sign array
  let A : Ω → (ι × κ → ℤˣ) := fun ω p => ζ p ω
  have hA : Measurable A := Measurable.of_eval hmeas
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ (A ω)) P := fun Φ =>
    (Integrable.of_finite (μ := P.map A)).comp_measurable hA
  let rows : (ι × κ → ℤˣ) → ι → EuclideanSpace ℝ κ := fun a i =>
    WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ)
  let μ₂ : (ι × κ → ℤˣ) → Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) := fun a =>
    (hopfieldSmoothedGibbs β (fun _ => h) (rows a)).prod
      (hopfieldSmoothedGibbs β (fun _ => h) (rows a))
  have key := integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt
    (P := P) (fun ω => μ₂ (A ω)) (hBm.prod hBm) hf0 hf2
    (hfin fun a => ∫ z, f z ∂(μ₂ a)[|B ×ˢ B])
    (hfin fun a => (μ₂ a).real (B ×ˢ B)ᶜ)
    (hfin fun a => ∫ z, f z ^ 2 ∂μ₂ a)
  simp only [μ₂, Measure.cond_prod, hopfieldSmoothedGibbs_cond_eq_tilted _ hβ0 hN _ hBm] at key
  refine key.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) _)
  -- the mass outside `B × B` is at most twice the mass outside `B`
  have hcompl : ∀ a, (μ₂ a).real (B ×ˢ B)ᶜ ≤
      2 * (hopfieldSmoothedGibbs β (fun _ => h) (rows a)).real {z | r ≤ dist z c} := fun a => by
    set μ := hopfieldSmoothedGibbs β (fun _ => h) (rows a)
    have hsub : (B ×ˢ B)ᶜ ⊆ ({z | r ≤ dist z c} ×ˢ univ) ∪ (univ ×ˢ {z | r ≤ dist z c}) := by
      intro p hp
      simp only [mem_compl_iff, mem_prod, not_and_or, B, mem_closedBall, not_le] at hp
      rcases hp with hp | hp
      · exact Or.inl ⟨hp.le, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hp.le⟩
    calc (μ₂ a).real (B ×ˢ B)ᶜ
        ≤ (μ₂ a).real (({z | r ≤ dist z c} ×ˢ univ) ∪ (univ ×ˢ {z | r ≤ dist z c})) :=
          measureReal_mono hsub
      _ ≤ (μ₂ a).real ({z | r ≤ dist z c} ×ˢ univ) + (μ₂ a).real (univ ×ˢ {z | r ≤ dist z c}) :=
          measureReal_union_le _ _
      _ = 2 * μ.real {z | r ≤ dist z c} := by
          simp only [μ₂, μ, measureReal_prod_prod, probReal_univ, mul_one, one_mul]
          ring
  have hout : ∫ ω, (μ₂ (A ω)).real (B ×ˢ B)ᶜ ∂P ≤ 2 * (K₀ * Real.exp (-(N / K₀))) := by
    refine (integral_mono (hfin fun a => (μ₂ a).real (B ×ˢ B)ᶜ)
      ((hfin fun a => (hopfieldSmoothedGibbs β (fun _ => h) (rows a)).real
        {z | r ≤ dist z c}).const_mul 2) fun ω => hcompl (A ω)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hK k₀ hmeas hpiv hind hlaw hN hload) zero_le_two
  calc √(∫ ω, (μ₂ (A ω)).real (B ×ˢ B)ᶜ ∂P)
      ≤ √(2 * (K₀ * Real.exp (-(N / K₀)))) := Real.sqrt_le_sqrt hout
    _ = √(2 * K₀) * Real.exp (-(N / (2 * K₀))) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity), ← Real.exp_half]
        congr 2
        ring
    _ ≤ (2 * K₀ + 2) * Real.exp (-(N / (2 * K₀ + 2))) := by
        gcongr
        · nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * K₀), Real.sqrt_nonneg (2 * K₀)]
        · linarith

/-- **The scheme of Proposition 4.5.10 for two replicas.** For the pivot pattern array, `M ≤ N`,
`β ≥ 1`, random measures `G ω` on pairs (the restricted law `G* ⊗ G*`), a continuous `g` on pairs
with `|g p| ≤ c₀ (1 + ‖p‖²)` (sup norm) and a center `a` with `|a| ≤ A`, assume
* the two-replica transfer (4.146) from `G` to `Ḡ ⊗ Ḡ` with constant `D ≥ 1`, and
* the moments `E ⟨(g - a)^(2j)⟩* ≤ √(K j / N)^j` for every `j ≥ 1` (Proposition 4.5.6).
Then for `1 ≤ k ≤ N`, `E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻ ≤ √(64 (K + (1536 (c₀ + A))⁴ D³) k / N)^k`, the
averages `⟨·⟩⁻` being over `Ḡ ⊗ Ḡ`. -/
theorem integral_integral_smoothedGibbs_prod_sub_pow_le_of_transfer {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    (G : Ω → Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ))
    {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hgc : Continuous g)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg : ∀ p, |g p| ≤ c₀ * (1 + ‖p‖ ^ 2)) {a A : ℝ} (ha : |a| ≤ A)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 1 ≤ D)
    (htrans : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ, (∀ p, 0 ≤ f p) →
      (∀ ω, MemLp f 2 ((hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))))) →
      ∫ ω, ∫ p, f p ∂(hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P ≤
        ∫ ω, ∫ p, f p ∂G ω ∂P + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ p, f p ^ 2 ∂(hopfieldSmoothedGibbs β h
            (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
            (hopfieldSmoothedGibbs β h
            (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P))
    (hstar : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, ∫ p, (g p - a) ^ (2 * j) ∂G ω ∂P ≤ √(K * j / Fintype.card ι) ^ j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    ∫ ω, ∫ p, (g p - ∫ ω', ∫ q, g q ∂(hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P) ^
        (2 * k) ∂(hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P ≤
      √(64 * (K + (1536 * (c₀ + A)) ^ 4 * D ^ 3) * k / Fintype.card ι) ^ k := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  let Gb : (ι × κ → ℤˣ) → Measure (EuclideanSpace ℝ κ) := fun b => hopfieldSmoothedGibbs β h
    (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have hint : ∀ ω n, Integrable (fun p => (g p - a) ^ n)
      ((Gb fun p => ζ p ω).prod (Gb fun p => ζ p ω)) :=
    fun ω n => integrable_sub_pow_prod_hopfieldSmoothedGibbs _ hβ0 hN h hgc hc₀ hg a n
  have hsq : ∀ j (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ),
      ((g p - a) ^ (2 * j)) ^ 2 = (g p - a) ^ (4 * j) :=
    fun j p => by rw [← pow_mul]; ring_nf
  refine integral_integral_sub_pow_le_of_transfer (b := 1536 * (c₀ + A))
    (fun ω => (Gb fun p => ζ p ω).prod (Gb fun p => ζ p ω)) G hK hD hNpos hk
    (fun ω => hgc.aestronglyMeasurable) (fun ω j _ => hint ω (2 * j))
    (fun j _ => hfin fun b => ∫ p, (g p - a) ^ (2 * j) ∂(Gb b).prod (Gb b))
    (hfin fun b => ∫ p, g p ∂(Gb b).prod (Gb b))
    (fun j hj _ => hstar j hj) (fun j _ _ => ?_) (fun j _ hjk => ?_)
  · refine htrans _ (fun p => (even_two_mul j).pow_nonneg _) fun ω => ?_
    refine (memLp_two_iff_integrable_sq
      (show Continuous fun p => (g p - a) ^ (2 * j) by fun_prop).aestronglyMeasurable).2 ?_
    simpa only [hsq] using hint ω (4 * j)
  · simp only [hsq]
    refine (integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw hM hβ h
      hgc hc₀ hg a (hjk.trans hkN)).2.trans ?_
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
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      let G : Ω → Measure (EuclideanSpace ℝ κ) := fun ω => hopfieldSmoothedGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
      ∫ ω, ∫ p, (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j -
          ∫ ω', ∫ q, ∑ j ∈ Finset.univ.filter (· ≠ k₀), q.1 j * q.2 j ∂(G ω').prod (G ω') ∂P) ^
          (2 * k) ∂(G ω).prod (G ω) ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L₀, hL₀, htr⟩ :=
    exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add.{u, v, w}
  obtain ⟨L₆, hL₆, hP6⟩ := exists_const_integral_twoReplica_overlap_sub_pow_le.{w, u, v}
  refine ⟨L₀ * L₆ ^ 3, one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL₆),
    fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₆, hK₆, hP⟩ := hP6 β hβ h m hh.le hm hroot
  obtain ⟨D, hD, htr'⟩ := htr hL₆ hβ.le hh hm hroot
  refine ⟨64 * (K₆ + (1536 * (1 + 4)) ^ 4 * D ^ 3), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hmeas hpiv hind hlaw hN hload k hk hkN G
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hm4 : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1.le
  have hβ1 : 1 ≤ β := hβ.le
  have hL₆3 : L₆ ≤ L₆ ^ 3 := le_self_pow₀ hL₆ (by norm_num)
  -- the loads needed by Proposition 4.5.6 and by the two-replica (4.146)
  have hl6 : (Fintype.card κ : ℝ) ≤ m ^ 4 / (L₆ * β) * Fintype.card ι := by
    refine hload.trans ?_
    gcongr
    calc L₆ ≤ L₆ ^ 3 := hL₆3
      _ = 1 * L₆ ^ 3 := (one_mul _).symm
      _ ≤ L₀ * L₆ ^ 3 := by gcongr
  have hlT : (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L₆ ^ 2 * β) := by
    refine hload.trans ?_
    rw [show (Fintype.card ι : ℝ) * m ^ 4 / (L₀ * L₆ ^ 2 * β) =
      m ^ 4 / (L₀ * L₆ ^ 2 * β) * Fintype.card ι by ring]
    gcongr
    norm_num
  have hMN : Fintype.card κ ≤ Fintype.card ι := by
    have : (Fintype.card κ : ℝ) ≤ Fintype.card ι := by
      refine hl6.trans ?_
      calc m ^ 4 / (L₆ * β) * Fintype.card ι ≤ 1 * Fintype.card ι := by
            gcongr
            rw [div_le_one (by positivity)]
            nlinarith [one_le_mul_of_one_le_of_one_le hL₆ hβ1]
        _ = Fintype.card ι := one_mul _
    exact_mod_cast this
  -- the ball `B` of (4.125), its two-replica version `B₂`, and the tilt `ψ` of `G*`
  set B : Set (EuclideanSpace ℝ κ) :=
    closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L₆ * Real.sqrt β)) with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hB2 : ∀ z ∈ B, ‖z‖ ≤ 2 := fun z hz => by
    have h1 := closedBall_smul_single_subset_closedBall_zero k₀ m (m / (L₆ * Real.sqrt β)) hz
    rw [mem_closedBall_zero_iff, abs_of_pos hm] at h1
    have h2 : m / (L₆ * Real.sqrt β) ≤ m := div_le_self hm.le
      (one_le_mul_of_one_le_of_one_le hL₆ (Real.one_le_sqrt.2 hβ1))
    linarith
  let ψ : Ω → EuclideanSpace ℝ κ → ℝ := fun ω z => ∑ i, Real.log (Real.cosh (β *
    ⟪(WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ + h)) -
    β * Fintype.card ι / 2 * ‖z‖ ^ 2
  have hψ : ∀ ω, Measurable (ψ ω) := fun ω => by
    have hlog : ∀ i : ι, Continuous fun z : EuclideanSpace ℝ κ => Real.log (Real.cosh (β *
        ⟪(WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ + h)) :=
      fun i => (Real.continuous_cosh.comp (by fun_prop)).log fun _ => (Real.cosh_pos _).ne'
    exact (show Continuous (ψ ω) by fun_prop).measurable
  -- the two-replica law of Proposition 4.5.6 is `G* ⊗ G*`
  have hbr : ∀ ω (Φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ),
      ∫ z, Φ (replicaProj 0 z, replicaProj 1 z) ∂(volume.restrict
        {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B}).tilted
        (fun z => ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j =>
          ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), replicaProj r z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2) =
      ∫ p, Φ p ∂((volume.restrict B).tilted (ψ ω)).prod ((volume.restrict B).tilted (ψ ω)) :=
    fun ω Φ => by
      have e : (fun z : EuclideanSpace ℝ (Fin 2 × κ) => ∑ i, ∑ r, Real.log (Real.cosh (β *
          ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ),
            replicaProj r z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2) =
          fun z => ψ ω (replicaProj 0 z) + ψ ω (replicaProj 1 z) := funext fun z => by
        simp only [ψ, Fin.sum_univ_two, Finset.sum_add_distrib]
        rw [norm_sq_eq_sum_norm_sq_replicaProj z, Fin.sum_univ_two]
        ring
      rw [e]
      exact integral_tilted_restrict_replicaProj_eq_integral_prod hBm (hψ ω) Φ
  -- Proposition 4.5.6 and the bound `|E ⟨U_{1,2}⟩*| ≤ 4` on its center
  have hP' := hP Ω P ι κ k₀ ζ hN hpiv hind hlaw hl6
  have hB2m : MeasurableSet {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B} :=
    (isClosed_setOf_forall_replicaProj_mem isClosed_closedBall).measurableSet
  have hcenter : |∫ ω', ∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j) ∂(
      volume.restrict {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B}).tilted
      (fun z => ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j =>
        ((ζ (i, j) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ), replicaProj r z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖z‖ ^ 2) ∂P| ≤ 4 := by
    have hb : ∀ ω', ‖∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j) ∂(volume.restrict
        {z : EuclideanSpace ℝ (Fin 2 × κ) | ∀ r, replicaProj r z ∈ B}).tilted
        (fun z => ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j =>
          ((ζ (i, j) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ), replicaProj r z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2)‖ ≤ 4 := fun ω' => by
      rw [Real.norm_eq_abs]
      refine abs_integral_tilted_restrict_le hB2m _ (by norm_num) fun z hz => ?_
      have h1 := abs_sum_filter_ne_mul_le k₀ (replicaProj 0 z) (replicaProj 1 z)
      simp only [replicaProj_apply] at h1
      refine h1.trans ?_
      have a0 := hB2 _ (hz 0)
      have a1 := hB2 _ (hz 1)
      nlinarith [norm_nonneg (replicaProj 0 z), norm_nonneg (replicaProj 1 z)]
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hb)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
    exact this
  have hgrow : ∀ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ,
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j| ≤ 1 * (1 + ‖p‖ ^ 2) := fun p => by
    refine (abs_sum_filter_ne_mul_le k₀ p.1 p.2).trans ?_
    have a1 := norm_fst_le p
    have a2 := norm_snd_le p
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]
  refine integral_integral_smoothedGibbs_prod_sub_pow_le_of_transfer k₀ hN hpiv hind hlaw hMN hβ1
    (fun _ => h) (fun ω => ((volume.restrict B).tilted (ψ ω)).prod ((volume.restrict B).tilted
      (ψ ω))) (g := fun p => ∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j) (by fun_prop)
    zero_le_one hgrow hcenter hK₆.le hD
    (fun f hf0 hf2 => htr' k₀ hmeas hpiv hind hlaw hN hlT f hf0 hf2) (fun j hj => ?_) hk hkN
  have h2 := (hP' j hj).2
  dsimp only at h2
  refine (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))).trans h2
  exact (hbr ω fun p => (∑ l ∈ Finset.univ.filter (· ≠ k₀), p.1 l * p.2 l - _) ^ (2 * j)).symm

end SpinGlasses

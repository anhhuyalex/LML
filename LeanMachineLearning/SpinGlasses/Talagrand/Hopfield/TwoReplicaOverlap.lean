/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapFluctuation
public import LeanMachineLearning.ForMathlib.Analysis.Convex.QuadraticConcave

/-!
# Proposition 4.5.6: fluctuations of the two-replica overlap `U_{1,2}`

Talagrand, *Spin Glasses*, Section 4.5, Proposition 4.5.6, (4.144)–(4.145). Two replicas
`(z¹, z²)` are a point `z` of `EuclideanSpace ℝ (Fin 2 × κ)`, with `z¹ = replicaProj 0 z` and
`z² = replicaProj 1 z`, so that `‖z‖² = ‖z¹‖² + ‖z²‖²` and Lebesgue measure is the product of the
two copies. The two-replica law of (4.145) at `λ = 0` has density `exp (ψ(z¹) + ψ(z²))` on
`B × B = {z | ∀ r, replicaProj r z ∈ B}`, and `U_{1,2}(z) = ∑_{k ≠ k₀} z¹_k z²_k`.

* The curvature event (`exists_const_measureReal_not_maurey_twoReplica_le`): on the event of
  Theorem 4.2.2 on the ball `B`, `ψ + κ N ‖·‖²` is concave on `B`, hence
  `ψ(z¹) + ψ(z²) + κ N ‖z‖²` is concave on `B × B`. The book's observation that
  `λ U_{1,2} - κ / 2 ‖z‖²` is concave for `λ ≤ κ` is `LinearMap.concaveOn_apply_self_of_nonpos`,
  so every tilt `λ N U_{1,2}` with `0 ≤ λ ≤ κ / 2` keeps a margin `κ N / 2` and satisfies Maurey's
  bound (4.129) on `B × B`.
* Proposition 4.5.6 (`exists_const_integral_twoReplica_overlap_sub_pow_le`) is then the generic
  theorem `exists_const_integral_tiltedMean_sub_pow_le_of_maurey` with two replicas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

section ReplicaProj

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ]

/-- The replica `r` of a point of `EuclideanSpace ℝ (ρ × κ)`: `replicaProj r z k = z (r, k)`. -/
noncomputable def replicaProj (r : ρ) : EuclideanSpace ℝ (ρ × κ) →L[ℝ] EuclideanSpace ℝ κ :=
  (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (r, k))

omit [Fintype ρ] [Fintype κ] in
@[simp]
theorem replicaProj_apply (r : ρ) (z : EuclideanSpace ℝ (ρ × κ)) (k : κ) :
    replicaProj r z k = z (r, k) := rfl

/-- The squared norm of a replica configuration is the sum over the replicas. -/
theorem norm_sq_eq_sum_norm_sq_replicaProj (z : EuclideanSpace ℝ (ρ × κ)) :
    ‖z‖ ^ 2 = ∑ r, ‖replicaProj r z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, replicaProj_apply, Fintype.sum_prod_type]

/-- Each replica projection is a contraction. -/
theorem norm_replicaProj_le (r : ρ) (z : EuclideanSpace ℝ (ρ × κ)) :
    ‖replicaProj r z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [norm_sq_eq_sum_norm_sq_replicaProj z]
  exact Finset.single_le_sum (f := fun r => ‖replicaProj r z‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ r)

end ReplicaProj

/-- **Cauchy–Schwarz for the off-pivot overlap:**
`|∑_{j ≠ k₀} x_j y_j| ≤ ‖x‖ ‖y‖`. -/
theorem abs_sum_filter_ne_mul_le {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (x y : EuclideanSpace ℝ κ) :
    |∑ j ∈ Finset.univ.filter (· ≠ k₀), x j * y j| ≤ ‖x‖ * ‖y‖ := by
  have hx : √(∑ j ∈ Finset.univ.filter (· ≠ k₀), x j ^ 2) ≤ ‖x‖ :=
    Real.sqrt_le_iff.2 ⟨norm_nonneg _, sum_filter_ne_sq_le_norm_sq k₀ x⟩
  have hy : √(∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2) ≤ ‖y‖ :=
    Real.sqrt_le_iff.2 ⟨norm_nonneg _, sum_filter_ne_sq_le_norm_sq k₀ y⟩
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ.filter (· ≠ k₀)) (fun j => x j)
    (fun j => y j)
  have hcs' := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ.filter (· ≠ k₀)) (fun j => -x j)
    (fun j => y j)
  simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hcs'
  have hprod := mul_le_mul hx hy (Real.sqrt_nonneg _) (norm_nonneg _)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The overlap `U_{1,2}(z) = ∑_{k ≠ k₀} z¹_k z²_k` is bounded by `‖z¹‖ ‖z²‖`, and its increments by
`‖x¹‖ ‖x² - y²‖ + ‖x¹ - y¹‖ ‖y²‖`. -/
theorem abs_sum_filter_ne_mul_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ κ) :
    |∑ j ∈ Finset.univ.filter (· ≠ k₀), x₁ j * x₂ j -
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), y₁ j * y₂ j| ≤
      ‖x₁‖ * ‖x₂ - y₂‖ + ‖x₁ - y₁‖ * ‖y₂‖ := by
  have e : ∑ j ∈ Finset.univ.filter (· ≠ k₀), x₁ j * x₂ j -
      ∑ j ∈ Finset.univ.filter (· ≠ k₀), y₁ j * y₂ j =
      ∑ j ∈ Finset.univ.filter (· ≠ k₀), x₁ j * (x₂ - y₂) j +
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x₁ - y₁) j * y₂ j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply]; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_filter_ne_mul_le k₀ _ _)
    (abs_sum_filter_ne_mul_le k₀ _ _))

/-- The bilinear form `(x, y) ↦ t ∑_{k ≠ k₀} x¹_k y²_k - c ⟪x, y⟫` on two replicas, whose
quadratic form is `t U_{1,2} - c ‖·‖²`. -/
private noncomputable def twoReplicaQuadForm {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (t c : ℝ) :
    EuclideanSpace ℝ (Fin 2 × κ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × κ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => t * ∑ j ∈ Finset.univ.filter (· ≠ k₀), x (0, j) * y (1, j) -
      c * ⟪x, y⟫)
    (fun x x' y => by
      simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, inner_add_left]; ring)
    (fun a x y => by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, real_inner_smul_left]
      ring)
    (fun x y y' => by
      simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, inner_add_right]; ring)
    (fun a x y => by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum,
        real_inner_smul_right]
      ring)

/-- **The concavity of (4.145):** for `0 ≤ t ≤ 2 c`, `z ↦ t U_{1,2}(z) - c ‖z‖²` is concave, since
`2 z¹_k z²_k ≤ (z¹_k)² + (z²_k)²`. -/
theorem concaveOn_mul_sum_filter_ne_mul_sub_mul_norm_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ 2 * c) :
    ConcaveOn ℝ Set.univ fun z : EuclideanSpace ℝ (Fin 2 × κ) =>
      t * ∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j) - c * ‖z‖ ^ 2 := by
  have hq := LinearMap.concaveOn_apply_self_of_nonpos (twoReplicaQuadForm k₀ t c) fun v => by
    simp only [twoReplicaQuadForm, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq]
    have h1 := abs_sum_filter_ne_mul_le k₀ (replicaProj 0 v) (replicaProj 1 v)
    simp only [replicaProj_apply] at h1
    have h2 := norm_sq_eq_sum_norm_sq_replicaProj v
    rw [Fin.sum_univ_two] at h2
    have h3 : t * ∑ j ∈ Finset.univ.filter (· ≠ k₀), v (0, j) * v (1, j) ≤
        t * (‖replicaProj 0 v‖ * ‖replicaProj 1 v‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) ht
    nlinarith [sq_nonneg (‖replicaProj 0 v‖ - ‖replicaProj 1 v‖), sq_nonneg ‖v‖]
  convert hq using 2 with z
  simp only [twoReplicaQuadForm, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq]

section ReplicaSet

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ]

omit [Fintype ρ] [Fintype κ] in
/-- The replica set `{z | ∀ r, replicaProj r z ∈ B}` of a convex set is convex. -/
theorem convex_setOf_forall_replicaProj_mem {B : Set (EuclideanSpace ℝ κ)} (hB : Convex ℝ B) :
    Convex ℝ {z : EuclideanSpace ℝ (ρ × κ) | ∀ r, replicaProj r z ∈ B} :=
  fun x hx y hy a b ha hb hab r => by
    simp only [map_add, map_smul]
    exact hB (hx r) (hy r) ha hb hab

omit [Fintype ρ] [Fintype κ] in
/-- The replica set of a closed set is closed. -/
theorem isClosed_setOf_forall_replicaProj_mem {B : Set (EuclideanSpace ℝ κ)} (hB : IsClosed B) :
    IsClosed {z : EuclideanSpace ℝ (ρ × κ) | ∀ r, replicaProj r z ∈ B} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun r => hB.preimage (replicaProj r).continuous

/-- The replica set of a subset of `closedBall 0 R` lies in `closedBall 0 (√|ρ| R)`. -/
theorem setOf_forall_replicaProj_mem_subset_closedBall {B : Set (EuclideanSpace ℝ κ)} {R : ℝ}
    (hR : 0 ≤ R) (hB : B ⊆ closedBall 0 R) :
    {z : EuclideanSpace ℝ (ρ × κ) | ∀ r, replicaProj r z ∈ B} ⊆
      closedBall 0 (√(Fintype.card ρ) * R) := fun z hz => by
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq_sum_norm_sq_replicaProj z, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ r, ‖replicaProj r z‖ ^ 2 ≤ ∑ _r : ρ, R ^ 2 :=
        Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (hB (hz r))) 2
    _ = (Fintype.card ρ : ℝ) * R ^ 2 := by simp

/-- The replica set of a closed ball of positive radius has positive volume: it contains the ball
around the configuration with every replica at the centre. -/
theorem volume_setOf_forall_replicaProj_mem_closedBall_ne_zero (c : EuclideanSpace ℝ κ) {r : ℝ}
    (hr : 0 < r) :
    volume {z : EuclideanSpace ℝ (ρ × κ) | ∀ r', replicaProj r' z ∈ closedBall c r} ≠ 0 := by
  set z₀ : EuclideanSpace ℝ (ρ × κ) := WithLp.toLp 2 fun p => c p.2
  have hz₀ : ∀ r', replicaProj r' z₀ = c := fun r' => by ext j; simp [z₀]
  have hsub : ball z₀ r ⊆ {z | ∀ r', replicaProj r' z ∈ closedBall c r} := fun z hz r' => by
    rw [mem_closedBall, dist_eq_norm, ← hz₀ r', ← map_sub]
    rw [mem_ball, dist_eq_norm] at hz
    exact (norm_replicaProj_le r' _).trans hz.le
  exact ((measure_ball_pos volume z₀ hr).trans_le (measure_mono hsub)).ne'

end ReplicaSet

/-- **The curvature event on `B × B`** (Talagrand, proof of Proposition 4.5.6, (4.145)). With `L`,
`κ'` from Theorem 4.2.2 on the ball `B` of (4.125), there is `K` such that, except with probability
`K e^{-N/K}`, for every `0 ≤ t ≤ κ' / 2` the two-replica law on `B₂ = B × B` with density
proportional to `exp (ψ(z¹) + ψ(z²) + t N U_{1,2}(z))` satisfies Maurey's bound (4.129)
`∫ (f - ∫ f)^(2k) ≤ 4 (16 k A² / (κ' N))^k` for every `A`-Lipschitz `f` on `B₂`. -/
theorem exists_const_measureReal_not_maurey_twoReplica_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β → ∃ κ' : ℝ, 0 < κ' ∧ ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ]
      [DecidableEq κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      let B₂ : Set (EuclideanSpace ℝ (Fin 2 × κ)) := {z | ∀ r, replicaProj r z ∈
        closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * Real.sqrt β))}
      P.real {ω | ¬ ∀ (t : ℝ), 0 ≤ t → t ≤ κ' / 2 →
        ∀ (f : EuclideanSpace ℝ (Fin 2 × κ) → ℝ) (A : ℝ), 0 ≤ A →
        (∀ x ∈ B₂, ∀ y ∈ B₂, |f x - f y| ≤ A * ‖x - y‖) → ∀ k : ℕ,
        let μ : Measure (EuclideanSpace ℝ (Fin 2 × κ)) := (volume.restrict B₂).tilted fun z =>
          ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), replicaProj r z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
            t * Fintype.card ι * ∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j)
        Integrable (fun x => (f x - ∫ y, f y ∂μ) ^ (2 * k)) μ ∧
          ∫ x, (f x - ∫ y, f y ∂μ) ^ (2 * k) ∂μ ≤
            4 * (16 * k * A ^ 2 / (κ' * Fintype.card ι)) ^ k} ≤
        K * Real.exp (-((Fintype.card ι : ℝ) / K)) := by
  obtain ⟨L, hL, hThm⟩ := exists_const_not_concaveOn_closedBall_sqrt_le.{u, v, w}
  refine ⟨L, hL, fun β hβ => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hThm β hβ
  refine ⟨κ', hκ', fun h m hh hm hroot => ?_⟩
  obtain ⟨K, hK, hprob⟩ := hrest h m hh hm hroot
  refine ⟨K, hK, fun Ω _ P _ ι κ _ _ _ k₀ ζ hN hpiv hind hlaw hload => ?_⟩
  intro B₂
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hprob Ω P ι κ k₀ ζ hpiv hind hlaw hload)
  intro ω hω
  by_contra hgood
  rw [Set.mem_ofPred_eq, not_not] at hgood
  refine hω fun t ht htκ f A hA hlip k => ?_
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set c : EuclideanSpace ℝ κ := m • EuclideanSpace.single k₀ (1 : ℝ)
  set rB : ℝ := m / (L * Real.sqrt β)
  have hrpos : 0 < rB := by positivity
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  set η : ι → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ)
  set g : EuclideanSpace ℝ (Fin 2 × κ) → ℝ := fun z =>
    ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪η i, replicaProj r z⟫ + h)) - β * N / 2 * ‖z‖ ^ 2 +
      t * N * ∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j) with hg
  -- concavity with margin `κ' N / 2` on `B × B`
  have hB₂conv : Convex ℝ B₂ := convex_setOf_forall_replicaProj_mem (convex_closedBall c rB)
  have hΦ : ∀ r : Fin 2, ConcaveOn ℝ B₂ fun z => ∑ i, Real.log (Real.cosh
      (β * ⟪η i, replicaProj r z⟫ + h)) - β * N / 2 * ‖replicaProj r z‖ ^ 2 +
      κ' * N * ‖replicaProj r z‖ ^ 2 := fun r =>
    (hgood.comp_linearMap (replicaProj r).toLinearMap).subset (fun z hz => hz r) hB₂conv
  have hq := concaveOn_mul_sum_filter_ne_mul_sub_mul_norm_sq k₀ (t := t * N) (c := κ' / 2 * N)
    (by positivity) (by nlinarith)
  have hconc : ConcaveOn ℝ B₂ fun z => g z + κ' * N / 2 * ‖z‖ ^ 2 := by
    refine (((hΦ 0).add (hΦ 1)).add (hq.subset (subset_univ _) hB₂conv)).congr fun z _ => ?_
    have h2 := norm_sq_eq_sum_norm_sq_replicaProj z
    rw [Fin.sum_univ_two] at h2
    simp only [hg, Pi.add_apply, Fin.sum_univ_two, Finset.sum_add_distrib, h2]
    ring
  -- Maurey's inequality on `B × B`
  have hRc : closedBall c rB ⊆ closedBall 0 (|m| + rB) :=
    closedBall_smul_single_subset_closedBall_zero k₀ m rB
  have hB₂cl : IsClosed B₂ := isClosed_setOf_forall_replicaProj_mem isClosed_closedBall
  have hB₂cpt : IsCompact B₂ := (isCompact_closedBall _ _).of_isClosed_subset hB₂cl
    (setOf_forall_replicaProj_mem_subset_closedBall (by positivity) hRc)
  have hgc : Continuous g := by
    have hlog : ∀ i (r : Fin 2), Continuous fun z : EuclideanSpace ℝ (Fin 2 × κ) =>
        Real.log (Real.cosh (β * ⟪η i, replicaProj r z⟫ + h)) := fun i r =>
      (Real.continuous_cosh.comp (by fun_prop)).log fun _ => (Real.cosh_pos _).ne'
    have hU : Continuous fun z : EuclideanSpace ℝ (Fin 2 × κ) =>
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j) := by fun_prop
    fun_prop
  have key := hconc.integral_sub_integral_pow_le_of_lipschitz (μ₀ := volume)
    hB₂cl.measurableSet (volume_setOf_forall_replicaProj_mem_closedBall_ne_zero c hrpos)
    hgc.measurable (hgc.rexp.continuousOn.integrableOn_compact hB₂cpt) (by positivity) hA hlip k
  refine ⟨key.1, key.2.trans_eq ?_⟩
  congr 2
  field_simp
  ring

/-- **Proposition 4.5.6 (Talagrand (4.144)).** There is `L > 0` such that for `β > 1`, `h ≥ 0` and
the positive root `m = tanh (β m + h)` there is `K` with the following property. For the pivot
disorder, `N ≥ 1` and `M ≤ m⁴ N / (L β)`, let `G*₂` be the two-replica law on `B × B` (`B` the ball
(4.125)) with density proportional to `exp (ψ(z¹) + ψ(z²))`, and
`U_{1,2}(z) = ∑_{k ≠ k₀} z¹_k z²_k`.
Then `E (⟨U_{1,2}⟩* - E ⟨U_{1,2}⟩*)^(2k) ≤ √(K k / N)^k` and
`E ⟨(U_{1,2} - E ⟨U_{1,2}⟩*)^(2k)⟩* ≤ √(K k / N)^k` for every `k ≥ 1`. -/
theorem exists_const_integral_twoReplica_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ]
      [DecidableEq κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k →
      let B₂ : Set (EuclideanSpace ℝ (Fin 2 × κ)) := {z | ∀ r, replicaProj r z ∈
        closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * Real.sqrt β))}
      let G : Ω → Measure (EuclideanSpace ℝ (Fin 2 × κ)) := fun ω =>
        (volume.restrict B₂).tilted fun z => ∑ i, ∑ r, Real.log (Real.cosh (β *
          ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), replicaProj r z⟫ +
            h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2
      let U : Ω → ℝ := fun ω =>
        ∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j) ∂G ω
      ∫ ω, (U ω - ∫ ω', U ω' ∂P) ^ (2 * k) ∂P ≤ √(K * k / Fintype.card ι) ^ k ∧
        ∫ ω, ∫ z, (∑ j ∈ Finset.univ.filter (· ≠ k₀), z (0, j) * z (1, j) - ∫ ω', U ω' ∂P) ^
          (2 * k) ∂G ω ∂P ≤ √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L, hL, hcurv⟩ := exists_const_measureReal_not_maurey_twoReplica_le.{u, v, w}
  refine ⟨L, hL, fun β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hcurv β hβ
  obtain ⟨K₀, hK₀, hprob⟩ := hrest h m hh hm hroot
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set r : ℝ := m / (L * Real.sqrt β)
  have hrpos : 0 < r := by positivity
  set R : ℝ := m + r
  obtain ⟨K, hK, hgen⟩ :=
    exists_const_integral_tiltedMean_sub_pow_le_of_maurey.{u, v, w, w} (ρ := Fin 2) (h := h)
      (M := R ^ 2)
      hβ0 (show 0 < √(Fintype.card (Fin 2)) * R by positivity)
      (show 0 < 64 * R ^ 2 / κ' by positivity) (show 0 < κ' / 2 by positivity) hK₀
  refine ⟨K, hK, fun Ω _ P _ ι κ _ _ _ k₀ ζ hN hpiv hind hlaw hload k hk => ?_⟩
  intro B₂ G U
  have hBR : closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r ⊆ closedBall 0 R := by
    simpa [abs_of_pos hm] using closedBall_smul_single_subset_closedBall_zero k₀ m r
  have hπR : ∀ z ∈ B₂, ∀ r' : Fin 2, ‖replicaProj r' z‖ ≤ R := fun z hz r' =>
    mem_closedBall_zero_iff.1 (hBR (hz r'))
  have hlip : ∀ x ∈ B₂, ∀ y ∈ B₂,
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), x (0, j) * x (1, j) -
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), y (0, j) * y (1, j)| ≤ 2 * R * ‖x - y‖ :=
    fun x hx y hy => by
      have h1 := abs_sum_filter_ne_mul_sub_le k₀ (replicaProj 0 x) (replicaProj 1 x)
        (replicaProj 0 y) (replicaProj 1 y)
      simp only [replicaProj_apply, ← map_sub] at h1
      refine h1.trans ?_
      have a1 := norm_replicaProj_le (0 : Fin 2) (x - y)
      have a2 := norm_replicaProj_le (1 : Fin 2) (x - y)
      have b1 := hπR x hx 0
      have b2 := hπR y hy 1
      nlinarith [norm_nonneg (replicaProj 0 x), norm_nonneg (replicaProj 1 y),
        norm_nonneg (replicaProj (0 : Fin 2) (x - y)),
        norm_nonneg (replicaProj (1 : Fin 2) (x - y))]
  refine hgen Ω P ι κ k₀ ζ (EuclideanSpace ℝ (Fin 2 × κ)) volume replicaProj B₂ _ _ hN hpiv hind
    hlaw norm_replicaProj_le
    ((isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_setOf_forall_replicaProj_mem isClosed_closedBall)
      (setOf_forall_replicaProj_mem_subset_closedBall (by positivity) hBR))
    (volume_setOf_forall_replicaProj_mem_closedBall_ne_zero _ hrpos)
    (setOf_forall_replicaProj_mem_subset_closedBall (by positivity) hBR) (by fun_prop)
    (fun z hz => ?_) (hprob Ω P ι κ k₀ ζ hN hpiv hind hlaw hload) (fun ω hω t ht k' => ?_) k hk
  · have h1 := abs_sum_filter_ne_mul_le k₀ (replicaProj 0 z) (replicaProj 1 z)
    simp only [replicaProj_apply] at h1
    refine h1.trans ?_
    rw [sq]
    exact mul_le_mul (hπR z hz 0) (hπR z hz 1) (norm_nonneg _) (by positivity)
  · simp only [Set.mem_ofPred_eq, not_not] at hω
    have h1 := (hω t ht.1 ht.2 _ (2 * R) (by positivity) hlip k').2
    exact h1.trans_eq (by congr 2; ring)

end SpinGlasses

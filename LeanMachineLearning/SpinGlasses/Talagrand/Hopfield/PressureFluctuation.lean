/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogCoshPressure
public import LeanMachineLearning.ForMathlib.Probability.Moments.TailMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressure

/-!
# Lemma 4.5.1: disorder fluctuations of the restricted pressure

Talagrand, *Spin Glasses*, Section 4.5, Lemma 4.5.1, (4.134). With the pivot column `k₀` equal to
`1` and independent uniform signs elsewhere, the pressure
`φ = N⁻¹ log ∫_B exp (∑ i, log cosh (β ⟪η i, z⟫ + h i) + V₀ z) dz`
on a set `B ⊆ closedBall 0 R` is a convex, `β R N^{-1/2}`-Lipschitz function of the off-pivot
entries. The convex-distance inequality then gives a Gaussian tail around a median, and (A.35)
with (3.22) gives `E (φ - E φ)^(2k) ≤ (256 β² R² k / N)^k`.

The Lean statement allows several replicas: `z` lives in any finite-dimensional space `E`, and the
energy is `∑ i, ∑ r, log cosh (β ⟪η i, π r z⟫ + h i)` for linear contractions `π r : E → ℝ^M`. It is
a `log cosh` pressure in the rows `π r† η i` (adjoints), so the same proof applies with Lipschitz
constant `β |ρ| R N^{-1/2}`. Two replicas on `B × B` give the pressure of (4.145).

The term `V₀` is any continuous function of `z` not depending on the disorder; in Section 4.5 it is
`-β N ‖z‖² / 2 + λ N f (z)` for the tilt `λ` and the observable `f` of (4.130), so the bound is
uniform in `λ` and `f`.

* `SpinGlasses.pivotRow_add_smul`, `SpinGlasses.sum_norm_pivotRow_sub_le`: the rows of the array
  are affine in the off-pivot entries, with total displacement at most `√N ‖X - Y‖`.
* `SpinGlasses.integral_restrictedPressure_sub_integral_pow_le`: Lemma 4.5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Nat

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
/-- The row `i` of the array with pivot column `1` preserves convex combinations of the off-pivot
entries. -/
theorem pivotRow_add_smul (k₀ : κ) (i : ι) (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀})
    (p : ℝ) :
    (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else (p • X + (1 - p) • Y) ⟨(i, k), h⟩ :
      EuclideanSpace ℝ κ) =
      p • (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) +
      (1 - p) • (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) := by
  ext k
  by_cases hk : k = k₀
  · simp only [hk, dite_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [hk]

/-- **The rows move by at most `√N ‖X - Y‖` in total:**
`∑ i, ‖row i X - row i Y‖ ≤ √N ‖X - Y‖` (Cauchy–Schwarz and `sum_norm_sq_offPivot_sub_eq`). -/
theorem sum_norm_pivotRow_sub_le (k₀ : κ) (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) :
    ∑ i, ‖(WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) -
      (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ)‖ ≤ Real.sqrt (Fintype.card ι) * ‖X - Y‖ := by
  have hrow : ∀ i, (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) -
      (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) =
      (WithLp.toLp 2 fun k => if h : k = k₀ then (0 : ℝ) else X ⟨(i, k), h⟩ - Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) := fun i => by
    ext k
    by_cases hk : k = k₀ <;> simp [hk]
  simp only [hrow]
  have hsum := sum_norm_sq_offPivot_sub_eq k₀ X Y
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) (by positivity)
    two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← hsum]
  exact sq_sum_le_card_mul_sum_sq

omit [Fintype ι] [Fintype κ] in
/-- For an array with the pivot column equal to `1`, the row built from the off-pivot entries is
the row of the array. -/
theorem pivotRow_valVec (k₀ : κ) (a : ι × κ → ℤˣ) (ha : ∀ i, a (i, k₀) = 1) (i : ι) :
    (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else
        valVec (fun (_ : {p : ι × κ // p.2 ≠ k₀}) (ε : ℤˣ) => ((ε : ℤ) : ℝ))
          (fun q => a q.1) ⟨(i, k), h⟩ : EuclideanSpace ℝ κ) =
      (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
  ext k
  by_cases hk : k = k₀
  · subst hk; simp [ha]
  · simp [hk, valVec_apply]

omit [DecidableEq κ] in
/-- **Lemma 4.5.1 (Talagrand (4.134)), for any number of replicas.** Let the pivot column `k₀` of
the sign array `ζ` be `1` and the other entries independent uniform signs, `N ≥ 1`, `β > 0`. Let
`E` be a finite-dimensional real inner product space with a measure `μ₀` finite on compact sets,
`π r : E → ℝ^M` (`r ∈ ρ`, `ρ` finite and nonempty) linear contractions, `B ⊆ closedBall 0 R` a
measurable set with `μ₀ B ≠ 0`, and `V₀` continuous. The pressure
`φ = N⁻¹ log ∫_B exp (∑ i, ∑ r, log cosh (β ⟪η i, π r z⟫ + h i) + V₀ z) dμ₀`
satisfies `E (φ - E φ)^(2k) ≤ (256 β² |ρ|² R² k / N)^k` for every `k ≥ 1`. One replica
(`ρ = Unit`, `π = id`, `μ₀ = volume`) is the book's (4.134); two replicas on `B × B` give the
pressure of (4.145). -/
theorem integral_restrictedPressure_sub_integral_pow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hι : 0 < Fintype.card ι) {ρ E : Type*} [Fintype ρ] [Nonempty ρ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ₀ : Measure E} [IsFiniteMeasureOnCompacts μ₀] (π : ρ → E →L[ℝ] EuclideanSpace ℝ κ)
    (hπ : ∀ r z, ‖π r z‖ ≤ ‖z‖) {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (h : ι → ℝ)
    {B : Set E} (hBm : MeasurableSet B) (hB0 : μ₀ B ≠ 0)
    (hBR : B ⊆ Metric.closedBall 0 R) {V₀ : E → ℝ} (hV₀ : Continuous V₀) {k : ℕ} (hk : 1 ≤ k) :
    let F : Ω → ℝ := fun ω => (Fintype.card ι : ℝ)⁻¹ * Real.log (∫ z in B, Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
        EuclideanSpace ℝ κ), π r z⟫ + h i)) + V₀ z) ∂μ₀)
    Integrable (fun ω => (F ω - ∫ ω', F ω' ∂P) ^ (2 * k)) P ∧
      ∫ ω, (F ω - ∫ ω', F ω' ∂P) ^ (2 * k) ∂P ≤
        (256 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2 * k / Fintype.card ι) ^ k := by
  classical
  intro F
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.2 hι
  set n : ℝ := (Fintype.card ρ : ℝ) with hn
  have hnpos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set ν : {p : ι × κ // p.2 ≠ k₀} → Measure ℤˣ := fun _ => uniformOn (Set.univ : Set ℤˣ)
  set v : {p : ι × κ // p.2 ≠ k₀} → ℤˣ → ℝ := fun _ ε => ((ε : ℤ) : ℝ) with hv
  set row : ι → EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} → EuclideanSpace ℝ κ := fun i X =>
    WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ with hrowdef
  -- the replica rows `π r† (row i X)` in `E`
  set rowE : ι × ρ → EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} → E := fun p X =>
    ContinuousLinearMap.adjoint (π p.2) (row p.1 X) with hrowE
  have henergy : ∀ X (z : E), ∑ p, Real.log (Real.cosh (β * ⟪rowE p X, z⟫ + h p.1)) =
      ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) := fun X z => by
    rw [Fintype.sum_prod_type]
    simp only [hrowE, ContinuousLinearMap.adjoint_inner_left]
  set G : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} → ℝ := fun X =>
    N⁻¹ * Real.log (∫ z in B, Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) + V₀ z) ∂μ₀) with hG
  have : NeZero (μ₀.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hcont : ∀ X, Continuous fun z : E =>
      ∑ p, Real.log (Real.cosh (β * ⟪rowE p X, z⟫ + h p.1)) + V₀ z := fun X => by
    have hlog : ∀ p, Continuous fun z : E =>
        Real.log (Real.cosh (β * ⟪rowE p X, z⟫ + h p.1)) := fun p =>
      (Real.continuous_cosh.comp (by fun_prop)).log fun _ => (Real.cosh_pos _).ne'
    fun_prop
  have hint : ∀ X, Integrable (fun z => Real.exp
      (∑ p, Real.log (Real.cosh (β * ⟪rowE p X, z⟫ + h p.1)) + V₀ z)) (μ₀.restrict B) :=
    fun X => ((hcont X).rexp.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hBR
  have hRae : ∀ᵐ z ∂(μ₀.restrict B), ‖z‖ ≤ R :=
    (ae_restrict_iff' hBm).2 (ae_of_all _ fun z hz => mem_closedBall_zero_iff.1 (hBR hz))
  -- convex sublevel sets and the Lipschitz constant
  have hlinE : ∀ p X Y (a : ℝ), rowE p (a • X + (1 - a) • Y) = a • rowE p X + (1 - a) • rowE p Y :=
    fun p X Y a => by
      simp only [hrowE]
      rw [show row p.1 (a • X + (1 - a) • Y) = a • row p.1 X + (1 - a) • row p.1 Y from
        pivotRow_add_smul k₀ p.1 X Y a, map_add, map_smul, map_smul]
  have hconv : ConvexOn ℝ Set.univ G := by
    have := (convexOn_log_integral_exp_sum_log_cosh rowE hlinE β (fun p => h p.1) V₀
      (fun X => (hcont X).aemeasurable) hint).smul (inv_nonneg.2 hNpos.le)
    simpa only [smul_eq_mul, henergy] using this
  have hGconv : ∀ a, Convex ℝ {q | G q ≤ a} := fun a => by
    simpa only [Set.mem_univ, true_and] using hconv.convex_le a
  set L : ℝ := β * n * R * (Real.sqrt N)⁻¹ with hL
  have hLpos : 0 < L := by positivity
  have hadj : ∀ r (x : EuclideanSpace ℝ κ), ‖ContinuousLinearMap.adjoint (π r) x‖ ≤ ‖x‖ :=
    fun r x => by
      refine (ContinuousLinearMap.le_opNorm _ x).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simpa using hπ r z)
  have hlip : ∀ q ∈ Set.univ, ∀ q' ∈ Set.univ, G q - G q' ≤ L * ‖q - q'‖ := by
    intro q _ q' _
    have h1 := abs_log_integral_exp_sum_log_cosh_sub_le rowE β (fun p => h p.1) V₀ hRae hint q q'
    simp only [henergy] at h1
    rw [abs_of_pos hβ] at h1
    have h2 : ∑ p, ‖rowE p q - rowE p q'‖ ≤ n * (Real.sqrt N * ‖q - q'‖) := by
      calc ∑ p, ‖rowE p q - rowE p q'‖ ≤ ∑ p : ι × ρ, ‖row p.1 q - row p.1 q'‖ :=
            Finset.sum_le_sum fun p _ => by
              simpa only [hrowE, map_sub] using hadj p.2 (row p.1 q - row p.1 q')
        _ = n * ∑ i, ‖row i q - row i q'‖ := by
            rw [Fintype.sum_prod_type, hn, Finset.mul_sum]; simp
        _ ≤ n * (Real.sqrt N * ‖q - q'‖) :=
            mul_le_mul_of_nonneg_left (sum_norm_pivotRow_sub_le k₀ q q') hnpos.le
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
    calc G q - G q' ≤ N⁻¹ * (β * R * (n * (Real.sqrt N * ‖q - q'‖))) := by
          rw [hG, ← mul_sub]
          refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h1.trans ?_)) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L * ‖q - q'‖ := by
          rw [hL]
          field_simp
          rw [Real.sq_sqrt hNpos.le]
  -- the median tail on the product space, transported to `P`
  have hc : (Measure.pi ν).real {x | valVec v x ∈ (Set.univ : Set _)} = 1 := by simp
  obtain ⟨m, hm⟩ := exists_median_measureReal_abs_sub_ge_le ν (v := v) (D := 2) (by norm_num)
    (fun _ a b => abs_units_cast_sub_le a b) convex_univ hGconv hLpos hlip (by rw [hc]; norm_num)
  have hlaw' := hind.hasLaw_pi hlaw
  have hrowv : ∀ ω i, row i (valVec v fun q => ζ q.1 ω) =
      (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) :=
    fun ω => pivotRow_valVec k₀ (fun p => ζ p ω) (fun i => hpiv i ω)
  have hF : ∀ ω, F ω = G (valVec v fun q => ζ q.1 ω) := fun ω => by
    simp only [hG, hrowv]
    rfl
  set s : ℝ := 16 * β ^ 2 * n ^ 2 * R ^ 2 / N with hs
  have hspos : 0 < s := by positivity
  have htail : ∀ u, 0 < u → P.real {ω | u ≤ |F ω - m|} ≤ 4 * Real.exp (-(u ^ 2 / s)) := by
    intro u hu
    have e := hlaw'.measureReal_eq (p := fun x => u ≤ |G (valVec v x) - m|) .of_discrete
    have hset : {ω | u ≤ |F ω - m|} = {ω | u ≤ |G (valVec v fun q => ζ q.1 ω) - m|} := by
      ext ω; simp only [Set.mem_ofPred_eq, hF]
    rw [hset, e]
    refine (hm u hu.le).trans (le_of_eq ?_)
    rw [hc, sub_self, zero_add, div_one]
    congr 2
    rw [hs, hL, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    field_simp
    ring
  have hFm : AEMeasurable F P := by
    have : F = (fun x => G (valVec v x)) ∘ fun ω q => ζ q.1 ω := funext hF
    rw [this]
    exact (Measurable.of_discrete).comp_aemeasurable hlaw'.aemeasurable
  obtain ⟨hi, hle⟩ := integral_sub_integral_pow_le_of_measureReal_abs_sub_ge_le hFm m
    (by norm_num) hspos htail hk
  refine ⟨hi, hle.trans ?_⟩
  have hfac : ((k ! : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h4 : (4 : ℝ) ≤ 4 ^ k := le_self_pow₀ (by norm_num) (by omega)
  calc (4 : ℝ) ^ k * (4 * k ! * s ^ k) ≤ 4 ^ k * (4 ^ k * k ^ k * s ^ k) := by gcongr
    _ = (256 * β ^ 2 * n ^ 2 * R ^ 2 * k / N) ^ k := by
        rw [show (4 : ℝ) ^ k * (4 ^ k * k ^ k * s ^ k) = (4 * (4 * k) * s) ^ k by
          rw [mul_pow, mul_pow, mul_pow]; ring]
        congr 1
        rw [hs]
        field_simp
        ring

end SpinGlasses

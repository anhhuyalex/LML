/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulAddBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ExternalFieldSelection
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricEquations
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricSolution

/-!
# Convergence of the overlaps of the Hopfield model to the replica-symmetric solution

Under the hypotheses of Sections 4.5 and 4.6 of Talagrand's book (`β > 1`, `h > 0`,
`m = tanh (β m + h) > 0` and `M ≤ m⁴ N / (L β)`), the magnetization `μ_N`, the overlap `q_N` and the
noise overlap `r_N` satisfy the replica-symmetric equations with error `K N^{-1/4}`
(`exists_const_replicaSymmetric_equations`). Those equations have exactly one solution near
`(m², m)`, and the solution is stable, so `(μ_N, q_N, r_N)` is close to the solution as soon as it
lies in the rectangle where the map contracts. Theorem 4.4.4 of the book puts it there for large
`N`.

## Main results

* `SpinGlasses.IsHopfieldRSContraction.exists_const_abs_sub_le`: an approximate solution of the
  equations is close to the exact one.
* `SpinGlasses.exists_const_abs_magnetization_sub_le_and_noise_le`: the first localization of the
  averages.
* `SpinGlasses.exists_const_abs_overlap_sub_replicaSymmetric_le`: `(μ_N, q_N, r_N)` is within
  `K N^{-1/8}` of the solution at load `M / N`.
* `SpinGlasses.exists_const_tendsto_overlap_replicaSymmetric`: the limit when `N → ∞` and
  `M / N → α`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Sections 4.4-4.6.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Topology

namespace SpinGlasses

universe u v w

/-- If `r (1 - β (1 - q))² ≃ α q` up to `ε` and `q ≃ Q` up to `ε`, then
`√r ≃ √(α Q) / (1 - β (1 - Q))` up to a multiple of `√ε`. -/
private theorem abs_mul_sqrt_sub_mul_sqrt_div_le {α β q r Q D₁ ε : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq : |q| ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hD₁ : 0 < D₁) (hD : D₁ ≤ 1 - β * (1 - Q)) (hε : 0 ≤ ε) (h1 : |q - Q| ≤ ε)
    (h2 : |r * (1 - β * (1 - q)) ^ 2 - α * q| ≤ ε) :
    |β * √r - β * √(α * Q) / (1 - β * (1 - Q))| ≤
      β * √(2 + 2 * β + 4 * β ^ 2) / D₁ * √ε := by
  set D := 1 - β * (1 - Q) with hDdef
  have hDpos : 0 < D := hD₁.trans_le hD
  have hq' := abs_le.1 hq
  have hsum : |(1 - β * (1 - q)) + D| ≤ 2 + 4 * β := by
    have e1 : β * (1 - q) ≤ β * 2 := by gcongr; linarith
    have e2 : 0 ≤ β * (1 - q) := mul_nonneg hβ (by linarith)
    have e3 : β * (1 - Q) ≤ β * 1 := by gcongr; linarith
    have e4 : 0 ≤ β * (1 - Q) := mul_nonneg hβ (by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |r * D ^ 2 - α * Q| ≤ (2 + 2 * β + 4 * β ^ 2) * ε := by
    have hid : r * D ^ 2 - α * Q = (r * (1 - β * (1 - q)) ^ 2 - α * q) +
        α * (q - Q) - r * (β * (q - Q)) * ((1 - β * (1 - q)) + D) := by
      rw [hDdef]
      ring
    rw [hid]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hr, abs_of_nonneg hβ]
    calc _ ≤ ε + 1 * ε + 1 * (β * ε) * (2 + 4 * β) := by gcongr
      _ = _ := by ring
  have h4 := abs_sqrt_sub_sqrt_le_sqrt_abs_sub (r * D ^ 2) (α * Q)
  rw [Real.sqrt_mul hr, Real.sqrt_sq hDpos.le] at h4
  have h5 := h4.trans (Real.sqrt_le_sqrt h3)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 + 2 * β + 4 * β ^ 2) ε] at h5
  have hid : β * √r - β * √(α * Q) / D = β / D * (√r * D - √(α * Q)) := by field_simp
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ β / D₁ * (√(2 + 2 * β + 4 * β ^ 2) * √ε) := by gcongr
    _ = _ := by ring

/-- `𝔼 tanh²` is `2 β + 2 τ`-Lipschitz on the rectangle of the replica-symmetric map. -/
private theorem abs_overlap_sub_overlap_le {β h τ : ℝ} (hβ : 0 ≤ β) {p p' : ℝ × ℝ}
    (hp : p.2 ∈ Icc 0 τ) (hp' : p'.2 ∈ Icc 0 τ) :
    |∫ z, Real.tanh (p'.2 * z + (β * p'.1 + h)) ^ 2 ∂gaussianReal 0 1 -
      ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1| ≤
      (2 * β + 2 * τ) * dist p' p := by
  have h1 := (abs_integral_tanh_pow_mul_add_gaussianReal_sub_le (a := β * p.1 + h)
    (a' := β * p'.1 + h) hp hp').2
  have hτ : 0 ≤ τ := hp.1.trans hp.2
  have e1 : |β * p'.1 + h - (β * p.1 + h)| ≤ β * dist p' p := by
    rw [show β * p'.1 + h - (β * p.1 + h) = β * (p'.1 - p.1) by ring, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hβ
  have e2 : |p'.2 - p.2| ≤ dist p' p := le_max_right _ _
  calc _ ≤ _ := h1
    _ ≤ 2 * (β * dist p' p) + 2 * τ * dist p' p := by gcongr
    _ = _ := by ring

/-- A point `(μ', β √r')` of the rectangle at distance at most `x` from the solution, together with
`q'` within `ε` of its overlap, is close to the solution in the coordinates `μ`, `q`, `r`. -/
private theorem abs_sub_le_of_dist_le {α β h m τ μ q r μ' q' r' x ε : ℝ} (hβ : 1 < β)
    (hτβ : τ ≤ β) (hα : 0 ≤ α) (hC : IsHopfieldRSContraction α β h m τ)
    (hS : IsHopfieldRSSolution α β h m μ q r) (hr' : 0 ≤ r')
    (hp : (μ', β * √r') ∈ Icc (m - m / 40, 0) (m + m / 40, τ))
    (e2 : |q' - ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1| ≤ ε)
    (hd : dist (μ', β * √r') (μ, β * √r) ≤ x) :
    |μ' - μ| ≤ x ∧ |q' - q| ≤ ε + 4 * β * x ∧ |r' - r| ≤ 2 * x := by
  have hβ0 : 0 < β := by linarith
  have hx : 0 ≤ x := dist_nonneg.trans hd
  obtain ⟨hp₀, -⟩ := hC.isFixedPt_of_isHopfieldRSSolution hβ0.le hS
  have hsr {y : ℝ} (hy : β * √y ≤ τ) : √y ≤ 1 := by
    by_contra! h1
    linarith [mul_lt_mul_of_pos_left h1 hβ0]
  refine ⟨(le_max_left _ _).trans hd, ?_, ?_⟩
  · have h1 := abs_overlap_sub_overlap_le (h := h) hβ0.le (p := (μ, β * √r))
      (p' := (μ', β * √r')) ⟨hp₀.1.2, hp₀.2.2⟩ ⟨hp.1.2, hp.2.2⟩
    simp only [hS.overlap_eq] at h1
    have h2 : (2 * β + 2 * τ) * dist (μ', β * √r') (μ, β * √r) ≤ 4 * β * x :=
      mul_le_mul (by linarith) hd dist_nonneg (by positivity)
    linarith [abs_sub_le q' (∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1) q]
  · have h1 : |β * √r' - β * √r| ≤ x := (le_max_right _ _).trans hd
    rw [← mul_sub, abs_mul, abs_of_pos hβ0] at h1
    have h2 : |√r' - √r| ≤ β * |√r' - √r| := le_mul_of_one_le_left (abs_nonneg _) hβ.le
    have h3 : r' - r = (√r' - √r) * (√r' + √r) := by
      linear_combination -(Real.sq_sqrt hr') + Real.sq_sqrt (hS.variance_nonneg hα)
    rw [h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √r' + √r)]
    calc _ ≤ x * (1 + 1) := by
          gcongr
          exacts [h2.trans h1, hsr hp.2.2, hsr hp₀.2.2]
      _ = _ := by ring

/-- **An approximate solution of the replica-symmetric equations is close to the exact one.** The
constant `C` depends on `β` and `m` only, not on the load `α ∈ [0, 1]`. If `(μ', q', r')` lies in
the rectangle and solves the equations up to `ε`, its distance to the solution is at most
`C (ε + √ε)`. -/
theorem IsHopfieldRSContraction.exists_const_abs_sub_le {β h m τ : ℝ} (hβ : 1 < β) (hm : 0 < m)
    (hτβ : τ ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α μ q r : ℝ}, 0 ≤ α → α ≤ 1 → IsHopfieldRSContraction α β h m τ →
      IsHopfieldRSSolution α β h m μ q r → ∀ {μ' q' r' ε : ℝ}, 0 ≤ ε → 0 ≤ r' → |q'| ≤ 1 →
      (μ', β * √r') ∈ Icc (m - m / 40, 0) (m + m / 40, τ) →
      |μ' - ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ∂gaussianReal 0 1| ≤ ε →
      |q' - ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1| ≤ ε →
      |r' * (1 - β * (1 - q')) ^ 2 - α * q'| ≤ ε →
      |μ' - μ| ≤ C * (ε + √ε) ∧ |q' - q| ≤ C * (ε + √ε) ∧ |r' - r| ≤ C * (ε + √ε) := by
  have hβ0 : 0 < β := by linarith
  set D₁ := 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) with hD₁def
  set A := 1 + β * √(2 + 2 * β + 4 * β ^ 2) / |D₁| with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨1 + 4 * β * (4 / m ^ 2 * A), by positivity, ?_⟩
  intro α μ q r hα hα1 hC hS μ' q' r' ε hε hr' hq' hp e1 e2 e3
  obtain ⟨hp₀, hfix⟩ := hC.isFixedPt_of_isHopfieldRSSolution hβ0.le hS
  have hD₁ : 0 < D₁ := (hC.sqrt_div_lt _ (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)])).1
  set Q := ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1 with hQ
  have hD : D₁ ≤ 1 - β * (1 - Q) := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 (hC.abs_overlap_sub_le _ hp)).1 hβ0.le
    simp only [← hQ] at this
    linarith
  have hQ1 : Q ≤ 1 := by
    have : 0 ≤ ∫ z, (1 - Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2) ∂gaussianReal 0 1 :=
      integral_nonneg fun z => sub_nonneg.2 (abs_le.1 (Real.abs_tanh_sq_le_one _)).2
    rw [integral_one_sub_tanh_sq_mul_add_gaussianReal] at this
    linarith
  have hsr {x : ℝ} (hx : β * √x ≤ τ) : √x ≤ 1 := by
    by_contra! h1
    linarith [mul_lt_mul_of_pos_left h1 hβ0]
  have hr1 : r' ≤ 1 := by simpa using hsr hp.2.2
  have e4 := abs_mul_sqrt_sub_mul_sqrt_div_le hα hα1 hβ0.le hr' hr1 hq'
    (integral_nonneg fun z => sq_nonneg _) hQ1 hD₁ hD hε e2 e3
  have hε' : 0 ≤ √ε := Real.sqrt_nonneg ε
  -- the distance to the fixed point
  have hd : dist (μ', β * √r') (μ, β * √r) ≤ 4 / m ^ 2 * A * (ε + √ε) := by
    refine (hC.dist_le_of_isFixedPt hm hp hp₀ hfix).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)
    · rw [hopfieldRSMap_def, Real.dist_eq]
      refine e1.trans ?_
      linarith [mul_le_mul_of_nonneg_right hA1 (by positivity : 0 ≤ ε + √ε)]
    · rw [hopfieldRSMap_def, Real.dist_eq]
      refine e4.trans ?_
      rw [← abs_of_pos hD₁]
      have hc : 0 ≤ β * √(2 + 2 * β + 4 * β ^ 2) / |D₁| := by positivity
      rw [hA]
      linarith [mul_nonneg hc hε]
  set B := 4 / m ^ 2 * A with hB
  have hB0 : 0 ≤ B := by positivity
  have hBe0 : 0 ≤ B * (ε + √ε) := by positivity
  have hBe : B * (ε + √ε) ≤ β * (B * (ε + √ε)) := le_mul_of_one_le_left hBe0 hβ.le
  obtain ⟨s1, s2, s3⟩ := abs_sub_le_of_dist_le hβ hτβ hα hC hS hr' hp e2 hd
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Outside the event `ρ₀ ≤ dist (m(σ)) (m e_{k₀})`, the magnetization along `k₀` is within `ρ₀` of
`m` and the other coordinates have square sum at most `ρ₀²`; on the event, trivial bounds hold. -/
private theorem magnetization_bounds {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {m ρ₀ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hρ₀ : 0 ≤ ρ₀)
    (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    |hopfieldMagnetization η σ k₀ - m| ≤ ρ₀ + 2 * {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ)
        (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 σ ∧
      ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization η σ k ^ 2 ≤
        ρ₀ ^ 2 + Fintype.card κ * {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ)
          (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 σ := by
  set A := {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ) (m • EuclideanSpace.single k₀ (1 : ℝ))}
  have h1 (k : κ) := abs_hopfieldMagnetization_apply_le_one η σ k
  by_cases hA : σ ∈ A
  · simp only [Set.indicator_of_mem hA, Pi.one_apply, mul_one]
    refine ⟨?_, ?_⟩
    · have := abs_le.1 (h1 k₀)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · calc _ ≤ ∑ k ∈ Finset.univ.filter (· ≠ k₀), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => (sq_le_one_iff_abs_le_one _).2 (h1 k)
        _ ≤ Fintype.card κ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_le_univ _
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  · simp only [Set.indicator_of_notMem hA, mul_zero, add_zero]
    have hlt : ‖hopfieldMagnetization η σ - m • EuclideanSpace.single k₀ (1 : ℝ)‖ ≤ ρ₀ := by
      rw [← dist_eq_norm]
      exact (not_le.1 hA).le
    refine ⟨?_, ?_⟩
    · have h2 := (PiLp.norm_apply_le (hopfieldMagnetization η σ -
        m • EuclideanSpace.single k₀ (1 : ℝ)) k₀).trans hlt
      simpa [Real.norm_eq_abs] using h2
    · refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hlt 2)
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _)
      simp [(Finset.mem_filter.1 hk).2]

/-- For random probability measures `G ω`, `|𝔼 ∫ f ω ∂(G ω) - m| ≤ 𝔼 ∫ |f ω - m| ∂(G ω)`. -/
private theorem abs_integral_integral_sub_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
    {f : Ω → X → ℝ} {m : ℝ} (hf : ∀ ω, Integrable (f ω) (G ω))
    (hF : Integrable (fun ω => ∫ σ, f ω σ ∂G ω) P)
    (hm : Integrable (fun ω => ∫ σ, |f ω σ - m| ∂G ω) P) :
    |∫ ω, ∫ σ, f ω σ ∂G ω ∂P - m| ≤ ∫ ω, ∫ σ, |f ω σ - m| ∂G ω ∂P := by
  have h1 (ω : Ω) : ∫ σ, (f ω σ - m) ∂G ω = ∫ σ, f ω σ ∂G ω - m := by
    rw [integral_sub (hf ω) (integrable_const _)]
    simp
  have h2 : ∫ ω, ∫ σ, f ω σ ∂G ω ∂P - m = ∫ ω, ∫ σ, (f ω σ - m) ∂G ω ∂P := by
    simp only [h1]
    rw [integral_sub hF (integrable_const _)]
    simp
  rw [h2]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hm (ae_of_all _ fun ω => abs_integral_le_integral_abs))

/-- The load `M ≤ N a b / L` with `a, b ≤ 1 ≤ L` gives `M ≤ N`. -/
private theorem card_le_of_le_mul_div {M N a b L : ℝ} (hN : 0 ≤ N) (hL : 1 ≤ L) (ha : a ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) (h : M ≤ N * a * b / L) : M ≤ N := by
  refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hb0 ha).trans (hb.trans hL)) hN

/-- **First localization of the averages.** For `0 < ρ₀ ≤ m` and a load `M ≤ N ρ₀² m² / L`, the mean
magnetization along the first pattern is within `ρ₀ + K / N` of `m`, and the mean square sum of the
other overlaps is at most `ρ₀² + K / N`. This is Theorem 4.4.4 of Talagrand's book, averaged. -/
theorem exists_const_abs_magnetization_sub_le_and_noise_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - m| ≤ ρ₀ + K / Fintype.card ι ∧
      hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] ≤ ρ₀ ^ 2 + K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_integral_measureReal_spin_notNear_le.{u, v, w}
  refine ⟨L, hL, fun {m ρ₀} hm hρ₀ hρm {β h} hβ hh hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hm hρ₀ hρm hβ hh hroot
  refine ⟨8 * K ^ 3, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload
  let G : Ω → Measure (ι → ℤˣ) := fun ω => hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]
  let mag : Ω → (ι → ℤˣ) → EuclideanSpace ℝ κ := fun ω =>
    hopfieldMagnetization fun i k => ζ (i, k) ω
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hA := H k₀ hpiv hind hlaw hN hload
  set A : Ω → Set (ι → ℤˣ) := fun ω =>
    {σ | ρ₀ ≤ dist (mag ω σ) (m • EuclideanSpace.single k₀ (1 : ℝ))} with hAdef
  have hI (F : (ι × κ → ℤˣ) → (ι → ℤˣ) → ℝ) :
      Integrable (fun ω => ∫ σ, F (fun p => ζ p ω) σ ∂G ω) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun a =>
      ∫ σ, F a σ ∂(Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun i l => a (i, l)) σ)
  have hAi : Integrable (fun ω => (G ω).real (A ω)) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun a =>
      (Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun i l => a (i, l)) σ).real
          {σ | ρ₀ ≤ dist (hopfieldMagnetization (fun i l => a (i, l)) σ)
            (m • EuclideanSpace.single k₀ (1 : ℝ))}
  have hG0 : 0 ≤ ∫ ω, (G ω).real (A ω) ∂P := integral_nonneg fun ω => measureReal_nonneg
  have hNA : Fintype.card ι * ∫ ω, (G ω).real (A ω) ∂P ≤ 4 * K ^ 3 / Fintype.card ι := by
    refine (mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left
      (Real.exp_neg_le_natCast_div_pow (by positivity) 2) hK.le)) (Nat.cast_nonneg _)).trans_eq ?_
    field_simp
    norm_num
  obtain ⟨h2N, h0⟩ : 2 * (4 * K ^ 3 / Fintype.card ι) = 8 * K ^ 3 / Fintype.card ι ∧
    0 ≤ 4 * K ^ 3 / Fintype.card ι := ⟨by ring, by positivity⟩
  have hmean {f : Ω → (ι → ℤˣ) → ℝ} {a b : ℝ} := integral_integral_le_add_mul_measureReal
    (f := f) (a := a) (b := b) (fun ω => (Set.toFinite (A ω)).measurableSet.nullMeasurableSet) hAi
  have hb (ω : Ω) := magnetization_bounds k₀ hm hm1 hρ₀.le fun i l => ζ (i, l) ω
  constructor
  · refine (abs_integral_integral_sub_le (fun _ => .of_finite)
      (hI fun a σ => hopfieldMagnetization (fun i l => a (i, l)) σ k₀)
      (hI fun a σ => |hopfieldMagnetization (fun i l => a (i, l)) σ k₀ - m|)).trans
      ((hmean (fun _ _ => abs_nonneg _) fun ω σ => (hb ω σ).1).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hN1 hG0]
  · refine (hmean (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      fun ω σ => (hb ω σ).2).trans ?_
    have hκ := card_le_of_le_mul_div (by linarith) hL (pow_le_one₀ hρ₀.le (hρm.trans hm1))
      (sq_nonneg m) (pow_le_one₀ hm.le hm1) hload
    linarith [mul_le_mul_of_nonneg_right hκ hG0]

/-- For `x ≥ 1`, `1 / x ≤ x^{-1/8}` and `x^{-1/4} + √(x^{-1/4}) ≤ 2 x^{-1/8}`, with the constant
`K` inside. -/
private theorem add_sqrt_le_mul_rpow {K x : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) :
    1 / x ≤ x ^ (-(1 / 8 : ℝ)) ∧
      K * x ^ (-(1 / 4 : ℝ)) + √(K * x ^ (-(1 / 4 : ℝ))) ≤ (K + √K) * x ^ (-(1 / 8 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h2 : √(x ^ (-(1 / 4 : ℝ))) = x ^ (-(1 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  · rw [Real.sqrt_mul hK, h2, add_mul]
    gcongr

/-- The choice of the radius `ρ₀ = m / √(C₀ β)`, `C₀ = 6400 + 2 Λ`, in the first localization: the
rectangle of height `τ ≥ √(β / Λ) m` contains the averages as soon as `K / N ≤ δ`. -/
private theorem exists_radius {Λ β m τ : ℝ} (hΛ : 1 ≤ Λ) (hβ : 1 < β) (hm : 0 < m)
    (hτ : √(β / Λ) * m ≤ τ) :
    ∃ ρ₀ δ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ m ∧ ρ₀ ^ 2 = m ^ 2 / ((6400 + 2 * Λ) * β) ∧ 0 < δ ∧
      ρ₀ + δ ≤ m / 40 ∧ ∀ r, r ≤ ρ₀ ^ 2 + δ → β * √r ≤ τ := by
  have hβ0 : 0 < β := by linarith
  have hsq : (m / √((6400 + 2 * Λ) * β)) ^ 2 = m ^ 2 / ((6400 + 2 * Λ) * β) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have h80 : 80 ≤ √((6400 + 2 * Λ) * β) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul_of_nonneg_left hβ.le (by positivity : 0 ≤ 6400 + 2 * Λ)
    linarith
  have hρ : m / √((6400 + 2 * Λ) * β) ≤ m / 80 := by gcongr
  refine ⟨m / √((6400 + 2 * Λ) * β), min (m / 80) (m ^ 2 / (2 * Λ * β)),
    div_pos hm (by linarith), by linarith, hsq, by positivity, ?_, fun r hr => ?_⟩
  · linarith [min_le_left (m / 80) (m ^ 2 / (2 * Λ * β))]
  · have hle : r ≤ m ^ 2 / (Λ * β) := by
      refine hr.trans ?_
      have e1 : m ^ 2 / ((6400 + 2 * Λ) * β) ≤ m ^ 2 / (2 * Λ * β) := by
        gcongr
        linarith
      have e2 : m ^ 2 / (2 * Λ * β) + m ^ 2 / (2 * Λ * β) = m ^ 2 / (Λ * β) := by
        field_simp
        norm_num
      rw [hsq]
      linarith [min_le_right (m / 80) (m ^ 2 / (2 * Λ * β))]
    refine le_trans ?_ hτ
    calc β * √r ≤ β * √(m ^ 2 / (Λ * β)) := by gcongr
      _ = √(β ^ 2 * (m ^ 2 / (Λ * β))) := by
          rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0.le]
      _ = √(β / Λ * m ^ 2) := by
          congr 1
          field_simp
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]

/-- The two cases of the rate: a large system has error `C (ε + √ε)`, and a small one, with
`K₂ / N > δ`, has error `2 + K₂ / N`. -/
private theorem errors_le_mul_rpow {C K₁ K₂ δ N η ε : ℝ} (hC : 0 < C) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hδ : 0 < δ) (hN : 1 ≤ N) (hη : 0 < η) (h₁ : 1 / N ≤ η)
    (h₂ : ε + √ε ≤ (K₁ + √K₁) * η) :
    C * (ε + √ε) ≤ (C * (K₁ + √K₁) + (2 + K₂) * (K₂ / δ)) * η ∧
      (δ < K₂ / N → 2 + K₂ / N ≤ (C * (K₁ + √K₁) + (2 + K₂) * (K₂ / δ)) * η) := by
  refine ⟨?_, fun hlt => ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left h₂ hC.le
    have h4 : 0 ≤ (2 + K₂) * (K₂ / δ) * η := by positivity
    linarith
  · have h1 : 1 ≤ K₂ / δ * η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      have : K₂ / N ≤ K₂ * η := by
        rw [div_eq_mul_one_div]
        gcongr
      linarith
    have h2 : K₂ / N ≤ K₂ := div_le_self hK₂.le hN
    have h3 : 0 ≤ C * (K₁ + √K₁) * η := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 + K₂)
    linarith

/-- Trivial bounds for the distance to the solution, for small systems. -/
private theorem abs_sub_le_two_add {α β h m τ μ q r μ' q' r' ρ₀ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hm1 : m ≤ 1) (hτβ : τ ≤ β) (hC : IsHopfieldRSContraction α β h m τ)
    (hS : IsHopfieldRSSolution α β h m μ q r) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : ρ₀ ≤ 1 / 40)
    (hμ : |μ' - m| ≤ ρ₀ + x) (hq : |q'| ≤ 1) (hr₀ : 0 ≤ r') (hr₁ : r' ≤ ρ₀ ^ 2 + x)
    (hx : 0 ≤ x) : |μ' - μ| ≤ 2 + x ∧ |q' - q| ≤ 2 + x ∧ |r' - r| ≤ 2 + x := by
  have h1 := abs_le.1 hS.abs_magnetization_sub_le
  have h2 := abs_le.1 hμ
  have h3 := abs_le.1 hq
  have h4 := hS.overlap_mem_Icc
  have h5 := hS.variance_nonneg hα
  have h6 : r ≤ 1 := by
    have h7 : β * √r ≤ β * 1 := by
      rw [mul_one]
      exact (hC.isFixedPt_of_isHopfieldRSSolution hβ.le hS).1.2.2.trans hτβ
    simpa using le_of_mul_le_mul_left h7 hβ
  have h8 : ρ₀ ^ 2 ≤ 1 := pow_le_one₀ hρ₀ (by linarith)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [h4.2], by linarith [h4.1]⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The overlaps of the Hopfield model converge to the replica-symmetric solution.** There is a
universal `L ≥ 1` such that, for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)`, the
replica-symmetric equations have exactly one solution near `(m², m)` at every load
`α ∈ [0, m⁴ / (L β)]`, and there is `K > 0` with the following property. For the pattern array on
`Option ι × κ` (pattern `k₀` all ones, the other entries independent uniform signs) with
`M ≤ m⁴ N / (L β)`, `N = card ι + 1` and `M = card κ`, the magnetization `μ_N = ν(m_{k₀})`, the
overlap `q_N = ν(R_{1,2})` and the noise overlap `r_N = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` are within
`K N^{-1/8}` of the solution `(μ, q, r)` at load `M / N`. -/
theorem exists_const_abs_overlap_sub_replicaSymmetric_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      (∀ α : ℝ, 0 ≤ α → α ≤ m ^ 4 / (L * β) →
        ∃! x : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β h m x.1 x.2.1 x.2.2) ∧
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : Option ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : Option ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * (Fintype.card ι + 1) →
      ∀ {μ q r : ℝ}, IsHopfieldRSSolution (Fintype.card κ / (Fintype.card ι + 1)) β h m μ q r →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - μ| ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 8 : ℝ)) ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι + 1 : ℝ)] - q| ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 8 : ℝ)) ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] - r| ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_replicaSymmetric_equations.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_abs_magnetization_sub_le_and_noise_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  obtain ⟨hL₁₀, hL₂₀⟩ : 0 < L₁ ∧ 0 < L₂ := ⟨by linarith, by linarith⟩
  have hΛL : Λ ≤ L₁ + (6400 + 2 * Λ) * L₂ := by
    linarith [mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ 6400 + 2 * Λ)]
  refine ⟨L₁ + (6400 + 2 * Λ) * L₂, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hτ, hτβ, hC⟩ := H₃ β h m hβ hh.le hm hroot
  have hadm {α : ℝ} (hα : α ≤ m ^ 4 / ((L₁ + (6400 + 2 * Λ) * L₂) * β)) :=
    hopfield_load_admissible_of_le_div hΛ hΛL hβ hm hm1 hα
  refine ⟨fun α hα hα' => (hC α hα (hadm hα').2).existsUnique_isHopfieldRSSolution hβ0 hm hm1
    (le_trans (by positivity) hτ), ?_⟩
  obtain ⟨ρ₀, δ, hρ₀, hρm, hρsq, hδ, hρδ, hrad⟩ := exists_radius hΛ hβ hm hτ
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ hm hρ₀ hρm hβ.le hh hroot
  obtain ⟨C, hCpos, hstab⟩ := IsHopfieldRSContraction.exists_const_abs_sub_le (h := h) hβ hm hτβ
  refine ⟨C * (K₁ + √K₁) + (2 + K₂) * (K₂ / δ), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hload μ q r hS
  set N : ℝ := Fintype.card ι + 1 with hN
  obtain ⟨hN1, hN0⟩ : 1 ≤ N ∧ 0 < N := ⟨le_add_of_nonneg_left (Nat.cast_nonneg _), by positivity⟩
  have hcard : (Fintype.card (Option ι) : ℝ) = N := by simp [hN]
  have hα' : (Fintype.card κ : ℝ) / N ≤ m ^ 4 / ((L₁ + (6400 + 2 * Λ) * L₂) * β) :=
    (div_le_iff₀ hN0).2 hload
  obtain ⟨hα1, hreg⟩ := hadm hα'
  have hCα := hC _ (by positivity) hreg
  have hpos : 0 ≤ (6400 + 2 * Λ) * L₂ := by positivity
  obtain ⟨e1, e2, -, e4⟩ := H₁ k₀ hpiv hind hlaw (hload.trans (by
    gcongr
    linarith))
  obtain ⟨f1, f2⟩ := H₂ k₀ hpiv hind hlaw Fintype.card_pos (by
    rw [hcard, hρsq]
    refine hload.trans ?_
    calc _ ≤ m ^ 4 / ((6400 + 2 * Λ) * L₂ * β) * N := by gcongr; linarith
      _ = _ := by field_simp)
  obtain ⟨g1, g2, g3⟩ := hopfieldGibbs_overlap_parameters_le k₀ hpiv
    (fun q => (hlaw q).aemeasurable) β h (Finset.univ.filter (· ≠ k₀))
  rw [hcard] at f1 f2 g3
  obtain ⟨j1, j2⟩ := add_sqrt_le_mul_rpow hK₁.le hN1
  obtain ⟨u1, u2⟩ := errors_le_mul_rpow hCpos hK₁ hK₂ hδ hN1 (by positivity) j1 j2
  rcases le_or_gt (K₂ / N) δ with hle | hlt
  · have hmem := abs_le.1 (f1.trans (by linarith : ρ₀ + K₂ / N ≤ m / 40))
    obtain ⟨s1, s2, s3⟩ := hstab (by positivity) hα1 hCα hS (by positivity) g1 g3
      ⟨⟨by linarith, by positivity⟩, by linarith, hrad _ (g2.trans (f2.trans (by linarith)))⟩
      e1 e2 e4
    exact ⟨s1.trans u1, s2.trans u1, s3.trans u1⟩
  · obtain ⟨s1, s2, s3⟩ := abs_sub_le_two_add (by positivity) hβ0 hm1 hτβ hCα hS hρ₀.le
      (by linarith) f1 g3 g1 (g2.trans f2) (by positivity)
    exact ⟨s1.trans (u2 hlt), s2.trans (u2 hlt), s3.trans (u2 hlt)⟩

/-- If the pairs `(μ, β √r)` of solutions converge, then so do the solutions. -/
private theorem tendsto_solution_of_tendsto_pair {β h m μ q r : ℝ} (hβ : 0 < β) {I : Type*}
    {l : Filter I} {a : I → ℝ} {α : ℝ} {x : I → ℝ × ℝ × ℝ} (hα : 0 ≤ α)
    (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hx : ∀ᶠ i in l, IsHopfieldRSSolution (a i) β h m (x i).1 (x i).2.1 (x i).2.2)
    (hS : IsHopfieldRSSolution α β h m μ q r)
    (hlim : Tendsto (fun i => ((x i).1, β * √(x i).2.2)) l (𝓝 (μ, β * √r))) :
    Tendsto (fun i => (x i).1) l (𝓝 μ) ∧ Tendsto (fun i => (x i).2.1) l (𝓝 q) ∧
      Tendsto (fun i => (x i).2.2) l (𝓝 r) := by
  have h2 : Tendsto (fun i => β * √(x i).2.2) l (𝓝 (β * √r)) := hlim.snd_nhds
  refine ⟨hlim.fst_nhds, ?_, ?_⟩
  · have hbd : ∀ᶠ i in l, β * √(x i).2.2 ≤ β * √r + 1 :=
      (h2.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ => le_of_lt
    have h0 := (tendsto_iff_dist_tendsto_zero.1 hlim).const_mul (2 * β + 2 * (β * √r + 1))
    rw [mul_zero] at h0
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
    filter_upwards [hx, hbd] with i hi hb
    have := abs_overlap_sub_overlap_le (h := h) hβ.le (p := (μ, β * √r))
      (p' := ((x i).1, β * √(x i).2.2)) (τ := β * √r + 1) ⟨by positivity, by linarith⟩
      ⟨by positivity, hb⟩
    simpa only [hS.overlap_eq, hi.overlap_eq, ← Real.dist_eq] using this
  · have h3 := ((h2.div_const β).pow 2)
    have hr0 := hS.variance_nonneg hα
    simp only [mul_div_cancel_left₀ _ hβ.ne', Real.sq_sqrt hr0] at h3
    refine h3.congr' ?_
    filter_upwards [hx, ha] with i hi hai
    exact Real.sq_sqrt (hi.variance_nonneg hai)

/-- **The limits of the overlaps of the Hopfield model.** For `β > 1`, `h > 0`, the positive root
`m = tanh (β m + h)` and a load `0 ≤ α < m⁴ / (L β)`, consider any family of systems with
`N = card ι + 1 → ∞` and `M / N → α`. Then the magnetization `ν(m_{k₀})`, the overlap `ν(R_{1,2})`
and the noise overlap `ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` converge to the solution `(μ, q, r)` of the
replica-symmetric equations at load `α`. -/
theorem exists_const_tendsto_overlap_replicaSymmetric :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∀ {α : ℝ}, 0 ≤ α → α < m ^ 4 / (L * β) → ∀ {μ q r : ℝ}, IsHopfieldRSSolution α β h m μ q r →
      ∀ {I : Type*} {l : Filter I} {Ω : I → Type w} {ι : I → Type u} {κ : I → Type v}
      [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
      [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (k₀ : ∀ i, κ i)
      {ζ : ∀ i, Option (ι i) × κ i → Ω i → ℤˣ}, (∀ i j ω, ζ i (j, k₀ i) ω = 1) →
      (∀ i, iIndepFun (fun (q : {p : Option (ι i) × κ i // p.2 ≠ k₀ i}) => ζ i q.val) (P i)) →
      (∀ i, ∀ q : {p : Option (ι i) × κ i // p.2 ≠ k₀ i},
        HasLaw (ζ i q.val) (uniformOn (Set.univ : Set ℤˣ)) (P i)) →
      Tendsto (fun i => (Fintype.card (ι i) : ℝ) + 1) l atTop →
      Tendsto (fun i => (Fintype.card (κ i) : ℝ) / (Fintype.card (ι i) + 1)) l (𝓝 α) →
      Tendsto (fun i => hopfieldMeanMagnetization[P i, β, fun _ => h, ζ i; k₀ i]) l (𝓝 μ) ∧
      Tendsto (fun i => hopfieldMeanOverlap[P i, β, fun _ => h, ζ i;
        (Fintype.card (ι i) + 1 : ℝ)]) l (𝓝 q) ∧
      Tendsto (fun i => hopfieldMeanNoiseOverlap[P i, β, fun _ => h, ζ i; k₀ i]) l (𝓝 r) := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_overlap_sub_replicaSymmetric_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  refine ⟨L + Λ, by linarith, fun {β h m} hβ hh hm hroot {α} hα hαlt {μ q r} hS => ?_⟩
  intro I l Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hex, K, hK, H⟩ := H hβ hh hm hroot
  obtain ⟨-, -, hC⟩ := H₃ β h m hβ hh.le hm hroot
  have hLle : m ^ 4 / ((L + Λ) * β) ≤ m ^ 4 / (L * β) := by
    gcongr
    linarith
  have hadm {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ m ^ 4 / ((L + Λ) * β)) :
      IsHopfieldRSContraction a β h m (τ β m) :=
    hC a h0 (hopfield_load_admissible_of_le_div hΛ (by linarith) hβ hm hm1 ha).2
  set a : I → ℝ := fun i => (Fintype.card (κ i) : ℝ) / (Fintype.card (ι i) + 1) with haeq
  have ha0 (i : I) : 0 ≤ a i := by positivity
  have hle : ∀ᶠ i in l, a i ≤ m ^ 4 / ((L + Λ) * β) :=
    (hload.eventually (gt_mem_nhds hαlt)).mono fun _ => le_of_lt
  have hchoice (i : I) : ∃ x : ℝ × ℝ × ℝ, a i ≤ m ^ 4 / ((L + Λ) * β) →
      IsHopfieldRSSolution (a i) β h m x.1 x.2.1 x.2.2 := by
    by_cases hi : a i ≤ m ^ 4 / ((L + Λ) * β)
    · obtain ⟨x, hx, -⟩ := hex (a i) (ha0 i) (hi.trans hLle)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hchoice
  have hx' := hle.mono hx
  obtain ⟨t1, t2, t3⟩ := tendsto_solution_of_tendsto_pair hβ0 hα (Eventually.of_forall ha0) hx' hS
    ((hadm hα hαlt.le).tendsto_of_tendsto_load hβ0.le hm hload
      (hle.mono fun i hi => hadm (ha0 i) hi) hx' hS)
  have hzero : Tendsto (fun i => K * ((Fintype.card (ι i) : ℝ) + 1) ^ (-(1 / 8 : ℝ))) l (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hN).const_mul K
  have hfin {f : I → ℝ} {g : I → ℝ} {c : ℝ} (hg : Tendsto g l (𝓝 c))
      (hfg : ∀ᶠ i in l, |f i - g i| ≤ K * ((Fintype.card (ι i) : ℝ) + 1) ^ (-(1 / 8 : ℝ))) :
      Tendsto f l (𝓝 c) := by
    have h1 := (squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hfg) hzero).add hg
    simpa using h1
  have hall : ∀ᶠ i in l, _ := hle.mono fun i hi => H (k₀ i) (hpiv i) (hind i) (hlaw i)
    ((div_le_iff₀ (by positivity)).1 (hi.trans hLle)) (hx i hi)
  exact ⟨hfin t1 (hall.mono fun i hi => hi.1), hfin t2 (hall.mono fun i hi => hi.2.1),
    hfin t3 (hall.mono fun i hi => hi.2.2)⟩

end SpinGlasses

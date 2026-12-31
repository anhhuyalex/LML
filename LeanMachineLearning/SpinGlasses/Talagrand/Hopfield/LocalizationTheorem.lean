/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.DyadicCover
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizationRegion
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RadialMass
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ScaledMassBound

/-!
# Theorem 4.3.2: the smoothed Gibbs measure concentrates near the signed basis vectors

Talagrand, Section 4.3. Write `N = |ι|`, `M = |κ|` and `c (k, τ) = τ m eₖ` for the `2 M` signed
basis centers.

* `SpinGlasses.dist_signedBasis_ge`: distinct signed centers are at distance `≥ m`.
* `SpinGlasses.exists_const_integral_measureReal_smoothedGibbs_away_le`: there is a universal
  `L ≥ 1` such that for `0 < ρ₀ ≤ m` there is `K > 0` with
  `E Ḡ {z | ∀ (k, τ), ρ₀ < ‖z - τ m eₖ‖} ≤ K exp (-N / K)`
  whenever `M ≤ N ρ₀² m² / L`. The proof covers the set by the far region `{2 m ≤ ‖z‖}`
  (Proposition 4.3.6), the big ball (4.109), and the dyadic annuli (4.112) around each center.
* `SpinGlasses.exists_const_integral_measureReal_magnetizationGibbs_away_le`,
  `SpinGlasses.exists_const_integral_measureReal_spin_away_le`: the same bound for the magnetization
  law `G'` and for the Gibbs measure on the spins.

The first two theorems are for the rows `S (η i)`, where `S` fixes `e_{k₀}` and multiplies the other
coordinates by `s ∈ [0, 1]`, and for the set of points `z` such that `S z` is far from every center.
The constant `K` does not depend on `s`; the book has `s = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open Submodule (orthogonalScaling)
open scoped RealInnerProductSpace

universe u v w

namespace SpinGlasses

/-- Distinct signed basis centers `τ m eₖ` are at distance at least `m`. -/
theorem dist_signedBasis_ge {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℝ} (hm : 0 < m)
    {p q : κ × ℤˣ} (hpq : p ≠ q) :
    m ≤ dist ((((p.2 : ℤ) : ℝ) * m) • EuclideanSpace.single p.1 (1 : ℝ) :
        EuclideanSpace ℝ κ)
      ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ)) := by
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le _ p.1)
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  have hp : ((p.2 : ℤ) : ℝ) = 1 ∨ ((p.2 : ℤ) : ℝ) = -1 :=
    Int.units_cast_eq_one_or _
  have hq : ((q.2 : ℤ) : ℝ) = 1 ∨ ((q.2 : ℤ) : ℝ) = -1 :=
    Int.units_cast_eq_one_or _
  by_cases hk : p.1 = q.1
  · have hne : q.2 ≠ p.2 := fun h => hpq (Prod.ext hk h.symm)
    have hne' : ((q.2 : ℤ) : ℝ) ≠ ((p.2 : ℤ) : ℝ) := by
      intro h; exact hne (Units.ext (by exact_mod_cast h))
    simp only [hk, ite_true, Real.norm_eq_abs]
    rw [le_abs]
    rcases hp with h | h <;> rcases hq with h' | h' <;> rw [h, h'] at hne' ⊢ <;>
      first | exact absurd rfl hne' | (left; linarith) | (right; linarith)
  · simp only [hk, ite_false, Real.norm_eq_abs]
    rcases hp with h | h <;> simp [h, le_abs_self]

/-- Distance `≥ a` from every signed basis center gives distance `≥ a` from `± m eₖ'`. -/
private theorem away_of_dist {κ : Type*} [Fintype κ] [DecidableEq κ] {m a : ℝ}
    {z : EuclideanSpace ℝ κ}
    (hz : ∀ q : κ × ℤˣ, a ≤ dist z
      ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))) (k' : κ) :
    a ≤ ‖z - m • EuclideanSpace.single k' (1 : ℝ)‖ ∧
      a ≤ ‖z + m • EuclideanSpace.single k' (1 : ℝ)‖ := by
  refine ⟨?_, ?_⟩
  · simpa [dist_eq_norm] using hz (k', 1)
  · simpa [dist_eq_norm, sub_eq_add_neg] using hz (k', -1)

/-- **The covering of the proof of Theorem 4.3.2.** Let `μ` be a finite measure, `f` a map to `ℝ^κ`,
and `m / 2 ^ (l + 1) < ρ₀`. The mass of the points `x` with `f x` at distance `> ρ₀` from every
signed center `τ m eₖ` is at most the sum of the masses of the far region `{2 m ≤ ‖f x‖}`, of the
part of the ball of radius `2 m` at distance at least `m / 2` from every center, and of the dyadic
annuli around the centers. -/
private theorem measureReal_preimage_away_le {κ X : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → EuclideanSpace ℝ κ)
    {m ρ₀ : ℝ} (hm : 0 < m) {l : ℕ} (hl : m / 2 ^ (l + 1) < ρ₀) :
    μ.real (f ⁻¹' {z | ∀ q : κ × ℤˣ, ρ₀ < dist z
        ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))}) ≤
      μ.real (f ⁻¹' {z | 2 * m ≤ ‖z‖}) +
      μ.real (f ⁻¹' (Metric.closedBall 0 (2 * m) ∩ {z | ∀ q : κ × ℤˣ, m / 2 ≤ dist z
        ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})) +
      ∑ p : κ × ℤˣ, ∑ j ∈ Finset.Icc 1 l, μ.real (f ⁻¹' (Metric.closedBall
        ((((p.2 : ℤ) : ℝ) * m) • EuclideanSpace.single p.1 (1 : ℝ)) (m / 2 ^ j) ∩
          {z | ∀ q : κ × ℤˣ, m / 2 ^ (j + 1) ≤ dist z
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (le_trans (measureReal_union_le _ _)
    (add_le_add (measureReal_union_le _ _) (le_trans (measureReal_biUnion_finset_le _ _)
      (Finset.sum_le_sum fun p _ => measureReal_biUnion_finset_le _ _))))
  intro x hx
  by_cases hf : 2 * m ≤ ‖f x‖
  · exact Or.inl (Or.inl hf)
  · push Not at hf
    rcases Metric.dyadic_cover (fun p q hpq => dist_signedBasis_ge hm hpq) hl hx with hfar |
        ⟨p, j, hj1, hjl, h1, h2, h3⟩
    · exact Or.inl (Or.inr ⟨by simpa using hf.le, hfar⟩)
    · refine Or.inr ?_
      simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_Icc, exists_prop, true_and]
      exact ⟨p, j, ⟨hj1, hjl⟩, h2, h3⟩

/-- **The covering of the proof of Theorem 4.3.2, averaged.** Let `ν ω` be random finite measures
and let `B` bound the expected mass of each region in `measureReal_preimage_away_le`. Then the
expected mass of the points `x` with `f x` at distance `> ρ₀` from every signed center is at most
`(2 + 2 M l) B`, where `M` is the number of coordinates. -/
private theorem integral_measureReal_preimage_away_le {Ω κ X : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace X] (ν : Ω → Measure X)
    [∀ ω, IsFiniteMeasure (ν ω)] (f : X → EuclideanSpace ℝ κ)
    (hint : ∀ A, Integrable (fun ω => (ν ω).real (f ⁻¹' A)) P)
    {m ρ₀ B : ℝ} (hm : 0 < m) {l : ℕ} (hl : m / 2 ^ (l + 1) < ρ₀)
    (hfar : ∫ ω, (ν ω).real (f ⁻¹' {z | 2 * m ≤ ‖z‖}) ∂P ≤ B)
    (hbig : ∫ ω, (ν ω).real (f ⁻¹' (Metric.closedBall 0 (2 * m) ∩
      {z | ∀ q : κ × ℤˣ, m / 2 ≤ dist z
        ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})) ∂P ≤ B)
    (hann : ∀ p : κ × ℤˣ, ∀ j ∈ Finset.Icc 1 l, ∫ ω, (ν ω).real (f ⁻¹' (Metric.closedBall
      ((((p.2 : ℤ) : ℝ) * m) • EuclideanSpace.single p.1 (1 : ℝ)) (m / 2 ^ j) ∩
        {z | ∀ q : κ × ℤˣ, m / 2 ^ (j + 1) ≤ dist z
          ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})) ∂P ≤ B) :
    ∫ ω, (ν ω).real (f ⁻¹' {z | ∀ q : κ × ℤˣ, ρ₀ < dist z
        ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))}) ∂P ≤
      (2 + 2 * Fintype.card κ * l) * B := by
  have hs := integrable_finsetSum (Finset.univ : Finset (κ × ℤˣ)) fun p _ =>
    integrable_finsetSum (Finset.Icc 1 l) fun j _ => hint (Metric.closedBall
      ((((p.2 : ℤ) : ℝ) * m) • EuclideanSpace.single p.1 (1 : ℝ)) (m / 2 ^ j) ∩
        {z | ∀ q : κ × ℤˣ, m / 2 ^ (j + 1) ≤ dist z
          ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})
  refine (integral_mono (hint _) (((hint _).add (hint _)).add hs) fun ω =>
    measureReal_preimage_away_le (ν ω) f hm hl).trans ?_
  rw [integral_add' ((hint _).add (hint _)) hs, integral_add' (hint _) (hint _),
    integral_finsetSum _ fun p _ => integrable_finsetSum _ fun j _ => hint _]
  refine (add_le_add (add_le_add hfar hbig) (Finset.sum_le_sum fun p _ =>
    (integral_finsetSum _ fun j _ => hint _).trans_le (Finset.sum_le_sum (hann p)))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, Fintype.card_units_int]
  push_cast
  ring

/-- The two exponential terms of Proposition 4.3.6 are at most `exp (-(θ N))` each if
`θ ≤ 6 (m² / 15360)²`. A pure statement about real numbers. -/
private theorem far_terms_le {N m θ F C : ℝ} (hN : 0 ≤ N) (hF : 0 ≤ F) (hC : 5 + F ≤ C)
    (hθ : θ ≤ 6 * (m ^ 2 / 15360) ^ 2) :
    4 * Real.exp (-(6 * (N * (m ^ 2 / 15360) ^ 2))) + F * Real.exp (-(N * m ^ 4 / 24)) ≤
      C * Real.exp (-(θ * N)) := by
  have h := mul_le_mul_of_nonneg_right hθ hN
  have e1 : Real.exp (-(6 * (N * (m ^ 2 / 15360) ^ 2))) ≤ Real.exp (-(θ * N)) :=
    Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(N * m ^ 4 / 24)) ≤ Real.exp (-(θ * N)) :=
    Real.exp_le_exp.2 (by linarith [(by positivity : 0 ≤ N * m ^ 4)])
  linarith [mul_le_mul_of_nonneg_left e2 hF, Real.exp_pos (-(θ * N)),
    mul_le_mul_of_nonneg_right hC (Real.exp_pos (-(θ * N))).le]

/-- **The bounded regions of the proof of Theorem 4.3.2.** The expected mass that the smoothed
Gibbs measure gives to the points `z` with `S z` in the ball of radius `ρ` around `t eₖ` and at
distance at least `a` from every signed center `τ m eₖ`, for `ρ ≤ 4 a` and radii `ρ` at least `ρ₀`.
The bound depends on `ρ₀` but not on `ρ`. The big ball (4.109) is `t = 0`, `ρ = 2 m`, `a = m / 2`;
the annuli (4.112) are `t = τ m`, `ρ = m / 2 ^ j`, `a = m / 2 ^ (j + 1)`. -/
private theorem exists_const_integral_measureReal_closedBall_inter_far_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m → 0 < Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {ρ₀ θ : ℝ}, 0 < ρ₀ → θ ≤ ρ₀ ^ 2 * m ^ 2 / L →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {a ρ t : ℝ} (k : κ), |t| + ρ ≤ 2 * m → ρ₀ ≤ ρ → a ≤ m → ρ ≤ 4 * a →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s ⁻¹'
            (Metric.closedBall (t • EuclideanSpace.single k (1 : ℝ)) ρ ∩
              {z | ∀ q : κ × ℤˣ, a ≤ dist z
              ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})) ∂P ≤
        (5 + 2 / m) * Real.exp (-(θ * Fintype.card ι)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_integral_measureReal_smoothedGibbs_region_le.{u, v, w}
  refine ⟨L, hL1, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h m hβ hh hm hroot hN s hs0 hs1 ρ₀ θ hρ₀ hθ hload
    a ρ t k htρ hρ ham hρa
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hL0 : 0 < L := by linarith
  have ha : a / m * m = a := div_mul_cancel₀ a hm.ne'
  have hle : (Fintype.card ι : ℝ) * ρ₀ ^ 2 * m ^ 2 / L ≤ Fintype.card ι * ρ ^ 2 * m ^ 2 / L := by
    gcongr
  refine (hL k₀ hζ hβ hh hm hroot hN (ξ := a / m) k htρ (by linarith)
    (div_pos (by linarith) hm) ((div_le_one hm).2 ham) (by rwa [mul_assoc, ha]) (hload.trans hle)
    (Metric.isClosed_closedBall_inter_far _ _ ρ a).measurableSet Set.inter_subset_left
    (fun z hz k' => by rw [ha]; exact away_of_dist hz.2 k') hs0 hs1).trans ?_
  refine mul_le_mul (add_le_add_right (sqrt_sq_add_div_le hs0 hs1 hm hm1.le
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root (by linarith) hh hm hroot)) 5)
    (Real.exp_le_exp.2 (neg_le_neg (le_trans ?_ hle))) (Real.exp_pos _).le (by positivity)
  calc θ * Fintype.card ι ≤ ρ₀ ^ 2 * m ^ 2 / L * Fintype.card ι := by gcongr
    _ = _ := by ring

/-- **Theorem 4.3.2, smoothed form.** There is a universal `L ≥ 1` such that for `0 < ρ₀ ≤ m`
there is `K > 0` with the following property. With sign rows as in
`exists_const_integral_measureReal_smoothedGibbs_region_le`, `β ≥ 1`, `h ≥ 0`,
`m = tanh (β m + h)`, the load `M ≤ N ρ₀² m² / L`, and with `S` for `s ∈ [0, 1]` as there, the
smoothed Gibbs measure for the rows `S (η i)` gives to the set of points `z` with `S z` at distance
`> ρ₀` from every signed center `τ m eₖ` an expected mass at most `K exp (-N / K)`. -/
theorem exists_const_integral_measureReal_smoothedGibbs_away_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h : ℝ}, 1 ≤ β → 0 ≤ h → Real.tanh (β * m + h) = m → 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | ∀ q : κ × ℤˣ, ρ₀ < dist
              (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨Lr, hLr1, hLr⟩ :=
    exists_const_integral_measureReal_closedBall_inter_far_le.{u, v, w}
  obtain ⟨Lf, hLf1, hLf⟩ := exists_const_integral_measureReal_far_mass_le.{u, v, w}
  refine ⟨max Lr Lf, hLr1.trans (le_max_left _ _), fun {m ρ₀} hm hρ₀ hρm => ?_⟩
  have hLrL : Lr ≤ max Lr Lf := le_max_left _ _
  have hLfL : Lf ≤ max Lr Lf := le_max_right _ _
  set L := max Lr Lf
  obtain ⟨l, hl1, hl2⟩ := exists_nat_dyadic_scale hρ₀ hρm
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (6 * (m ^ 2 / 15360) ^ 2) (ρ₀ ^ 2 * m ^ 2 / L) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθ ▸ lt_min (by positivity) (by positivity)
  obtain ⟨K, hK0, hK⟩ := Real.exists_add_mul_mul_exp_neg_le hθ0 (A := 2 * (5 + 2 / m))
    (B := 2 * (5 + 2 / m) * l) (by positivity) (by positivity)
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h hβ hh hroot hN hload s hs0 hs1
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hloadr := hload.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hLrL)
  have hloadf : (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / Lf := by
    calc (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 2 * m ^ 2 / Lf := hload.trans (by gcongr)
      _ = Fintype.card ι * m ^ 4 / Lf := by ring
  have hMN : (Fintype.card κ : ℝ) ≤ Fintype.card ι :=
    hloadf.trans ((div_le_self (by positivity) hLf1).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hm.le hm1.le)))
  have hreg := fun a ρ t => hLr k₀ hζ hβ hh hm hroot hN hs0 hs1 hρ₀ (hθ.trans_le
    ((min_le_right _ _).trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hLrL)))
    hloadr (a := a) (ρ := ρ) (t := t)
  -- the covering by the far region, the big ball and the annuli
  refine (integral_measureReal_preimage_away_le (B := (5 + 2 / m) * Real.exp (-(θ *
    Fintype.card ι))) _ _ (fun A => integrable_comp_pivot_array k₀ hζ.apply_pivot
      hζ.aemeasurable fun a : ι × κ → ℤˣ => (hopfieldSmoothedGibbs β (fun _ => h)
        fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ))).real
    (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s ⁻¹' A)) hm hl2 ?_ ?_ ?_).trans ?_
  · exact (hLf k₀ hζ hβ hh hm hroot hN hloadf hs0 hs1).trans (far_terms_le
      (Nat.cast_nonneg _) (Real.sqrt_nonneg _) (add_le_add_right (sqrt_sq_add_div_le hs0 hs1 hm
        hm1.le (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root (by linarith) hh hm
          hroot)) 5) (hθ.trans_le (min_le_left _ _)))
  · simpa only [zero_smul] using hreg (m / 2) (2 * m) 0 k₀ (by simp) (by linarith)
      (by linarith) (by linarith)
  · intro p j hj
    have habs : |((p.2 : ℤ) : ℝ) * m| = m := by simp [abs_mul, abs_unit_intCast, hm.le]
    have hmj : m / 2 ^ j ≤ m := div_le_self hm.le (one_le_pow₀ (by norm_num))
    have hj2 : m / 2 ^ (j + 1) = m / 2 ^ j / 2 := by rw [pow_succ, div_div]
    have hj0 : 0 < m / 2 ^ j := by positivity
    exact hreg _ _ _ p.1 (by rw [habs]; linarith) (hl1.trans (div_le_div_of_nonneg_left hm.le
      (by positivity) (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.1 hj).2)))
      (by linarith) (by linarith)
  · refine le_trans ?_ (hK (Fintype.card ι) (Nat.cast_nonneg _))
    calc _ ≤ (2 + 2 * Fintype.card ι * l) * ((5 + 2 / m) * Real.exp (-(θ * Fintype.card ι))) := by
          gcongr
      _ = _ := by ring

/-- Square-root load bookkeeping for the transfer radius: `2 √(M / (β N)) ≤ ρ₀ / 2`. -/
private theorem two_mul_sqrt_le {M N β ρ₀ m L : ℝ} (hN : 0 < N) (hβ : 1 ≤ β) (hL : 1 ≤ L)
    (hρ₀ : 0 < ρ₀) (hm0 : 0 < m) (hm : m ≤ 1) (hM : M ≤ N * ρ₀ ^ 2 * m ^ 2 / (16 * L)) :
    2 * Real.sqrt (M / (β * N)) ≤ ρ₀ / 2 := by
  have h1 : N * ρ₀ ^ 2 * m ^ 2 / (16 * L) ≤ N * ρ₀ ^ 2 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : m ^ 2 ≤ L := by nlinarith
    have h2 : 0 ≤ N * ρ₀ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h2]
  have h3 : M / (β * N) ≤ (ρ₀ / 4) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : N * ρ₀ ^ 2 / 16 ≤ (ρ₀ / 4) ^ 2 * (β * N) := by
      have : 0 ≤ (ρ₀ / 4) ^ 2 * N := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hβ this]
    linarith
  have h4 : Real.sqrt (M / (β * N)) ≤ ρ₀ / 4 := Real.sqrt_le_iff.2 ⟨by positivity, h3⟩
  linarith

/-- **From the smoothed Gibbs measure to `G'` for the points far from given centers.** Let `A` be a
linear map with `‖A‖ ≤ 1` and let `ρ` be at least four times the scale `√(dim E / (β N))` of the
Gaussian noise. The `G'`-mass of the points `z` with `A z` at distance `> ρ` from every center
`c q` is at most `5 / 2` times the mass that the smoothed Gibbs measure gives to the points with
`A z` at distance `> ρ / 2` from every center. -/
theorem measureReal_hopfieldMagnetizationGibbs_away_le {ι E : Type*} {J : Sort*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : ι → E) {β ρ : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι) (h : ι → ℝ)
    {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (c : J → E)
    (hr : 2 * √(finrank ℝ E / (β * Fintype.card ι)) ≤ ρ / 2) :
    (hopfieldMagnetizationGibbs β h x).real {z | ∀ q, ρ < dist (A z) (c q)} ≤
      5 / 2 * (hopfieldSmoothedGibbs β h x).real {z | ∀ q, ρ / 2 < dist (A z) (c q)} := by
  refine measureReal_hopfieldMagnetizationGibbs_le_five_halves_mul _ hβ hN _ hr ?_
  intro z hz y hy q
  have hy' : ‖y‖ ≤ ρ / 2 := by simpa using hy
  have h1 := dist_triangle (A z) (A (z + y)) (c q)
  have h2 : dist (A z) (A (z + y)) ≤ ‖y‖ := by
    rw [map_add, dist_self_add_right]
    exact A.le_of_opNorm_le_of_le hA le_rfl |>.trans_eq (one_mul _)
  linarith [hz q]

/-- A factor `c ≥ 1` is absorbed in the constant `K` of `K exp (-x / K)`. -/
private theorem mul_mul_exp_neg_div_le {c K x : ℝ} (hc : 1 ≤ c) (hK : 0 < K) (hx : 0 ≤ x) :
    c * (K * Real.exp (-(x / K))) ≤ c * K * Real.exp (-(x / (c * K))) := by
  rw [← mul_assoc]
  gcongr
  exact le_mul_of_one_le_left hK.le hc

/-- **Theorem 4.3.2 for the magnetization Gibbs measure `G'`.** There is a universal `L ≥ 1` such
that for `0 < ρ₀ ≤ m` there is `K > 0` with the following property. With random sign rows,
`β ≥ 1`, `h ≥ 0`, `m = tanh (β m + h)`, the load `M ≤ N ρ₀² m² / L`, and `S` for `s ∈ [0, 1]` as in
the smoothed form, the law `G'` for the rows `S (η i)` satisfies
`E G' {z | ∀ (k, τ), ρ₀ < ‖S z - τ m eₖ‖} ≤ K exp (-N / K)`. -/
theorem exists_const_integral_measureReal_magnetizationGibbs_away_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h : ℝ}, 1 ≤ β → 0 ≤ h → Real.tanh (β * m + h) = m → 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          {z | ∀ q : κ × ℤˣ, ρ₀ < dist
              (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_integral_measureReal_smoothedGibbs_away_le.{u, v, w}
  refine ⟨16 * L, by linarith, fun {m ρ₀} hm hρ₀ hρm => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hL hm (half_pos hρ₀) (by linarith)
  refine ⟨5 / 2 * K, by positivity, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h hβ hh hroot hN hload s hs0 hs1
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hL0 : 0 < L := by linarith
  have hload' : (Fintype.card κ : ℝ) ≤
      Fintype.card ι * (ρ₀ / 2) ^ 2 * m ^ 2 / L := by
    refine hload.trans ?_
    have hX : 0 ≤ (Fintype.card ι : ℝ) * ρ₀ ^ 2 * m ^ 2 := by positivity
    have e : (Fintype.card ι : ℝ) * (ρ₀ / 2) ^ 2 * m ^ 2 =
        (Fintype.card ι : ℝ) * ρ₀ ^ 2 * m ^ 2 / 4 := by ring
    rw [div_le_div_iff₀ (by positivity) hL0, e]
    nlinarith [mul_nonneg hX hL0.le]
  have hS := hK k₀ hζ hβ hh hroot hN hload' hs0 hs1
  have hr : 2 * Real.sqrt (finrank ℝ (EuclideanSpace ℝ κ) / (β * Fintype.card ι)) ≤ ρ₀ / 2 := by
    rw [finrank_euclideanSpace]
    exact two_mul_sqrt_le hNr hβ (le_trans (le_refl _) hL1) hρ₀ hm hm1.le hload
  have hpt := fun ω => measureReal_hopfieldMagnetizationGibbs_away_le mappedPatternRows[
      orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω] hβ0 hN (fun _ => h)
    (Submodule.opNorm_orthogonalScaling_le_one (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ))
      (abs_le.2 ⟨by linarith, hs1⟩))
    (fun q : κ × ℤˣ => (((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ)) hr
  -- from here on the set of the smoothed Gibbs measure is a variable
  obtain ⟨C, hC⟩ : ∃ C, C = {z | ∀ q : κ × ℤˣ, ρ₀ / 2 < dist
    (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s z)
    ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} := ⟨_, rfl⟩
  rw [← hC] at hS
  simp only [← hC] at hpt
  have hint : Integrable (fun ω =>
      (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real C) P :=
    integrable_comp_pivot_array k₀ hζ.apply_pivot hζ.aemeasurable
      fun a => (hopfieldSmoothedGibbs β (fun _ => h) fun i =>
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real C
  calc _ ≤ ∫ ω, 5 / 2 *
          (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
              orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real C ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => measureReal_nonneg)
          (hint.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = 5 / 2 *
          ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
              orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real C ∂P :=
        integral_const_mul _ _
    _ ≤ 5 / 2 * (K * Real.exp (-(Fintype.card ι / K))) := by gcongr
    _ ≤ _ := mul_mul_exp_neg_div_le (by norm_num) hK0 hNr.le

/-- **Theorem 4.3.2 (Talagrand), spin-event form.** There is a universal `L ≥ 1` such that for
`0 < ρ₀ ≤ m` there is `K > 0` with the following property. For the Hopfield Hamiltonian with
random sign patterns `ζ (i, k)` (the first pattern identically one, the others independent uniform
signs), `β ≥ 1`, `h ≥ 0`, `m = tanh (β m + h)` and the load `M ≤ N ρ₀² m² / L`, the expected Gibbs
mass of the spin configurations whose magnetization `N⁻¹ ∑ σ i • η i` is at distance `> ρ₀` from
every `± m eₖ` is at most `K exp (-N / K)`. -/
theorem exists_const_integral_measureReal_spin_away_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h : ℝ}, 1 ≤ β → 0 ≤ h → Real.tanh (β * m + h) = m → 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∫ ω, (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ∀ q : κ × ℤˣ, ρ₀ < dist ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
            (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_integral_measureReal_magnetizationGibbs_away_le.{u, v, w}
  refine ⟨L, hL1, fun {m ρ₀} hm hρ₀ hρm => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hL hm hρ₀ hρm
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h hβ hh hroot hN hload
  have hopen : MeasurableSet {z : EuclideanSpace ℝ κ | ∀ q : κ × ℤˣ, ρ₀ < dist z
      ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} := by
    simp only [Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun q =>
      isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  have h1 := hK k₀ hζ hβ hh hroot hN hload zero_le_one le_rfl
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply] at h1
  refine le_of_eq_of_le ?_ h1
  congr 1
  funext ω
  exact (measureReal_hopfieldMagnetizationGibbs_eq_spin β (fun _ => h)
    (fun i k => ζ (i, k) ω) hN hopen).symm

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.DyadicCover
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizationRegion
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RadialMass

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

/-- Rate bookkeeping: `N θ ≤ N ρ² m² / Lr` once `ρ₀ ≤ ρ`, `Lr ≤ L`, `θ ≤ ρ₀² m² / L`. -/
private theorem rate_le {N θ ρ₀ ρ m L Lr : ℝ} (hN : 0 ≤ N) (hLr : 0 < Lr) (hLrL : Lr ≤ L)
    (hρ₀ : 0 ≤ ρ₀) (hρ : ρ₀ ≤ ρ) (hθ : θ ≤ ρ₀ ^ 2 * m ^ 2 / L) :
    N * θ ≤ N * ρ ^ 2 * m ^ 2 / Lr := by
  have h1 : ρ₀ ^ 2 * m ^ 2 / L ≤ ρ ^ 2 * m ^ 2 / Lr := by
    gcongr
  calc N * θ ≤ N * (ρ ^ 2 * m ^ 2 / Lr) := by gcongr; exact hθ.trans h1
    _ = N * ρ ^ 2 * m ^ 2 / Lr := by ring

/-- Load bookkeeping: `M ≤ N ρ₀² m² / L` implies `M ≤ N ρ² m² / Lr` for `ρ₀ ≤ ρ`, `Lr ≤ L`. -/
private theorem load_le {N M ρ₀ ρ m L Lr : ℝ} (hN : 0 ≤ N) (hLr : 0 < Lr) (hLrL : Lr ≤ L)
    (hρ₀ : 0 ≤ ρ₀) (hρ : ρ₀ ≤ ρ) (hM : M ≤ N * ρ₀ ^ 2 * m ^ 2 / L) :
    M ≤ N * ρ ^ 2 * m ^ 2 / Lr := by
  refine hM.trans ?_
  gcongr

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
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      ∀ {β h : ℝ}, 1 ≤ β → 0 ≤ h → Real.tanh (β * m + h) = m → 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real
          {z | ∀ q : κ × ℤˣ, ρ₀ < dist (patternScaling[k₀, s] z)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨Lr, hLr1, hLr⟩ := exists_const_integral_measureReal_smoothedGibbs_region_le.{u, v, w}
  obtain ⟨Lf, hLf1, hLf⟩ := exists_const_integral_measureReal_far_mass_le.{u, v, w}
  have hLrL : Lr ≤ max Lr Lf := le_max_left _ _
  have hLfL : Lf ≤ max Lr Lf := le_max_right _ _
  refine ⟨max Lr Lf, le_trans hLr1 hLrL, ?_⟩
  intro m ρ₀ hm hρ₀ hρm
  set L := max Lr Lf with hLdef
  have hL0 : 0 < L := by linarith
  obtain ⟨l, hl1, hl2⟩ := exists_nat_dyadic_scale hρ₀ hρm
  set θ₁ : ℝ := 6 * (m ^ 2 / 15360) ^ 2 with hθ₁
  set θ₂ : ℝ := ρ₀ ^ 2 * m ^ 2 / L with hθ₂
  set θ : ℝ := min θ₁ θ₂ with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  obtain ⟨K, hK0, hK⟩ := Real.exists_add_mul_mul_exp_neg_le hθ0 (A := 2 * (5 + 2 / m))
    (B := 2 * (5 + 2 / m) * l) (by positivity) (by positivity)
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw β h hβ hh hroot hN hload s hs0 hs1
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set M : ℝ := (Fintype.card κ : ℝ) with hMdef
  have hMN : M ≤ N := by
    refine hload.trans ((div_le_iff₀ hL0).2 ?_)
    have h1 : ρ₀ ^ 2 * m ^ 2 ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hρ₀.le (by linarith))
      (pow_le_one₀ hm.le hm1.le) (sq_nonneg _) zero_le_one
    linarith [mul_le_mul_of_nonneg_left h1 hNr.le,
      mul_le_mul_of_nonneg_left (hLr1.trans hLrL) hNr.le]
  have hF : 5 + √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) ≤ 5 + 2 / m :=
    add_le_add_right (sqrt_sq_add_div_le hs0 hs1 hm hm1.le
      (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root (by linarith) hh hm hroot)) 5
  -- the mass function
  let g : Set (EuclideanSpace ℝ κ) → Ω → ℝ := fun A ω =>
    (hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real
      (patternScaling[k₀, s] ⁻¹' A)
  have hint : ∀ A, Integrable (g A) P := fun A =>
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable)
      (fun a : ι × κ → ℤˣ => (hopfieldSmoothedGibbs β (fun _ => h)
        fun i => patternScaling[k₀, s]
          (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real
            (patternScaling[k₀, s] ⁻¹' A))
  -- the covering sets
  set cc : κ × ℤˣ → EuclideanSpace ℝ κ :=
    fun q => (((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ) with hcc
  set Aw : Set (EuclideanSpace ℝ κ) := {z | ∀ q, ρ₀ < dist z (cc q)} with hAw
  set Far : Set (EuclideanSpace ℝ κ) := {z | 2 * m ≤ ‖z‖} with hFar
  set Big : Set (EuclideanSpace ℝ κ) :=
    Metric.closedBall 0 (2 * m) ∩ {z | ∀ q, m / 2 ≤ dist z (cc q)} with hBig
  set Ann : κ × ℤˣ → ℕ → Set (EuclideanSpace ℝ κ) := fun p j =>
    Metric.closedBall (cc p) (m / 2 ^ j) ∩ {z | ∀ q, m / 2 ^ (j + 1) ≤ dist z (cc q)} with hAnn
  have hexpθ : ∀ r : ℝ, N * θ ≤ r → Real.exp (-r) ≤ Real.exp (-(θ * N)) := fun r hr =>
    Real.exp_le_exp.2 (by linarith)
  -- the far region
  have hFarB : ∫ ω, g Far ω ∂P ≤ (5 + 2 / m) * Real.exp (-(θ * N)) := by
    have hload' : M ≤ N * m ^ 4 / Lf := by
      have := load_le (m := m) hNr.le (by linarith) hLfL hρ₀.le hρm hload
      calc M ≤ N * m ^ 2 * m ^ 2 / Lf := this
        _ = N * m ^ 4 / Lf := by ring
    have h1 := hLf k₀ hpiv hind hlaw hβ hh hm hroot hN hload' hs0 hs1
    have e1 : Real.exp (-(6 * (N * (m ^ 2 / 15360) ^ 2))) ≤ Real.exp (-(θ * N)) :=
      Real.exp_le_exp.2 (by
        have : θ ≤ θ₁ := min_le_left _ _
        have h2 := mul_le_mul_of_nonneg_right this hNr.le
        rw [hθ₁] at h2
        linarith)
    have e2 : Real.exp (-(N * m ^ 4 / 24)) ≤ Real.exp (-(θ * N)) :=
      Real.exp_le_exp.2 (by
        have : θ ≤ θ₁ := min_le_left _ _
        have h2 := mul_le_mul_of_nonneg_right this hNr.le
        rw [hθ₁] at h2
        linarith [(by positivity : 0 ≤ N * m ^ 4)])
    refine h1.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num))
      (mul_le_mul_of_nonneg_left e2 (Real.sqrt_nonneg _))) ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  -- the big ball
  have hBigB : ∫ ω, g Big ω ∂P ≤ (5 + 2 / m) * Real.exp (-(θ * N)) := by
    have hmeas : MeasurableSet Big :=
      (Metric.isClosed_closedBall_inter_far cc 0 (2 * m) (m / 2)).measurableSet
    have h1 := hLr k₀ hpiv hind hlaw hβ hh hm hroot hN (ξ := 1 / 2) (ρ := 2 * m) (t := 0) k₀
      (by simp) (by linarith) (by norm_num) (by norm_num) (by linarith)
      (load_le (m := m) hNr.le (by linarith) hLrL hρ₀.le (by linarith : ρ₀ ≤ 2 * m) hload)
      hmeas (by
        intro z hz
        have := hz.1
        simpa using this)
      (fun z hz k' => by
        have := away_of_dist (m := m) (a := m / 2) hz.2 k'
        exact ⟨by linarith [this.1], by linarith [this.2]⟩) hs0 hs1
    have e := hexpθ _ (rate_le (m := m) (θ := θ) hNr.le (by linarith) hLrL hρ₀.le
      (by linarith : ρ₀ ≤ 2 * m) (min_le_right _ _))
    exact h1.trans (mul_le_mul hF e (Real.exp_pos _).le (by positivity))
  -- the annuli
  have hAnnB : ∀ p : κ × ℤˣ, ∀ j ∈ Finset.Icc 1 l,
      ∫ ω, g (Ann p j) ω ∂P ≤ (5 + 2 / m) * Real.exp (-(θ * N)) := by
    intro p j hj
    rw [Finset.mem_Icc] at hj
    have hpow : (0 : ℝ) < 2 ^ j := by positivity
    have hρj : ρ₀ ≤ m / 2 ^ j := hl1.trans
      (div_le_div_of_nonneg_left hm.le hpow (pow_le_pow_right₀ (by norm_num) hj.2))
    have hmj : m / 2 ^ j ≤ m := div_le_self hm.le (one_le_pow₀ (by norm_num))
    have habs : |((p.2 : ℤ) : ℝ) * m| = m := by
      rw [abs_mul, abs_of_pos hm, abs_unit_intCast, one_mul]
    have hξ : (1 : ℝ) / 2 ^ (j + 1) * m = m / 2 ^ (j + 1) := by ring
    have hmeas : MeasurableSet (Ann p j) :=
      (Metric.isClosed_closedBall_inter_far cc (cc p) (m / 2 ^ j) (m / 2 ^ (j + 1))).measurableSet
    have h1 := hLr k₀ hpiv hind hlaw hβ hh hm hroot hN (ξ := 1 / 2 ^ (j + 1))
      (ρ := m / 2 ^ j) (t := ((p.2 : ℤ) : ℝ) * m) p.1
      (by rw [habs]; linarith) (by positivity) (by positivity)
      (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      (by
        have : (4 : ℝ) * (1 / 2 ^ (j + 1)) * m = 2 * (m / 2 ^ j) := by
          rw [pow_succ]; field_simp; ring
        rw [this]; have : 0 ≤ m / 2 ^ j := by positivity
        linarith)
      (load_le (m := m) hNr.le (by linarith) hLrL hρ₀.le hρj hload)
      hmeas Set.inter_subset_left
      (fun z hz k' => by
        have := away_of_dist (m := m) (a := m / 2 ^ (j + 1)) hz.2 k'
        rw [hξ]; exact this) hs0 hs1
    have e := hexpθ _ (rate_le (m := m) (θ := θ) hNr.le (by linarith) hLrL hρ₀.le hρj
      (min_le_right _ _))
    exact h1.trans (mul_le_mul hF e (Real.exp_pos _).le (by positivity))
  -- sum up
  calc ∫ ω, g Aw ω ∂P ≤ (2 + 2 * M * l) * ((5 + 2 / m) * Real.exp (-(θ * N))) :=
        integral_measureReal_preimage_away_le _ _ hint hm hl2 hFarB hBigB hAnnB
    _ ≤ (2 + 2 * N * l) * ((5 + 2 / m) * Real.exp (-(θ * N))) := by gcongr
    _ = (2 * (5 + 2 / m) + 2 * (5 + 2 / m) * l * N) * Real.exp (-(θ * N)) := by ring
    _ ≤ K * Real.exp (-(N / K)) := hK (Fintype.card ι) (Nat.cast_nonneg _)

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
    rw [dist_eq_norm, ← map_sub, sub_add_cancel_left, map_neg, norm_neg]
    exact A.le_of_opNorm_le_of_le hA le_rfl |>.trans_eq (one_mul _)
  linarith [hz q]

/-- **Theorem 4.3.2 for the magnetization Gibbs measure `G'`.** There is a universal `L ≥ 1` such
that for `0 < ρ₀ ≤ m` there is `K > 0` with the following property. With random sign rows,
`β ≥ 1`, `h ≥ 0`, `m = tanh (β m + h)`, the load `M ≤ N ρ₀² m² / L`, and `S` for `s ∈ [0, 1]` as in
the smoothed form, the law `G'` for the rows `S (η i)` satisfies
`E G' {z | ∀ (k, τ), ρ₀ < ‖S z - τ m eₖ‖} ≤ K exp (-N / K)`. -/
theorem exists_const_integral_measureReal_magnetizationGibbs_away_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      ∀ {β h : ℝ}, 1 ≤ β → 0 ≤ h → Real.tanh (β * m + h) = m → 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldMagnetizationGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real
          {z | ∀ q : κ × ℤˣ, ρ₀ < dist (patternScaling[k₀, s] z)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_integral_measureReal_smoothedGibbs_away_le.{u, v, w}
  refine ⟨16 * L, by linarith, ?_⟩
  intro m ρ₀ hm hρ₀ hρm
  obtain ⟨K, hK0, hK⟩ := hL hm (half_pos hρ₀) (by linarith)
  refine ⟨5 / 2 * K, by positivity, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw β h hβ hh hroot hN hload s hs0 hs1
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
  have hS := hK k₀ hpiv hind hlaw hβ hh hroot hN hload' hs0 hs1
  have hr : 2 * Real.sqrt (finrank ℝ (EuclideanSpace ℝ κ) / (β * Fintype.card ι)) ≤ ρ₀ / 2 := by
    rw [finrank_euclideanSpace]
    exact two_mul_sqrt_le hNr hβ (le_trans (le_refl _) hL1) hρ₀ hm hm1.le hload
  have hpt := fun ω => measureReal_hopfieldMagnetizationGibbs_away_le
    scaledPatternRows[k₀, s; ζ, ω] hβ0 hN (fun _ => h)
    (opNorm_smul_id_add_smul_starProjection_le_one (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ))
      (abs_le.2 ⟨by linarith, hs1⟩))
    (fun q : κ × ℤˣ => (((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ)) hr
  -- from here on the set of the smoothed Gibbs measure is a variable
  obtain ⟨C, hC⟩ : ∃ C, C = {z | ∀ q : κ × ℤˣ, ρ₀ / 2 < dist (patternScaling[k₀, s] z)
    ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} := ⟨_, rfl⟩
  rw [← hC] at hS
  simp only [← hC] at hpt
  have hint : Integrable (fun ω =>
      (hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real C) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable)
      fun a => (hopfieldSmoothedGibbs β (fun _ => h) fun i => patternScaling[k₀, s]
        (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real C
  calc _ ≤ ∫ ω, 5 / 2 *
          (hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real C ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => measureReal_nonneg)
          (hint.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = 5 / 2 *
          ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real C ∂P :=
        integral_const_mul _ _
    _ ≤ 5 / 2 * (K * Real.exp (-(Fintype.card ι / K))) := by gcongr
    _ ≤ 5 / 2 * (K * Real.exp (-(Fintype.card ι / (5 / 2 * K)))) := by
        have : (Fintype.card ι : ℝ) / (5 / 2 * K) ≤ Fintype.card ι / K := by
          gcongr; linarith
        gcongr
    _ = 5 / 2 * K * Real.exp (-(Fintype.card ι / (5 / 2 * K))) := by ring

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
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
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
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw β h hβ hh hroot hN hload
  classical
  have hopen : MeasurableSet {z : EuclideanSpace ℝ κ | ∀ q : κ × ℤˣ, ρ₀ < dist z
      ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} := by
    simp only [Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun q =>
      isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  have h1 := hK k₀ hpiv hind hlaw hβ hh hroot hN hload zero_le_one le_rfl
  simp only [one_smul_id_add_smul_starProjection, ContinuousLinearMap.id_apply] at h1
  refine le_of_eq_of_le ?_ h1
  congr 1
  funext ω
  exact (measureReal_hopfieldMagnetizationGibbs_eq_spin β (fun _ => h)
    (fun i k => ζ (i, k) ω) hN hopen).symm

end SpinGlasses

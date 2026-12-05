/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.DerivativeFluctuationCGF
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PressureFluctuation

/-!
# Corollary 4.5.3 and Propositions 4.5.4–4.5.5: fluctuations of overlaps under `G*`

Talagrand, *Spin Glasses*, Section 4.5, (4.130)–(4.133), Corollary 4.5.3 (4.141) and Propositions
4.5.4 (4.142) and 4.5.5 (4.143). Let `G*` be the restriction of the Hopfield law `exp ψ` to a
compact set `B` of positive volume inside the ball of radius `R`, and `g` a continuous observable
with `|g| ≤ M` on `B`. Suppose that, off an event of probability `≤ K₀ e^{-N/K₀}`, every tilt
`ψ + λ N g` with `0 ≤ λ ≤ λ₀` satisfies Maurey's moment bound (4.129) for `g`. Then
`E (⟨g⟩* - E ⟨g⟩*)^(2k) ≤ √(K k / N)^k` and `E ⟨(g - E ⟨g⟩*)^(2k)⟩* ≤ √(K k / N)^k`.

The proof is Lemma 4.5.2 for the random convex function
`φ(λ) = N⁻¹ log ∫ exp (λ N g) dG*` on `[0, λ₀]`:
* its derivative is the tilted mean of `g` (`DerivativeFluctuationData.of_cgf`);
* the curvature (4.132) is the tilted variance, bounded on the event by (4.129) and everywhere by
  `4 N M²` (`integral_sub_integral_pow_le_of_ae_mem_Icc`), which gives (4.133);
* the values have the fluctuations (4.134) of Lemma 4.5.1, because `φ(λ)` is the difference of
  two pressures of that lemma (`cgf_tilted`);
* `DerivativeFluctuationData.integral_pow_sub_le_sqrt_pow` gives the mean bound for every `k ≥ 1`.

The Gibbs moment around `E ⟨g⟩*` splits into the Gibbs fluctuation and the disorder fluctuation
(`integral_sub_pow_le_two_pow_mul_add`). The Gibbs fluctuation is (4.129) at `λ = 0` on the event
and at most `(4 M²)^k` off it (`Real.le_sqrt_pow_of_le_pow_add_sq_pow_mul_exp`).

The curvature event comes from Theorem 4.2.2 on the ball (4.125)
(`exists_const_measureReal_not_maurey_closedBall_sqrt_le`), which covers the tilts
`t N U_{1,1} + ⟪u, z⟫`, hence both `g = U_{1,1}` and `g = z_j`.

* `SpinGlasses.exists_const_integral_tiltedMean_sub_pow_le_of_maurey`: the generic statement.
* `SpinGlasses.exists_const_integral_tiltedMean_offPivotSq_sub_pow_le`: Corollary 4.5.3 and
  Proposition 4.5.4 (`g = U_{1,1} = ∑_{k ≠ k₀} z_k²`).
* `SpinGlasses.exists_const_integral_tiltedMean_coord_sub_pow_le`: Proposition 4.5.5 (`g = z_j`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w x

/-- **Overlap fluctuations under `G*` from Maurey's bound (4.129)** (the common proof of
Talagrand's Corollary 4.5.3 and Propositions 4.5.4–4.5.5; the replicas are for Proposition 4.5.6).
Fix a finite nonempty set `ρ` of replicas, `β, R > 0`, `M`, `c₀ > 0`, `λ₀ > 0`, `K₀ > 0`. There is
`K` such that for the pivot disorder, `N ≥ 1`, a finite-dimensional space `E` with a measure `μ₀`
finite on compact sets,
contractions `π r : E → ℝ^M`, the energy
`ψ z = ∑ i, ∑ r, log cosh (β ⟪η i, π r z⟫ + h) - β N ‖z‖² / 2`, a compact set
`B ⊆ closedBall 0 R` with `μ₀ B ≠ 0`, a continuous `g` with `|g| ≤ M` on `B`, and an event `S` of
probability `≤ K₀ e^{-N/K₀}` off which every tilt `ψ + t N g` (`0 ≤ t ≤ λ₀`) of the restricted law
satisfies `∫ (g - ∫ g)^(2k') ≤ 4 (c₀ k' / N)^k'`, the mean `⟨g⟩* = ∫ g dG*` and `g` itself satisfy
`E (⟨g⟩* - E ⟨g⟩*)^(2k) ≤ √(K k / N)^k` and `E ⟨(g - E ⟨g⟩*)^(2k)⟩* ≤ √(K k / N)^k`. -/
theorem exists_const_integral_tiltedMean_sub_pow_le_of_maurey {ρ : Type*} [Fintype ρ] [Nonempty ρ]
    {β h R M c₀ lam₀ K₀ : ℝ}
    (hβ0 : 0 < β) (hRpos : 0 < R) (hc₀ : 0 < c₀) (hlam : 0 < lam₀) (hK₀ : 0 < K₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ)
      (E : Type x) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ₀ : Measure E) [IsFiniteMeasureOnCompacts μ₀]
      (π : ρ → E →L[ℝ] EuclideanSpace ℝ κ) (B : Set E) (g : E → ℝ) (S : Set Ω),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (∀ r z, ‖π r z‖ ≤ ‖z‖) → IsCompact B → μ₀ B ≠ 0 → B ⊆ closedBall 0 R → Continuous g →
      (∀ z ∈ B, |g z| ≤ M) →
      P.real S ≤ K₀ * Real.exp (-(Fintype.card ι / K₀)) →
      (∀ ω ∉ S, ∀ t ∈ Icc 0 lam₀, ∀ k' : ℕ,
        let μ : Measure E := (μ₀.restrict B).tilted fun z =>
          ∑ i, ∑ r, Real.log (Real.cosh (β *
            ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), π r z⟫ + h)) -
            β * Fintype.card ι / 2 * ‖z‖ ^ 2 + t * Fintype.card ι * g z
        ∫ z, (g z - ∫ y, g y ∂μ) ^ (2 * k') ∂μ ≤ 4 * (c₀ * k' / Fintype.card ι) ^ k') →
      ∀ k : ℕ, 1 ≤ k →
      let G : Ω → Measure E := fun ω =>
        (μ₀.restrict B).tilted fun z => ∑ i, ∑ r, Real.log (Real.cosh (β *
          ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), π r z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2
      let U : Ω → ℝ := fun ω => ∫ z, g z ∂G ω
      ∫ ω, (U ω - ∫ ω', U ω' ∂P) ^ (2 * k) ∂P ≤ √(K * k / Fintype.card ι) ^ k ∧
        ∫ ω, ∫ z, (g z - ∫ ω', U ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤ √(K * k / Fintype.card ι) ^ k := by
  -- constants of Lemma 4.5.2 (with `C₀ = M`) and of the Gibbs moments
  set C₁ : ℝ := 4 * c₀ + 4 * M ^ 2 * K₀ ^ 2 with hC₁
  set c : ℝ := 1024 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2 with hc
  set D : ℝ := max 1 K₀ with hD
  set K₁ : ℝ := 2 * (81 * C₁ ^ 2 * c + 16 * M ^ 4 * D ^ 3) + 16 * M ^ 4 * c / (lam₀ ^ 4 * C₁ ^ 2)
    with hK₁
  set a : ℝ := 4 * c₀ with ha
  set K₂ : ℝ := 2 * (a * (2 * M) ^ 2 + (2 * M) ^ 4 * D ^ 3) + a * (2 * M) ^ 2 with hK₂
  have hC₁pos : 0 < C₁ := by positivity
  refine ⟨16 * max K₁ K₂, by positivity, fun Ω _ P _ ι κ _ _ k₀ ζ E _ _ _ _ _ μ₀ _ π B g S hN hpiv
    hind hlaw hπ hBc hB0 hBR hgc hgM hS hgood k hk => ?_⟩
  intro Gs U
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have : NeZero (μ₀.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  -- the energy of an array, the observable and the restricted laws
  let η : (ι × κ → ℤˣ) → ι → EuclideanSpace ℝ κ := fun a i =>
    WithLp.toLp 2 fun j => ((a (i, j) : ℤ) : ℝ)
  let ψ : (ι × κ → ℤˣ) → E → ℝ := fun a z =>
    ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪η a i, π r z⟫ + h)) - β * N / 2 * ‖z‖ ^ 2
  let X : E → ℝ := fun z => N * g z
  let ν : (ι × κ → ℤˣ) → Measure E := fun a => (μ₀.restrict B).tilted (ψ a)
  have hψc : ∀ a, Continuous (ψ a) := fun a => by
    have hlog : ∀ i r, Continuous fun z : E =>
        Real.log (Real.cosh (β * ⟪η a i, π r z⟫ + h)) := fun i r =>
      (Real.continuous_cosh.comp (by fun_prop)).log fun _ => (Real.cosh_pos _).ne'
    fun_prop
  have hint : ∀ a (t : ℝ), Integrable (fun z => Real.exp (ψ a z + t * X z))
      (μ₀.restrict B) := fun a t =>
    ((hψc a).add (continuous_const.mul (continuous_const.mul hgc))).rexp.continuousOn
      |>.integrableOn_compact hBc
  have hint0 : ∀ a, Integrable (fun z => Real.exp (ψ a z)) (μ₀.restrict B) := fun a => by
    simpa using hint a 0
  have hprobν : ∀ a, IsProbabilityMeasure (ν a) := fun a => isProbabilityMeasure_tilted (hint0 a)
  have hgB : ∀ᵐ z ∂(μ₀.restrict B), g z ∈ Icc (-M) M :=
    (ae_restrict_iff' hBm).2 (ae_of_all _ fun z hz => abs_le.1 (hgM z hz))
  have hXB : ∀ᵐ z ∂(μ₀.restrict B), X z ∈ Icc (-(N * M)) (N * M) :=
    hgB.mono fun z hz => ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hXabs : ∀ a, ∀ᵐ z ∂ν a, |X z| ≤ N * M := fun a =>
    tilted_absolutelyContinuous _ _ (hXB.mono fun z hz => abs_le.2 hz)
  -- the disorder enters through the finite sign array
  let A : Ω → (ι × κ → ℤˣ) := fun ω p => ζ p ω
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ (A ω)) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  -- the curvature event of (4.129), for the tilts `ψ + t X`
  have hgood' : ∀ ω ∉ S, ∀ t ∈ Icc 0 lam₀, ∀ k' : ℕ,
      ∫ z, (g z - ∫ y, g y ∂(μ₀.restrict B).tilted
      fun z => ψ (A ω) z + t * X z) ^ (2 * k') ∂(μ₀.restrict B).tilted
      (fun z => ψ (A ω) z + t * X z) ≤ 4 * (c₀ * k' / N) ^ k' := fun ω hω t ht k' => by
    have hfun : (fun z => ψ (A ω) z + t * X z) = fun z =>
        ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) :
          EuclideanSpace ℝ κ), π r z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
          t * Fintype.card ι * g z :=
      funext fun z => by simp only [ψ, X, η, A]; ring
    rw [hfun]
    exact hgood ω hω t ht k'
  have hXm : Measurable X := (continuous_const.mul hgc).measurable
  have htt : ∀ a (t : ℝ), (ν a).tilted (fun z => t * X z) =
      (μ₀.restrict B).tilted (fun z => ψ a z + t * X z) := fun a t =>
    tilted_tilted (hint0 a) _
  -- (4.132): the tilted variance of `X = N g` on the curvature event
  have hvar_on : ∀ ω ∉ S, ∀ t ∈ Icc 0 lam₀, ∫ z, (X z - ∫ y, X y ∂(ν (A ω)).tilted
      fun z => t * X z) ^ 2 ∂(ν (A ω)).tilted (fun z => t * X z) ≤ 4 * c₀ * N := by
    intro ω hω t ht
    rw [htt]
    set μ := (μ₀.restrict B).tilted (fun z => ψ (A ω) z + t * X z)
    have e : ∀ z, (X z - ∫ y, X y ∂μ) ^ 2 = N ^ 2 * (g z - ∫ y, g y ∂μ) ^ 2 := fun z => by
      simp only [X, integral_const_mul]; ring
    simp only [e, integral_const_mul]
    have h1 := hgood' ω hω t ht 1
    simp only [mul_one, pow_one, Nat.cast_one] at h1
    calc N ^ 2 * ∫ z, (g z - ∫ y, g y ∂μ) ^ 2 ∂μ ≤ N ^ 2 * (4 * (c₀ / N)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 4 * c₀ * N := by field_simp
  -- the tilted variance everywhere, from `|X| ≤ N M` on `B`
  have hvar_all : ∀ a (t : ℝ), ∫ z, (X z - ∫ y, X y ∂(ν a).tilted fun z => t * X z) ^ 2
      ∂(ν a).tilted (fun z => t * X z) ≤ 4 * (N * M) ^ 2 := by
    intro a t
    rw [htt]
    have : IsProbabilityMeasure ((μ₀.restrict B).tilted fun z => ψ a z + t * X z) :=
      isProbabilityMeasure_tilted (hint a t)
    have h1 := integral_sub_integral_pow_le_of_ae_mem_Icc
      (ν := (μ₀.restrict B).tilted fun z => ψ a z + t * X z) hXm.aestronglyMeasurable
      (tilted_absolutelyContinuous _ _ hXB) 1
    simp only [mul_one, pow_one] at h1
    exact h1.trans_eq (by ring)
  -- increments of `w` times the tilted mean, from a variance bound
  set w : ℝ := N⁻¹ with hw
  have hw0 : 0 ≤ w := inv_nonneg.2 hNpos.le
  have hinc : ∀ a {x y V : ℝ}, x ≤ y → (∀ t ∈ Icc x y, ∫ z, (X z - ∫ y, X y ∂(ν a).tilted
      fun z => t * X z) ^ 2 ∂(ν a).tilted (fun z => t * X z) ≤ V) →
      w * ∫ z, X z ∂(ν a).tilted (fun z => y * X z) -
        w * ∫ z, X z ∂(ν a).tilted (fun z => x * X z) ≤ w * V * (y - x) := by
    intro a x y V hxy hV
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (integral_tilted_mul_sub_le_of_integral_sq_le hXm.aemeasurable (hXabs a) hxy hV) hw0
  -- the good event, made measurable
  set G : Set Ω := (toMeasurable P S)ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable P S).compl
  have hGS : ∀ ω ∈ G, ω ∉ S := fun ω hω hS' => hω (subset_toMeasurable P S hS')
  have hGc : P.real Gᶜ ≤ K₀ * Real.exp (-(N / K₀)) := by
    rw [hGdef, compl_compl, measureReal_def, measure_toMeasurable]; exact hS
  have hIcc : ∀ {x y : ℝ}, x ∈ Icc 0 lam₀ → y ∈ Icc 0 lam₀ → Icc x y ⊆ Icc 0 lam₀ :=
    fun hx hy => Icc_subset_Icc hx.1 hy.2
  have hon : ∀ ω ∈ G, ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
      w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => y * X z) -
        w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => x * X z) ≤ 4 * c₀ * (y - x) := by
    intro ω hω x hx y hy hxy
    refine (hinc (A ω) hxy fun t ht => hvar_on ω (hGS ω hω) t (hIcc hx hy ht)).trans_eq ?_
    rw [hw]; field_simp
  have hoff : ∀ ω, ∀ x y : ℝ, x ≤ y →
      w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => y * X z) -
        w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => x * X z) ≤ 4 * N * M ^ 2 * (y - x) := by
    intro ω x y hxy
    refine (hinc (A ω) hxy fun t _ => hvar_all (A ω) t).trans_eq ?_
    rw [hw]; field_simp
  -- (4.133): the mean increments
  have hexpK : N * Real.exp (-(N / K₀)) ≤ K₀ := by
    have := Real.exp_neg_le_natCast_div_pow (div_pos hNpos hK₀) 1
    rw [Nat.cast_one, pow_one, one_div_div] at this
    calc N * Real.exp (-(N / K₀)) ≤ N * (K₀ / N) := mul_le_mul_of_nonneg_left this hNpos.le
      _ = K₀ := by field_simp
  have hmean : ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
      ∫ ω, w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => y * X z) ∂P -
        ∫ ω, w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => x * X z) ∂P ≤ C₁ * (y - x) := by
    intro x hx y hy hxy
    have hyx : 0 ≤ y - x := sub_nonneg.2 hxy
    rw [← integral_sub (hfin fun a => w * ∫ z, X z ∂(ν a).tilted (fun z => y * X z))
      (hfin fun a => w * ∫ z, X z ∂(ν a).tilted (fun z => x * X z))]
    have hpt : ∀ ω, w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => y * X z) -
        w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => x * X z) ≤
        4 * c₀ * (y - x) + 4 * N * M ^ 2 * (y - x) * Gᶜ.indicator 1 ω := by
      intro ω
      by_cases hω : ω ∈ G
      · have := hon ω hω x hx y hy hxy
        have h0 : Gᶜ.indicator (1 : Ω → ℝ) ω = 0 := indicator_of_notMem (by simpa using hω) _
        rw [h0, mul_zero, add_zero]; exact this
      · have h1 : Gᶜ.indicator (1 : Ω → ℝ) ω = 1 := indicator_of_mem hω _
        rw [h1, mul_one]
        have : 0 ≤ 4 * c₀ * (y - x) := by positivity
        linarith [hoff ω x y hxy]
    have hind1 : Integrable (fun ω => 4 * N * M ^ 2 * (y - x) * Gᶜ.indicator (1 : Ω → ℝ) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hGm.compl).const_mul _
    have hgi : Integrable (fun ω => 4 * c₀ * (y - x) +
        4 * N * M ^ 2 * (y - x) * Gᶜ.indicator (1 : Ω → ℝ) ω) P := (integrable_const _).add hind1
    have hfi : Integrable (fun ω => w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => y * X z) -
        w * ∫ z, X z ∂(ν (A ω)).tilted (fun z => x * X z)) P :=
      hfin fun a => w * ∫ z, X z ∂(ν a).tilted (fun z => y * X z) -
        w * ∫ z, X z ∂(ν a).tilted (fun z => x * X z)
    refine (integral_mono hfi hgi hpt).trans ?_
    rw [integral_add (integrable_const _) hind1, integral_const, integral_const_mul,
      integral_indicator_one hGm.compl, probReal_univ, one_smul]
    have h2 : 4 * N * M ^ 2 * (y - x) * P.real Gᶜ ≤ 4 * M ^ 2 * K₀ ^ 2 * (y - x) := by
      calc 4 * N * M ^ 2 * (y - x) * P.real Gᶜ
          ≤ 4 * N * M ^ 2 * (y - x) * (K₀ * Real.exp (-(N / K₀))) :=
            mul_le_mul_of_nonneg_left hGc (by positivity)
        _ = 4 * M ^ 2 * K₀ * (y - x) * (N * Real.exp (-(N / K₀))) := by ring
        _ ≤ 4 * M ^ 2 * K₀ * (y - x) * K₀ := mul_le_mul_of_nonneg_left hexpK (by positivity)
        _ = 4 * M ^ 2 * K₀ ^ 2 * (y - x) := by ring
    rw [hC₁]; linarith
  -- the data of Lemma 4.5.2 for `φ ω λ = N⁻¹ cgf X (ν ω) λ`
  have hd := DerivativeFluctuationData.of_cgf (P := P) (ν := fun ω => ν (A ω)) hXm hw0 hlam
    (fun ω => hXabs (A ω)) (fun t => (hfin fun a => cgf X (ν a) t).1)
    (fun t => (hfin fun a => ∫ z, X z ∂(ν a).tilted fun z => t * X z).1) hGm hmean
    fun ω hω x hx y hy hxy => (hon ω hω x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right
        (by rw [hC₁]; linarith [show 0 ≤ 4 * M ^ 2 * K₀ ^ 2 by positivity]) (sub_nonneg.2 hxy))
  have eC₀ : w * (N * M) = M := by rw [hw]; field_simp
  rw [eC₀] at hd
  -- (4.134) for `φ`: it is the difference of two pressures of Lemma 4.5.1
  let F : ℝ → Ω → ℝ := fun t ω => (Fintype.card ι : ℝ)⁻¹ * Real.log (∫ z in B, Real.exp
    (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), π r z⟫ + h)) + (-(β * N / 2 * ‖z‖ ^ 2) + t * X z)) ∂μ₀)
  have hF : ∀ t, Integrable (fun ω => (F t ω - ∫ ω', F t ω' ∂P) ^ (2 * k)) P ∧
      ∫ ω, (F t ω - ∫ ω', F t ω' ∂P) ^ (2 * k) ∂P ≤
        (256 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2 * k / Fintype.card ι) ^ k := fun t =>
    integral_restrictedPressure_sub_integral_pow_le k₀ hpiv hind hlaw hN π hπ hβ0 hRpos
      (fun _ => h) hBm hB0 hBR (V₀ := fun z => -(β * N / 2 * ‖z‖ ^ 2) + t * X z)
      ((continuous_const.mul (continuous_norm.pow 2)).neg.add
        (continuous_const.mul (continuous_const.mul hgc))) hk
  have hφF : ∀ ω t, w * cgf X (ν (A ω)) t = F t ω - F 0 ω := fun ω t => by
    rw [cgf_tilted (hint0 (A ω)) X t (hint (A ω) t), mul_sub]
    congr 2
    · congr 1; refine integral_congr_ae (ae_of_all _ fun z => ?_); simp only [ψ, η, A]; ring_nf
    · congr 1; refine integral_congr_ae (ae_of_all _ fun z => ?_); simp only [ψ, η, A]; ring_nf
  have hFi : ∀ t, Integrable (F t) P := fun t =>
    hfin fun a => (Fintype.card ι : ℝ)⁻¹ * Real.log (∫ z in B, Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪η a i, π r z⟫ + h)) +
        (-(β * N / 2 * ‖z‖ ^ 2) + t * X z)) ∂μ₀)
  have hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, (w * cgf X (ν (A ω)) x -
      ∫ ω', w * cgf X (ν (A ω')) x ∂P) ^ (2 * k) ∂P ≤ (c * k / N) ^ k := by
    intro x _
    simp only [hφF]
    rw [integral_sub (hFi x) (hFi 0)]
    set a : Ω → ℝ := fun ω => F x ω - ∫ ω', F x ω' ∂P
    set b : Ω → ℝ := fun ω => -(F 0 ω - ∫ ω', F 0 ω' ∂P)
    have e : ∀ ω, F x ω - F 0 ω - (∫ ω', F x ω' ∂P - ∫ ω', F 0 ω' ∂P) = a ω + b ω := fun ω => by
      simp only [a, b]; ring
    have hb : Integrable (fun ω => b ω ^ (2 * k)) P := by
      simpa only [b, (even_two_mul k).neg_pow] using (hF 0).1
    have hsplit := (integral_add_pow_two_mul_le (X := a) (Y := b)
      ((hFi x).1.sub aestronglyMeasurable_const)
      ((hFi 0).1.sub aestronglyMeasurable_const).neg (hF x).1 hb).2
    simp only [e]
    refine hsplit.trans ?_
    rw [show (∫ ω, b ω ^ (2 * k) ∂P) = ∫ ω, (F 0 ω - ∫ ω', F 0 ω' ∂P) ^ (2 * k) ∂P from
      integral_congr_ae (ae_of_all _ fun ω => (even_two_mul k).neg_pow _)]
    have h2 : (2 : ℝ) ^ (2 * k - 1) * 2 = 4 ^ k := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]; norm_num
    calc (2 : ℝ) ^ (2 * k - 1) * (∫ ω, a ω ^ (2 * k) ∂P +
          ∫ ω, (F 0 ω - ∫ ω', F 0 ω' ∂P) ^ (2 * k) ∂P)
        ≤ 2 ^ (2 * k - 1) * ((256 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2 * k / N) ^ k +
            (256 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2 * k / N) ^ k) := by
          gcongr <;> [exact (hF x).2; exact (hF 0).2]
      _ = (c * k / N) ^ k := by
          rw [← two_mul, ← mul_assoc, h2, ← mul_pow, hc]; congr 1; ring
  -- Lemma 4.5.2 in the form `√(K k / N) ^ k`
  have hKD : K₀ ≤ D := le_max_right _ _
  have hδ : P.real Gᶜ ≤ D * Real.exp (-(N / D)) := by
    refine hGc.trans (mul_le_mul hKD (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      (by positivity))
    exact div_le_div_of_nonneg_left hNpos.le hK₀ hKD
  have hint' : ∀ x ∈ Icc 0 lam₀, Integrable (fun ω => (w * cgf X (ν (A ω)) x -
      ∫ ω', w * cgf X (ν (A ω')) x ∂P) ^ (2 * k)) P := fun x _ =>
    hfin fun a => (w * cgf X (ν a) x - ∫ ω', w * cgf X (ν (A ω')) x ∂P) ^ (2 * k)
  have hcor := hd.integral_pow_sub_le_sqrt_pow hlam hC₁pos (by positivity) (le_max_left _ _)
    hNpos hδ hk hint' hmom
  -- the derivative at `0` is the mean of `g`
  have h0 : (0 : ℝ) ∈ Icc 0 lam₀ := ⟨le_rfl, hlam.le⟩
  have hder : ∀ ω, derivWithin (fun t => w * cgf X (ν (A ω)) t) (Icc 0 lam₀) 0 = U ω := by
    intro ω
    rw [(hasDerivAt_mul_cgf hXm.aemeasurable (hXabs (A ω)) w 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hlam 0 h0)]
    simp only [zero_mul]
    rw [show (fun _ : E => (0 : ℝ)) = 0 from rfl, tilted_zero]
    simp only [X, integral_const_mul, hw, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    rfl
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have part1 : ∫ ω, (U ω - ∫ ω', U ω' ∂P) ^ (2 * k) ∂P ≤ √(K₁ * k / N) ^ k := by
    calc ∫ ω, (U ω - ∫ ω', U ω' ∂P) ^ (2 * k) ∂P
      = ∫ ω, (derivWithin (fun t => w * cgf X (ν (A ω)) t) (Icc 0 lam₀) 0 -
          ∫ ω', w * ∫ z, X z ∂(ν (A ω')).tilted (fun z => 0 * X z) ∂P) ^ (2 * k) ∂P := by
          congr 1
          funext ω
          rw [hder ω]
          congr 2
          refine integral_congr_ae (ae_of_all _ fun ω' => ?_)
          rw [← hder ω', (hasDerivAt_mul_cgf hXm.aemeasurable (hXabs (A ω')) w 0).hasDerivWithinAt
            |>.derivWithin (uniqueDiffOn_Icc hlam 0 h0)]
      _ ≤ _ := hcor
  refine ⟨part1.trans (by gcongr; linarith [le_max_left K₁ K₂]), ?_⟩
  -- Proposition 4.5.4: the Gibbs moments around the Gibbs mean, from (4.129) at `λ = 0`
  have hgb : ∀ b, ∀ᵐ z ∂ν b, g z ∈ Icc (-M) M := fun b => tilted_absolutelyContinuous _ _ hgB
  set Y : (ι × κ → ℤˣ) → ℝ := fun b => ∫ z, (g z - ∫ y, g y ∂ν b) ^ (2 * k) ∂ν b with hY
  have hYle : ∀ b, Y b ≤ ((2 * M) ^ 2) ^ k := fun b =>
    (integral_sub_integral_pow_le_of_ae_mem_Icc hgc.aestronglyMeasurable (hgb b) k).trans_eq
      (by ring)
  have hY0 : ∀ b, 0 ≤ Y b := fun b =>
    integral_nonneg fun z => (even_two_mul k).pow_nonneg _
  have hYgood : ∀ ω ∉ S, Y (A ω) ≤ (a * k / N) ^ k := fun ω hω => by
    have h1 := hgood' ω hω 0 h0 k
    simp only [zero_mul, add_zero] at h1
    refine h1.trans ?_
    have h4 : (4 : ℝ) ≤ 4 ^ k := le_self_pow₀ (by norm_num) (by omega)
    calc 4 * (c₀ * k / N) ^ k ≤ 4 ^ k * (c₀ * k / N) ^ k := by gcongr
      _ = (a * k / N) ^ k := by rw [← mul_pow, ha]; congr 1; ring
  -- the expected Gibbs moment: good event, bad event, and the deterministic bound
  have hEY : ∫ ω, Y (A ω) ∂P ≤ √(K₂ * k / N) ^ k := by
    have hE1 := integral_le_integral_add_mul_measureReal (P := P) (X := fun ω => Y (A ω))
      (c := (a * k / N) ^ k) hGm.compl (integrable_const (0 : ℝ)) (fun ω => hY0 (A ω))
      (fun ω hω => by simpa using hYgood ω (hGS ω (not_not.1 hω))) (fun ω _ => hYle (A ω))
      (fun ω _ => by positivity)
    have hE2 : ∫ ω, Y (A ω) ∂P ≤ ((2 * M) ^ 2) ^ k :=
      (integral_mono (hfin Y) (integrable_const _) fun ω => hYle (A ω)).trans_eq (by simp)
    have h := Real.le_sqrt_pow_of_le_pow_add_sq_pow_mul_exp (a := a) (b := 2 * M)
      (by positivity) (le_max_left 1 K₀) hNpos hk (hE1.trans (by
        simp only [integral_const, probReal_univ, one_smul, zero_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ (by positivity)))) hE2
    exact h.trans_eq (by rw [hK₂, hD])
  -- combine the Gibbs and the disorder fluctuations
  set cst : ℝ := ∫ ω', U ω' ∂P
  calc ∫ ω, ∫ z, (g z - cst) ^ (2 * k) ∂Gs ω ∂P
      ≤ ∫ ω, 2 ^ (2 * k - 1) * (Y (A ω) + (U ω - cst) ^ (2 * k)) ∂P :=
        integral_mono (hfin fun b => ∫ z, (g z - cst) ^ (2 * k) ∂ν b)
          (hfin fun b => 2 ^ (2 * k - 1) * (Y b + (∫ y, g y ∂ν b - cst) ^ (2 * k)))
          fun ω => integral_sub_pow_le_two_pow_mul_add hgc.aestronglyMeasurable (hgb (A ω)) cst k
    _ = 2 ^ (2 * k - 1) * (∫ ω, Y (A ω) ∂P + ∫ ω, (U ω - cst) ^ (2 * k) ∂P) := by
        rw [integral_const_mul, integral_add (hfin Y)
          (hfin fun b => (∫ y, g y ∂ν b - cst) ^ (2 * k))]
    _ ≤ 2 ^ (2 * k - 1) * (√(max K₁ K₂ * k / N) ^ k + √(max K₁ K₂ * k / N) ^ k) := by
        gcongr
        · exact hEY.trans (by gcongr; exact le_max_right K₁ K₂)
        · exact part1.trans (by gcongr; exact le_max_left K₁ K₂)
    _ = √(16 * max K₁ K₂ * k / N) ^ k := by
        rw [← two_mul, ← mul_assoc, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul,
          ← mul_pow]
        congr 1
        rw [show 16 * max K₁ K₂ * k / N = 4 ^ 2 * (max K₁ K₂ * k / N) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        norm_num

/-- **Corollary 4.5.3 (Talagrand (4.141)).** There is `L > 0` such that for `β > 1`, `h ≥ 0` and the
positive root `m = tanh (β m + h)` there is `K` with the following property. Let the pivot column
`k₀` be `1` and the other entries independent uniform signs, `N ≥ 1`, `M ≤ m⁴ N / (L β)`, and let
`G*` be the law `exp (∑ log cosh (β ⟪η_i, z⟫ + h) - β N ‖z‖² / 2)` restricted to the ball
`B = closedBall (m e_{k₀}) (m / (L √β))` of (4.125). Then the mean overlap
`⟨U_{1,1}⟩* = ∫ ∑_{k ≠ k₀} z_k² dG*` satisfies `E (⟨U_{1,1}⟩* - E ⟨U_{1,1}⟩*)^(2k) ≤ √(K k / N)^k`
for every `k ≥ 1`, and (**Proposition 4.5.4**, (4.142)) the overlap itself satisfies
`E ⟨(U_{1,1} - E ⟨U_{1,1}⟩*)^(2k)⟩* ≤ √(K k / N)^k`. -/
theorem exists_const_integral_tiltedMean_offPivotSq_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ]
      [DecidableEq κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k →
      let B : Set (EuclideanSpace ℝ κ) :=
        closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * Real.sqrt β))
      let G : Ω → Measure (EuclideanSpace ℝ κ) := fun ω =>
        (volume.restrict B).tilted fun z => ∑ i, Real.log (Real.cosh (β *
          ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2
      let U : Ω → ℝ := fun ω => ∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 ∂G ω
      ∫ ω, (U ω - ∫ ω', U ω' ∂P) ^ (2 * k) ∂P ≤ √(K * k / Fintype.card ι) ^ k ∧
        ∫ ω, ∫ z, (∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 - ∫ ω', U ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤
          √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L, hL, hcurv⟩ := exists_const_measureReal_not_maurey_closedBall_sqrt_le.{u, v, w}
  refine ⟨L, hL, fun β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hcurv β hβ
  obtain ⟨K₀, hK₀, hprob⟩ := hrest h m hh hm hroot
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set r : ℝ := m / (L * Real.sqrt β)
  have hrpos : 0 < r := by positivity
  set R : ℝ := m + r
  obtain ⟨K, hK, hgen⟩ :=
    exists_const_integral_tiltedMean_sub_pow_le_of_maurey.{u, v, w, w} (ρ := Unit) (h := h)
    hβ0 (show 0 < R by positivity) (show 0 < 64 * R ^ 2 / κ' by positivity)
    (show 0 < κ' / 2 by positivity) hK₀
  refine ⟨K, hK, fun Ω _ P _ ι κ _ _ _ k₀ ζ hN hpiv hind hlaw hload k hk => ?_⟩
  have hBR : closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r ⊆ closedBall 0 R := by
    simpa [abs_of_pos hm] using closedBall_smul_single_subset_closedBall_zero k₀ m r
  have hlip : ∀ x ∈ closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r,
      ∀ y ∈ closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r,
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), x j ^ 2 - ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2| ≤
        2 * R * ‖x - y‖ := fun x hx y hy =>
    abs_sum_filter_ne_sq_sub_le_of_norm_le k₀ (mem_closedBall_zero_iff.1 (hBR hx))
      (mem_closedBall_zero_iff.1 (hBR hy))
  have hbd : ∀ z ∈ closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r,
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2| ≤ R ^ 2 := fun z hz => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact (sum_filter_ne_sq_le_norm_sq k₀ z).trans
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (hBR hz)) 2)
  obtain ⟨h1, h2⟩ := hgen Ω P ι κ k₀ ζ (EuclideanSpace ℝ κ) volume
    (fun _ => ContinuousLinearMap.id ℝ _) (closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r)
    (fun z => ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2) _ hN hpiv hind hlaw
    (fun _ _ => le_rfl) (isCompact_closedBall _ _) (measure_closedBall_pos volume _ hrpos).ne' hBR
    (by fun_prop) hbd (hprob Ω P ι κ k₀ ζ hN hpiv hind hlaw hload) (fun ω hω t ht k' => by
      simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply]
      simp only [Set.mem_ofPred_eq, not_not] at hω
      have h1 := (hω t ht.1 ht.2 0 _ (2 * R) (by positivity) hlip k').2
      simp only [inner_zero_left, add_zero] at h1
      exact h1.trans_eq (by congr 2; ring)) k hk
  simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- **Proposition 4.5.5 (Talagrand (4.143)).** With `L`, `β`, `h`, `m`, the pivot disorder and the
ball `B` of (4.125) as in Corollary 4.5.3, there is `K` such that every coordinate `z_j` satisfies
`E (⟨z_j⟩* - E ⟨z_j⟩*)^(2k) ≤ √(K k / N)^k` and `E ⟨(z_j - E ⟨z_j⟩*)^(2k)⟩* ≤ √(K k / N)^k` for
every `k ≥ 1`. The tilts `ψ + λ N z_j` are the linear tilts `⟪λ N e_j, z⟫` of the curvature
event. -/
theorem exists_const_integral_tiltedMean_coord_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ]
      [DecidableEq κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ (j : κ) (k : ℕ), 1 ≤ k →
      let B : Set (EuclideanSpace ℝ κ) :=
        closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * Real.sqrt β))
      let G : Ω → Measure (EuclideanSpace ℝ κ) := fun ω =>
        (volume.restrict B).tilted fun z => ∑ i, Real.log (Real.cosh (β *
          ⟪(WithLp.toLp 2 fun j => ((ζ (i, j) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2
      let U : Ω → ℝ := fun ω => ∫ z, z j ∂G ω
      ∫ ω, (U ω - ∫ ω', U ω' ∂P) ^ (2 * k) ∂P ≤ √(K * k / Fintype.card ι) ^ k ∧
        ∫ ω, ∫ z, (z j - ∫ ω', U ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤ √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L, hL, hcurv⟩ := exists_const_measureReal_not_maurey_closedBall_sqrt_le.{u, v, w}
  refine ⟨L, hL, fun β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hcurv β hβ
  obtain ⟨K₀, hK₀, hprob⟩ := hrest h m hh hm hroot
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set r : ℝ := m / (L * Real.sqrt β)
  have hrpos : 0 < r := by positivity
  set R : ℝ := m + r
  obtain ⟨K, hK, hgen⟩ :=
    exists_const_integral_tiltedMean_sub_pow_le_of_maurey.{u, v, w, w} (ρ := Unit) (h := h)
    hβ0 (show 0 < R by positivity) (show 0 < 16 / κ' by positivity)
    (show 0 < κ' / 2 by positivity) hK₀
  refine ⟨K, hK, fun Ω _ P _ ι κ _ _ _ k₀ ζ hN hpiv hind hlaw hload j k hk => ?_⟩
  have hBR : closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r ⊆ closedBall 0 R := by
    simpa [abs_of_pos hm] using closedBall_smul_single_subset_closedBall_zero k₀ m r
  have hcoord : ∀ x : EuclideanSpace ℝ κ, |x j| ≤ ‖x‖ := fun x => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  obtain ⟨h1, h2⟩ := hgen Ω P ι κ k₀ ζ (EuclideanSpace ℝ κ) volume
    (fun _ => ContinuousLinearMap.id ℝ _) (closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r)
    (fun z => z j) _ hN hpiv hind hlaw (fun _ _ => le_rfl) (isCompact_closedBall _ _)
    (measure_closedBall_pos volume _ hrpos).ne' hBR (by fun_prop)
    (fun z hz => (hcoord z).trans (mem_closedBall_zero_iff.1 (hBR hz)))
    (hprob Ω P ι κ k₀ ζ hN hpiv hind hlaw hload) (fun ω hω t _ k' => by
      simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply]
      simp only [Set.mem_ofPred_eq, not_not] at hω
      have h1 := (hω 0 le_rfl (by positivity) ((t * Fintype.card ι) • EuclideanSpace.single j 1)
        (fun z => z j) 1 zero_le_one (fun x _ y _ => by simpa using hcoord (x - y)) k').2
      simp only [zero_mul, add_zero, inner_smul_left, EuclideanSpace.inner_single_left, map_one,
        one_mul, conj_trivial] at h1
      exact h1.trans_eq (by congr 2; ring)) k hk
  simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply] at h1 h2
  exact ⟨h1, h2⟩

end SpinGlasses

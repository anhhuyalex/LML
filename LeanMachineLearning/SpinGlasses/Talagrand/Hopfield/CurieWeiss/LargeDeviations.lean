/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteTilted
public import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted
public import LeanMachineLearning.ForMathlib.Probability.VaradhanLDP
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.FiberMass
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Concentration
import LeanMachineLearning.ForMathlib.Order.Filter.Extr

/-!
# Large deviation principle for the Curie--Weiss magnetization

For any family of finite spin types `ι n` with `card (ι n) → ∞` along a nontrivial filter `l`,
and any real `β, h₀`, the law `μ_n` of the magnetization per spin `m_N(σ) = N⁻¹ ∑ σ_i` under
the Boltzmann measure at `(β, h₀)` satisfies a large deviation principle on `[-1, 1]` with rate
function `I*(m) = Φ(β, h₀) - φ_{β, h₀}(m)`:

* `SpinGlasses.curieWeiss_ldp_upper`: upper bound on closed sets `F` (in fact any set with
  uniform gap on `[-1, 1]`).
* `SpinGlasses.curieWeiss_ldp_lower`: lower bound on open sets `G`.
* `SpinGlasses.curieWeiss_freeEntropy_sub_eq_sSup_legendre`: applying Varadhan's lemma
  (`ProbabilityTheory.tendsto_inv_mul_log_integral_exp_of_ldp`) to the zero-field LDP derives
  `Φ(β, h') - Φ(β, 0) = sup_{m ∈ [-1, 1]} (h' m - I₀*(m))` (Krzakala--Zdeborová, (1.14)).
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology Set

namespace SpinGlasses

section FiniteVolume

/-- **Arbitrary-index-type finite-volume estimate (4.14):** for any finite spin type `ι` with
`0 < N = card ι`, `0 ≤ j ≤ N`, and `φ ≤ b` on `S ∩ [-1, 1]`, the Gibbs probability of
`{N⁻¹ ∑ σ i ∈ S}` is at most `(e² / (2 √(2π))) (N + 1)² exp (N b - N φ ((2 j - N) / N))`. -/
theorem gibbs_mass_le_of_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {β h b : ℝ}
    {S : Set ℝ} [DecidablePred (· ∈ S)] {j : ℕ} (hN : 0 < Fintype.card ι)
    (hj : j ≤ Fintype.card ι)
    (hS : ∀ t ∈ S ∩ Icc (-1 : ℝ) 1, β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) ≤ b) :
    (∑ σ : ι → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ S then
          Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ)) ≤
    Real.exp 2 / (2 * √(2 * Real.pi)) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      Real.exp (Fintype.card ι * b - Fintype.card ι *
        (β * ((2 * (j : ℝ) - Fintype.card ι) / Fintype.card ι) ^ 2 / 2 +
          h * ((2 * (j : ℝ) - Fintype.card ι) / Fintype.card ι) +
          Real.binEntropy ((1 + (2 * (j : ℝ) - Fintype.card ι) / Fintype.card ι) / 2))) := by
  set N : ℕ := Fintype.card ι
  set φj : ℝ := β * ((2 * (j : ℝ) - N) / N) ^ 2 / 2 + h * ((2 * (j : ℝ) - N) / N) +
    Real.binEntropy ((1 + (2 * (j : ℝ) - N) / N) / 2)
  set L : ℝ := Real.exp 2 / (2 * √(2 * Real.pi))
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnum := sum_ite_exp_sq_add_le_card_add_one_mul_exp (ι := ι) (c := β / (2 * N))
    (h := h) (b := N * b) (P := fun k : ℤ => ((k : ℝ) / N) ∈ S) (fun i hi hP => by
      rw [sum_exp_sq_add_exponent_eq β h hN]
      refine mul_le_mul_of_nonneg_left (hS _ ⟨?_, two_mul_sub_div_mem_Icc hN hi⟩) hNr.le
      simpa using hP)
  simp only [Int.cast_sum] at hnum
  have hden := exp_add_mul_binEntropy_le_mul_sqrt_mul_sum_exp_sq_add (ι := ι)
    (c := β / (2 * N)) (h := h) (j := j) hN hj
  rw [sum_exp_sq_add_exponent_eq β h hN] at hden
  set Z : ℝ := ∑ σ : ι → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
    h * ∑ i, ((σ i : ℤ) : ℝ))
  set A : ℝ := ∑ σ : ι → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ S then
    Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
      else 0
  have hZ0 : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hsqrt0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNr
  have hsqrt1 : √(N : ℝ) ≤ N + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [div_le_iff₀ hZ0]
  refine le_of_mul_le_mul_right ?_ hsqrt0
  have hsplit : Real.exp (N * b) = Real.exp (N * b - N * φj) * Real.exp (N * φj) := by
    rw [← Real.exp_add]; ring_nf
  calc A * √(N : ℝ) ≤ ((N + 1) * Real.exp (N * b)) * (N + 1) := by gcongr
    _ = ((N + 1) ^ 2 * Real.exp (N * b - N * φj)) * Real.exp (N * φj) := by
        rw [hsplit]; ring
    _ ≤ ((N + 1) ^ 2 * Real.exp (N * b - N * φj)) * (L * √(N : ℝ) * Z) := by gcongr
    _ = L * ((N + 1) ^ 2) * Real.exp (N * b - N * φj) * Z * √(N : ℝ) := by ring

/-- The magnetization per spin `(∑ i, (σ i : ℤ)) / card ι` always lies in `[-1, 1]` when
`0 < card ι`. -/
theorem sum_spins_div_card_mem_Icc {ι : Type*} [Fintype ι] (hN : 0 < Fintype.card ι)
    (σ : ι → ℤˣ) : (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ Icc (-1 : ℝ) 1 := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hsum : |∑ i : ι, ((σ i : ℤ) : ℝ)| ≤ Fintype.card ι := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i : ι, |((σ i : ℤ) : ℝ)| = 1 := fun i => by
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
    simp [h1]
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hNr, div_le_one hNr]
  exact hsum

end FiniteVolume

section LDP

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ n, Fintype (ι n)]

/-- The Curie–Weiss Boltzmann measure on spin configurations, with the rescaled field. -/
noncomputable def cwBoltzmann (ι : Type*) [Fintype ι] (β h₀ : ℝ) :
    @Measure (ι → ℤˣ) ⊤ :=
  letI : MeasurableSpace (ι → ℤˣ) := ⊤
  Measure.count.tilted fun σ : ι → ℤˣ =>
    β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ)

/-- The law of the average magnetization under the finite Curie–Weiss Boltzmann measure.
The field parameter includes the factor of inverse temperature. -/
noncomputable def cwMagLaw (ι : Type*) [Fintype ι] (β h₀ : ℝ) : Measure ℝ :=
  letI : MeasurableSpace (ι → ℤˣ) := ⊤
  (cwBoltzmann ι β h₀).map fun σ : ι → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι

private theorem isProbabilityMeasure_cwMagLaw (ι : Type*) [Fintype ι] (β h₀ : ℝ) :
    IsProbabilityMeasure (cwMagLaw ι β h₀) := by
  let _ : MeasurableSpace (ι → ℤˣ) := ⊤
  have hfin : Integrable (fun σ : ι → ℤˣ => Real.exp
      (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ)))
      Measure.count := .of_finite
  have : IsProbabilityMeasure (cwBoltzmann ι β h₀) := isProbabilityMeasure_tilted hfin
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 this

/-- The CGF of the average magnetization at slope `card ι * k` is the log partition
function at field `h₀ + k` minus the one at `h₀`. This is the finite-volume identity
in Krzakala--Zdeborová, Section 1.2.3, with the rescaled field. -/
theorem cgf_cwMagLaw_card_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι)
    (β h₀ k : ℝ) :
    cgf id (cwMagLaw ι β h₀) ((Fintype.card ι : ℝ) * k) =
      Real.log (∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) *
        (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + (h₀ + k) * ∑ i, ((σ i : ℤ) : ℝ))) -
      Real.log (∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) *
        (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ))) := by
  let _ : MeasurableSpace (ι → ℤˣ) := ⊤
  let N : ℝ := Fintype.card ι
  let M (σ : ι → ℤˣ) : ℝ := ∑ i, ((σ i : ℤ) : ℝ)
  let E (σ : ι → ℤˣ) : ℝ := β / (2 * N) * M σ ^ 2 + h₀ * M σ
  let A (σ : ι → ℤˣ) : ℝ := M σ / N
  have hA : AEMeasurable A (Measure.count.tilted E) := (measurable_of_finite A).aemeasurable
  change Real.log (mgf id ((Measure.count.tilted E).map A) (N * k)) = _
  rw [mgf_id_map hA]
  change cgf A (Measure.count.tilted E) (N * k) = _
  rw [cgf_tilted Integrable.of_finite A (N * k) Integrable.of_finite]
  simp only [integral_count]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  have hNr : N ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hscale : N * k * A σ = k * M σ := by dsimp [A]; field_simp
  rw [hscale]
  dsimp [E, M, N]
  ring

/-- The limiting scaled CGF of Curie–Weiss magnetization is the difference of the thermodynamic
pressures at fields `h₀ + k` and `h₀` (Krzakala--Zdeborová, Section 1.2.3).
The result is for any filter and any family of finite spin types with diverging cardinalities. -/
theorem tendsto_inv_card_mul_cgf_cwMagLaw
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h₀ k : ℝ) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ *
      cgf id (cwMagLaw (ι n) β h₀) ((Fintype.card (ι n) : ℝ) * k)) l
      (𝓝 (sSup ((fun t : ℝ => β * t ^ 2 / 2 + (h₀ + k) * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) -
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + h₀ * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1))) := by
  classical
  refine ((tendsto_inv_card_mul_log_sum_exp_sq_add hcard β (h₀ + k)).sub
    (tendsto_inv_card_mul_log_sum_exp_sq_add hcard β h₀)).congr' ?_
  filter_upwards [hcard.eventually_gt_atTop 0] with n hN
  rw [cgf_cwMagLaw_card_mul hN, mul_sub]

private theorem cwMagLaw_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (β h₀ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) [DecidablePred (· ∈ S)] :
    cwMagLaw ι β h₀ S = ENNReal.ofReal (
      (∑ σ : ι → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ S then
          Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h₀ * ∑ i, ((σ i : ℤ) : ℝ))) := by
  let _ : MeasurableSpace (ι → ℤˣ) := ⊤
  have : IsProbabilityMeasure (cwMagLaw ι β h₀) := isProbabilityMeasure_cwMagLaw ι β h₀
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  change (cwMagLaw ι β h₀).real S = _
  rw [cwMagLaw, Measure.real, Measure.map_apply (measurable_of_finite _) hS]
  have hreal := real_count_tilted_finset (α := ι → ℤˣ)
    (fun σ => β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ))
    (Finset.univ.filter fun σ : ι → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ S)
  have hpre : (fun σ : ι → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι) ⁻¹' S =
      ((Finset.univ.filter fun σ : ι → ℤˣ =>
        (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ S) : Set (ι → ℤˣ)) := by
    ext σ; simp
  rw [hpre]
  change (cwBoltzmann ι β h₀).real _ = _
  rw [cwBoltzmann, hreal]
  congr 1
  rw [Finset.sum_filter]

/-- **Curie--Weiss LDP upper bound:** for any closed set `F : Set ℝ` and any `b` strictly below
the infimum of the rate function `I*(t) = Φ(β, h₀) - φ_{β, h₀}(t)` on `F ∩ [-1, 1]`, eventually
the law of the magnetization charges `F` by at most `exp (-card (ι n) * b)`. -/
theorem curieWeiss_ldp_upper
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h₀ : ℝ)
    {F : Set ℝ} (hF : IsClosed F) {b : ℝ}
    (hb : ∀ t ∈ F ∩ Icc (-1 : ℝ) 1, b <
      sSup ((fun u : ℝ => β * u ^ 2 / 2 + h₀ * u + Real.binEntropy ((1 + u) / 2)) ''
          Icc (-1 : ℝ) 1) -
        (β * t ^ 2 / 2 + h₀ * t + Real.binEntropy ((1 + t) / 2))) :
    ∀ᶠ n in l,
      (letI : MeasurableSpace (ι n → ℤˣ) := ⊤
      (Measure.count.tilted fun σ : ι n → ℤˣ =>
          β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ)).map
        (fun σ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) F ≤
        ENNReal.ofReal (Real.exp (-((Fintype.card (ι n) : ℝ) * b))) := by
  classical
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h₀ * t + Real.binEntropy ((1 + t) / 2)
  set Φ : ℝ := sSup (φ '' Icc (-1 : ℝ) 1)
  have hφ_cont : Continuous φ := Real.continuous_sq_add_binEntropy β h₀
  obtain ⟨t₀, ht₀, hmax⟩ := Real.exists_isMaxOn_sq_add_binEntropy β h₀
  have hΦ_eq : Φ = φ t₀ := (hmax.isGreatest_image ht₀).csSup_eq
  have hKF : IsCompact (F ∩ Icc (-1 : ℝ) 1) := isCompact_Icc.inter_left hF
  obtain ⟨c, hbc, hc_bound⟩ : ∃ c > b, ∀ t ∈ F ∩ Icc (-1 : ℝ) 1, φ t ≤ Φ - c := by
    by_cases hne : (F ∩ Icc (-1 : ℝ) 1).Nonempty
    · obtain ⟨t₁, ht₁, ht₁_max⟩ := hKF.exists_isMaxOn hne hφ_cont.continuousOn
      have hlt : b < Φ - φ t₁ := hb t₁ ht₁
      refine ⟨(b + (Φ - φ t₁)) / 2, by linarith, fun t ht => ?_⟩
      have hle : φ t ≤ φ t₁ := ht₁_max ht
      linarith
    · refine ⟨b + 1, by linarith, fun t ht => (hne ⟨t, ht⟩).elim⟩
  set δ : ℝ := (c - b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨j, hj, hjt⟩ := exists_tendsto_grid_point ht₀
  have hφ_grid : Tendsto (fun n => φ ((2 * ((j (Fintype.card (ι n)) : ℕ) : ℝ) -
      Fintype.card (ι n)) / Fintype.card (ι n))) l (𝓝 (φ t₀)) :=
    (hφ_cont.continuousWithinAt.tendsto.comp hjt).comp hcard
  have hpoly : Tendsto (fun N : ℕ =>
      (Real.exp 2 / (2 * √(2 * Real.pi))) * ((N : ℝ) + 1) ^ 2 * Real.exp (-(δ * N)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_natCast_add_one_pow_mul_exp_neg 2 hδ).const_mul
      (Real.exp 2 / (2 * √(2 * Real.pi)))
    simpa [mul_assoc] using h
  have hpoly_ev : ∀ᶠ n in l,
      (Real.exp 2 / (2 * √(2 * Real.pi))) * ((Fintype.card (ι n) : ℝ) + 1) ^ 2 *
        Real.exp (-(δ * Fintype.card (ι n))) ≤ 1 :=
    (hpoly.comp hcard).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hgrid_ev : ∀ᶠ n in l,
      Φ - δ ≤ φ ((2 * ((j (Fintype.card (ι n)) : ℕ) : ℝ) - Fintype.card (ι n)) /
        Fintype.card (ι n)) :=
    hφ_grid.eventually (by rw [← hΦ_eq]; exact le_mem_nhds (by linarith : Φ - δ < Φ))
  filter_upwards [hcard.eventually (eventually_gt_atTop 0), hpoly_ev, hgrid_ev] with
    n hN hpoly_n hgrid_n
  have heq : (letI : MeasurableSpace (ι n → ℤˣ) := ⊤
      (Measure.count.tilted fun σ : ι n → ℤˣ =>
          β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ)).map
        (fun σ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) F =
      cwMagLaw (ι n) β h₀ F := rfl
  rw [heq, cwMagLaw_apply_eq β h₀ hF.measurableSet]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgb := gibbs_mass_le_of_le_card (ι := ι n) (β := β) (h := h₀) (b := Φ - c) (S := F)
    (j := j (Fintype.card (ι n))) hN (hj _) hc_bound
  refine hgb.trans ?_
  set N : ℕ := Fintype.card (ι n)
  set φj : ℝ := φ ((2 * ((j N : ℕ) : ℝ) - N) / N)
  have hexp_split : Real.exp (N * (Φ - c) - N * φj) ≤
      Real.exp (-(δ * N)) * Real.exp (-((N : ℝ) * b)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hc_eq : c = b + 2 * δ := by dsimp [δ]; ring
    rw [hc_eq]
    nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N, hgrid_n]
  calc Real.exp 2 / (2 * √(2 * Real.pi)) * ((N : ℝ) + 1) ^ 2 * Real.exp (N * (Φ - c) - N * φj)
      ≤ Real.exp 2 / (2 * √(2 * Real.pi)) * ((N : ℝ) + 1) ^ 2 *
          (Real.exp (-(δ * N)) * Real.exp (-((N : ℝ) * b))) := by gcongr
    _ = (Real.exp 2 / (2 * √(2 * Real.pi)) * ((N : ℝ) + 1) ^ 2 * Real.exp (-(δ * N))) *
          Real.exp (-((N : ℝ) * b)) := by ring
    _ ≤ 1 * Real.exp (-((N : ℝ) * b)) := by gcongr
    _ = Real.exp (-((N : ℝ) * b)) := one_mul _

/-- **Curie--Weiss LDP lower bound:** for any open set `G : Set ℝ`, any `m ∈ G ∩ [-1, 1]`, and
any `ε > 0`, eventually the law of the magnetization charges `G` by at least
`exp (-card (ι n) * (I*(m) + ε))`. -/
theorem curieWeiss_ldp_lower
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h₀ : ℝ)
    {G : Set ℝ} (hG : IsOpen G) {m : ℝ} (hm : m ∈ G ∩ Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ENNReal.ofReal (Real.exp (-((Fintype.card (ι n) : ℝ) *
      (sSup ((fun u : ℝ => β * u ^ 2 / 2 + h₀ * u + Real.binEntropy ((1 + u) / 2)) ''
          Icc (-1 : ℝ) 1) -
        (β * m ^ 2 / 2 + h₀ * m + Real.binEntropy ((1 + m) / 2)) + ε)))) ≤
      (letI : MeasurableSpace (ι n → ℤˣ) := ⊤
      (Measure.count.tilted fun σ : ι n → ℤˣ =>
          β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ)).map
        (fun σ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) G := by
  classical
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h₀ * t + Real.binEntropy ((1 + t) / 2)
  set Φ : ℝ := sSup (φ '' Icc (-1 : ℝ) 1)
  obtain ⟨j, hj, hjt⟩ := exists_tendsto_grid_point hm.2
  have hjn : Tendsto (fun n => (2 * ((j (Fintype.card (ι n)) : ℕ) : ℝ) - Fintype.card (ι n)) /
      Fintype.card (ι n)) l (𝓝 m) :=
    (tendsto_nhdsWithin_iff.1 hjt).1.comp hcard
  have hG_ev : ∀ᶠ n in l, (2 * ((j (Fintype.card (ι n)) : ℕ) : ℝ) - Fintype.card (ι n)) /
      Fintype.card (ι n) ∈ G := hjn.eventually (hG.mem_nhds hm.1)
  have hfibre : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log
      ((∑ σ : ι n → ℤˣ,
        if ∑ i, ((σ i : ℤ)) = 2 * (j (Fintype.card (ι n)) : ℤ) - Fintype.card (ι n) then
          Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ)) else 0) /
      ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h₀ * ∑ i, ((σ i : ℤ) : ℝ)))) l (𝓝 (φ m - Φ)) :=
    tendsto_inv_card_mul_log_sum_ite_eq_div (l := l) (ι := ι) hcard β h₀
      (fun n => hj (Fintype.card (ι n))) hjn
  have hrate_ev : ∀ᶠ n in l, -(Φ - φ m + ε) < (Fintype.card (ι n) : ℝ)⁻¹ * Real.log
      ((∑ σ : ι n → ℤˣ,
        if ∑ i, ((σ i : ℤ)) = 2 * (j (Fintype.card (ι n)) : ℤ) - Fintype.card (ι n) then
          Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ)) else 0) /
      ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h₀ * ∑ i, ((σ i : ℤ) : ℝ))) :=
    hfibre.eventually (Ioi_mem_nhds (by dsimp only [Φ, φ]; linarith))
  filter_upwards [hcard.eventually (eventually_gt_atTop 0), hG_ev, hrate_ev] with n hN hGn hrate
  have hNpos : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.2 hN
  have heq : (letI : MeasurableSpace (ι n → ℤˣ) := ⊤
      (Measure.count.tilted fun σ : ι n → ℤˣ =>
          β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ)).map
        (fun σ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) G =
      cwMagLaw (ι n) β h₀ G := rfl
  rw [heq, cwMagLaw_apply_eq β h₀ hG.measurableSet]
  refine ENNReal.ofReal_le_ofReal ?_
  have hW_pos : 0 < ∑ σ : ι n → ℤˣ,
      (if ∑ i, ((σ i : ℤ)) = 2 * (j (Fintype.card (ι n)) : ℤ) - Fintype.card (ι n) then
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h₀ * ∑ i, ((σ i : ℤ) : ℝ)) else 0) := by
    rw [sum_ite_eq_exp_sq_add_eq_choose_mul _ _ (hj _)]
    exact mul_pos (Nat.cast_pos.2 (Nat.choose_pos (hj _))) (Real.exp_pos _)
  have hZ_pos : 0 < ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) *
      (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hfibre_le : Real.exp (-((Fintype.card (ι n) : ℝ) * (Φ - φ m + ε))) ≤
      (∑ σ : ι n → ℤˣ,
        if ∑ i, ((σ i : ℤ)) = 2 * (j (Fintype.card (ι n)) : ℤ) - Fintype.card (ι n) then
          Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h₀ * ∑ i, ((σ i : ℤ) : ℝ)) else 0) /
      ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h₀ * ∑ i, ((σ i : ℤ) : ℝ)) := by
    rw [← Real.exp_log (div_pos hW_pos hZ_pos)]
    refine Real.exp_le_exp.2 ?_
    rw [lt_inv_mul_iff₀ hNpos] at hrate
    linarith
  refine hfibre_le.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) hZ_pos.le)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    have h1' : (∑ i, ((σ i : ℤ) : ℝ)) = 2 * ((j (Fintype.card (ι n)) : ℕ) : ℝ) -
        Fintype.card (ι n) := by
      exact_mod_cast h1
    rw [h1']
    exact hGn
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- **Derivation of Equation (1.14) via Varadhan's lemma:** applying Varadhan's lemma to the
Curie--Weiss zero-field LDP gives
`N⁻¹ log (Z_N(β, h') / Z_N(β, 0)) → sup_{m ∈ [-1, 1]} (h' m - I₀*(m))`,
and hence `Φ(β, h') - Φ(β, 0) = sup_{m ∈ [-1, 1]} (h' m - I₀*(m))`. -/
theorem curieWeiss_freeEntropy_sub_eq_sSup_legendre (β h' : ℝ) :
    sSup ((fun t : ℝ => β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) -
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) =
      sSup ((fun m : ℝ => h' * m - (sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t +
          Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) -
        (β * m ^ 2 / 2 + 0 * m + Real.binEntropy ((1 + m) / 2)))) '' Icc (-1 : ℝ) 1) := by
  set φ₀ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)
  set Φ₀ : ℝ := sSup (φ₀ '' Icc (-1 : ℝ) 1)
  set I₀ : ℝ → ℝ := fun t => Φ₀ - φ₀ t
  set μ : ℕ → Measure ℝ := fun N => cwMagLaw (Fin N) β 0
  have hI₀ : LowerSemicontinuousOn I₀ (Icc (-1 : ℝ) 1) := by
    have hφ₀ := Real.continuous_sq_add_binEntropy β 0
    exact (continuous_const.sub hφ₀).continuousOn.lowerSemicontinuousOn
  have hvar := tendsto_inv_mul_log_integral_exp_of_ldp (l := atTop) (X := ℝ)
    (μ := μ) (a := fun N : ℕ => (N : ℝ)) (K := Icc (-1 : ℝ) 1) (I := I₀) (ψ := fun m : ℝ => h' * m)
    tendsto_natCast_atTop_atTop isCompact_Icc ⟨0, by norm_num⟩
    (Eventually.of_forall fun N =>
      have : IsProbabilityMeasure (μ N) := isProbabilityMeasure_cwMagLaw (Fin N) β 0
      inferInstance)
    ((eventually_gt_atTop 0).mono fun N hN => by
      let _ : MeasurableSpace (Fin N → ℤˣ) := ⊤
      change cwMagLaw (Fin N) β 0 (Icc (-1 : ℝ) 1)ᶜ = 0
      rw [cwMagLaw, Measure.map_apply (measurable_of_finite _) measurableSet_Icc.compl]
      have hempty : (fun σ : Fin N → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (Fin N)) ⁻¹'
          (Icc (-1 : ℝ) 1)ᶜ = ∅ := by
        ext σ
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        exact sum_spins_div_card_mem_Icc (by simpa only [Fintype.card_fin] using hN) σ
      rw [hempty, measure_empty])
    (continuous_const.sub
      (Real.continuous_sq_add_binEntropy β 0)).continuousOn.lowerSemicontinuousOn
    (continuous_const.mul continuous_id).continuousOn
    (fun F hF b hb => by
      have hup := curieWeiss_ldp_upper (l := atTop) (ι := fun N => Fin N)
        ((tendsto_congr fun n => Fintype.card_fin n).2 tendsto_id) β 0 hF hb
      refine hup.mono fun N hN => hN.trans_eq ?_
      rw [Fintype.card_fin])
    (fun G hG m hm ε hε => by
      have hlo := curieWeiss_ldp_lower (l := atTop) (ι := fun N => Fin N)
        ((tendsto_congr fun n => Fintype.card_fin n).2 tendsto_id) β 0 hG hm hε
      refine hlo.mono fun N hN => le_trans (le_of_eq ?_) hN
      dsimp only [I₀, Φ₀, φ₀, Pi.sub_apply]
      rw [Fintype.card_fin])
  have hlim_ratio := tendsto_inv_card_mul_cgf_cwMagLaw (ι := fun N : ℕ => Fin N)
    ((tendsto_congr Fintype.card_fin).2 tendsto_id) β 0 h'
  simpa only [Fintype.card_fin, zero_add, cgf, mgf, id_eq, mul_assoc, μ, Φ₀, φ₀] using
    tendsto_nhds_unique hlim_ratio (by
      simpa only [Fintype.card_fin, cgf, mgf, id_eq, mul_assoc, μ] using hvar)

end LDP

end SpinGlasses

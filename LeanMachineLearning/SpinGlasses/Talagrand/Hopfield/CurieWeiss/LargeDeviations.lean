/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic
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
* `SpinGlasses.tendsto_inv_mul_log_integral_exp_mul_cwMagLaw`: Varadhan's lemma
  (`ProbabilityTheory.tendsto_inv_mul_log_integral_exp_of_ldp`) applied to the zero-field LDP.
* `SpinGlasses.curieWeiss_freeEntropy_sub_eq_sSup_legendre`: the resulting identity
  `Φ(β, h') - Φ(β, 0) = sup_{m ∈ [-1, 1]} (h' m - I₀*(m))` (Krzakala--Zdeborová, (1.14)).
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology Set

namespace SpinGlasses

section LDP

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ n, Fintype (ι n)]

/-- The law of the average magnetization `N⁻¹ ∑ σ i` under the finite Curie–Weiss Boltzmann
measure, the counting measure on `ι → ℤˣ` (with its discrete σ-algebra) tilted by
`β / (2 N) (∑ σ)² + h₀ ∑ σ`. The field parameter includes the factor of inverse temperature.
`cwMagLaw_apply` writes its masses as the ratios of sums used in `Concentration.lean`. -/
noncomputable def cwMagLaw (ι : Type*) [Fintype ι] (β h₀ : ℝ) : Measure ℝ :=
  letI : MeasurableSpace (ι → ℤˣ) := ⊤
  (Measure.count.tilted fun σ : ι → ℤˣ =>
      β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ)).map
    fun σ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι

theorem cwMagLaw_def (ι : Type*) [Fintype ι] (β h₀ : ℝ) :
    cwMagLaw ι β h₀ =
      letI : MeasurableSpace (ι → ℤˣ) := ⊤
      (Measure.count.tilted fun σ : ι → ℤˣ =>
          β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ)).map
        fun σ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι := rfl

private theorem isProbabilityMeasure_cwMagLaw (ι : Type*) [Fintype ι] (β h₀ : ℝ) :
    IsProbabilityMeasure (cwMagLaw ι β h₀) := by
  let _ : MeasurableSpace (ι → ℤˣ) := ⊤
  have hfin : Integrable (fun σ : ι → ℤˣ => Real.exp
      (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ)))
      Measure.count := .of_finite
  have := isProbabilityMeasure_tilted hfin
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

/-- The mass of a measurable set `S` under `cwMagLaw` is the Gibbs probability of
`{N⁻¹ ∑ σ i ∈ S}`, written as a ratio of sums over configurations. -/
theorem cwMagLaw_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (β h₀ : ℝ) {S : Set ℝ}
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
  rw [cwMagLaw_def, Measure.real, Measure.map_apply (measurable_of_finite _) hS]
  have hreal := real_count_tilted_finset (α := ι → ℤˣ)
    (fun σ => β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ))
    (Finset.univ.filter fun σ : ι → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ S)
  have hpre : (fun σ : ι → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι) ⁻¹' S =
      ((Finset.univ.filter fun σ : ι → ℤˣ =>
        (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ S) : Set (ι → ℤˣ)) := by
    ext σ; simp
  rw [hpre, ← Measure.real, hreal]
  congr 1
  rw [Finset.sum_filter]

/-- **Curie--Weiss LDP upper bound:** for any closed set `F : Set ℝ` and any `b` strictly below
the infimum of the rate function `I*(t) = Φ(β, h₀) - φ_{β, h₀}(t)` on `F ∩ [-1, 1]`, eventually
the law of the magnetization charges `F` by at most `exp (-card (ι n) * b)`. -/
theorem curieWeiss_ldp_upper
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h₀ : ℝ) :
    LDPUpperBound l (fun n => cwMagLaw (ι n) β h₀) (fun n => (Fintype.card (ι n) : ℝ))
      (Icc (-1 : ℝ) 1) (fun t =>
        sSup ((fun u : ℝ => β * u ^ 2 / 2 + h₀ * u + Real.binEntropy ((1 + u) / 2)) ''
            Icc (-1 : ℝ) 1) -
          (β * t ^ 2 / 2 + h₀ * t + Real.binEntropy ((1 + t) / 2))) := by
  intro F hF b hb
  classical
  obtain ⟨t₀, ht₀, hmax⟩ := Real.exists_isMaxOn_sq_add_binEntropy β h₀
  rw [(hmax.isGreatest_image ht₀).csSup_eq] at hb
  -- by compactness the rate function has a lower bound `c > b` on `F ∩ [-1, 1]`
  obtain ⟨c, hbc, hc⟩ := (isCompact_Icc.inter_left hF).exists_forall_le'
    (continuous_const.sub (Real.continuous_sq_add_binEntropy β h₀)).continuousOn hb
  filter_upwards [eventually_gibbs_mass_le_exp hcard ht₀ (fun t ht => le_sub_comm.1 (hc t ht))
    (hbc.trans_eq (sub_sub_cancel _ c).symm)] with n hn
  rw [cwMagLaw_apply β h₀ hF.measurableSet]
  exact ENNReal.ofReal_le_ofReal hn

/-- **Curie--Weiss LDP lower bound:** for any open set `G : Set ℝ`, any `m ∈ G ∩ [-1, 1]`, and
any `ε > 0`, eventually the law of the magnetization charges `G` by at least
`exp (-card (ι n) * (I*(m) + ε))`. -/
theorem curieWeiss_ldp_lower
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h₀ : ℝ) :
    LDPLowerBound l (fun n => cwMagLaw (ι n) β h₀) (fun n => (Fintype.card (ι n) : ℝ))
      (Icc (-1 : ℝ) 1) (fun t =>
        sSup ((fun u : ℝ => β * u ^ 2 / 2 + h₀ * u + Real.binEntropy ((1 + u) / 2)) ''
            Icc (-1 : ℝ) 1) -
          (β * t ^ 2 / 2 + h₀ * t + Real.binEntropy ((1 + t) / 2))) := by
  intro G hG m hm ε hε
  classical
  obtain ⟨j, hj, hjt⟩ := exists_tendsto_grid_point hm.2
  have hjn : Tendsto (fun n => (2 * ((j (Fintype.card (ι n)) : ℕ) : ℝ) - Fintype.card (ι n)) /
      Fintype.card (ι n)) l (𝓝 m) :=
    (tendsto_nhdsWithin_iff.1 hjt).1.comp hcard
  have hrate := (tendsto_inv_card_mul_log_sum_ite_eq_div hcard β h₀ (fun n => hj _)
    hjn).eventually_const_lt
    ((neg_lt_neg (lt_add_of_pos_right _ hε)).trans_eq (neg_sub _ _))
  filter_upwards [hcard.eventually (eventually_gt_atTop 0), hjn.eventually (hG.mem_nhds hm.1),
    hrate] with n hN hGn hrate
  have hZ : 0 < ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) *
      (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h₀ * ∑ i, ((σ i : ℤ) : ℝ)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [lt_inv_mul_iff₀ (Nat.cast_pos.2 hN),
    Real.lt_log_iff_exp_lt (div_pos (sum_ite_eq_exp_sq_add_pos _ _ (hj _)) hZ), mul_neg] at hrate
  rw [cwMagLaw_apply β h₀ hG.measurableSet]
  -- the fibre of `2 j - N` is contained in the event
  refine ENNReal.ofReal_le_ofReal (hrate.le.trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun σ _ => ?_) hZ.le))
  split_ifs with h1 h2
  · exact le_rfl
  · have h1' : (∑ i, ((σ i : ℤ) : ℝ)) = 2 * ((j (Fintype.card (ι n)) : ℕ) : ℝ) -
        Fintype.card (ι n) := by exact_mod_cast h1
    exact absurd (h1' ▸ hGn) h2
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- **Equation (1.14) with its large-deviation content** (Krzakala--Zdeborová): Varadhan's lemma
applied to the zero-field Curie--Weiss large deviation principle gives, for `μ_N` the law of the
magnetization at `(β, 0)`,
`N⁻¹ log ∫ exp (N h' m) dμ_N(m) → sup_{m ∈ [-1, 1]} (h' m - I₀*(m))`. -/
theorem tendsto_inv_mul_log_integral_exp_mul_cwMagLaw (β h' : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        Real.log (∫ m, Real.exp (N * (h' * m)) ∂cwMagLaw (Fin N) β 0)) atTop
      (𝓝 (sSup ((fun m : ℝ => h' * m - (sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t +
          Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) -
        (β * m ^ 2 / 2 + 0 * m + Real.binEntropy ((1 + m) / 2)))) '' Icc (-1 : ℝ) 1))) := by
  set φ₀ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)
  set Φ₀ : ℝ := sSup (φ₀ '' Icc (-1 : ℝ) 1)
  set I₀ : ℝ → ℝ := fun t => Φ₀ - φ₀ t
  set μ : ℕ → Measure ℝ := fun N => cwMagLaw (Fin N) β 0
  exact tendsto_inv_mul_log_integral_exp_of_ldp (l := atTop) (X := ℝ)
    (μ := μ) (a := fun N : ℕ => (N : ℝ)) (K := Icc (-1 : ℝ) 1) (I := I₀) (ψ := fun m : ℝ => h' * m)
    tendsto_natCast_atTop_atTop isCompact_Icc ⟨0, by norm_num⟩
    (Eventually.of_forall fun N =>
      have : IsProbabilityMeasure (μ N) := isProbabilityMeasure_cwMagLaw (Fin N) β 0
      inferInstance)
    ((eventually_gt_atTop 0).mono fun N hN => by
      let _ : MeasurableSpace (Fin N → ℤˣ) := ⊤
      change cwMagLaw (Fin N) β 0 (Icc (-1 : ℝ) 1)ᶜ = 0
      rw [cwMagLaw_def, Measure.map_apply (measurable_of_finite _) measurableSet_Icc.compl]
      have hempty : (fun σ : Fin N → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (Fin N)) ⁻¹'
          (Icc (-1 : ℝ) 1)ᶜ = ∅ := by
        ext σ
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        exact sum_spins_div_card_mem_Icc σ
      rw [hempty, measure_empty])
    (continuous_const.sub
      (Real.continuous_sq_add_binEntropy β 0)).continuousOn.lowerSemicontinuousOn
    (continuous_const.mul continuous_id).continuousOn
    (by
      simpa only [Fintype.card_fin] using curieWeiss_ldp_upper (l := atTop) (ι := fun N => Fin N)
        ((tendsto_congr fun n => Fintype.card_fin n).2 tendsto_id) β 0)
    (by
      simpa only [Fintype.card_fin] using curieWeiss_ldp_lower (l := atTop) (ι := fun N => Fin N)
        ((tendsto_congr fun n => Fintype.card_fin n).2 tendsto_id) β 0)

/-- **Equation (1.14):** `Φ(β, h') - Φ(β, 0) = sup_{m ∈ [-1, 1]} (h' m - I₀*(m))`, obtained by
identifying the Varadhan limit `tendsto_inv_mul_log_integral_exp_mul_cwMagLaw` with the limit of
`N⁻¹ log (Z_N(β, h') / Z_N(β, 0))`. -/
theorem curieWeiss_freeEntropy_sub_eq_sSup_legendre (β h' : ℝ) :
    sSup ((fun t : ℝ => β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) -
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) =
      sSup ((fun m : ℝ => h' * m - (sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t +
          Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) -
        (β * m ^ 2 / 2 + 0 * m + Real.binEntropy ((1 + m) / 2)))) '' Icc (-1 : ℝ) 1) := by
  have hvar := tendsto_inv_mul_log_integral_exp_mul_cwMagLaw β h'
  have hlim_ratio := tendsto_inv_card_mul_cgf_cwMagLaw (ι := fun N : ℕ => Fin N)
    ((tendsto_congr Fintype.card_fin).2 tendsto_id) β 0 h'
  simpa only [Fintype.card_fin, zero_add] using tendsto_nhds_unique hlim_ratio (by
    simpa only [Fintype.card_fin, cgf, mgf, id_eq, mul_assoc] using hvar)

end LDP

end SpinGlasses

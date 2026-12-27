/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Generic chaining

Let `Y e`, `e : E`, be countably many sub-Gaussian variables with variance proxies `(σ e)²`, and let
`a e ≥ 0` be arbitrary levels. The largest excess `Z = sup_e (Y e / σ e - a e)₊` has
`𝔼 Z ≤ √(π / 2) ∑ e, exp (-(a e)² / 2)`, and `Y e ≤ σ e (a e + Z)` for all `e` at once. So the
supremum of sums of `Y e` over an arbitrary family of finite sets of links is bounded by the largest
weighted length of a set, with no metric, partition or independence assumption. Chaining bounds
are choices of the links, the sets and the levels; admissible nets give Talagrand's `γ₂` bound, and
nets of given radii the entropy number bound.

## Main results

* `ProbabilityTheory.lintegral_iSup_ofReal_div_sub_le`: the excess over the levels.
* `ProbabilityTheory.ae_forall_ofReal_le_mul_add`: every variable is bounded by its level and the
  excess.
* `ProbabilityTheory.lintegral_iSup_ofReal_sum_le`: the chaining bound for sets of links.
* `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_tsum_radius`: the entropy number form of
  Dudley's bound on a pseudometric space.
* `ProbabilityTheory.exists_admissible_net_of_cover`: admissible nets from coverings.
* `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_of_admissible`,
  `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_of_forall_exists_eq`: **generic chaining** along
  admissible nets.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 6.24.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, Chapter 2.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {Y : E → Ω → ℝ} {σ a : E → ℝ≥0}

/-- The expected excess of one sub-Gaussian variable, normalized by `σ`, over the level `a`. -/
private lemma lintegral_ofReal_div_sub_le {X : Ω → ℝ} {s b : ℝ≥0}
    (h : HasSubgaussianMGF X (s ^ 2) μ) :
    ∫⁻ ω, ENNReal.ofReal (X ω / s - b) ∂μ ≤
      ENNReal.ofReal √(π / 2) * ENNReal.ofReal (exp (-(b : ℝ) ^ 2 / 2)) := by
  rcases eq_zero_or_pos s with rfl | hs
  · have h0 : ENNReal.ofReal (-(b : ℝ)) = 0 :=
      ENNReal.ofReal_of_nonpos (neg_nonpos.2 b.coe_nonneg)
    simp [h0]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpos (ω : Ω) : ENNReal.ofReal (X ω / s - b) = ENNReal.ofReal (max (X ω / s - b) 0) := by simp
  simp only [hpos]
  rw [lintegral_eq_lintegral_meas_lt μ (f := fun ω => max (X ω / s - b) 0)
    (ae_of_all _ fun _ => le_max_right _ _)
    (((h.aemeasurable.div_const _).sub_const _).max aemeasurable_const)]
  have hint : Integrable (fun u : ℝ => exp (-(1 / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have htail (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : μ {ω | u < max (X ω / s - b) 0} ≤
      ENNReal.ofReal (exp (-(b : ℝ) ^ 2 / 2) * exp (-(1 / 2) * u ^ 2)) := by
    have hu0 : (0 : ℝ) < u := hu
    have hsub : {ω | u < max (X ω / s - b) 0} ⊆ {ω | s * (b + u) ≤ X ω} := fun ω hω => by
      rcases lt_max_iff.1 (show u < max (X ω / s - b) 0 from hω) with h1 | h1
      · have h2 : (b : ℝ) + u < X ω / s := by linarith only [h1]
        exact ((lt_div_iff₀' hs').1 h2).le
      · exact absurd h1 (not_lt_of_gt hu0)
    have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((h.measure_ge_le (by positivity)).trans ?_)
    rw [← exp_add, exp_le_exp, NNReal.coe_pow]
    have h3 : -(s * (b + u)) ^ 2 / (2 * (s : ℝ) ^ 2) = -(b + u) ^ 2 / 2 := by
      field_simp
    have h4 : 0 ≤ (b : ℝ) * u := mul_nonneg b.coe_nonneg hu0.le
    linear_combination h3 + h4
  refine (setLIntegral_mono' measurableSet_Ioi htail).trans (le_of_eq ?_)
  have hval : ∫ u in Ioi (0 : ℝ), exp (-(1 / 2) * u ^ 2) = √(π / 2) := by
    have h5 : π / (1 / 2) = 2 ^ 2 * (π / 2) := by ring
    rw [integral_gaussian_Ioi, h5, sqrt_mul (by positivity), sqrt_sq two_pos.le]
    ring
  have hprod : ∫ u in Ioi (0 : ℝ), exp (-(b : ℝ) ^ 2 / 2) * exp (-(1 / 2) * u ^ 2) =
      √(π / 2) * exp (-(b : ℝ) ^ 2 / 2) := by
    rw [integral_const_mul, hval, mul_comm]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _).integrableOn
    (ae_of_all _ fun _ => by positivity), hprod, ENNReal.ofReal_mul (sqrt_nonneg _)]

/-- The Gaussian weight of the level `2 √(log n)` is `n⁻²`. -/
theorem exp_neg_sq_two_mul_sqrt_log_div_two {n : ℕ} (hn : n ≠ 0) :
    exp (-(2 * √(log n)) ^ 2 / 2) = ((n : ℝ) ^ 2)⁻¹ := by
  have h : -(2 * √(log n)) ^ 2 / 2 = -log ((n : ℝ) ^ 2) := by
    rw [mul_pow, sq_sqrt (log_natCast_nonneg _), log_pow]
    push_cast
    ring
  rw [h, exp_neg, exp_log (by positivity)]

variable [Countable E]

/-- **The excess over the levels**: for countably many sub-Gaussian variables `Y e` with variance
proxies `(σ e)²`, the expected value of `sup_e (Y e / σ e - a e)₊` is at most
`√(π / 2) ∑ e, exp (-(a e)² / 2)`. -/
theorem lintegral_iSup_ofReal_div_sub_le (h : ∀ e, HasSubgaussianMGF (Y e) (σ e ^ 2) μ) :
    ∫⁻ ω, ⨆ e, ENNReal.ofReal (Y e ω / σ e - a e) ∂μ ≤
      ENNReal.ofReal √(π / 2) * ∑' e, ENNReal.ofReal (exp (-(a e : ℝ) ^ 2 / 2)) := by
  have hm (e : E) : AEMeasurable (fun ω => ENNReal.ofReal (Y e ω / σ e - a e)) μ :=
    (((h e).aemeasurable.div_const _).sub_const _).ennreal_ofReal
  refine (lintegral_mono fun ω => iSup_le fun e => le_tsum _ e).trans ?_
  rw [lintegral_tsum hm, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun e => lintegral_ofReal_div_sub_le (h e)

/-- Almost surely every link is at most `σ e (a e + Z)`, where `Z` is the largest excess. -/
theorem ae_forall_ofReal_le_mul_add (h : ∀ e, HasSubgaussianMGF (Y e) (σ e ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∀ e, ENNReal.ofReal (Y e ω) ≤
      σ e * a e + σ e * ⨆ e, ENNReal.ofReal (Y e ω / σ e - a e) := by
  refine ae_all_iff.2 fun e => ?_
  rcases eq_or_ne (σ e) 0 with hs | hs
  · have h0 : HasSubgaussianMGF (Y e) 0 μ := by simpa [hs] using h e
    filter_upwards [h0.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
    simp [hω]
  refine ae_of_all _ fun ω => ?_
  have hs' : (0 : ℝ) < σ e := by
    exact_mod_cast pos_iff_ne_zero.2 hs
  have hY : Y e ω ≤ σ e * a e + σ e * max (Y e ω / σ e - a e) 0 := by
    rw [← mul_add, ← div_le_iff₀' hs']
    linarith only [le_max_left (Y e ω / σ e - a e) 0]
  refine (ENNReal.ofReal_le_ofReal hY).trans ?_
  have hz : ENNReal.ofReal (max (Y e ω / σ e - a e) 0) = ENNReal.ofReal (Y e ω / σ e - a e) := by
    simp
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (σ e).coe_nonneg,
    ENNReal.ofReal_mul (σ e).coe_nonneg, hz]
  simp only [ENNReal.ofReal_coe_nnreal]
  exact add_le_add le_rfl (mul_le_mul_right (le_iSup (fun e =>
    ENNReal.ofReal (Y e ω / σ e - a e)) e) _)

/-- **Chaining over sets of links**: for countably many sub-Gaussian links `Y e` with variance
proxies `(σ e)²`, any levels `a e` and any family of finite sets `P t` of links,
`𝔼 sup_t (∑ e ∈ P t, Y e)₊` is at most
`sup_t ∑ σ e a e + (sup_t ∑ σ e) √(π / 2) ∑ e, exp (-(a e)² / 2)`. -/
theorem lintegral_iSup_ofReal_sum_le {T : Type*} (h : ∀ e, HasSubgaussianMGF (Y e) (σ e ^ 2) μ)
    (P : T → Finset E) (a : E → ℝ≥0) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (∑ e ∈ P t, Y e ω) ∂μ ≤
      (⨆ t, ∑ e ∈ P t, (σ e * a e : ℝ≥0∞)) + (⨆ t, ∑ e ∈ P t, (σ e : ℝ≥0∞)) *
        (ENNReal.ofReal √(π / 2) * ∑' e, ENNReal.ofReal (exp (-(a e : ℝ) ^ 2 / 2))) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  set A := ⨆ t, ∑ e ∈ P t, (σ e * a e : ℝ≥0∞) with hA
  set B := ⨆ t, ∑ e ∈ P t, (σ e : ℝ≥0∞) with hB
  set Z : Ω → ℝ≥0∞ := fun ω => ⨆ e, ENNReal.ofReal (Y e ω / σ e - a e) with hZ
  have hZm : AEMeasurable Z μ := AEMeasurable.iSup fun e =>
    (((h e).aemeasurable.div_const _).sub_const _).ennreal_ofReal
  have hle : ∀ᵐ ω ∂μ, (⨆ t, ENNReal.ofReal (∑ e ∈ P t, Y e ω)) ≤ A + B * Z ω := by
    filter_upwards [ae_forall_ofReal_le_mul_add (a := a) h] with ω hω
    refine iSup_le fun t => ?_
    have h1 : ENNReal.ofReal (∑ e ∈ P t, Y e ω) ≤ ∑ e ∈ P t, ENNReal.ofReal (Y e ω) :=
      Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
        (fun _ _ => ENNReal.ofReal_add_le) _ _
    refine h1.trans ((Finset.sum_le_sum fun e _ => hω e).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add (le_iSup (fun t => ∑ e ∈ P t, (σ e * a e : ℝ≥0∞)) t)
      (mul_le_mul_left (le_iSup (fun t => ∑ e ∈ P t, (σ e : ℝ≥0∞)) t) _)
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · simp [Finset.eq_empty_of_isEmpty]
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul'' _ hZm]
  exact add_le_add (mul_le_of_le_one_right' (h e₀).measure_univ_le_one)
    (mul_le_mul_right (lintegral_iSup_ofReal_div_sub_le h) _)

/-- The total weight of the links of level `n` of an admissible net, at the levels `3 √(2 ^ n)`,
is at most `2 ^ -(n + 1)`. -/
private lemma two_pow_mul_exp_le (n : ℕ) :
    ((2 ^ 2 ^ n * 2 ^ 2 ^ (n + 1) : ℕ) : ℝ) *
        exp (-((3 * NNReal.sqrt (2 ^ n) : ℝ≥0) : ℝ) ^ 2 / 2) ≤ (1 / 2) ^ (n + 1) := by
  have ha : -((3 * NNReal.sqrt (2 ^ n) : ℝ≥0) : ℝ) ^ 2 / 2 = (2 ^ n : ℕ) * (-(9 / 2)) := by
    have h2 : √((2 : ℝ) ^ n) ^ 2 = 2 ^ n := sq_sqrt (by positivity)
    push_cast
    linear_combination (-9 / 2 : ℝ) * h2
  have h8 : 2 ^ 2 ^ n * 2 ^ 2 ^ (n + 1) = 8 ^ 2 ^ n := by
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    rw [h2, pow_add, ← mul_pow, ← mul_pow]
    norm_num
  have hc : ((2 ^ 2 ^ n * 2 ^ 2 ^ (n + 1) : ℕ) : ℝ) = 8 ^ 2 ^ n := by exact_mod_cast h8
  have h16 : (16 : ℝ) ≤ exp (9 / 2) := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ two_pos.le h2 4
      _ = exp 4 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ exp (9 / 2) := exp_le_exp.2 (by norm_num)
  have hbase : 8 * exp (-(9 / 2)) ≤ 1 / 2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith only [h16]
  rw [ha, hc, exp_natCast_mul, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hbase _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self)

/-- The links of an admissible net, at the levels `3 √(2 ^ n)`, have total weight at most `1`. -/
private lemma tsum_links_le_one {T ι : Type*} {net : ℕ → ι → T} (hfin : ∀ n, (range (net n)).Finite)
    (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n) :
    ∑' e : Σ n, range (net n) × range (net (n + 1)),
      ENNReal.ofReal (exp (-((3 * NNReal.sqrt (2 ^ e.1) : ℝ≥0) : ℝ) ^ 2 / 2)) ≤ 1 := by
  have hgeo : ∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ (n + 1)) = 1 := by
    have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), h2]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [tsum_sigma', ← hgeo]
  refine tsum_le_tsum fun n => ?_
  have := (hfin n).fintype
  have := (hfin (n + 1)).fintype
  have hle : Fintype.card (range (net n) × range (net (n + 1))) ≤ 2 ^ 2 ^ n * 2 ^ 2 ^ (n + 1) := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul (hcard n) (hcard (n + 1))
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_left (Nat.cast_le.2 hle) _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (two_pow_mul_exp_le n)

/-- **Generic chaining** along admissible nets ([van Handel], Theorem 6.24). Let the increments
`X s - X t` be sub-Gaussian with variance proxy `d s t ^ 2`, and let `net n` take at most
`2 ^ 2 ^ n` values, with `net 0` the constant `t₀`. Then the expected supremum of
`X (net N t) - X t₀` over `t` and `N` is at most
`5 sup_t ∑ n, √(2 ^ n) d (net (n + 1) t) (net n t)`. The function `d` need not be a metric and the
index set is arbitrary. -/
theorem lintegral_iSup_ofReal_sub_le_of_admissible {T ι : Type*} {X : T → Ω → ℝ} {d : T → T → ℝ≥0}
    {net : ℕ → ι → T} {t₀ : T} (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (d s t ^ 2) μ)
    (hfin : ∀ n, (range (net n)).Finite) (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n)
    (h0 : ∀ t, net 0 t = t₀) :
    ∫⁻ ω, ⨆ t, ⨆ N, ENNReal.ofReal (X (net N t) ω - X t₀ ω) ∂μ ≤
      5 * ⨆ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) t) (net n t) := by
  have (n : ℕ) : Countable (range (net n)) := (hfin n).countable.to_subtype
  set E := Σ n, range (net n) × range (net (n + 1))
  set S := ⨆ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) t) (net n t) with hS
  let link (t : ι) : ℕ ↪ E :=
    ⟨fun n => ⟨n, ⟨net n t, mem_range_self t⟩, ⟨net (n + 1) t, mem_range_self t⟩⟩,
      fun _ _ hab => congrArg Sigma.fst hab⟩
  have hbound := lintegral_iSup_ofReal_sum_le (μ := μ) (E := E)
    (Y := fun e ω => X e.2.2 ω - X e.2.1 ω) (σ := fun e => d e.2.2 e.2.1)
    (fun e => h e.2.2 e.2.1) (fun p : ι × ℕ => (Finset.range p.2).map (link p.1))
    (fun e => 3 * NNReal.sqrt (2 ^ e.1))
  have htel (p : ι × ℕ) (ω : Ω) : ∑ e ∈ (Finset.range p.2).map (link p.1), (X e.2.2 ω - X e.2.1 ω) =
      X (net p.2 p.1) ω - X t₀ ω := by
    rw [Finset.sum_map, ← h0 p.1]
    exact Finset.sum_range_sub (fun n => X (net n p.1) ω) p.2
  simp only [htel, iSup_prod, Finset.sum_map] at hbound
  have hlen (t : ι) (N : ℕ) : ∑ n ∈ Finset.range N, (d (net (n + 1) t) (net n t) : ℝ≥0∞) ≤ S := by
    refine le_trans (le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_le_tsum _))
      (le_iSup (fun t : ι => ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) t) (net n t)) t)
    refine le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 ?_)
    exact NNReal.one_le_sqrt.2 (one_le_pow₀ one_le_two)
  have hweight (t : ι) (N : ℕ) : ∑ n ∈ Finset.range N,
      ((d (net (n + 1) t) (net n t) : ℝ≥0∞) * (3 * NNReal.sqrt (2 ^ n) : ℝ≥0)) ≤ 3 * S := by
    have hterm (n : ℕ) : (d (net (n + 1) t) (net n t) : ℝ≥0∞) * (3 * NNReal.sqrt (2 ^ n) : ℝ≥0) =
        3 * ((NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) t) (net n t)) := by
      push_cast
      ring
    simp only [hterm, ← Finset.mul_sum]
    exact mul_le_mul_right ((sum_le_tsum _).trans
      (le_iSup (fun t : ι => ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) t) (net n t)) t)) _
  have hpi : ENNReal.ofReal √(π / 2) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    refine ENNReal.ofReal_le_ofReal (sqrt_le_iff.2 ⟨two_pos.le, ?_⟩)
    linarith only [pi_le_four]
  refine hbound.trans ?_
  have h5 : (5 : ℝ≥0∞) * S = 3 * S + S * (2 * 1) := by ring
  rw [h5]
  exact add_le_add (iSup_le fun t => iSup_le (hweight t))
    (mul_le_mul' (iSup_le fun t => iSup_le (hlen t))
      (mul_le_mul' hpi (tsum_links_le_one hfin hcard)))

/-- Generic chaining for nets which reach every point: if every point `x i` is one of its
approximants `net N i`, then the expected supremum of `X (x i) - X t₀` is at most
`5 sup_i ∑ n, √(2 ^ n) d (net (n + 1) i) (net n i)`. -/
theorem lintegral_iSup_ofReal_sub_le_of_forall_exists_eq {T ι : Type*} {X : T → Ω → ℝ}
    {d : T → T → ℝ≥0} {net : ℕ → ι → T} {t₀ : T} {x : ι → T}
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (d s t ^ 2) μ)
    (hfin : ∀ n, (range (net n)).Finite) (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n)
    (h0 : ∀ i, net 0 i = t₀) (hex : ∀ i, ∃ N, net N i = x i) :
    ∫⁻ ω, ⨆ i, ENNReal.ofReal (X (x i) ω - X t₀ ω) ∂μ ≤
      5 * ⨆ i, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) i) (net n i) := by
  refine (lintegral_mono fun ω => iSup_le fun i => ?_).trans
    (lintegral_iSup_ofReal_sub_le_of_admissible h hfin hcard h0)
  obtain ⟨N, hN⟩ := hex i
  exact le_iSup_of_le i (le_iSup_of_le N (by rw [hN]))

variable {T : Type*} [PseudoMetricSpace T] {X : T → Ω → ℝ} {C : ℕ → Finset T} {r : ℕ → ℝ≥0} {t₀ : T}

/-- **Admissible nets from coverings**: let the finite sets `C n`, of at most `2 ^ 2 ^ n` points and
with `C 0 = {t₀}`, cover the finite set `F` within distance `r n`. Then there are admissible nets
on `F`, starting at `t₀`, which stay within `r n` of each point and are equal to it from the level
`#F` on. -/
theorem exists_admissible_net_of_cover (F : Finset T) (hcard : ∀ n, (C n).card ≤ 2 ^ 2 ^ n)
    (h0 : C 0 = {t₀}) (hcov : ∀ n, ∀ t ∈ F, ∃ c ∈ C n, nnDist t c ≤ r n) :
    ∃ net : ℕ → F → T, (∀ n, (range (net n)).Finite) ∧ (∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n) ∧
      (∀ i, net 0 i = t₀) ∧ (∀ n ≥ F.card, ∀ i, net n i = i) ∧
      ∀ n (i : F), nnDist (i : T) (net n i) ≤ r n := by
  classical
  choose c hcC hcr using fun (n : ℕ) (i : F) => hcov n i i.property
  let net (n : ℕ) (i : F) : T := if n < F.card then c n i else i
  have hsub (n : ℕ) : range (net n) ⊆ if n < F.card then (C n : Set T) else F := by
    refine range_subset_iff.2 fun i => ?_
    by_cases hn : n < F.card <;> simp [net, hn, hcC]
  refine ⟨net, fun n => ?_, fun n => ?_, fun i => ?_,
    fun n hn i => by simp [net, not_lt.2 hn], fun n i => ?_⟩
  · refine Finite.subset ?_ (hsub n)
    split_ifs <;> exact Finset.finite_toSet _
  · by_cases hn : n < F.card
    · refine (ncard_le_ncard (hsub n) ?_).trans ?_ <;> simp [hn, hcard]
    refine (ncard_le_ncard (hsub n) ?_).trans ?_
    · simp [hn]
    rw [ite_eq_right hn, ncard_coe_finset]
    exact (le_of_not_gt hn).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  · have hF : 0 < F.card := Finset.card_pos.2 ⟨i, i.property⟩
    have hmem : c 0 i ∈ C 0 := hcC 0 i
    rw [h0, Finset.mem_singleton] at hmem
    simpa [net, hF] using hmem
  · by_cases hn : n < F.card <;> simp [net, hn, hcr]

/-- The entropy number bound over a finite set of points. -/
private lemma lintegral_iSup_mem_finset_le_tsum_radius (F : Finset T)
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    (hcard : ∀ n, (C n).card ≤ 2 ^ 2 ^ n) (h0 : C 0 = {t₀})
    (hcov : ∀ n, ∀ t ∈ F, ∃ c ∈ C n, nnDist t c ≤ r n) :
    ∫⁻ ω, ⨆ t ∈ F, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ ≤
      5 * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (r (n + 1) + r n) := by
  obtain ⟨net, hfin, hncard, hnet0, hex, hdist⟩ := exists_admissible_net_of_cover F hcard h0 hcov
  have hsup (ω : Ω) : ⨆ t ∈ F, ENNReal.ofReal (X t ω - X t₀ ω) =
      ⨆ i : F, ENNReal.ofReal (X i ω - X t₀ ω) :=
    (iSup_subtype' (p := (· ∈ F)) (f := fun t _ => ENNReal.ofReal (X t ω - X t₀ ω)))
  simp only [hsup]
  refine (lintegral_iSup_ofReal_sub_le_of_forall_exists_eq (net := net) (x := fun i : F => (i : T))
    h hfin hncard hnet0 fun i => ⟨F.card, hex _ le_rfl i⟩).trans ?_
  have hstep (i : F) (n : ℕ) : nnDist (net (n + 1) i) (net n i) ≤ r (n + 1) + r n :=
    (nnDist_triangle_left _ _ (i : T)).trans (add_le_add (hdist (n + 1) i) (hdist n i))
  have hterm (i : F) (n : ℕ) :
      (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * nnDist (net (n + 1) i) (net n i) ≤
        (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (r (n + 1) + r n) :=
    mul_le_mul_right (by exact_mod_cast hstep i n) _
  exact mul_le_mul_right (iSup_le fun i => tsum_le_tsum (hterm i)) _

/-- **The entropy number bound** ([van Handel], Section 6.4): let `T` be a pseudometric space, let
the increments `X s - X t` be sub-Gaussian with variance proxy `dist s t ^ 2`, let `s` be a
countable set of points, and let the finite sets `C n`, of at most `2 ^ 2 ^ n` points and with
`C 0 = {t₀}`, cover `s` within distance `r n`. Then the expected supremum of `X t - X t₀` over
`t ∈ s` is at most `5 ∑ n, √(2 ^ n) (r (n + 1) + r n)`. -/
theorem lintegral_iSup_ofReal_sub_le_tsum_radius {s : Set T} (hs : s.Countable)
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    (hcard : ∀ n, (C n).card ≤ 2 ^ 2 ^ n) (h0 : C 0 = {t₀})
    (hcov : ∀ n, ∀ t ∈ s, ∃ c ∈ C n, nnDist t c ≤ r n) :
    ∫⁻ ω, ⨆ t ∈ s, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ ≤
      5 * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (r (n + 1) + r n) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨τ, rfl⟩ := hs.exists_eq_range hne
  let F (m : ℕ) : Finset T := (Finset.range m).image τ
  have hF (m : ℕ) : ∀ t ∈ F m, t ∈ range τ := fun t ht => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
    exact mem_range_self k
  have hsup (ω : Ω) : ⨆ t ∈ range τ, ENNReal.ofReal (X t ω - X t₀ ω) =
      ⨆ m, ⨆ t ∈ F m, ENNReal.ofReal (X t ω - X t₀ ω) := by
    refine le_antisymm (iSup₂_le ?_) (iSup_le fun m => iSup₂_le fun t ht => ?_)
    · rintro t ⟨k, rfl⟩
      exact le_iSup_of_le (k + 1) (le_iSup₂_of_le (τ k)
        (Finset.mem_image_of_mem τ (Finset.self_mem_range_succ k)) le_rfl)
    · exact le_iSup₂_of_le t (hF m t ht) le_rfl
  have hmeas (m : ℕ) : AEMeasurable (fun ω => ⨆ t ∈ F m, ENNReal.ofReal (X t ω - X t₀ ω)) μ :=
    AEMeasurable.biSup (F m : Set T) (F m).countable_toSet fun t _ =>
      (h t t₀).aemeasurable.ennreal_ofReal
  have hmono (ω : Ω) : Monotone fun m => ⨆ t ∈ F m, ENNReal.ofReal (X t ω - X t₀ ω) :=
    fun a b hab => biSup_mono fun t ht =>
      Finset.image_subset_image (Finset.range_mono hab) ht
  simp only [hsup]
  rw [lintegral_iSup' hmeas (ae_of_all _ hmono)]
  exact iSup_le fun m => lintegral_iSup_mem_finset_le_tsum_radius (F m) h hcard h0
    fun n t ht => hcov n t (hF m t ht)

end ProbabilityTheory

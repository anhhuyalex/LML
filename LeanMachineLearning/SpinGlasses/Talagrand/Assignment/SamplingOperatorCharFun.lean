/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ComplexProdOneAdd
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformCharFun
import Mathlib.MeasureTheory.Measure.LevyConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments

/-!
# The cavity operators `A` and `B` through characteristic functions

Talagrand defines the operators `A` and `B` of Theorem 7.1.2 by the Poisson formulas (7.9) and
(7.10). The library defines them by their approximation properties (7.82) and (7.87)
(`IsRowRatioLimitLaw` and `IsColumnRatioLimitLaw`). This file computes the laws that satisfy these
properties. For an input law `η` on `[0, ∞)` and a constant `c`, consider the function
`s ↦ exp (c ∫∫₀^∞ (exp (i s y e^{-β x}) - 1) dx dη(y))`.
It is the characteristic function of the Poisson sum `∑ᵢ Yᵢ exp (-β ξᵢ / c)` of the book. Let `S`
have a law with this characteristic function. Then

* `B(η)` is the law of `1 / (1 + S)`, with `c = 1`
  (`IsColumnRatioLimitLaw.eq_map_inv_one_add`);
* `A(η)` is the law of `1 / S`, with `c = 1 + α` (`IsRowRatioLimitLaw.eq_map_inv`).

The proof takes vectors `u` whose empirical measures approximate `η` and the sums
`S_N = ∑ a(ℓ) u(ℓ)` with i.i.d. weights `a(ℓ) = exp (-β N X_ℓ)`. The characteristic function of
`S_N` is a product of factors `1 + O(1 / N)`, and it tends to the function above
(`tendsto_charFun_map_sum_mul_weightLaw`). Lévy's theorem gives the weak convergence of `S_N`, and
(7.82) and (7.87) give the limits of `1 / S_N` and `1 / (1 + S_N)`. For `A` the map `x ↦ 1 / x` is
not continuous at `0`. We compare the images of `S_N` and of `T_N = 1 / S_N` under the continuous
maps `s ↦ 1 / (1 + s)` and `t ↦ t / (1 + t)`, which are equal, and invert the second map at the end.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (7.9)-(7.10) and Section 7.6.
-/

public section

open TauCeti.Probability

open TauCeti

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal SpinGlasses.Assignment

namespace SpinGlasses

variable {β : ℝ}

/-! ### The limit of the characteristic functions of the weighted sums -/

/-- The characteristic function of a weighted sum of i.i.d. weights is a product. -/
private lemma charFun_map_sum_mul_weightLaw {κ : Type*} [Fintype κ] (γ : ℝ) (u : κ → ℝ) (s : ℝ) :
    charFun ((Measure.pi fun _ : κ => weightLaw[γ]).map fun a => ∑ j, a j * u j) s =
      ∏ j, charFun weightLaw[γ] (s * u j) := by
  simp only [charFun_apply_real]
  rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
    ← integral_fintype_prod_eq_prod
      (fun (j : κ) (t : ℝ) => Complex.exp (((s * u j : ℝ) : ℂ) * t * Complex.I))]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

section Limit

variable {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
  {n : ι → ℝ} {u : ∀ i, κ i → ℝ} {c : ℝ} {η : Measure ℝ}

/-- Empirical measures close to a law with a finite second moment have bounded second moments. -/
private lemma exists_eventually_inv_mul_sum_one_add_sq_le
    (hη : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂η ≠ ⊤)
    (hc : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / n i) l (𝓝 c))
    (hu : Tendsto (fun i => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (u i)) η)
      l (𝓝 0)) :
    ∃ K, ∀ᶠ i in l, 0 ≤ n i → (n i)⁻¹ * ∑ j, (1 + u i j ^ 2) ≤ K := by
  refine ⟨(c + 1) * (1 + (2 + 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂η).toReal)), ?_⟩
  filter_upwards [hc.eventually (ge_mem_nhds (lt_add_one c)),
    (ENNReal.tendsto_nhds_zero.1 hu) 1 one_pos] with i hi hui hn
  have h := inv_card_mul_sum_sq_le_of_transportCost_le_one hη hui
  calc (n i)⁻¹ * ∑ j, (1 + u i j ^ 2)
      = (Fintype.card (κ i) : ℝ) / n i *
          (1 + (Fintype.card (κ i) : ℝ)⁻¹ * ∑ j, u i j ^ 2) := by
        rcases isEmpty_or_nonempty (κ i) with _ | _
        · simp
        · rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          field_simp
    _ ≤ _ := mul_le_mul hi (by gcongr)
        (add_nonneg zero_le_one (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          sq_nonneg _))) ((div_nonneg (Nat.cast_nonneg _) hn).trans hi)

/-- The limit of the exponents: `n⁻¹ ∑ⱼ ψ(s u(j)) → c ∫ ψ(s y) dη(y)`, where
`ψ(v) = ∫₀^∞ (exp (i v e^{-β x}) - 1) dx`, because `ψ` is Lipschitz. -/
private lemma tendsto_inv_mul_sum_integral_cexp_exp_neg [∀ i, Nonempty (κ i)]
    (hβ : 0 < β) (hη : Integrable (fun y => y) η)
    (hc : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / n i) l (𝓝 c))
    (hu : Tendsto (fun i => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (u i)) η)
      l (𝓝 0)) (s : ℝ) :
    Tendsto (fun i => (n i : ℂ)⁻¹ * ∑ j, ∫ x in Ioi (0 : ℝ),
        (Complex.exp (((s * (u i j * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) l
      (𝓝 (c * ∫ y, (∫ x in Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂η)) := by
  have hL := lipschitzWith_integral_Ioi_cexp_exp_neg hβ s
  have hint : Integrable (fun y => ∫ x in Ioi (0 : ℝ),
      (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) η := by
    refine (hη.norm.const_mul (|s| / β)).mono' hL.continuous.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    simp only [← mul_assoc s]
    refine (norm_integral_Ioi_cexp_exp_neg_le hβ _ 0).trans_eq ?_
    rw [mul_zero, Real.exp_zero, abs_mul, Real.norm_eq_abs]; ring
  refine (((Complex.continuous_ofReal.tendsto c).comp hc).mul
    (tendsto_integral_of_tendsto_transportCost_edist_sq hu hL
      (fun i => integrable_empiricalFiniteMeasure _) hint)).congr fun i => ?_
  rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Function.comp_apply,
      Complex.real_smul]
  have : (Fintype.card (κ i) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp

/-- The sums of `charFun ρ (s u(j)) - 1`, where `ρ` is the law of one weight, have the same limit as
the exponents in `tendsto_inv_mul_sum_integral_cexp_exp_neg`. -/
private lemma tendsto_sum_charFun_weightLaw_sub_one [∀ i, Nonempty (κ i)]
    (hβ : 0 < β) (hη : Integrable (fun y => y) η) (hn : Tendsto n l atTop)
    (hc : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / n i) l (𝓝 c))
    (hu : Tendsto (fun i => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (u i)) η)
      l (𝓝 0)) {K : ℝ} (hK : ∀ᶠ i in l, 0 ≤ n i → (n i)⁻¹ * ∑ j, (1 + u i j ^ 2) ≤ K) (s : ℝ) :
    Tendsto (fun i => ∑ j, (charFun weightLaw[β * n i] (s * u i j) - 1)) l
      (𝓝 (c * ∫ y, (∫ x in Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂η)) := by
  refine (tendsto_inv_mul_sum_integral_cexp_exp_neg hβ hη hc hu s).congr_dist ?_
  have hexp : Tendsto (fun i => |s| / β * Real.exp (-β * n i) * K) l (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg
      (neg_lt_zero.2 hβ))).const_mul (|s| / β)).mul_const K
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hexp
  filter_upwards [hK, hn.eventually_gt_atTop 0] with i hKi hni
  rw [dist_comm, dist_eq_norm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j, (n i)⁻¹ * (|s * u i j| * Real.exp (-β * n i) / β) :=
        norm_sum_le_of_le _ fun j _ => by
          simpa only [← mul_assoc s] using norm_charFun_map_exp_neg_mul_sub_le hβ hni (s * u i j)
    _ = |s| / β * Real.exp (-β * n i) * ((n i)⁻¹ * ∑ j, |u i j|) := by
        simp only [Finset.mul_sum, abs_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hKi hni.le)) (by positivity)
        gcongr with j
        nlinarith [sq_nonneg (|u i j| - 1), sq_abs (u i j)]

/-- The squares of `charFun ρ (s u(j)) - 1` have sum at most `(s / β)² n⁻¹ K → 0`. -/
private lemma tendsto_sum_norm_charFun_weightLaw_sub_one_sq (hβ : 0 < β) (hn : Tendsto n l atTop)
    {K : ℝ} (hK : ∀ᶠ i in l, 0 ≤ n i → (n i)⁻¹ * ∑ j, (1 + u i j ^ 2) ≤ K) (s : ℝ) :
    Tendsto (fun i => ∑ j, ‖charFun weightLaw[β * n i] (s * u i j) - 1‖ ^ 2) l (𝓝 0) := by
  have hlim : Tendsto (fun i => (|s| / β) ^ 2 * (n i)⁻¹ * K) l (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hn).const_mul ((|s| / β) ^ 2)).mul_const K
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _) ?_ hlim
  filter_upwards [hK, hn.eventually_gt_atTop 0] with i hKi hni
  calc _ ≤ ∑ j, ((n i)⁻¹ * (|s * u i j| / β)) ^ 2 := by
        gcongr with j; exact norm_charFun_map_exp_neg_mul_sub_one_le hβ hni _
    _ = (|s| / β) ^ 2 * (n i)⁻¹ * ((n i)⁻¹ * ∑ j, u i j ^ 2) := by
        simp only [Finset.mul_sum, abs_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sq_abs (u i j)]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hKi hni.le)) (by positivity)
        gcongr with j
        linarith

/-- **The limit of the characteristic functions of the cavity sums.** Let the vectors `u i` have
empirical measures that tend to a law `η` with a finite second moment, in the quadratic transport
cost. Let `n i → ∞` and let (number of entries of `u i`) / `n i → c`. For i.i.d. weights `a(j)` at
the scale `β n i` the characteristic functions of `∑ⱼ a(j) u i j` tend to
`s ↦ exp (c ∫∫₀^∞ (exp (i s y e^{-β x}) - 1) dx dη(y))`. -/
theorem tendsto_charFun_map_sum_mul_weightLaw [∀ i, Nonempty (κ i)] [IsProbabilityMeasure η]
    (hβ : 0 < β) (hη : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂η ≠ ⊤) (hn : Tendsto n l atTop)
    (hc : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / n i) l (𝓝 c))
    (hu : Tendsto (fun i => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (u i)) η)
      l (𝓝 0)) (s : ℝ) :
    Tendsto (fun i => charFun ((Measure.pi fun _ : κ i => weightLaw[β * n i]).map
        fun a => ∑ j, a j * u i j) s) l
      (𝓝 (Complex.exp ((c : ℂ) * ∫ y, (∫ x in Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂η))) := by
  have hη1 : Integrable (fun y => y) η :=
    integrable_of_lintegral_enorm_rpow_ne_top aestronglyMeasurable_id one_le_two hη
  obtain ⟨K, hK⟩ := exists_eventually_inv_mul_sum_one_add_sq_le hη hc hu
  refine (Complex.tendsto_prod_one_add_exp
    (tendsto_sum_charFun_weightLaw_sub_one hβ hη1 hn hc hu hK s)
    (tendsto_sum_norm_charFun_weightLaw_sub_one_sq hβ hn hK s)).congr fun i => ?_
  rw [charFun_map_sum_mul_weightLaw]
  simp only [add_sub_cancel]

end Limit

/-! ### Weak limits of the sums and of their inverses -/

/-- A weak limit of laws on `[0, ∞)` is carried by `[0, ∞)`. -/
private lemma ae_nonneg_of_tendsto {θ : ℕ → ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ}
    (hθ : Tendsto θ atTop (𝓝 ρ)) (h0 : ∀ k, ∀ᵐ x ∂(θ k : Measure ℝ), 0 ≤ x) :
    ∀ᵐ x ∂(ρ : Measure ℝ), 0 ≤ x := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hθ (isOpen_Iio (a := (0 : ℝ)))
  have h1 (k : ℕ) : (θ k : Measure ℝ) (Iio 0) = 0 := by
    simpa only [ae_iff, not_le] using! h0 k
  simp only [h1, liminf_const, nonpos_iff_eq_zero] at h
  simpa only [ae_iff, not_le] using! h

/-- If `θ k → ρ` and `τ k → ν` weakly and the continuous images `h(θ k)` and `g(τ k)` agree for
large `k`, then `h(ρ) = g(ν)`. -/
private lemma map_eq_map_of_tendsto {θ τ : ℕ → ProbabilityMeasure ℝ} {ρ ν : ProbabilityMeasure ℝ}
    (hθ : Tendsto θ atTop (𝓝 ρ)) (hτ : Tendsto τ atTop (𝓝 ν)) {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : Continuous h)
    (heq : ∀ᶠ k in atTop, (θ k : Measure ℝ).map h = (τ k : Measure ℝ).map g) :
    (ρ : Measure ℝ).map h = (ν : Measure ℝ).map g :=
  congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique
    ((ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hθ hh).congr'
      (heq.mono fun _ hk => Subtype.ext hk))
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hτ hg))

private lemma continuous_inv_one_add_abs : Continuous fun x : ℝ => (1 + |x|)⁻¹ :=
  (continuous_const.add continuous_abs).inv₀ fun x =>
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)).ne'

/-- Sums with nonnegative coefficients are nonnegative for almost all weights. -/
private lemma ae_nonneg_sum_mul_weightLaw {κ : Type*} [Fintype κ] {γ : ℝ} (hγ : 0 ≤ γ) {u : κ → ℝ}
    (hu : ∀ j, 0 ≤ u j) :
    ∀ᵐ a ∂(Measure.pi fun _ : κ => weightLaw[γ]), 0 ≤ ∑ j, a j * u j :=
  (ae_forall_pos_pi_weightLaw hγ).mono fun _ ha =>
    Finset.sum_nonneg fun j _ => mul_nonneg (ha j).le (hu j)

/-- For `S = ∑ a u > 0` and `T = 1 / S` we have `1 / (1 + S) = T / (1 + T)`. -/
private lemma map_map_sum_eq_map_map_inv_sum {κ : Type*} [Fintype κ] {γ : ℝ} (hγ : 0 ≤ γ)
    {u : κ → ℝ} (hu : ∀ j, 0 ≤ u j) (hu_pos : 0 < ∑ j, u j) :
    ((Measure.pi fun _ : κ => weightLaw[γ]).map fun a => ∑ j, a j * u j).map
        (fun x => (1 + |x|)⁻¹) =
      ((Measure.pi fun _ : κ => weightLaw[γ]).map fun a => (∑ j, a j * u j)⁻¹).map
        (fun x => |x| * (1 + |x|)⁻¹) := by
  have hh := continuous_inv_one_add_abs.measurable
  rw [Measure.map_map hh (by fun_prop),
    Measure.map_map (g := fun x : ℝ => |x| * (1 + |x|)⁻¹) (by fun_prop) (by fun_prop)]
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := 0) (g := u)
    (by simpa using hu_pos)
  refine Measure.map_congr ((ae_forall_pos_pi_weightLaw hγ).mono fun a ha => ?_)
  have hpos : 0 < ∑ i, a i * u i := Finset.sum_pos'
    (fun i _ => mul_nonneg (ha i).le (hu i)) ⟨j, Finset.mem_univ j, mul_pos (ha j) hj⟩
  simp only [Function.comp_apply, abs_inv, abs_of_pos hpos]
  field_simp
  ring

/-- If `1 / (1 + S)` and `T / (1 + T)` have the same law, with `S, T ≥ 0`, then `T` has the law of
`1 / S`. In particular `S > 0` almost surely. -/
private lemma eq_map_inv_of_map_eq {ρ ν : Measure ℝ} (hρ0 : ∀ᵐ x ∂ρ, 0 ≤ x)
    (hν0 : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ρ.map (fun x => (1 + |x|)⁻¹) = ν.map (fun x => |x| * (1 + |x|)⁻¹)) :
    ν = ρ.map fun x => x⁻¹ := by
  have hinv : Measurable fun r : ℝ => r / (1 - r) := by fun_prop
  replace h := congrArg (Measure.map fun r : ℝ => r / (1 - r)) h
  rw [Measure.map_map hinv continuous_inv_one_add_abs.measurable,
    Measure.map_map hinv (by fun_prop)] at h
  refine (Measure.map_id.symm.trans (Measure.map_congr (hν0.mono fun x hx => ?_))).trans
    (h.symm.trans (Measure.map_congr (hρ0.mono fun x hx => ?_)))
  all_goals
    have : 1 + x ≠ 0 := by positivity
    simp only [Function.comp_apply, id, abs_of_nonneg hx]
    field_simp
    simp

/-! ### The two operators -/

/-- **The operator `B` in closed form.** Let `ν` be a probability measure on `[0, ∞)` with a finite
second moment and let `μ = B(ν)` in the sense of (7.87). Then `μ` is the law of `1 / (1 + S)` for
every random variable `S` whose law `ρ` has the characteristic function
`exp (∫∫₀^∞ (exp (i s y e^{-β x}) - 1) dx dν(y))`. The Poisson sum `∑ᵢ Yᵢ exp (-β ξᵢ)` of the book's
definition (7.10) has this characteristic function. -/
theorem IsColumnRatioLimitLaw.eq_map_inv_one_add (hβ : 0 < β) {ν μ ρ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (hνs : ν (Ici (0 : ℝ)) = 1) (hν2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤)
    (hB : IsColumnRatioLimitLaw β ν μ)
    (hρ : ∀ s : ℝ, charFun ρ s = Complex.exp (((1 : ℝ) : ℂ) * ∫ y, (∫ x in Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂ν)) :
    μ = ρ.map fun x => (1 + x)⁻¹ := by
  obtain ⟨N, w, hN, hw0, hwΔ, herr, hN_top⟩ := exists_empirical_approx_columnRatio_seq hβ hνs hν2
  have hN0 (k : ℕ) : (0 : ℝ) < N k := (mul_pos_iff_of_pos_left hβ).1 (one_pos.trans_le (hN k))
  have (k : ℕ) : Nonempty (Fin (N k)) := ⟨⟨0, Nat.cast_pos.1 (hN0 k)⟩⟩
  let θ (k : ℕ) : ProbabilityMeasure ℝ := ⟨(Measure.pi fun _ : Fin (N k) => weightLaw[β * N k]).map
    fun a => ∑ i, a i * w k i, inferInstance⟩
  let τ (k : ℕ) : ProbabilityMeasure ℝ := ⟨(Measure.pi fun _ : Fin (N k) => weightLaw[β * N k]).map
    fun a => (1 + ∑ i, a i * w k i)⁻¹, inferInstance⟩
  have hθ0 (k : ℕ) := ae_nonneg_sum_mul_weightLaw (mul_pos hβ (hN0 k)).le (hw0 k)
  have hθ : Tendsto θ atTop (𝓝 ⟨ρ, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun s => by
      refine (tendsto_charFun_map_sum_mul_weightLaw hβ hν2
        (tendsto_natCast_atTop_atTop.comp hN_top) (c := 1) ?_ hwΔ s).trans_eq ?_
      · simp [(hN0 _).ne']
      · rw [ProbabilityMeasure.coe_mk, hρ]
  have hτ : Tendsto τ atTop (𝓝 ⟨μ, inferInstance⟩) := by
    refine tendsto_probabilityMeasure_of_tendsto_transportCost_edist_sq
      (tendsto_transportCost_of_approx ?_ hwΔ fun k => hB (hN k) (hw0 k))
    simpa only [mul_zero] using (herr.const_mul 2).congr fun k => by ring
  have hρ0 : ∀ᵐ x ∂ρ, 0 ≤ x := ae_nonneg_of_tendsto hθ fun k =>
    (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Ici).2 (hθ0 k)
  have h := map_eq_map_of_tendsto hθ hτ continuous_id continuous_inv_one_add_abs
    (Eventually.of_forall fun k => by
      rw [Measure.map_id]
      exact (Measure.map_map continuous_inv_one_add_abs.measurable (by fun_prop)).trans
        (Measure.map_congr ((hθ0 k).mono fun a ha => by simp [abs_of_nonneg ha])))
  rw [Measure.map_id] at h
  exact h.symm.trans (Measure.map_congr (hρ0.mono fun x hx => by simp [abs_of_nonneg hx]))

/-- **The operator `A` in closed form.** Let `μ` be a probability measure on `[0, 1]` with a
positive mean, at least `α₀ / 4`, and let `ν = A(μ)` in the sense of (7.82). Then `ν` is the law of
`1 / S` for every random variable `S` whose law `ρ` has the characteristic function
`exp ((1 + α) ∫∫₀^∞ (exp (i s y e^{-β x}) - 1) dx dμ(y))`. The Poisson sum
`∑ᵢ Yᵢ exp (-β ξᵢ / (1 + α))` of the book's definition (7.9) has this characteristic function.

The bound `α₀ / 4` is the range in which (7.82) says anything. No smallness of `β` is needed. -/
theorem IsRowRatioLimitLaw.eq_map_inv {α α₀ κ K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hκ : 1 + α ≤ κ)
    (hβ : 0 < β) {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμs : μ (Icc (0 : ℝ) 1) = 1) (hμ0 : 0 < ∫ x, x ∂μ) (hμm : α₀ / 4 ≤ ∫ x, x ∂μ)
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν)
    (hρ : ∀ s : ℝ, charFun ρ s = Complex.exp (((1 + α : ℝ) : ℂ) * ∫ y, (∫ x in Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂μ)) :
    ν = ρ.map fun x => x⁻¹ := by
  obtain ⟨N, M, u, hN, hNM, hMκ, hN_inv, hMN, hu, hum, huΔ, humean⟩ :=
    exists_empirical_approx_rowRatio_seq hα hκ hβ hμs hμm
  have hN0 (k : ℕ) : (0 : ℝ) < N k := (mul_pos_iff_of_pos_left hβ).1 (one_pos.trans_le (hN k))
  have hM0 (k : ℕ) : 0 < M k := (Nat.cast_pos.1 (hN0 k)).trans_le (hNM k)
  have (k : ℕ) : Nonempty (Fin (M k)) := ⟨⟨0, hM0 k⟩⟩
  have hN_top : Tendsto (fun k => (N k : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, one_div, inv_inv] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hN_inv, Eventually.of_forall fun k => one_div_pos.2 (hN0 k)⟩)
  let θ (k : ℕ) : ProbabilityMeasure ℝ := ⟨(Measure.pi fun _ : Fin (M k) => weightLaw[β * N k]).map
    fun a => ∑ i, a i * u k i, inferInstance⟩
  let τ (k : ℕ) : ProbabilityMeasure ℝ := ⟨(Measure.pi fun _ : Fin (M k) => weightLaw[β * N k]).map
    fun a => (∑ i, a i * u k i)⁻¹, inferInstance⟩
  have hθ0 (k : ℕ) := ae_nonneg_sum_mul_weightLaw (mul_pos hβ (hN0 k)).le fun i => (hu k i).1
  have hθ : Tendsto θ atTop (𝓝 ⟨ρ, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun s => by
      refine (tendsto_charFun_map_sum_mul_weightLaw hβ
        ((lintegral_enorm_rpow_le_one_of_measure_Icc hμs zero_le_two).trans_lt
          ENNReal.one_lt_top).ne hN_top (c := 1 + α) ?_ huΔ s).trans_eq ?_
      · simpa only [Fintype.card_fin, Real.norm_eq_abs] using
          tendsto_iff_norm_sub_tendsto_zero.2 hMN
      · rw [ProbabilityMeasure.coe_mk, hρ]
  have hτ : Tendsto τ atTop (𝓝 ⟨ν, inferInstance⟩) := by
    refine tendsto_probabilityMeasure_of_tendsto_transportCost_edist_sq
      (tendsto_transportCost_of_approx ?_ huΔ fun k => hA (hN k) (hNM k) (hMκ k)
        (fun i => (hu k i).1) (fun i => (hu k i).2) (hum k))
    simpa using ((hN_inv.add hMN).const_mul K₁).add
      (((humean.const_sub (∫ x, x ∂μ)).pow 2).const_mul (L₁ * β ^ 2))
  refine eq_map_inv_of_map_eq
    (ae_nonneg_of_tendsto hθ fun k =>
      (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Ici).2 (hθ0 k))
    (ae_nonneg_of_tendsto hτ fun k =>
      (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Ici).2
        ((hθ0 k).mono fun a ha => inv_nonneg.2 ha))
    (map_eq_map_of_tendsto hθ hτ (continuous_abs.mul continuous_inv_one_add_abs)
      continuous_inv_one_add_abs ?_)
  filter_upwards [humean.eventually (lt_mem_nhds hμ0)] with k hk
  exact map_map_sum_eq_map_map_inv_sum (mul_pos hβ (hN0 k)).le (fun i => (hu k i).1)
    ((pos_iff_pos_of_mul_pos hk).1 (inv_pos.2 (Nat.cast_pos.2 (hM0 k))))

end SpinGlasses

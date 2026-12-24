/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.HomogeneousScaleMixture
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaleMixtureDensity
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
public import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# The Bessel density of the prior of a one-hidden-layer linear network

With one hidden layer of width `n`, input `x` and `m` outputs, the output has density
`(4 π κ²)^(-m/2) · 2/Γ(n/2) · (r/(2κ))^((n-m)/2) · K_((n-m)/2) (r/κ)` at norm `r`, where
`κ² = C_W² ‖x‖² / (dIn n)`.

## Main results

* `map_eval_single_hidden_eq_withDensity`: thesis (2.11).

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, (2.11).
* The Macdonald integral is DLMF 10.32.10, as formalized in Tau Ceti.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- After the substitution `w = 2 s` the mixture integrand is the Macdonald integrand. -/
private lemma chiSquared_mul_gaussian_two_mul {n m : ℕ} (hn : 0 < n) {κ r s : ℝ} (hκ : 0 < κ)
    (hs : 0 < s) :
    chiSquaredPDFReal n (2 * s) * ((√(2 * Real.pi * (κ ^ 2 * (2 * s))))⁻¹ ^ m *
        Real.exp (-r ^ 2 / (2 * (κ ^ 2 * (2 * s))))) =
      (4 * Real.pi * κ ^ 2) ^ (-((m : ℝ) / 2)) / (2 * Real.Gamma (n / 2)) *
        (s ^ (((n : ℝ) - m) / 2 - 1) * Real.exp (-(s + (r / κ) ^ 2 / 4 / s))) := by
  set ν : ℝ := ((n : ℝ) - m) / 2 with hν
  set c : ℝ := r / κ with hc
  have h1 : (√(2 * Real.pi * (κ ^ 2 * (2 * s))))⁻¹ ^ m =
      (4 * Real.pi * κ ^ 2) ^ (-((m : ℝ) / 2)) * s ^ (-((m : ℝ) / 2)) := by
    rw [← Real.mul_rpow (by positivity) hs.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul_natCast (by positivity)]
    congr 1 <;> ring
  have h2 : (2 * s) ^ ((n : ℝ) / 2 - 1) = 2 ^ ((n : ℝ) / 2) / 2 * s ^ ((n : ℝ) / 2 - 1) := by
    rw [Real.mul_rpow two_pos.le hs.le, Real.rpow_sub two_pos, Real.rpow_one]
  have h3 : s ^ (ν - 1) = s ^ ((n : ℝ) / 2 - 1) * s ^ (-((m : ℝ) / 2)) := by
    rw [← Real.rpow_add hs, hν]
    congr 1
    ring
  have h4 : Real.exp (-(s + c ^ 2 / 4 / s)) =
      Real.exp (-(2 * s) / 2) * Real.exp (-r ^ 2 / (2 * (κ ^ 2 * (2 * s)))) := by
    rw [← Real.exp_add, hc]
    congr 1
    field_simp
    ring
  have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2n : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  rw [chiSquaredPDFReal_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s), h1, h2]
  simp only [h3, h4]
  field_simp

/-- The mixture of Gaussian densities against the chi-squared density, as a Macdonald integral. -/
private lemma integral_chiSquared_mul_gaussian {n m : ℕ} (hn : 0 < n) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) :
    IntegrableOn (fun w => chiSquaredPDFReal n w *
        ((√(2 * Real.pi * (κ ^ 2 * w)))⁻¹ ^ m * Real.exp (-r ^ 2 / (2 * (κ ^ 2 * w)))))
      (Set.Ioi 0) ∧
    ∫ w in Set.Ioi 0, chiSquaredPDFReal n w *
        ((√(2 * Real.pi * (κ ^ 2 * w)))⁻¹ ^ m * Real.exp (-r ^ 2 / (2 * (κ ^ 2 * w)))) =
      (4 * Real.pi * κ ^ 2) ^ (-((m : ℝ) / 2)) * (2 / Real.Gamma (n / 2)) *
        (r / (2 * κ)) ^ (((n : ℝ) - m) / 2) *
        (Complex.positiveAxisBesselK ((((n : ℝ) - m) / 2 : ℝ) : ℂ) (r / κ)).re := by
  set ν : ℝ := ((n : ℝ) - m) / 2 with hν
  set c : ℝ := r / κ with hc
  have hc0 : 0 < c := by positivity
  set A : ℝ := (4 * Real.pi * κ ^ 2) ^ (-((m : ℝ) / 2)) / (2 * Real.Gamma (n / 2)) with hA
  set I : ℝ → ℝ := fun s => s ^ (ν - 1) * Real.exp (-(s + c ^ 2 / 4 / s)) with hI
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), chiSquaredPDFReal n (2 * s) *
      ((√(2 * Real.pi * (κ ^ 2 * (2 * s))))⁻¹ ^ m *
        Real.exp (-r ^ 2 / (2 * (κ ^ 2 * (2 * s))))) = A * I s :=
    fun s hs => chiSquared_mul_gaussian_two_mul hn hκ hs
  have hint : IntegrableOn I (Set.Ioi 0) := by
    have h := (Complex.integrableOn_cpow_mul_exp_neg_add_div_Ioi (ν : ℂ)
      (show 0 < c ^ 2 / 4 by positivity)).re
    refine h.congr_fun (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
    have e : (s : ℂ) ^ ((ν : ℂ) - 1) = ((s ^ (ν - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hs.le]
      push_cast
      rfl
    simp only [e, hI, ← Complex.ofReal_mul]
    exact RCLike.ofReal_re _
  have hcomp : IntegrableOn (fun s => chiSquaredPDFReal n (2 * s) *
      ((√(2 * Real.pi * (κ ^ 2 * (2 * s))))⁻¹ ^ m *
        Real.exp (-r ^ 2 / (2 * (κ ^ 2 * (2 * s)))))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint.const_mul A) (fun s hs => (hpt s hs).symm) measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · have h := (integrableOn_Ioi_comp_mul_left_iff (fun w => chiSquaredPDFReal n w *
      ((√(2 * Real.pi * (κ ^ 2 * w)))⁻¹ ^ m * Real.exp (-r ^ 2 / (2 * (κ ^ 2 * w))))) 0
      two_pos).1 hcomp
    rwa [mul_zero] at h
  · have h := integral_comp_mul_left_Ioi (fun w => chiSquaredPDFReal n w *
      ((√(2 * Real.pi * (κ ^ 2 * w)))⁻¹ ^ m * Real.exp (-r ^ 2 / (2 * (κ ^ 2 * w))))) 0 two_pos
    rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ two_ne_zero] at h
    rw [← h, Complex.re_positiveAxisBesselK_ofReal_eq_integral ν hc0, hA,
      show r / (2 * κ) = c / 2 by rw [hc]; ring]
    have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpow : (c / 2) ^ ν * (c / 2) ^ (-ν) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    have hJ : ∫ s in Set.Ioi 0, s ^ (ν - 1) * Real.exp (-(s + c ^ 2 / 4 / s)) =
        ∫ s in Set.Ioi 0, I s := rfl
    rw [hJ]
    field_simp
    linear_combination (-1 : ℝ) * (∫ s in Set.Ioi 0, I s) * hpow

/-- The product of the centred Gaussian densities of variance `v` at `y`. -/
private lemma prod_gaussianPDF_eq_ofReal {m : ℕ} {v : ℝ} (hv : 0 < v) (y : Fin m → ℝ) :
    ∏ i, gaussianPDF 0 v.toNNReal (y i) = ENNReal.ofReal
      ((√(2 * Real.pi * v))⁻¹ ^ m * Real.exp (-√(∑ i, y i ^ 2) ^ 2 / (2 * v))) := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hv.le, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), ← Finset.sum_div,
    Finset.sum_neg_distrib]

/-- The mixture density over the hidden layer is the Bessel density. -/
private lemma lintegral_prod_gaussianPDF_eq_bessel {n m : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : 0 < κ)
    {y : Fin m → ℝ} (hy : 0 < √(∑ i, y i ^ 2)) :
    ∫⁻ g, ∏ i, gaussianPDF 0 (κ ^ 2 * ∑ j, g j ^ 2).toNNReal (y i) ∂γ[Fin n] =
      ENNReal.ofReal ((4 * Real.pi * κ ^ 2) ^ (-((m : ℝ) / 2)) * (2 / Real.Gamma (n / 2)) *
        (√(∑ i, y i ^ 2) / (2 * κ)) ^ (((n : ℝ) - m) / 2) *
        (Complex.positiveAxisBesselK ((((n : ℝ) - m) / 2 : ℝ) : ℂ)
          (√(∑ i, y i ^ 2) / κ)).re) := by
  set F : ℝ → ℝ≥0∞ := fun w => ∏ i, gaussianPDF 0 (κ ^ 2 * w).toNNReal (y i) with hF
  have hFm : Measurable F := by
    rw [hF]
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  have hchi : (γ[Fin n]).map (fun g => ∑ j, g j ^ 2) = chiSquaredMeasure n := by
    rw [map_sum_sq_pi_gaussianReal, Fintype.card_fin]
    simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsupp : (chiSquaredPDF n * F) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (chiSquaredPDF n * F) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with w hw
    rcases lt_or_gt_of_ne (show w ≠ 0 from hw) with h | h
    · simp [Set.indicator_of_notMem (show w ∉ Set.Ioi (0 : ℝ) from not_lt.2 h.le),
        chiSquaredPDF_of_neg h]
    · rw [Set.indicator_of_mem (show w ∈ Set.Ioi (0 : ℝ) from h)]
  obtain ⟨hint, hval⟩ := integral_chiSquared_mul_gaussian (m := m) hn hκ hy
  calc ∫⁻ g, F (∑ j, g j ^ 2) ∂γ[Fin n]
      = ∫⁻ w, F w ∂chiSquaredMeasure n := by
        rw [← hchi, lintegral_map hFm (by fun_prop)]
    _ = ∫⁻ w in Set.Ioi 0, (chiSquaredPDF n * F) w := by
        have hm : Measurable (chiSquaredPDF n) := measurable_chiSquaredPDF n
        rw [chiSquaredMeasure_eq_withDensity hn', lintegral_withDensity_eq_lintegral_mul _ hm hFm,
          ← lintegral_indicator measurableSet_Ioi, lintegral_congr_ae hsupp]
    _ = ∫⁻ w in Set.Ioi 0, ENNReal.ofReal (chiSquaredPDFReal n w *
          ((√(2 * Real.pi * (κ ^ 2 * w)))⁻¹ ^ m *
            Real.exp (-√(∑ i, y i ^ 2) ^ 2 / (2 * (κ ^ 2 * w))))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) => ?_
        rw [Pi.mul_apply, hF]
        dsimp only
        rw [prod_gaussianPDF_eq_ofReal (by positivity) y, chiSquaredPDF_eq_ofReal,
          ENNReal.ofReal_mul (chiSquaredPDFReal_nonneg (by positivity) _)]
    _ = _ := by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
        refine (ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) => ?_
        exact mul_nonneg (chiSquaredPDFReal_nonneg (by positivity) _) (by positivity)

/-- With one hidden layer, the random factor of the output variance is that layer's energy. -/
private lemma map_single_layer {n m : ℕ} {L : List ℕ} (hL : L = [n]) (c : ℝ) :
    ((Measure.pi fun ℓ : Fin L.length => γ[Fin (L.get ℓ)]).prod γ[Fin m]).map
        (fun p i => √(c * ∏ ℓ, (𝔼 i, p.1 ℓ i ^ 2)) * p.2 i) =
      ((γ[Fin n]).prod γ[Fin m]).map fun p i => √(c * (𝔼 i, p.1 i ^ 2)) * p.2 i := by
  subst hL
  set e : ((ℓ : Fin [n].length) → Fin ([n].get ℓ) → ℝ) → (Fin n → ℝ) := fun h => h ⟨0, by simp⟩
  have he : MeasurePreserving e (Measure.pi fun ℓ : Fin [n].length => γ[Fin ([n].get ℓ)])
      (γ[Fin n]) :=
    measurePreserving_eval (fun ℓ : Fin [n].length => γ[Fin ([n].get ℓ)]) ⟨0, by simp⟩
  have h := (he.prod (MeasurePreserving.id γ[Fin m])).map_eq
  rw [← h, Measure.map_map (by fun_prop) (he.measurable.prodMap measurable_id)]
  congr 1
  funext p i
  have : ∏ ℓ : Fin [n].length, (𝔼 i, p.1 ℓ i ^ 2) = (𝔼 i, e p.1 i ^ 2) :=
    Fin.prod_univ_one (fun ℓ : Fin 1 => (𝔼 i, p.1 ℓ i ^ 2))
  rw [this]
  rfl

/-- **The Bessel density** (thesis (2.11)). For a network with one hidden layer of width `n > 0`,
`m > 0` outputs and `κ = C_W √(‖x‖² / (dIn n)) > 0`, the output has density
`(4πκ²)^(-m/2) · 2/Γ(n/2) · (r/(2κ))^((n-m)/2) · K_((n-m)/2)(r/κ)` at norm `r`. -/
theorem map_eval_single_hidden_eq_withDensity {dIn dOut n : ℕ} (hn : 0 < n) (hOut : 0 < dOut)
    (S : MLPShape dIn dOut) (hS : S.hiddenWidths = [n]) {Cw : ℝ≥0} (hCw : Cw ≠ 0)
    {x : Fin dIn → ℝ} (hx : (𝔼 i, x i ^ 2) ≠ 0) {κ : ℝ}
    (hκ : κ = Cw * √((𝔼 i, x i ^ 2) / n)) :
    ((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map fun θ => S.eval id θ x) =
      volume.withDensity fun y : Fin dOut → ℝ =>
      ENNReal.ofReal ((4 * Real.pi * κ ^ 2) ^ (-((dOut : ℝ) / 2)) * (2 / Real.Gamma (n / 2)) *
        (√(∑ i, y i ^ 2) / (2 * κ)) ^ (((n : ℝ) - dOut) / 2) *
        (Complex.positiveAxisBesselK ((((n : ℝ) - dOut) / 2 : ℝ) : ℂ)
          (√(∑ i, y i ^ 2) / κ)).re) := by
  have hq : 0 < (𝔼 i, x i ^ 2) := (Finset.expect_nonneg fun _ _ => sq_nonneg _).lt_of_ne' hx
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos hq hn'))
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have : Nonempty (Fin dOut) := Fin.pos_iff_nonempty.1 hOut
  have hpos : ∀ᵐ g ∂γ[Fin n], 0 < κ ^ 2 * ∑ j, g j ^ 2 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have h0 : ∀ᵐ g ∂γ[Fin n], g ⟨0, hn⟩ ≠ 0 :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) ⟨0, hn⟩).quasiMeasurePreserving.ae
        (p := fun u => u ≠ 0) (measure_eq_zero_iff_ae_notMem.1 (measure_singleton _))
    refine h0.mono fun g hg => mul_pos (by positivity) ?_
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, hn⟩, Finset.mem_univ _, by positivity⟩
  have hV : ∀ g : Fin n → ℝ, (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
      * (𝔼 i, g i ^ 2) = κ ^ 2 * ∑ j, g j ^ 2 := fun g => by
    rw [hS, hκ, Fintype.expect_eq_sum_div_card (f := fun i => g i ^ 2),
      div_eq_inv_mul (∑ i, g i ^ 2), mul_pow, Real.sq_sqrt (div_nonneg hq.le hn'.le),
      Fintype.card_fin, List.length_singleton]
    ring
  rw [map_eval_gaussianInit_eq_map_scaleMixture S Cw posHomogeneous_id]
  simp only [id_eq]
  rw [map_single_layer hS ((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2))]
  simp_rw [hV]
  rw [map_sqrt_mul_pi_gaussianReal_eq_withDensity (γ[Fin n]) (by fun_prop) hpos]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Fin dOut → ℝ))]
    with y hy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show y ≠ 0 from hy)
  refine lintegral_prod_gaussianPDF_eq_bessel hn hκ0 (Real.sqrt_pos.2 ?_)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

end NeuralNetwork.DeepLinear

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzAffine
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import TauCeti.Analysis.Real.Sqrt
import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Lipschitz estimates for the Gaussian averages in Hanen's leading term

Step E5 of the proof of the even case of Theorem 1.11.1 (the book's "very simple matter").
The leading term of Proposition 1.11.11 for the reduced system differs from the one for the
full system by `O((N+2)^{-1/2})` in the bracket. The bracket is a Gaussian average of a bounded
Lipschitz function of `r z + h` with `r = β √q`; this module collects the Lipschitz bounds in `r`
and the comparison `|r - rm| ≲ (N+2)^{-1/2}`. The model-free ingredients (Lipschitz bounds for
powers, `√`, `sech ^ n`, `tanh ^ 4`, and for affine averages of a Lipschitz function against any
finite measure with a first moment) live in
`ForMathlib/Analysis/SpecialFunctions/LipschitzBounds.lean` and
`ForMathlib/MeasureTheory/Integral/LipschitzAffine.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real
namespace SpinGlasses

/-- The Gaussian average of `(cosh (r z + h) ^ (4p))⁻¹` is `4p`-Lipschitz in `r`. -/
theorem abs_integral_inv_cosh_pow_sub_le (p : ℕ) (r r' h : ℝ) :
    |(∫ z : ℝ, (Real.cosh (r * z + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1) -
      ∫ z : ℝ, (Real.cosh (r' * z + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1| ≤
      ((4 * p : ℕ) : ℝ) * |r - r'| :=
  norm_integral_gaussianReal_comp_sub_le (fun u => (Real.cosh u ^ (4 * p))⁻¹) _
    (fun u v => abs_inv_cosh_pow_sub_le (4 * p) u v) r r' h

/-- A Gaussian average of `(cosh ∘ f) ^ (-k)` has absolute value at most one. -/
theorem abs_integral_inv_cosh_pow_le_one (k : ℕ) (f : ℝ → ℝ) :
    |∫ z : ℝ, (Real.cosh (f z) ^ k)⁻¹ ∂gaussianReal 0 1| ≤ 1 :=
  abs_integral_le_of_forall_abs_le _ fun z => by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _))

/-- The Gaussian average of `tanh (r z + h) ^ 4` is 4-Lipschitz in `r`. -/
theorem abs_integral_tanh_pow_four_sub_le (r r' h : ℝ) :
    |(∫ z : ℝ, Real.tanh (r * z + h) ^ 4 ∂gaussianReal 0 1) -
      ∫ z : ℝ, Real.tanh (r' * z + h) ^ 4 ∂gaussianReal 0 1| ≤ 4 * |r - r'| :=
  norm_integral_gaussianReal_comp_sub_le (fun u => Real.tanh u ^ 4) 4 abs_tanh_pow_four_sub_le
    r r' h

/-- **Parameter gap.** The effective field strengths `r = β √q` of the full system and
`rm = βm √qm` of the reduced system (`βm = β √((N+1)/(N+2))`, `|q - qm| ≤ L/(N+2)`) differ by at
most `|β| √(L + 1) / √(N+2)`. -/
theorem abs_mul_sqrt_sub_reduced_le (β q qm L : ℝ) (N : ℕ) (hqm : qm ∈ Set.Icc (0 : ℝ) 1)
    (hqq : |q - qm| ≤ L / ((N : ℝ) + 2)) :
    |β * √q - β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)) * √qm| ≤
      |β| * √(L + 1) / √((N : ℝ) + 2) := by
  have ht : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  set θ : ℝ := ((N : ℝ) + 1) / ((N : ℝ) + 2) with hθ
  have h2 : |q - θ * qm| ≤ (L + 1) / ((N : ℝ) + 2) := by
    have e : q - θ * qm = (q - qm) + qm / ((N : ℝ) + 2) := by rw [hθ]; field_simp; ring
    rw [e, add_div]
    refine (abs_add_le _ _).trans (add_le_add hqq ?_)
    rw [abs_of_nonneg (div_nonneg hqm.1 ht.le)]
    exact div_le_div_of_nonneg_right hqm.2 ht.le
  rw [show β * √q - β * √θ * √qm = β * (√q - √(θ * qm)) by
    rw [Real.sqrt_mul (by positivity)]; ring, abs_mul, mul_div_assoc, ← Real.sqrt_div' _ ht.le]
  exact mul_le_mul_of_nonneg_left
    ((Real.abs_sqrt_sub_sqrt_le _ _).trans (Real.sqrt_le_sqrt h2)) (abs_nonneg _)

/-- The reduced-system bracket, rescaled by `θ = (N+1)/(N+2)`, is the full-system bracket with
`A` replaced by `θ A`. Pure algebra, kept apart so that no Gaussian average is unfolded. -/
theorem rescaled_reduced_bracket_eq_full_bracket (N : ℝ) (hN : 0 < N + 1) (b A : ℝ) :
    ((N + 1) / (N + 2)) * (4 * ((N + 1)⁻¹ + (b * ((N + 1) / (N + 2))) * (A / (N + 1)))) =
      4 * ((N + 2)⁻¹ + b * (((N + 1) / (N + 2)) * A / (N + 2))) := by
  have h2 : N + 2 ≠ 0 := by linarith
  field_simp

/-- **Closeness of the two leading terms.** If `0 ≤ b ≤ B`, the parameters `θ Am` and `A` lie in
`[0, B]` and are `Cδ ε` close with `ε = 1/√t`, and the two cosh averages `Jm`, `J` are `CJ ε` close,
then the two leading terms are `O(t^{-(2p+1)/2})` close. All quantities are plain real numbers. -/
theorem abs_hanen_leading_term_sub_le_of_close (p : ℕ) {t b x y B Jm J Cδ CJ : ℝ} (ht : 0 < t)
    (hb : b ∈ Set.Icc 0 B) (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B)
    (hxy : |x - y| ≤ Cδ / √t) (hJ1 : |Jm| ≤ 1) (hJ : |Jm - J| ≤ CJ / √t) :
    |(4 * (t⁻¹ + b * (x / t))) ^ p * Jm - (4 * (t⁻¹ + b * (y / t))) ^ p * J| ≤
      (4 * (1 + B * B)) ^ p * (p * (B * Cδ) + CJ) / t ^ (((2 * p + 1 : ℕ) : ℝ) / 2) := by
  have hB : 0 ≤ B := hb.1.trans hb.2
  have hbd : ∀ z ∈ Set.Icc 0 B, |4 * (t⁻¹ + b * (z / t))| ≤ 4 * (1 + B * B) / t := by
    intro z hz
    have := hz.1
    have := hb.1
    rw [abs_of_nonneg (by positivity),
      show 4 * (t⁻¹ + b * (z / t)) = 4 * (1 + b * z) / t by field_simp]
    gcongr
    exacts [hb.2, hz.2]
  have hd : |4 * (t⁻¹ + b * (x / t)) - 4 * (t⁻¹ + b * (y / t))| ≤
      4 * (1 + B * B) / t * (B * (Cδ / √t)) := by
    have h0 : 0 ≤ Cδ / √t := (abs_nonneg _).trans hxy
    have he : |4 * (t⁻¹ + b * (x / t)) - 4 * (t⁻¹ + b * (y / t))| = 4 / t * (b * |x - y|) := by
      have h := abs_mul (4 / t) (b * (x - y))
      rw [abs_of_pos (div_pos four_pos ht), abs_mul b, abs_of_nonneg hb.1] at h
      exact (congrArg abs (by ring)).trans h
    refine he.trans_le (mul_le_mul ?_ (mul_le_mul hb.2 hxy (abs_nonneg _) hB)
      (mul_nonneg hb.1 (abs_nonneg _)) (by positivity))
    gcongr
    nlinarith only [mul_nonneg hB hB]
  refine (abs_pow_mul_sub_pow_mul_le (hbd x hx) (hbd y hy) hd hJ1 hJ p).trans_eq ?_
  have hsq : t ^ (((2 * p + 1 : ℕ) : ℝ) / 2) = t ^ p * √t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [hsq, div_pow]
  field_simp

/-- The parameter `α = 1 - 2q + 𝔼 tanh⁴ (β √q z + h)` moves by at most `(4 G + 2 L) / √t` when
the effective field moves by `G / √t` and `q` by `L / t`, for `t ≥ 1`. -/
theorem abs_alpha_sub_le {r rm h q qm G L t : ℝ} (ht : 1 ≤ t) (hr : |r - rm| ≤ G / √t)
    (hq : |q - qm| ≤ L / t) :
    |((∫ z : ℝ, Real.tanh (r * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1) -
        ((∫ z : ℝ, Real.tanh (rm * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * qm + 1)| ≤
      (4 * G + 2 * L) / √t := by
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans hq
    rwa [le_div_iff₀ (one_pos.trans_le ht), zero_mul] at this
  have h1 := (abs_integral_tanh_pow_four_sub_le r rm h).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 4))
  have h2 : L / t ≤ L / √t := div_le_div_of_nonneg_left hL (by positivity)
    (Real.sqrt_le_self_iff.2 (.inr ht))
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 (hq.trans h2)
  rw [add_div, mul_div_assoc, mul_div_assoc, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The Gaussian average of `(cosh (a z c + h) ^ (4p))⁻¹` is `4p`-Lipschitz in the product `a c`. -/
theorem abs_integral_inv_cosh_pow_mul_sub_le (p : ℕ) (a c a' c' h : ℝ) :
    |(∫ z : ℝ, (Real.cosh (a * z * c + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1) -
      ∫ z : ℝ, (Real.cosh (a' * z * c' + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1| ≤
      ((4 * p : ℕ) : ℝ) * |a * c - a' * c'| := by
  simpa only [mul_right_comm] using abs_integral_inv_cosh_pow_sub_le p (a * c) (a' * c') h

/-- Stability of the rescaled variance `θ α / (1 - b α)`: if `θ` is `e`-close to `1` and the
parameters `b`, `α` move by at most `B e` and `c e`, then it moves by at most
`(B + B² (c + B)) e`. -/
theorem abs_mul_div_one_sub_mul_sub_div_le {B b b' a a' θ c e : ℝ} (hB : 0 < B)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hD : B⁻¹ ≤ 1 - b * a)
    (hD' : B⁻¹ ≤ 1 - b' * a') (hθ : |θ - 1| ≤ e) (hb : |b - b'| ≤ B * e)
    (hc : |a - a'| ≤ c * e) :
    |θ * (a' / (1 - b' * a')) - a / (1 - b * a)| ≤ (B + B ^ 2 * (c + B)) * e := by
  have h1 := (abs_div_one_sub_mul_sub_div_le hB ha ha' hD hD').trans
    (mul_le_mul_of_nonneg_left (add_le_add hc hb) (sq_nonneg B))
  have hA' := div_mem_Icc_of_inv_le hB hD' ha'
  have h2 : |(θ - 1) * (a' / (1 - b' * a'))| ≤ e * B := by
    rw [abs_mul, abs_of_nonneg hA'.1]
    exact mul_le_mul hθ hA'.2 hA'.1 ((abs_nonneg _).trans hθ)
  rw [abs_sub_comm] at h1
  calc _ = |(θ - 1) * (a' / (1 - b' * a')) + (a' / (1 - b' * a') - a / (1 - b * a))| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 h1)
    _ = _ := by ring

/-- For `t ≥ 1` and `1 - θ = 1 / t`, the factor `θ` changes `1` by at most `1 / √t` and a number
`b ∈ [0, B]` by at most `B / √t`. -/
theorem abs_sub_mul_le_of_one_sub_eq {t θ b B : ℝ} (ht : 1 ≤ t) (hθ : 1 - θ = 1 / t)
    (hb : 0 ≤ b) (hB : b ≤ B) : |θ - 1| ≤ 1 / √t ∧ |b - b * θ| ≤ B * (1 / √t) := by
  have h : 1 / t ≤ 1 / √t := one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_self_iff.2 (.inr ht))
  have hbθ : b - b * θ = b * (1 / t) := by rw [← hθ]; ring
  constructor
  · rwa [abs_sub_comm, hθ, abs_of_nonneg (by positivity)]
  · rw [hbθ, abs_of_nonneg (by positivity)]
    exact mul_le_mul hB h (by positivity) (hb.trans hB)

/-- **E5: the leading term of the reduced system is the leading term of the full system, up to
`O((N+2)^{-(2p+1)/2})`** (Talagrand: "a very simple matter"). The reduced system has inverse
temperature `βm = β √((N+1)/(N+2))` and a fixed point `qm` with `|q - qm| ≤ L/(N+2)`; both
parameters belong to one uniformly replica symmetric set. The bracket differs by `O((N+2)^{-1/2})`
(Lipschitz estimates in `r = β √q`), while its prefactor is `O((N+2)^{-p})`. -/
theorem sk_hanen_leading_term_shift {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    (L : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h βm q qm : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      βm = β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)) → (βm, h, qm) ∈ Θ →
      |q - qm| ≤ L / ((N : ℝ) + 2) →
      |(((N : ℝ) + 1) / ((N : ℝ) + 2)) ^ p *
          (4 * (((N : ℝ) + 1)⁻¹ + βm ^ 2 * (skPairLimitVariance βm qm
            (∫ z, Real.tanh (βm * √qm * z + h) ^ 4 ∂gaussianReal 0 1) / ((N : ℝ) + 1)))) ^ p *
          (∫ z : ℝ, (Real.cosh (βm * z * √qm + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1) -
        (4 * (((N : ℝ) + 2)⁻¹ + β ^ 2 * (skPairLimitVariance β q
            (∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) / ((N : ℝ) + 2)))) ^ p *
          (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (4 * p))⁻¹ ∂gaussianReal 0 1)| ≤
        K / ((N : ℝ) + 2) ^ (((2 * p + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨B, hB1, hB⟩ := hΘ.exists_bound
  have hB0 : 0 < B := one_pos.trans_le hB1
  set G : ℝ := B * √(|L| + 1) with hG
  set Cδ : ℝ := B + B ^ 2 * (4 * G + 2 * |L| + B) with hCδ
  refine ⟨(4 * (1 + B * B)) ^ p * (p * (B * Cδ) + (4 * p : ℕ) * G) + 1, by positivity, ?_⟩
  intro β h βm q qm hx N hβm' hxm hqq
  simp only [skPairLimitVariance_def]
  set α := (∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1
  set αm := (∫ z : ℝ, Real.tanh (βm * √qm * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * qm + 1
  set A := α / (1 - β ^ 2 * α)
  set Am := αm / (1 - βm ^ 2 * αm)
  have hbd := hB hx
  have hbdm := hB hxm
  rw [integral_tanh_pow_mul_z_sqrt_eq] at hbd hbdm
  have hα := tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint (hΘ.fixedPoint hx)
  have hαm := tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint (hΘ.fixedPoint hxm)
  rw [integral_tanh_pow_mul_z_sqrt_eq] at hα hαm
  set t : ℝ := (N : ℝ) + 2 with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hqq' : |q - qm| ≤ |L| / t := hqq.trans (by gcongr; exact le_abs_self L)
  set θ : ℝ := ((N : ℝ) + 1) / t with hθ
  have hθ1 : 1 - θ = 1 / t := by rw [hθ, ht]; field_simp; ring
  have hθ0 : 0 ≤ θ := by positivity
  have hθle : θ ≤ 1 := by rw [← sub_nonneg, hθ1]; positivity
  have hβm : βm ^ 2 = β ^ 2 * θ := by
    rw [hβm', mul_pow, Real.sq_sqrt hθ0]
  have hβB : |β| ≤ B := abs_le_of_sq_le_sq (by nlinarith [hbd.1]) hB0.le
  have hgap : |β * √q - βm * √qm| ≤ G / √t := by
    rw [hβm']
    exact (abs_mul_sqrt_sub_reduced_le β q qm |L| N (fixedPoint_mem_Icc (hΘ.fixedPoint hxm))
      hqq').trans (by rw [hG]; gcongr)
  have hθβ := abs_sub_mul_le_of_one_sub_eq ht1 hθ1 (sq_nonneg β) hbd.1
  rw [← hβm] at hθβ
  have hA := div_mem_Icc_of_inv_le hB0 hbd.2 hα
  have hAm := div_mem_Icc_of_inv_le hB0 hbdm.2 hαm
  have hδ : |θ * Am - A| ≤ Cδ / √t := by
    rw [div_eq_mul_one_div]
    exact abs_mul_div_one_sub_mul_sub_div_le hB0 hα hαm hbd.2 hbdm.2 hθβ.1 hθβ.2
      ((abs_alpha_sub_le ht1 hgap hqq').trans_eq (div_eq_mul_one_div _ _))
  have hJ := (abs_integral_inv_cosh_pow_mul_sub_le p βm √qm β √q h).trans
    (mul_le_mul_of_nonneg_left ((abs_sub_comm _ _).trans_le hgap) (Nat.cast_nonneg _))
  rw [← mul_div_assoc] at hJ
  have hlead := rescaled_reduced_bracket_eq_full_bracket (N : ℝ) (by positivity) (β ^ 2) Am
  rw [← ht, ← hθ] at hlead
  rw [← mul_pow, hβm, hlead]
  exact (abs_hanen_leading_term_sub_le_of_close p ht0 ⟨sq_nonneg β, hbd.1⟩
    ⟨mul_nonneg hθ0 hAm.1, (mul_le_of_le_one_left hAm.1 hθle).trans hAm.2⟩ hA hδ
    (abs_integral_inv_cosh_pow_le_one (4 * p) _) hJ).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- **Error assembly for the even case**, over plain reals. `Iphi` is the Taylor value, `Dp` the
`p`-th derivative at zero, `S` the sum over pairings, `Lm` and `La` the reduced and full leading
terms. -/
theorem abs_mul_sub_leading_le_of_taylor_and_pairing_bounds (p : ℕ)
    (b B J c card Iphi Dp S Lm La e1 e2 e3 : ℝ) (hb : 0 ≤ b)
    (hbB : b ≤ B) (hJ : |J| ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hcard : 0 ≤ card)
    (h1 : |Iphi - (p.factorial : ℝ)⁻¹ * Dp| ≤ e1) (h2 : Dp = b ^ p * p.factorial * J * S)
    (h3 : |S - card * Lm| ≤ e2) (h4 : |Lm - La| ≤ e3) :
    |c * Iphi - c * (b ^ p * J * (card * La))| ≤ e1 + B ^ p * (e2 + card * e3) := by
  have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
  have hDp : (p.factorial : ℝ)⁻¹ * Dp = b ^ p * J * S := by rw [h2]; field_simp
  have hbp0 : 0 ≤ b ^ p := pow_nonneg hb p
  have hbp1 : b ^ p ≤ B ^ p := pow_le_pow_left₀ hb hbB p
  have hBp : 0 ≤ B ^ p := hbp0.trans hbp1
  have hsplit : c * Iphi - c * (b ^ p * J * (card * La)) =
      c * (Iphi - (p.factorial : ℝ)⁻¹ * Dp) + c * (b ^ p * J) * (S - card * Lm) +
        c * (b ^ p * J) * card * (Lm - La) := by
    rw [hDp]; ring
  have hcb : |c * (b ^ p * J)| ≤ B ^ p := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hbp0]
    calc c * (b ^ p * |J|) ≤ 1 * (B ^ p * 1) := by gcongr
      _ = B ^ p := by ring
  rw [hsplit]
  calc _ ≤ |c * (Iphi - (p.factorial : ℝ)⁻¹ * Dp)| + |c * (b ^ p * J) * (S - card * Lm)| +
        |c * (b ^ p * J) * card * (Lm - La)| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ e1 + B ^ p * e2 + B ^ p * (card * e3) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · rw [abs_mul, abs_of_nonneg hc]
          calc c * _ ≤ 1 * e1 := by gcongr
            _ = e1 := one_mul _
        · rw [abs_mul]
          gcongr
        · rw [abs_mul, abs_mul, abs_of_nonneg hcard]
          calc |c * (b ^ p * J)| * card * |Lm - La| ≤ B ^ p * card * e3 := by gcongr
            _ = B ^ p * (card * e3) := by ring
    _ = _ := by ring

/-- The final identity of the even case: the Gaussian-moment form of Hanen's limit equals
`2^{-2p} b^p J · card · La`, with `La = (4 (1/t + b A/t))^p J` and `A = α/(1 - b α)`. -/
theorem gaussian_moment_eq_rescaled_leading_bracket (p : ℕ) (t b α A J card a2p : ℝ) (ht : 0 < t)
    (hD : 1 - b * α ≠ 0)
    (hA : A = α / (1 - b * α)) (hcard : card = a2p) :
    a2p * (b / (t * (1 - b * α))) ^ p * J ^ 2 =
      (2⁻¹) ^ (2 * p) * (b ^ p * J * (card * ((4 * (t⁻¹ + b * (A / t))) ^ p * J))) := by
  have e1 : b * (t⁻¹ + b * (A / t)) = b / (t * (1 - b * α)) := by
    rw [hA]; field_simp; ring
  have h44 : (2⁻¹ : ℝ) ^ (2 * p) * 4 ^ p = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  rw [← e1, hcard]
  calc a2p * (b * (t⁻¹ + b * (A / t))) ^ p * J ^ 2
      = ((2⁻¹ : ℝ) ^ (2 * p) * 4 ^ p) * (a2p * (b * (t⁻¹ + b * (A / t))) ^ p * J ^ 2) := by
        rw [h44, one_mul]
    _ = _ := by simp only [mul_pow]; ring

end SpinGlasses

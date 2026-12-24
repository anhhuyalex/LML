/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanLeTail
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.EmpiricalFieldAverages
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapConcentration

/-!
# Concentration of the overlap for random fields below the de Almeida–Thouless line

Let the external fields at the sites of the SK model be independent with a law `ν` that is not the
point mass at `0`. Let `q = 𝔼 tanh² (β √q Z + h)` and assume the strict condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`, where the expectations are over the field `h` and an
independent standard Gaussian variable `Z`. Then the overlap of two replicas is close to `q` up to
an exponentially small probability, where the probability is over the fields, the couplings and
the Gibbs measure. No moment of `ν` is needed.

The proof keeps the Gaussian field `w = β √q` fixed. For a sample `η` of the fields let `x` be the
average over the sites of `𝔼 tanh² (w Z + η i)`. By Hoeffding's inequality the averages over the
sites that occur in the hypotheses are close to their means for all samples except for a set of
exponentially small probability. For the other samples the overlap concentrates at `x` for the
inverse temperature `w / √x`, with constants that do not depend on the sample. This inverse
temperature is close to `β`, and `x` is close to `q`.

## Main result

* `SpinGlasses.exists_eventually_random_field_overlap_tail_le_of_almeidaThouless_lt_one`.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Corollary 3.3, for a constant field.
* W.-K. Chen, *On the Almeida-Thouless transition line in the Sherrington-Kirkpatrick model with
  centered Gaussian external field*, arXiv:2103.04802.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The energy of the SK model with the fields `η`. -/
local notation "E[" N "; " β "; " η "; " g "; " σ "]" => (√N)⁻¹ * β * ∑ p : FinPairs N,
  g p * ((σ (Prod.fst (Subtype.val p)) : ℤ) : ℝ) * ((σ (Prod.snd (Subtype.val p)) : ℤ) : ℝ) +
    ∑ i, η i * ((σ i : ℤ) : ℝ)

/-- The overlap of two configurations. -/
local notation "O[" N "; " σ "; " τ "]" =>
  (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))

/-- A solution `q` of the fixed point equation is positive if the law of the field is not the point
mass at `0`. -/
theorem fixedPoint_pos_of_not_ae_eq_zero {β q : ℝ} (hν : ¬ ∀ᵐ y ∂ν, y = 0)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q) :
    0 < q := by
  rw [integral_comp_mul_add_prod_eq (f := fun x => Real.tanh x ^ 2) (by fun_prop)
    Real.abs_tanh_sq_le_one] at hfix
  refine (integral_sq_integral_tanh_pos hν (β * √q)).trans_le (le_of_le_of_eq ?_ hfix)
  exact integral_mono (integrable_sq_integral_tanh _) (integrable_integral_comp_mul_add
    (f := fun x => Real.tanh x ^ 2) (by fun_prop) Real.abs_tanh_sq_le_one _) fun y =>
      sq_integral_le_integral_sq (integrable_tanh_sq_affine _ y)

/-- **Concentration for the good samples.** Let `w² a < q` and `m > 0`. There are constants such
that the overlap concentrates at `q`, for all `β'` near `w / √q` and for all deterministic fields
whose three averages over the sites are close to `q`, `a` and `m`. -/
private theorem exists_forall_site_field_overlap_tail_le_of_near {w q a m ε : ℝ} (hq : 0 < q)
    (ha : w ^ 2 * a < q) (hm : 0 < m) (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∃ s > 0, ∀ {N : ℕ} {β' : ℝ} {η : Fin N → ℝ}, 0 < N →
      |β' ^ 2 - w ^ 2 / q| ≤ s →
      |(N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (w * z + η i) ^ 2 ∂gaussianReal 0 1 - q| ≤ s →
      |(N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (w * z + η i) ^ 2) ^ 2 ∂gaussianReal 0 1 - a| ≤ s →
      |(N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (w * z + η i) ∂gaussianReal 0 1) ^ 2 - m| ≤ s →
      ∫ g : FinPairs N → ℝ, (Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun σ : Fin N → ℤˣ => E[N; β'; η; g; σ]).real
            {σ | ε ≤ |O[N; σ 0; σ 1] - q|} ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        C * Real.exp (-(c * N)) := by
  obtain ⟨r, hr, δ, hδ, hnear⟩ := exists_pos_forall_abs_sub_le_almeidaThouless hq ha hm
  obtain ⟨c, hc, C, hC, t, ht, htail⟩ := exists_forall_sk_site_field_overlap_tail_le
    (K := 2 * w ^ 2 / q) hδ (half_pos hq) (half_pos hm) (half_pos hε)
  obtain ⟨s, hs, hsr, hsε, hst⟩ : ∃ s > 0, s ≤ r ∧ s ≤ ε / 2 ∧
      3 * (1 + w ^ 2 * (2 / q ^ 2)) * s ≤ t :=
    ⟨min (min r (ε / 2)) (t / (3 * (1 + w ^ 2 * (2 / q ^ 2)))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨c, hc, C, hC, s, hs, fun {N β' η} hN hβ hx hy hv => ?_⟩
  obtain ⟨h1, hxq, h2, h3⟩ := hnear (hx.trans hsr) (hy.trans hsr) (hv.trans hsr)
  obtain ⟨x, hxdef⟩ : ∃ x, x = (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (w * z + η i) ^ 2
    ∂gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hxdef] at hx h1 hxq h2
  have hx0 : 0 < x := (half_pos hq).trans_le hxq
  have e : w / √x * √x = w := div_mul_cancel₀ _ (Real.sqrt_pos.2 hx0).ne'
  have e2 : (w / √x) ^ 2 = w ^ 2 / x := by rw [div_pow, Real.sq_sqrt hx0.le]
  have h4 : |β' ^ 2 - w ^ 2 / x| ≤ s + w ^ 2 * (2 / q ^ 2) * s := by
    refine (abs_sub_le _ (w ^ 2 / q) _).trans (add_le_add hβ
      ((abs_div_sub_div_le_mul_abs_sub (sq_nonneg w) hq hxq).trans ?_))
    rw [← mul_assoc]
    gcongr
  have key := htail (β := w / √x) (q := x) (η := η) (β' := β') (η' := η) hN
    (by rwa [e2, div_le_iff₀ hx0]) hxq (by rw [e, hxdef])
    (by rwa [e, e2, div_mul_eq_mul_div, div_le_iff₀ hx0]) (by rwa [e]) (by
      simp only [e2, sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero]
      linarith)
  have hi (S : Set (Fin 2 → Fin N → ℤˣ)) := integrable_real_pi_count_tilted
    (μ := Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    (f := fun g σ => E[N; β'; η; g; σ]) (fun σ => by fun_prop) S
  refine (integral_mono (hi _) (hi _) fun g => measureReal_mono fun σ hσ => ?_).trans key
  have h5 := abs_sub_le (O[N; σ 0; σ 1]) x q
  simp only [Set.mem_ofPred_eq] at hσ ⊢
  linarith

/-- **Exponential concentration of the overlap for random fields.** Let the fields at the sites be
independent with a law `ν` that is not the point mass at `0`, let `q = 𝔼 tanh² (β √q Z + h)`, and
assume the strict de Almeida–Thouless condition `β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. For every
`ε > 0` there are `c > 0` and `C` such that `𝔼 ⟨1{|R₁₂ - q| ≥ ε}⟩ ≤ C exp (- c N)` for the SK model
with `N` spins, for every `N ≥ 1` and for all inverse temperatures `β'` near `β`. The expectation is
over the fields and the couplings. The law `ν` needs no moments. -/
theorem exists_eventually_random_field_overlap_tail_le_of_almeidaThouless_lt_one {β q ε : ℝ}
    (hν : ¬ ∀ᵐ y ∂ν, y = 0)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) < 1) (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ β' in 𝓝 β, ∀ N : ℕ, 0 < N →
      ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), (Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun σ : Fin N → ℤˣ => E[N; β'; Prod.fst ω; Prod.snd ω; σ]).real
            {σ | ε ≤ |O[N; σ 0; σ 1] - q|}
          ∂((Measure.pi fun _ : Fin N => ν).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
        C * Real.exp (-(c * N)) := by
  have hq := fixedPoint_pos_of_not_ae_eq_zero hν hfix
  set w := β * √q with hw
  have hw2 : w ^ 2 = β ^ 2 * q := by rw [hw, mul_pow, Real.sq_sqrt hq.le]
  rw [integral_comp_mul_add_prod_eq (f := fun x => Real.tanh x ^ 2) (by fun_prop)
    Real.abs_tanh_sq_le_one] at hfix
  rw [integral_comp_mul_add_prod_eq (f := fun x => (1 - Real.tanh x ^ 2) ^ 2) (by fun_prop)
    Real.abs_one_sub_tanh_sq_sq_le] at hAT
  obtain ⟨c, hc, C, hC, s, hs, hgood⟩ := exists_forall_site_field_overlap_tail_le_of_near
    (w := w) hq (a := ∫ y, ∫ z, (1 - Real.tanh (w * z + y) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν)
    (by rw [hw2, mul_right_comm]; exact mul_lt_of_lt_one_left hq hAT)
    (integral_sq_integral_tanh_pos hν w) hε
  have hβ : ∀ᶠ β' in 𝓝 β, |β' ^ 2 - w ^ 2 / q| ≤ s := by
    have h1 : Continuous fun β' : ℝ => |β' ^ 2 - w ^ 2 / q| := by fun_prop
    exact h1.continuousAt.eventually_le_const (by simpa [hw2, hq.ne'] using hs)
  refine ⟨min c (2 * s ^ 2), by positivity, C + 6, by positivity, hβ.mono fun β' hβ' N hN => ?_⟩
  have hbad := measureReal_site_averages_ge_le (ν := ν) w N hs.le
  have hexp {b : ℝ} (hb : min c (2 * s ^ 2) ≤ b) :
      Real.exp (-(b * N)) ≤ Real.exp (-(min c (2 * s ^ 2) * N)) := by gcongr
  have hi := integrable_real_pi_count_tilted
    (μ := (Measure.pi fun _ : Fin N => ν).prod (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
    (f := fun ω σ => E[N; β'; Prod.fst ω; Prod.snd ω; σ]) (fun σ => by fun_prop)
    {σ : Fin 2 → Fin N → ℤˣ | ε ≤ |O[N; σ 0; σ 1] - q|}
  rw [integral_prod _ hi]
  refine (integral_le_measureReal_lt_add (δ := C * Real.exp (-(c * N)))
    hi.integral_prod_left.aemeasurable (ae_of_all _ fun η => ⟨integral_nonneg fun g =>
      measureReal_nonneg, integral_real_pi_count_tilted_le_one _⟩) (by positivity)).trans ?_
  rw [add_comm, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hexp (min_le_left _ _)) hC)
    ((measureReal_mono fun η hη => ?_).trans (hbad.trans ?_))
  · by_contra hη'
    simp only [Set.mem_ofPred_eq, not_or, not_le, hfix] at hη hη'
    exact hη.not_ge (hgood hN hβ' hη'.1.le hη'.2.1.le hη'.2.2.le)
  · rw [mul_right_comm 2 (N : ℝ) (s ^ 2)]
    exact mul_le_mul_of_nonneg_left (hexp (min_le_right _ _)) (by norm_num)

end SpinGlasses

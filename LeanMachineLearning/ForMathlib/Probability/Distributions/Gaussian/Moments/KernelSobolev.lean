/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.Primitive
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.KernelLeftDerivative
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval

/-!
# The Gaussian Sobolev criterion for the left derivative of a kernel

For `f ∈ L² (γ)` the left derivative at `1` of the kernel `K q = E f (Z) f (q Z + √(1 - q²) W)` is
finite exactly when `f` is almost everywhere equal to `c + ∫₀ g` with `g ∈ L² (γ)`, that is, when
`f` lies in the Gaussian Sobolev space `H¹ (γ)`; the derivative is then `E g (Z)²`. So it is
infinite as soon as `f` has a jump.

## Main results

* `ProbabilityTheory.tsum_ofReal_sq_hermite_coeff_ne_top_iff`: `∑ n cₙ² / n! < ∞` iff `f` is
  almost everywhere a primitive of some `g ∈ L²`.
* `ProbabilityTheory.tendsto_ofReal_gaussianKernel_leftDerivative_primitive`: the derivative of the
  kernel of a primitive is `E g (Z)²`.
* `ProbabilityTheory.tendsto_gaussianKernel_leftDerivative_atTop_of_jump`: a jump makes it infinite.

## References

* J. Zavatone-Veth and C. Pehlevan, *Activation function dependence of the storage capacity of
  treelike neural networks*, Physical Review E 103 (2021); quoted in J. Zavatone-Veth's PhD thesis
  (Harvard, 2024), Section 6.2.
* V. I. Bogachev, *Gaussian Measures*, 1998, Chapter 1 (the Hermite description of `H¹ (γ)`).
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology Nat

namespace ProbabilityTheory

/-- A function in `L² (γ)` whose Hermite coefficients of positive degree vanish is constant. -/
theorem ae_eq_integral_of_integral_hermite_succ_eq_zero {h : ℝ → ℝ}
    (hh : MemLp h 2 (gaussianReal 0 1))
    (h0 : ∀ n, ∫ z, aeval z (hermite (n + 1)) * h z ∂gaussianReal 0 1 = 0) :
    h =ᵐ[gaussianReal 0 1] fun _ => ∫ z, h z ∂gaussianReal 0 1 := by
  set m := ∫ z, h z ∂gaussianReal 0 1 with hm
  have hk : MemLp (fun z => h z - m) 2 (gaussianReal 0 1) := hh.sub (memLp_const m)
  have hc (n : ℕ) : ∫ z, aeval z (hermite n) * (h z - m) ∂gaussianReal 0 1 = 0 := by
    have hP : MemLp (fun z : ℝ => aeval z (hermite n)) 2 (gaussianReal 0 1) := by
      simpa only [eval_map_algebraMap] using TauCeti.memLp_eval_gaussianReal 0 1
        ((hermite n).map (algebraMap ℤ ℝ)) (p := 2) ENNReal.ofNat_ne_top
    have h1 : Integrable (fun z => aeval z (hermite n) * h z) (gaussianReal 0 1) :=
      hP.integrable_mul hh
    have h2 : Integrable (fun z : ℝ => aeval z (hermite n) * m) (gaussianReal 0 1) :=
      (hP.integrable one_le_two).mul_const m
    simp only [mul_sub]
    rw [integral_sub h1 h2, integral_mul_const]
    cases n with
    | zero => simp [hm]
    | succ n =>
      have hz := integral_hermite_succ_mul_gaussianReal_of_primitive
        (g := fun _ => (0 : ℝ)) (memLp_const 0) 1 n
      simp only [intervalIntegral.integral_zero, add_zero, mul_one, mul_zero,
        integral_zero] at hz
      rw [h0, hz, zero_mul, sub_zero]
  have hs := hasSum_sq_integral_hermite_mul_gaussianReal hk
  simp only [hc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hs
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (h z - m))
    hk.integrable_sq).1 (hs.unique hasSum_zero)
  filter_upwards [hz] with z hz
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)

/-- **Riesz–Fischer for Hermite coefficients**: a sequence `a` with `∑ aₙ² / n! < ∞` is the sequence
of Hermite coefficients of a function in `L² (γ)`. -/
theorem exists_memLp_integral_hermite_mul_gaussianReal {a : ℕ → ℝ}
    (ha : Summable fun n => a n ^ 2 / n !) :
    ∃ g : ℝ → ℝ, MemLp g 2 (gaussianReal 0 1) ∧
      ∀ n, ∫ z, aeval z (hermite n) * g z ∂gaussianReal 0 1 = a n := by
  set b : ℕ → ℝ := fun n => a n / √n ! with hb
  have hbm : Memℓp b 2 := by
    refine memℓp_gen (ha.congr fun n => ?_)
    simp only [hb, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _)]
  set g := (TauCeti.gaussianHermiteHilbertBasis ℝ).repr.symm ⟨b, hbm⟩ with hg
  refine ⟨g, Lp.memLp g, fun n => ?_⟩
  have h := TauCeti.gaussianHermiteHilbertBasis_repr_apply g n
  rw [hg, LinearIsometryEquiv.apply_symm_apply] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply, div_mul_eq_mul_div, integral_div,
    ← hg] at h
  have hn : √(n ! : ℝ) ≠ 0 := by positivity
  exact ((div_left_inj₀ hn).1 h).symm

/-- **The Gaussian Sobolev criterion**: the Hermite coefficients of `f ∈ L² (γ)` satisfy
`∑ n cₙ² / n! < ∞` exactly when `f` is almost everywhere a primitive of some `g ∈ L² (γ)`. -/
theorem tsum_ofReal_sq_hermite_coeff_ne_top_iff {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) :
    (∑' n : ℕ, ENNReal.ofReal
        (n * ((∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) ^ 2 / n !))) ≠ ∞ ↔
      ∃ g : ℝ → ℝ, MemLp g 2 (gaussianReal 0 1) ∧
        ∃ c, f =ᵐ[gaussianReal 0 1] fun x => c + ∫ t in 0..x, g t := by
  set a : ℕ → ℝ := fun n => ∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1 with ha
  have h0 (n : ℕ) : (0 : ℝ) ≤ n * (a n ^ 2 / n !) := by positivity
  have hshift (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (a (n + 1) ^ 2 / (n + 1)!) = a (n + 1) ^ 2 / n ! := by
    rw [Nat.factorial_succ]
    have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    push_cast
    field_simp
  have hiff : (∑' n : ℕ, ENNReal.ofReal (n * (a n ^ 2 / n !))) ≠ ∞ ↔
      Summable fun n => a (n + 1) ^ 2 / n ! := by
    simp_rw [← hshift]
    rw [summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) * (a n ^ 2 / n !)) 1]
    exact ⟨fun h => (ENNReal.summable_toReal h).congr fun n => ENNReal.toReal_ofReal (h0 n),
      fun h => h.tsum_ofReal_ne_top⟩
  rw [hiff]
  constructor
  · intro hs
    obtain ⟨g, hg, hga⟩ := exists_memLp_integral_hermite_mul_gaussianReal hs
    have hF := memLp_two_add_intervalIntegral_gaussianReal one_ne_zero hg 0
    have hc := ae_eq_integral_of_integral_hermite_succ_eq_zero (hf.sub hF) fun n => by
      have hP : MemLp (fun z : ℝ => aeval z (hermite (n + 1))) 2 (gaussianReal 0 1) := by
        simpa only [eval_map_algebraMap] using TauCeti.memLp_eval_gaussianReal 0 1
          ((hermite (n + 1)).map (algebraMap ℤ ℝ)) (p := 2) ENNReal.ofNat_ne_top
      simp only [Pi.sub_apply, mul_sub]
      have h1 : Integrable (fun z => aeval z (hermite (n + 1)) * f z) (gaussianReal 0 1) :=
        hP.integrable_mul hf
      have h2 : Integrable (fun z => aeval z (hermite (n + 1)) * (0 + ∫ t in 0..z, g t))
          (gaussianReal 0 1) := hP.integrable_mul hF
      rw [integral_sub h1 h2, integral_hermite_succ_mul_gaussianReal_of_primitive hg, hga,
        sub_self]
    refine ⟨g, hg, ∫ z, (f - fun x => 0 + ∫ t in 0..x, g t) z ∂gaussianReal 0 1, ?_⟩
    filter_upwards [hc] with z hz
    simp only [Pi.sub_apply, zero_add] at hz ⊢
    exact eq_add_of_sub_eq hz
  · rintro ⟨g, hg, c, hfg⟩
    refine (hasSum_sq_integral_hermite_mul_gaussianReal hg).summable.congr fun n => ?_
    rw [← integral_hermite_succ_mul_gaussianReal_of_primitive hg c]
    congr 2
    exact integral_congr_ae (hfg.mono fun z hz => by simp only [hz])

/-- **The left derivative of the Gaussian kernel of a primitive is `E g (Z)²`** (thesis (6.4)). -/
theorem tendsto_ofReal_gaussianKernel_leftDerivative_primitive {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1)) (c : ℝ) {f : ℝ → ℝ}
    (hf : f = fun x => c + ∫ t in 0..x, g t) :
    Tendsto (fun q => ENNReal.ofReal ((∫ z, f z ^ 2 ∂gaussianReal 0 1 -
        ∫ p, f p.1 * f (q * p.1 + √(1 - q ^ 2) * p.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) / (1 - q)))
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal (∫ z, g z ^ 2 ∂gaussianReal 0 1))) := by
  have hf2 : MemLp f 2 (gaussianReal 0 1) :=
    hf ▸ memLp_two_add_intervalIntegral_gaussianReal one_ne_zero hg c
  have h := tendsto_ofReal_gaussianKernel_leftDerivative hf2
  have hP := hasSum_sq_integral_hermite_mul_gaussianReal hg
  have hb (n : ℕ) : (0 : ℝ) ≤ (∫ z, aeval z (hermite n) * g z ∂gaussianReal 0 1) ^ 2 / n ! := by
    positivity
  convert h using 2
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← hP.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hb hP.summable]
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, zero_add]
  refine tsum_congr fun n => congrArg _ ?_
  rw [hf, integral_hermite_succ_mul_gaussianReal_of_primitive hg, Nat.factorial_succ]
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  push_cast
  field_simp

/-- A continuous function which is almost everywhere equal to `f` takes at `t` the limit of `f`
along any open set accumulating at `t`. -/
private lemma eq_of_ae_eq_of_tendsto_nhdsWithin {f h : ℝ → ℝ} (hh : Continuous h)
    (he : f =ᵐ[volume] h) {s : Set ℝ} (hs : IsOpen s) {t a : ℝ} (ht : t ∈ closure s)
    (ha : Tendsto f (𝓝[s] t) (𝓝 a)) : h t = a := by
  have hd : Dense {x | f x = h x} := Measure.dense_of_ae he
  have : (𝓝[s ∩ {x | f x = h x}] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (closure_minimal (hd.open_subset_closure_inter hs) isClosed_closure ht)
  refine tendsto_nhds_unique (l := 𝓝[s ∩ {x | f x = h x}] t)
    (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  refine (ha.mono_left (nhdsWithin_mono t inter_subset_left)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using hx.2

/-- **A jump makes the left derivative of the kernel infinite**: if `f ∈ L² (γ)` has distinct one
sided limits at a point, the difference quotient of its kernel at `1` tends to `+∞`. -/
theorem tendsto_gaussianKernel_leftDerivative_atTop_of_jump {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) {t a b : ℝ} (ha : Tendsto f (𝓝[<] t) (𝓝 a))
    (hb : Tendsto f (𝓝[>] t) (𝓝 b)) (hab : a ≠ b) :
    Tendsto (fun q => (∫ z, f z ^ 2 ∂gaussianReal 0 1 -
        ∫ p, f p.1 * f (q * p.1 + √(1 - q ^ 2) * p.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) / (1 - q)) (𝓝[<] 1) atTop := by
  have htop : (∑' n : ℕ, ENNReal.ofReal
      (n * ((∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) ^ 2 / n !))) = ∞ := by
    by_contra h
    obtain ⟨g, hg, c, hfg⟩ := (tsum_ofReal_sq_hermite_coeff_ne_top_iff hf).1 h
    have hl := locallyIntegrable_of_integrable_gaussianReal one_ne_zero (hg.integrable one_le_two)
    have hc : Continuous fun x => c + ∫ t in 0..x, g t :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b => (hl.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0)
    have he := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hfg
    have h1 := eq_of_ae_eq_of_tendsto_nhdsWithin hc he isOpen_Iio (t := t) (by simp) ha
    have h2 := eq_of_ae_eq_of_tendsto_nhdsWithin hc he isOpen_Ioi (t := t) (by simp) hb
    exact hab (h1.symm.trans h2)
  have h := tendsto_ofReal_gaussianKernel_leftDerivative hf
  rw [htop] at h
  exact ENNReal.tendsto_ofReal_nhds_top.1 h

end ProbabilityTheory

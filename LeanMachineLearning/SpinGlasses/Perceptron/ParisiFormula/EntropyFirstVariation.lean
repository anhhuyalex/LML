/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentRestriction
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightFunctionTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OptimalFieldPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness

/-!
# The first variation of the Ising entropy in the law of the path

Let `p` and `p'` be two monotone paths with values in `[0, c]`, `c < 1`. For `e ∈ (0, 1)` let `Q e`
be a monotone path with the law `(1 - e) law(p) + e law(p')`, so a small part `e` of the mass is
moved from `p` to `p'`. The entropy is a supremum over field paths `h`. This file bounds its growth
from above by the first variation at one pair of field paths: if `S(Q e) ≥ S(p) + e b(e)` and
`b(e) → A` for `e → 0`, then there are an optimal field path `h` of `p` and a field path `h'` with
`A ≤ ½ (∫ h' p' - ∫ h p + ∫ (F_h' - F_h) γ_h)`. Here `F_h` is the distribution function of the law
of `h`, and `γ_h` is the second moment of the derivative along the recursion of `h`. The path `h'`
is constant where `p'` is constant.

The proof takes an optimal field path of `Q e` of the form `H_e ∘ Q e`. The field functional `ℓ` is
convex in the law, so its difference quotient from `H_e ∘ p` towards `H_e ∘ p'` is nondecreasing in
the moved mass. Hence the quotient for `e` is at most the one for a fixed `e' > e`. With `e → 0`
along a subsequence the functions `H_e ∘ p` and `H_e ∘ p'` converge to `h` and `h'`. At the end `e'`
tends to `0`.

## Main results

* `SpinGlasses.IsMonotonePath.integral_abs_sub_le_of_map_eq_add`: mixing the laws of paths is a
  contraction in `L¹`.
* `SpinGlasses.IsMonotonePath.tendsto_monotoneFieldFunctional_sub_div`: the first variation of the
  field functional in the law of the path.
* `SpinGlasses.IsMonotonePath.exists_fields_of_add_le_isingEntropy`: the bound for the entropy.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SpinGlasses

open scoped PathLaw

variable {K T : ℝ}

/-- **Mixing the laws of paths is a contraction in `L¹`.** If the laws of the paths `q` and `r` are
`a law(p) + b law(p')` and `a law(g) + b law(g')`, then
`∫ |q - r| ≤ a ∫ |p - g| + b ∫ |p' - g'|`. -/
theorem IsMonotonePath.integral_abs_sub_le_of_map_eq_add {q r p p' g g' : ℝ → ℝ} {a b : ℝ}
    (hq : IsMonotonePath T q) (hr : IsMonotonePath T r) (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p') (hg : IsMonotonePath T g) (hg' : IsMonotonePath T g')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p'])
    (h' : 𝓛[r] = ENNReal.ofReal a • 𝓛[g] + ENNReal.ofReal b • 𝓛[g']) :
    ∫ u in (0 : ℝ)..1, |q u - r u| ≤
      a * (∫ u in (0 : ℝ)..1, |p u - g u|) + b * ∫ u in (0 : ℝ)..1, |p' u - g' u| := by
  have h1 {f l : ℝ → ℝ} (hf : IsMonotonePath T f) (hl : IsMonotonePath T l) :
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal |f u - l u| =
        ENNReal.ofReal (∫ u in (0 : ℝ)..1, |f u - l u|) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Ioo.sub hl.integrableOn_Ioo).abs
      (ae_of_all _ fun _ => abs_nonneg _)).symm
  have h2 (f : ℝ → ℝ) : 0 ≤ ∫ u in (0 : ℝ)..1, |f u| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have key := lintegral_ofReal_abs_sub_le_of_map_eq_add (μ := volume.restrict (Ioo (0 : ℝ) 1))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (ae_restrict_mem measurableSet_Ioo) hq.aemeasurable
    hq.monotoneOn hr.aemeasurable hr.monotoneOn hp.aemeasurable hp.monotoneOn hp'.aemeasurable
    hp'.monotoneOn hg.aemeasurable hg.monotoneOn hg'.aemeasurable hg'.monotoneOn h h'
  simp only [h1 hq hr, h1 hp hg, h1 hp' hg', ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
    at key
  rw [← ENNReal.ofReal_add (mul_nonneg ha (h2 _)) (mul_nonneg hb (h2 _))] at key
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg ha (h2 _))
    (mul_nonneg hb (h2 _)))).1 key

/-- If the paths `h n` and `h' n` converge pointwise to `g` and `g'`, then the paths with the laws
`a law(h n) + b law(h' n)` converge in `L¹` to the path with the law `a law(g) + b law(g')`. -/
theorem tendsto_integral_abs_sub_of_map_eq_add {h h' M : ℕ → ℝ → ℝ} {g g' m : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : ∀ n, IsMonotonePath T (h n)) (hh' : ∀ n, IsMonotonePath T (h' n))
    (hg : IsMonotonePath T g) (hg' : IsMonotonePath T g')
    (hM : ∀ n, IsMonotonePath T (M n)) (hm : IsMonotonePath T m)
    (hlim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => h n u) atTop (𝓝 (g u)))
    (hlim' : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => h' n u) atTop (𝓝 (g' u)))
    (hlaw : ∀ n, 𝓛[M n] = ENNReal.ofReal a • 𝓛[h n] + ENNReal.ofReal b • 𝓛[h' n])
    (hlawm : 𝓛[m] = ENNReal.ofReal a • 𝓛[g] + ENNReal.ofReal b • 𝓛[g']) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, |M n u - m u|) atTop (𝓝 0) := by
  have hae {x : ℕ → ℝ → ℝ} {y : ℝ → ℝ}
      (h : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => x n u) atTop (𝓝 (y u))) :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono h
  have h2 := ((tendsto_integral_abs_sub_of_ae_tendsto hh hg (hae hlim)).const_mul a).add
    ((tendsto_integral_abs_sub_of_ae_tendsto hh' hg' (hae hlim')).const_mul b)
  simp only [mul_zero, add_zero] at h2
  exact squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    abs_nonneg _) (fun n => (hM n).integral_abs_sub_le_of_map_eq_add hm (hh n) (hh' n) hg hg' ha hb
      (hlaw n) hlawm) h2

/-- **The first variation of the field functional in the law of the path.** The law of the path
moves from the law of `h` in the direction of the law of `h'`. -/
theorem IsMonotonePath.tendsto_monotoneFieldFunctional_sub_div {h h' : ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    (hh : IsMonotonePath T h) (hh' : IsMonotonePath T h')
    (hQ : ∀ e ∈ Ioo (0 : ℝ) 1, IsMonotonePath T (Q e))
    (hlaw : ∀ e ∈ Ioo (0 : ℝ) 1,
      𝓛[Q e] = ENNReal.ofReal (1 - e) • 𝓛[h] + ENNReal.ofReal e • 𝓛[h']) :
    Tendsto (fun e => (monotoneFieldFunctional (Q e) - monotoneFieldFunctional h) / e) (𝓝[>] 0)
      (𝓝 ((∫ t in 0..T, (𝓛[h'].real (Iic t) - 𝓛[h].real (Iic t)) *
        parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T
          (fun s => 𝓛[h].real (Iic s)) t) / 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (T / 2)
  have hconv : ConvexOn ℝ univ fun x => Real.log (Real.cosh x) - T / 2 := by
    simp only [sub_eq_add_neg]
    exact Real.convexOn_log_cosh.add_const _
  have := hh.isProbabilityMeasure_map
  have := hh'.isProbabilityMeasure_map
  have key := hh.tendsto_monotonePathRecursion_sub_div hh' h1 h2 h3 h4 hconv hQ fun e he t => by
    rw [hlaw e he, measureReal_smul_add_smul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.2 he.2.le), ENNReal.toReal_ofReal he.1.le]
  have hL := Real.lipschitzWith_log_cosh
  simp only [sub_eq_add_neg _ (T / 2), parisiDerivSecondMomentOfWeight_add_const
    hL.continuous.measurable hL.isBigO_one_add_abs] at key
  refine key.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
  simp only [← sub_eq_add_neg _ (T / 2)]
  rw [← monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => ((hQ e he).mem_Icc u hu).2,
    ← monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hh.mem_Icc u hu).2]

/-- **The growth of the entropy is at most a difference quotient of `ℓ`.** Let `q` have the law
`(1 - e) law(p) + e law(p')`, and let `H` be a nondecreasing function with values in `[0, K]`. Let
`M` be the path with the law `(1 - e') law(H ∘ p) + e' law(H ∘ p')` for some `e' ≥ e`. The value of
the trial field `H ∘ q` for `q` is at most the value of `H ∘ p` for `p`, plus `e` times the
difference quotient of `ℓ` between `H ∘ p` and `M` and the change of `½ ∫ h q`. -/
theorem monotoneFieldFunctional_comp_add_le {c e e' : ℝ} {q p p' M H : ℝ → ℝ}
    (he : e ∈ Ioo (0 : ℝ) 1) (hee : e ≤ e') (he' : e' ≤ 1)
    (hq : IsMonotonePath c q) (hp : IsMonotonePath c p) (hp' : IsMonotonePath c p')
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 - e) • 𝓛[p] + ENNReal.ofReal e • 𝓛[p'])
    (hH : Monotone H) (hHK : ∀ v, H v ∈ Icc 0 K) (hM : IsMonotonePath K M)
    (hlawM : 𝓛[M] = ENNReal.ofReal (1 - e') • 𝓛[fun u => H (p u)] +
      ENNReal.ofReal e' • 𝓛[fun u => H (p' u)]) :
    monotoneFieldFunctional (fun u => H (q u)) + (∫ u in (0 : ℝ)..1, H (q u) * q u) / 2 ≤
      monotoneFieldFunctional (fun u => H (p u)) + (∫ u in (0 : ℝ)..1, H (p u) * p u) / 2 +
        e * ((monotoneFieldFunctional M - monotoneFieldFunctional fun u => H (p u)) / e' +
          (∫ u in (0 : ℝ)..1, H (p' u) * p' u) / 2 -
            (∫ u in (0 : ℝ)..1, H (p u) * p u) / 2) := by
  have hcomp {p : ℝ → ℝ} (hp : IsMonotonePath c p) : IsMonotonePath K fun u => H (p u) :=
    ⟨hH.comp_monotoneOn hp.monotoneOn, fun u _ => hHK _⟩
  have hmap {p : ℝ → ℝ} (hp : IsMonotonePath c p) : 𝓛[fun u => H (p u)] = 𝓛[p].map H :=
    (AEMeasurable.map_map_of_aemeasurable hH.measurable.aemeasurable hp.aemeasurable).symm
  have he0 : 0 < e' := he.1.trans_le hee
  have hr : e / e' ≤ 1 := (div_le_one he0).2 hee
  have hr0 : 0 ≤ e / e' := (div_pos he.1 he0).le
  have hmix : 𝓛[fun u => H (q u)] = ENNReal.ofReal (1 - e / e') • 𝓛[fun u => H (p u)] +
      ENNReal.ofReal (e / e') • 𝓛[M] := by
    have c1 : ENNReal.ofReal (1 - e) = ENNReal.ofReal (1 - e / e') +
        ENNReal.ofReal (e / e') * ENNReal.ofReal (1 - e') := by
      rw [← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_add (sub_nonneg.2 hr)
        (mul_nonneg hr0 (sub_nonneg.2 he'))]
      congr 1
      field_simp
      ring
    have c2 : ENNReal.ofReal e = ENNReal.ofReal (e / e') * ENNReal.ofReal e' := by
      rw [← ENNReal.ofReal_mul hr0, div_mul_cancel₀ _ he0.ne']
    calc _ = ENNReal.ofReal (1 - e) • 𝓛[fun u => H (p u)] +
          ENNReal.ofReal e • 𝓛[fun u => H (p' u)] := by
          simp only [hmap hq, hmap hp, hmap hp', hlaw, Measure.map_add _ _ hH.measurable,
            Measure.map_smul _ hH.measurable.aemeasurable]
      _ = _ := by simp only [hlawM, c1, c2, smul_add, smul_smul, add_smul, add_assoc]
  have h1 := monotoneFieldFunctional_le_add_of_map_eq_add (hcomp hq) (hcomp hp) hM
    (sub_nonneg.2 hr) hr0 hmix
  rw [integral_comp_mul_eq_add_of_map_eq_add hq hp hp' (sub_nonneg.2 he.2.le) he.1.le hlaw hH hHK]
  calc _ ≤ _ := add_le_add_left h1 _
    _ = _ := by ring

/-- The integral of `h * q` is continuous along bounded monotone paths `h`. -/
theorem tendsto_integral_mul_path {c : ℝ} {q : ℝ → ℝ} {h : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hq : IsMonotonePath c q) (hh : ∀ n, IsMonotonePath K (h n))
    (hlim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => h n u) atTop (𝓝 (g u))) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, h n u * q u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, g u * q u)) := by
  have h2 := tendsto_integral_mul_of_isMonotonePath hh hlim (F := fun _ => q)
    (G := q) (C := c) (fun _ => hq.aemeasurable.aestronglyMeasurable) (fun _ u hu =>
      (abs_of_nonneg (hq.mem_Icc u hu).1).trans_le (hq.mem_Icc u hu).2)
    (ae_of_all _ fun _ => tendsto_const_nhds)
  simpa only [mul_comm (q _)] using h2

/-- The limit in the proof of `SpinGlasses.IsMonotonePath.exists_fields_of_add_le_isingEntropy`, for
a sequence of moved masses `e n` and convergent sequences of field paths `g n` and `g' n`. -/
private theorem limit_of_forall_exists_le {c A s : ℝ} {p p' h h' : ℝ → ℝ} {e b : ℕ → ℝ}
    {g g' : ℕ → ℝ → ℝ} (hp : IsMonotonePath c p) (hp' : IsMonotonePath c p')
    (hs : isingEntropy p = (s : EReal)) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 A)) (hg : ∀ n, IsMonotonePath K (g n))
    (hg' : ∀ n, IsMonotonePath K (g' n)) (hh : IsMonotonePath K h) (hh' : IsMonotonePath K h')
    (hlim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => g n u) atTop (𝓝 (h u)))
    (hlim' : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => g' n u) atTop (𝓝 (h' u)))
    (key : ∀ e' ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ → ℝ → ℝ, (∀ n, IsMonotonePath K (N n)) →
      (∀ n, 𝓛[N n] = ENNReal.ofReal (1 - e') • 𝓛[g n] + ENNReal.ofReal e' • 𝓛[g' n]) →
      ∀ᶠ n in atTop, s + e n * b n ≤ monotoneFieldFunctional (g n) +
        (∫ u in (0 : ℝ)..1, g n u * p u) / 2 +
          e n * ((monotoneFieldFunctional (N n) - monotoneFieldFunctional (g n)) / e' +
            (∫ u in (0 : ℝ)..1, g' n u * p' u) / 2 - (∫ u in (0 : ℝ)..1, g n u * p u) / 2)) :
    s = monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 ∧
      A ≤ ((∫ t in 0..K, (𝓛[h'].real (Iic t) - 𝓛[h].real (Iic t)) *
        parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) K
          (fun s => 𝓛[h].real (Iic s)) t) + (∫ u in (0 : ℝ)..1, h' u * p' u) -
            ∫ u in (0 : ℝ)..1, h u * p u) / 2 := by
  choose! M hM hlawM using fun e' (he' : e' ∈ Ioo (0 : ℝ) 1) => hh.exists_map_eq_add hh'
    (sub_nonneg.2 he'.2.le) he'.1.le (sub_add_cancel 1 e')
  have hi := tendsto_integral_mul_path hp hg hlim
  have hi' := tendsto_integral_mul_path hp' hg' hlim'
  have hl : Tendsto (fun n => monotoneFieldFunctional (g n)) atTop
      (𝓝 (monotoneFieldFunctional h)) := tendsto_monotoneFieldFunctional_of_tendsto_integral hg hh
    (tendsto_integral_abs_sub_of_ae_tendsto hg hh
      ((ae_restrict_mem measurableSet_Ioo).mono hlim))
  have hle (n : ℕ) : monotoneFieldFunctional (g n) + (∫ u in (0 : ℝ)..1, g n u * p u) / 2 ≤ s :=
    EReal.coe_le_coe_iff.1 (hs ▸ hp.le_isingEntropy (hg n))
  -- the limit of the difference quotients
  have hq (e' : ℝ) (he' : e' ∈ Ioo (0 : ℝ) 1) : ∃ B : ℕ → ℝ,
      Tendsto B atTop (𝓝 ((monotoneFieldFunctional (M e') - monotoneFieldFunctional h) / e' +
        (∫ u in (0 : ℝ)..1, h' u * p' u) / 2 - (∫ u in (0 : ℝ)..1, h u * p u) / 2)) ∧
      ∀ᶠ n in atTop, s + e n * b n ≤ monotoneFieldFunctional (g n) +
        (∫ u in (0 : ℝ)..1, g n u * p u) / 2 + e n * B n := by
    choose N hN hlawN using fun n => (hg n).exists_map_eq_add (hg' n)
      (sub_nonneg.2 he'.2.le) he'.1.le (sub_add_cancel 1 e')
    have hNl := tendsto_monotoneFieldFunctional_of_tendsto_integral hN (hM e' he')
      (tendsto_integral_abs_sub_of_map_eq_add (sub_nonneg.2 he'.2.le) he'.1.le hg hg' hh hh' hN
        (hM e' he') hlim hlim' hlawN (hlawM e' he'))
    exact ⟨_, (((hNl.sub hl).div_const e').add (hi'.div_const 2)).sub (hi.div_const 2),
      key e' he' N hN hlawN⟩
  refine ⟨le_antisymm ?_ (EReal.coe_le_coe_iff.1 (hs ▸ hp.le_isingEntropy hh)), ?_⟩
  · obtain ⟨B, hB, hBe⟩ := hq (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := (he0.mul hb).const_add s
    have h2 := (hl.add (hi.div_const 2)).add (he0.mul hB)
    rw [zero_mul, add_zero] at h1 h2
    exact le_of_tendsto_of_tendsto h1 h2 hBe
  have hder := ((hh.tendsto_monotoneFieldFunctional_sub_div hh' hM hlawM).add_const
    ((∫ u in (0 : ℝ)..1, h' u * p' u) / 2)).sub_const ((∫ u in (0 : ℝ)..1, h u * p u) / 2)
  refine (ge_of_tendsto hder ?_).trans_eq (by ring)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e' he'
  obtain ⟨B, hB, hBe⟩ := hq e' he'
  exact le_of_tendsto_of_tendsto hb hB (hBe.mono fun n hn =>
    le_of_mul_le_mul_left (by linarith [hle n]) (he n))

/-- **The first variation of the entropy in the law of the path.** Let `p` and `p'` be monotone
paths with values in `[0, c]`, where `c ≤ 𝔼 tanh² (z √K)`, and let `Q e` have the law
`(1 - e) law(p) + e law(p')`. Suppose that `S(Q e) ≥ S(p) + e b(e)` for all small `e > 0`, and that
`b(e) → A` for `e → 0`. Then there are an optimal field path `h` of `p` and a field path `h'`, both
with values in `[0, K]`, such that `A` is at most half of `∫ (F_h' - F_h) γ_h + ∫ h' p' - ∫ h p`.
The path `h'` is constant where `p'` is constant. -/
theorem IsMonotonePath.exists_fields_of_add_le_isingEntropy {c A : ℝ} {p p' : ℝ → ℝ}
    {Q : ℝ → ℝ → ℝ} {b : ℝ → ℝ} (hK : 0 ≤ K)
    (hc : c ≤ ∫ z, Real.tanh (z * √K) ^ 2 ∂gaussianReal 0 1) (hp : IsMonotonePath c p)
    (hp' : IsMonotonePath c p') (hQ : ∀ e ∈ Ioo (0 : ℝ) 1, IsMonotonePath c (Q e))
    (hlaw : ∀ e ∈ Ioo (0 : ℝ) 1,
      𝓛[Q e] = ENNReal.ofReal (1 - e) • 𝓛[p] + ENNReal.ofReal e • 𝓛[p'])
    (hb : Tendsto b (𝓝[>] 0) (𝓝 A))
    (hS : ∀ᶠ e in 𝓝[>] 0, isingEntropy p + ((e * b e : ℝ) : EReal) ≤ isingEntropy (Q e)) :
    ∃ h h', IsMonotonePath K h ∧ IsMonotonePath K h' ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, p' u = p' w → h' u = h' w) ∧ isingEntropy p =
        ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal) ∧
      A ≤ ((∫ t in 0..K, (𝓛[h'].real (Iic t) - 𝓛[h].real (Iic t)) *
        parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) K
          (fun s => 𝓛[h].real (Iic s)) t) + (∫ u in (0 : ℝ)..1, h' u * p' u) -
            ∫ u in (0 : ℝ)..1, h u * p u) / 2 := by
  obtain ⟨g, hg, hgs⟩ := hp.exists_field_eq_isingEntropy hK hc
  obtain ⟨e, -, he, he0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  choose H hH hHK hHS using fun n => (hQ _ (he n)).exists_monotone_comp_field_eq_isingEntropy hK hc
  have hcomp (n : ℕ) {p : ℝ → ℝ} (hp : IsMonotonePath c p) :
      IsMonotonePath K fun u => H n (p u) :=
    ⟨(hH n).comp_monotoneOn hp.monotoneOn, fun u _ => hHK n _⟩
  -- a convergent subsequence
  obtain ⟨φ, h, hφ, hh, hlim⟩ := exists_subseq_isMonotonePath_tendsto fun n => hcomp n hp
  obtain ⟨ψ, h', hψ, hh', hlim'⟩ := exists_subseq_isMonotonePath_tendsto fun n => hcomp (φ n) hp'
  have hθ : Tendsto (fun n => φ (ψ n)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hgt : Tendsto (fun n => e (φ (ψ n))) atTop (𝓝[>] 0) :=
    (tendsto_nhdsWithin_iff.2 ⟨he0, .of_forall fun n => (he n).1⟩).comp hθ
  obtain ⟨h1, h2⟩ := limit_of_forall_exists_le hp hp' hgs (fun n => (he (φ (ψ n))).1)
    (he0.comp hθ) (hb.comp hgt) (fun n => hcomp (φ (ψ n)) hp) (fun n => hcomp (φ (ψ n)) hp') hh hh'
    (fun u hu => (hlim u hu).comp hψ.tendsto_atTop) hlim' fun e' he' N hN hlawN => by
      filter_upwards [hgt.eventually hS, hgt.eventually (Ioo_mem_nhdsGT he'.1)] with n h1 h2
      rw [hgs, hHS, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      exact h1.trans (monotoneFieldFunctional_comp_add_le (he _) h2.2.le he'.2.le (hQ _ (he _)) hp
        hp' (hlaw _ (he _)) (hH _) (hHK _) (hN n) (hlawN n))
  refine ⟨h, h', hh, hh', fun u hu w hw huw => ?_, by rw [hgs, h1], h2⟩
  exact tendsto_nhds_unique (hlim' u hu) (by simpa only [huw] using hlim' w hw)

end SpinGlasses

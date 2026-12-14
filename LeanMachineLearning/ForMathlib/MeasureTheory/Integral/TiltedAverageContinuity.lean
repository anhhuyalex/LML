/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Perturbation and continuity of tilted averages

For a probability measure `ν` and bounded measurable potentials `f₁, f₂` and observables
`Y₁, Y₂`, the tilted averages `⟨Y₁⟩_{f₁}` and `⟨Y₂⟩_{f₂}` are written as quotients of integrals
and compared through the integrals of any majorants of `|Y₁ - Y₂|` and `|exp f₁ - exp f₂|`.
A pointwise limit of potentials and observables gives a limit of tilted averages.

## Main declarations

* `MeasureTheory.abs_integral_tilted_sub_integral_tilted_le_of_abs_sub_le`: the perturbation
  bound `e^{2C} ∫ a + 2 G e^{3C} ∫ c`.
* `MeasureTheory.tendsto_integral_tilted_of_tendsto`: the average `⟨Y_q⟩_{f_q}` converges along
  any countably generated filter when `Y_q → Y`, `f_q → f` pointwise with uniform bounds.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Real-number core of `abs_integral_tilted_sub_integral_tilted_le_of_abs_sub_le`. -/
private theorem abs_div_sub_div_le_of_bounds {A₁ A₂ Z₁ Z₂ K I J G : ℝ} (hK1 : 1 ≤ K)
    (hZ₁ : K⁻¹ ≤ Z₁) (hZ₂ : K⁻¹ ≤ Z₂) (hG : 0 ≤ G) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hA₂ : |A₂| ≤ G * K) (hA : |A₁ - A₂| ≤ K * I + G * J) (hZ : |Z₁ - Z₂| ≤ J) :
    |A₁ / Z₁ - A₂ / Z₂| ≤ K ^ 2 * I + 2 * G * K ^ 3 * J := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hz₁ : 0 < Z₁ := (inv_pos.2 hK0).trans_le hZ₁
  have hz₂ : 0 < Z₂ := (inv_pos.2 hK0).trans_le hZ₂
  have hi₁ : Z₁⁻¹ ≤ K := inv_le_of_inv_le₀ hK0 hZ₁
  have hi₂ : Z₂⁻¹ ≤ K := inv_le_of_inv_le₀ hK0 hZ₂
  have e : A₁ / Z₁ - A₂ / Z₂ = (A₁ - A₂) * Z₁⁻¹ + A₂ * (Z₂ - Z₁) * (Z₁⁻¹ * Z₂⁻¹) := by
    field_simp
    ring
  rw [e]
  have hz₁' : |Z₁⁻¹| ≤ K := by rw [abs_of_pos (inv_pos.2 hz₁)]; exact hi₁
  have hp : |Z₁⁻¹ * Z₂⁻¹| ≤ K * K := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hz₁), abs_of_pos (inv_pos.2 hz₂)]
    exact mul_le_mul hi₁ hi₂ (inv_pos.2 hz₂).le hK0.le
  have hZ' : |Z₂ - Z₁| ≤ J := by rwa [abs_sub_comm]
  have t1 : |(A₁ - A₂) * Z₁⁻¹| ≤ (K * I + G * J) * K := by
    rw [abs_mul]
    exact mul_le_mul hA hz₁' (abs_nonneg _) (by positivity)
  have t2 : |A₂ * (Z₂ - Z₁) * (Z₁⁻¹ * Z₂⁻¹)| ≤ G * K * J * (K * K) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hA₂ hZ' (abs_nonneg _) (by positivity)) hp (abs_nonneg _)
      (by positivity)
  have hKK : K ≤ K ^ 3 := by nlinarith [mul_nonneg hK0.le hK0.le]
  have := mul_le_mul_of_nonneg_left hKK (mul_nonneg hG hJ)
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  nlinarith [this]

/-- **Two bounded tilted averages are close when their potentials and observables are.**  If
`|f₁|, |f₂| ≤ C`, `|Y₁|, |Y₂| ≤ G`, `|Y₁ - Y₂| ≤ a` and `|exp f₁ - exp f₂| ≤ c` pointwise with `a`
and `c` integrable, then
`|⟨Y₁⟩_{f₁} - ⟨Y₂⟩_{f₂}| ≤ e^{2C} ∫ a + 2 G e^{3C} ∫ c`. -/
theorem abs_integral_tilted_sub_integral_tilted_le_of_abs_sub_le {ν : Measure α}
    [IsProbabilityMeasure ν] {f₁ f₂ Y₁ Y₂ a c : α → ℝ} {C G : ℝ} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hf₁C : ∀ x, |f₁ x| ≤ C) (hf₂C : ∀ x, |f₂ x| ≤ C) (hY₁G : ∀ x, |Y₁ x| ≤ G)
    (hY₂G : ∀ x, |Y₂ x| ≤ G) (ha : Integrable a ν) (hc : Integrable c ν)
    (hYa : ∀ x, |Y₁ x - Y₂ x| ≤ a x) (hfc : ∀ x, |Real.exp (f₁ x) - Real.exp (f₂ x)| ≤ c x) :
    |∫ x, Y₁ x ∂ν.tilted f₁ - ∫ x, Y₂ x ∂ν.tilted f₂| ≤
      Real.exp (2 * C) * ∫ x, a x ∂ν + 2 * G * Real.exp (3 * C) * ∫ x, c x ∂ν := by
  obtain ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure ν
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf₁C x₀)
  have hG : 0 ≤ G := (abs_nonneg _).trans (hY₁G x₀)
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp C := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ Real.one_le_exp hC
  have hKe : ∀ {f : α → ℝ}, (∀ x, |f x| ≤ C) → ∀ x, K⁻¹ ≤ Real.exp (f x) ∧ Real.exp (f x) ≤ K :=
    fun {f} h x => by
      rw [hK, ← Real.exp_neg]
      exact ⟨Real.exp_le_exp.2 (neg_le_of_abs_le (h x)), Real.exp_le_exp.2 (le_of_abs_le (h x))⟩
  have hEi : ∀ {f : α → ℝ}, Measurable f → (∀ x, |f x| ≤ C) →
      Integrable (fun x => Real.exp (f x)) ν := fun {f} hm h =>
    Integrable.of_bound hm.exp.aestronglyMeasurable K (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact (hKe h x).2)
  have hZ : ∀ {f : α → ℝ}, Measurable f → (∀ x, |f x| ≤ C) →
      K⁻¹ ≤ ∫ x, Real.exp (f x) ∂ν := fun {f} hm h => by
    have := integral_mono (integrable_const K⁻¹) (hEi hm h) fun x => (hKe h x).1
    simpa using this
  have hAi : ∀ {f Y : α → ℝ}, Measurable f → Measurable Y → (∀ x, |f x| ≤ C) →
      (∀ x, |Y x| ≤ G) → Integrable (fun x => Y x * Real.exp (f x)) ν := fun {f Y} hm hY h hYG =>
    Integrable.of_bound (hY.mul hm.exp).aestronglyMeasurable (G * K) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hYG x) (hKe h x).2 (Real.exp_pos _).le hG)
  have hA : ∀ {f Y : α → ℝ}, (∀ x, |f x| ≤ C) → (∀ x, |Y x| ≤ G) →
      |∫ x, Y x * Real.exp (f x) ∂ν| ≤ G * K := fun {f Y} h hYG => by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (C := G * K)
      (f := fun x => Y x * Real.exp (f x)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hYG x) (hKe h x).2 (Real.exp_pos _).le hG)
  have ha0 : ∀ x, 0 ≤ a x := fun x => (abs_nonneg _).trans (hYa x)
  have hI : 0 ≤ ∫ x, a x ∂ν := integral_nonneg ha0
  have hJ : 0 ≤ ∫ x, c x ∂ν := integral_nonneg fun x => (abs_nonneg _).trans (hfc x)
  have hdA : |(∫ x, Y₁ x * Real.exp (f₁ x) ∂ν) - ∫ x, Y₂ x * Real.exp (f₂ x) ∂ν| ≤
      K * ∫ x, a x ∂ν + G * ∫ x, c x ∂ν := by
    rw [← integral_sub (hAi hf₁ hY₁ hf₁C hY₁G) (hAi hf₂ hY₂ hf₂C hY₂G), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (ha.const_mul K) (hc.const_mul G)]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
      (f := fun x => Y₁ x * Real.exp (f₁ x) - Y₂ x * Real.exp (f₂ x))
      ((ha.const_mul K).add (hc.const_mul G)) (ae_of_all _ fun x => ?_) :)
    rw [Real.norm_eq_abs]
    have e : Y₁ x * Real.exp (f₁ x) - Y₂ x * Real.exp (f₂ x) =
        (Y₁ x - Y₂ x) * Real.exp (f₁ x) + Y₂ x * (Real.exp (f₁ x) - Real.exp (f₂ x)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (hYa x) (hKe hf₁C x).2 (Real.exp_pos _).le (ha0 x)).trans_eq
        (mul_comm _ _)
    · rw [abs_mul]
      exact mul_le_mul (hY₂G x) (hfc x) (abs_nonneg _) hG
  have hdZ : |(∫ x, Real.exp (f₁ x) ∂ν) - ∫ x, Real.exp (f₂ x) ∂ν| ≤ ∫ x, c x ∂ν := by
    rw [← integral_sub (hEi hf₁ hf₁C) (hEi hf₂ hf₂C)]
    exact Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
      (f := fun x => Real.exp (f₁ x) - Real.exp (f₂ x)) hc
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hfc x))
  rw [integral_tilted_eq_div, integral_tilted_eq_div]
  have h := abs_div_sub_div_le_of_bounds hK1 (hZ hf₁ hf₁C) (hZ hf₂ hf₂C) hG hI hJ
    (hA hf₂C hY₂G) hdA hdZ
  rw [show 2 * C = C + C by ring, show 3 * C = C + C + C by ring, Real.exp_add, Real.exp_add,
    Real.exp_add, ← hK]
  convert h using 2 <;> ring

/-- **Continuity of the tilted average along a pointwise limit.**  If `f q → f₀` and `Y q → Y₀`
pointwise along a countably generated filter, with `|f q| ≤ C` and `|Y q| ≤ G` eventually, then
`⟨Y q⟩_{f q} → ⟨Y₀⟩_{f₀}`: the numerator `∫ Y e^f` and the partition function `∫ e^f` converge by
dominated convergence, and the limit of the latter is positive. -/
theorem tendsto_integral_tilted_of_tendsto {ν : Measure α} [IsProbabilityMeasure ν] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {f Y : ι → α → ℝ} {f₀ Y₀ : α → ℝ} {C G : ℝ}
    (hf : ∀ᶠ q in l, Measurable (f q)) (hY : ∀ᶠ q in l, Measurable (Y q))
    (hf₀ : Measurable f₀) (hfC : ∀ᶠ q in l, ∀ x, |f q x| ≤ C) (hf₀C : ∀ x, |f₀ x| ≤ C)
    (hYG : ∀ᶠ q in l, ∀ x, |Y q x| ≤ G)
    (hft : ∀ x, Tendsto (fun q => f q x) l (𝓝 (f₀ x)))
    (hYt : ∀ x, Tendsto (fun q => Y q x) l (𝓝 (Y₀ x))) :
    Tendsto (fun q => ∫ x, Y q x ∂ν.tilted (f q)) l (𝓝 (∫ x, Y₀ x ∂ν.tilted f₀)) := by
  simp_rw [integral_tilted_eq_div]
  have hZ : Tendsto (fun q => ∫ x, Real.exp (f q x) ∂ν) l (𝓝 (∫ x, Real.exp (f₀ x) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp C)
      (hf.mono fun q hq => hq.exp.aestronglyMeasurable) ?_ (integrable_const _)
      (ae_of_all _ fun x => (Real.continuous_exp.tendsto _).comp (hft x))
    filter_upwards [hfC] with q hq
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (le_of_abs_le (hq x))
  have hA : Tendsto (fun q => ∫ x, Y q x * Real.exp (f q x) ∂ν) l
      (𝓝 (∫ x, Y₀ x * Real.exp (f₀ x) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => G * Real.exp C)
      ((hY.and hf).mono fun q hq => (hq.1.mul hq.2.exp).aestronglyMeasurable) ?_
      (integrable_const _)
      (ae_of_all _ fun x => (hYt x).mul ((Real.continuous_exp.tendsto _).comp (hft x)))
    filter_upwards [hfC, hYG] with q hq hq'
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hq' x) (Real.exp_le_exp.2 (le_of_abs_le (hq x))) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hq' x))
  refine hA.div hZ (integral_exp_pos (Integrable.of_bound hf₀.exp.aestronglyMeasurable
    (Real.exp C) (ae_of_all _ fun x => ?_))).ne'
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (le_of_abs_le (hf₀C x))

end MeasureTheory

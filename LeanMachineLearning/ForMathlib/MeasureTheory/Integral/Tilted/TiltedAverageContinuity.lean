/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul

/-!
# Perturbation and continuity of tilted averages

For a probability measure `ν` and bounded measurable potentials `f₁, f₂` and observables
`Y₁, Y₂`, the tilted averages `⟨Y₁⟩_{f₁}` and `⟨Y₂⟩_{f₂}` are written as quotients of integrals
and compared through the integrals of any majorants of `|Y₁ - Y₂|` and `|exp f₁ - exp f₂|`.
A pointwise limit of potentials and observables gives a limit of tilted averages.

## Main declarations

* `MeasureTheory.abs_integral_tilted_sub_integral_tilted_le_of_abs_sub_le`: the perturbation
  bound `e^{2C} ∫ a + 2 G e^{3C} ∫ c`.
* `MeasureTheory.tendsto_integral_tilted_of_dominated` and
  `MeasureTheory.tendsto_log_integral_exp_of_dominated`: dominated convergence for the average
  `⟨Y_q⟩_{f_q}` and for the logarithm of the partition function, for any measure.
* `MeasureTheory.tendsto_integral_integral_tilted_of_dominated`: the outer mean of a tilted average.
* `MeasureTheory.tendsto_integral_tilted_of_tendsto`: the case of a finite measure, potentials
  bounded above and bounded observables.
* `MeasureTheory.tendsto_integral_tilted_of_tendsto_const`: observables with a constant limit, for
  potentials that need not converge.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Real-number core of `abs_integral_tilted_sub_integral_tilted_le_of_abs_sub_le`. -/
private theorem abs_div_sub_div_le_of_bounds {A₁ A₂ Z₁ Z₂ K I J G : ℝ} (hK1 : 1 ≤ K)
    (hZ₁ : K⁻¹ ≤ Z₁) (hZ₂ : K⁻¹ ≤ Z₂) (hG : 0 ≤ G) (hJ : 0 ≤ J)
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
  have t1 : |(A₁ - A₂) * Z₁⁻¹| ≤ (K * I + G * J) * K :=
    abs_mul_le_mul_of_abs_le hA hz₁'
  have t2 : |A₂ * (Z₂ - Z₁) * (Z₁⁻¹ * Z₂⁻¹)| ≤ G * K * J * (K * K) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hA₂ hZ' (abs_nonneg _) (by positivity)) hp (abs_nonneg _)
      (by positivity)
  have hKK : K ≤ K ^ 3 := le_self_pow₀ hK1 (by norm_num)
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
  have hKe {f : α → ℝ} (h : ∀ x, |f x| ≤ C) (x : α) : Real.exp (f x) ≤ K :=
    hK ▸ Real.exp_le_exp.2 (le_of_abs_le (h x))
  have hEi {f : α → ℝ} (hm : Measurable f) (h : ∀ x, |f x| ≤ C) :
      Integrable (fun x => Real.exp (f x)) ν :=
    integrable_exp_of_ae_le hm.aemeasurable (ae_of_all _ fun x => le_of_abs_le (h x))
  have hZ {f : α → ℝ} (hm : Measurable f) (h : ∀ x, |f x| ≤ C) : K⁻¹ ≤ ∫ x, Real.exp (f x) ∂ν := by
    rw [hK, ← Real.exp_neg]
    exact (integral_exp_mem_Icc_of_ae_abs_le hm.aemeasurable (ae_of_all _ h)).1
  have hYe {f Y : α → ℝ} (h : ∀ x, |f x| ≤ C) (hYG : ∀ x, |Y x| ≤ G) (x : α) :
      ‖Y x * Real.exp (f x)‖ ≤ G * K :=
    abs_mul_le_mul_of_abs_le (hYG x) ((Real.abs_exp _).trans_le (hKe h x))
  have hAi {f Y : α → ℝ} (hm : Measurable f) (hY : Measurable Y) (h : ∀ x, |f x| ≤ C)
      (hYG : ∀ x, |Y x| ≤ G) : Integrable (fun x => Y x * Real.exp (f x)) ν :=
    Integrable.of_bound (hY.mul hm.exp).aestronglyMeasurable (G * K) (ae_of_all _ (hYe h hYG))
  have hA {f Y : α → ℝ} (h : ∀ x, |f x| ≤ C) (hYG : ∀ x, |Y x| ≤ G) :
      |∫ x, Y x * Real.exp (f x) ∂ν| ≤ G * K := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ (hYe h hYG))
  have ha0 : ∀ x, 0 ≤ a x := fun x => (abs_nonneg _).trans (hYa x)
  have hJ : 0 ≤ ∫ x, c x ∂ν := integral_nonneg fun x => (abs_nonneg _).trans (hfc x)
  have hdA : |(∫ x, Y₁ x * Real.exp (f₁ x) ∂ν) - ∫ x, Y₂ x * Real.exp (f₂ x) ∂ν| ≤
      K * ∫ x, a x ∂ν + G * ∫ x, c x ∂ν := by
    rw [← integral_sub (hAi hf₁ hY₁ hf₁C hY₁G) (hAi hf₂ hY₂ hf₂C hY₂G), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (ha.const_mul K) (hc.const_mul G)]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
      (f := fun x => Y₁ x * Real.exp (f₁ x) - Y₂ x * Real.exp (f₂ x))
      ((ha.const_mul K).add (hc.const_mul G)) (ae_of_all _ fun x => ?_) :)
    have e : Y₁ x * Real.exp (f₁ x) - Y₂ x * Real.exp (f₂ x) =
        (Y₁ x - Y₂ x) * Real.exp (f₁ x) + Y₂ x * (Real.exp (f₁ x) - Real.exp (f₂ x)) := by ring
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (hYa x) (hKe hf₁C x) (Real.exp_pos _).le (ha0 x)).trans_eq
        (mul_comm _ _)
    · exact abs_mul_le_mul_of_abs_le (hY₂G x) (hfc x)
  have hdZ : |(∫ x, Real.exp (f₁ x) ∂ν) - ∫ x, Real.exp (f₂ x) ∂ν| ≤ ∫ x, c x ∂ν := by
    rw [← integral_sub (hEi hf₁ hf₁C) (hEi hf₂ hf₂C)]
    exact Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
      (f := fun x => Real.exp (f₁ x) - Real.exp (f₂ x)) hc
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hfc x))
  rw [integral_tilted_eq_div, integral_tilted_eq_div]
  have h := abs_div_sub_div_le_of_bounds hK1 (hZ hf₁ hf₁C) (hZ hf₂ hf₂C) hG hJ
    (hA hf₂C hY₂G) hdA hdZ
  rw [show 2 * C = C + C by ring, show 3 * C = C + C + C by ring, Real.exp_add, Real.exp_add,
    Real.exp_add, ← hK]
  convert h using 2 <;> ring

/-- The limit of dominated exponential weights is integrable. -/
private theorem integrable_exp_of_tendsto {μ : Measure α} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {f : ι → α → ℝ} {f₀ g : α → ℝ}
    (hf : ∀ᶠ q in l, AEStronglyMeasurable (fun x => Real.exp (f q x)) μ) (hg : Integrable g μ)
    (hfg : ∀ᶠ q in l, ∀ᵐ x ∂μ, Real.exp (f q x) ≤ g x)
    (hft : ∀ᵐ x ∂μ, Tendsto (fun q => f q x) l (𝓝 (f₀ x))) :
    Integrable (fun x => Real.exp (f₀ x)) μ := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hu.eventually (hf.and hfg))
  have hu' : Tendsto (fun k => u (k + n)) atTop l := hu.comp (tendsto_add_atTop_nat n)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun k => Real.exp (f (u (k + n)) x)) atTop (𝓝 (Real.exp (f₀ x))) :=
    hft.mono fun x hx => ((Real.continuous_exp.tendsto _).comp hx).comp hu'
  refine hg.mono' (aestronglyMeasurable_of_tendsto_ae _
    (fun k => (hn (k + n) (Nat.le_add_left n k)).1) ht) ?_
  filter_upwards [ht, ae_all_iff.2 fun k => (hn (k + n) (Nat.le_add_left n k)).2] with x hx hb
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_of_tendsto' hx hb

/-- **Dominated convergence for the partition function.** If `f q → f₀` almost everywhere along a
countably generated filter and the weights `exp (f q)` have an integrable majorant, then
`log ∫ exp (f q) → log ∫ exp f₀`. -/
theorem tendsto_log_integral_exp_of_dominated {μ : Measure α} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → ℝ} {f₀ g : α → ℝ}
    (hf : ∀ᶠ q in l, AEStronglyMeasurable (fun x => Real.exp (f q x)) μ) (hg : Integrable g μ)
    (hfg : ∀ᶠ q in l, ∀ᵐ x ∂μ, Real.exp (f q x) ≤ g x)
    (hft : ∀ᵐ x ∂μ, Tendsto (fun q => f q x) l (𝓝 (f₀ x))) :
    Tendsto (fun q => Real.log (∫ x, Real.exp (f q x) ∂μ)) l
      (𝓝 (Real.log (∫ x, Real.exp (f₀ x) ∂μ))) := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simpa using tendsto_const_nhds
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  refine Tendsto.log ?_ (integral_exp_pos (integrable_exp_of_tendsto hf hg hfg hft)).ne'
  refine tendsto_integral_filter_of_dominated_convergence g hf (hfg.mono fun q hq => ?_) hg
    (hft.mono fun x hx => (Real.continuous_exp.tendsto _).comp hx)
  filter_upwards [hq] with x hx
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Dominated convergence for tilted averages.** Let `f q → f₀` and `Y q → Y₀` almost everywhere
along a countably generated filter. If the weights `exp (f q)` and the products `exp (f q) ‖Y q‖`
have integrable majorants, then the average of `Y q` for the tilt `f q` converges to the average of
`Y₀` for the tilt `f₀`. The measure may be infinite and the observable may be unbounded. -/
theorem tendsto_integral_tilted_of_dominated {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure α} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → ℝ}
    {Y : ι → α → V} {f₀ g h : α → ℝ} {Y₀ : α → V}
    (hf : ∀ᶠ q in l, AEStronglyMeasurable (fun x => Real.exp (f q x)) μ)
    (hY : ∀ᶠ q in l, AEStronglyMeasurable (Y q) μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hfg : ∀ᶠ q in l, ∀ᵐ x ∂μ, Real.exp (f q x) ≤ g x)
    (hYh : ∀ᶠ q in l, ∀ᵐ x ∂μ, Real.exp (f q x) * ‖Y q x‖ ≤ h x)
    (hft : ∀ᵐ x ∂μ, Tendsto (fun q => f q x) l (𝓝 (f₀ x)))
    (hYt : ∀ᵐ x ∂μ, Tendsto (fun q => Y q x) l (𝓝 (Y₀ x))) :
    Tendsto (fun q => ∫ x, Y q x ∂μ.tilted (f q)) l (𝓝 (∫ x, Y₀ x ∂μ.tilted f₀)) := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simpa using tendsto_const_nhds
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have he : ∀ᵐ x ∂μ, Tendsto (fun q => Real.exp (f q x)) l (𝓝 (Real.exp (f₀ x))) :=
    hft.mono fun x hx => (Real.continuous_exp.tendsto _).comp hx
  simp_rw [integral_tilted_eq_inv_smul]
  refine Tendsto.smul (Tendsto.inv₀ ?_
    (integral_exp_pos (integrable_exp_of_tendsto hf hg hfg hft)).ne') ?_
  · refine tendsto_integral_filter_of_dominated_convergence g hf (hfg.mono fun q hq => ?_) hg he
    filter_upwards [hq] with x hx
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  · refine tendsto_integral_filter_of_dominated_convergence h
      ((hf.and hY).mono fun q hq => hq.1.smul hq.2) (hYh.mono fun q hq => ?_) hh ?_
    · filter_upwards [hq] with x hx
      rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    · filter_upwards [he, hYt] with x hx hx' using hx.smul hx'

/-- **Dominated convergence for an outer mean of tilted averages.** Let the potentials `f q ω` and
the observables `Y q ω` depend on a random parameter `ω`. If the tilted averages converge for almost
every `ω` (for instance by `tendsto_integral_tilted_of_dominated`) and `‖Y q ω‖` is at most an
integrable function of `ω`, then the means of the tilted averages converge. -/
theorem tendsto_integral_integral_tilted_of_dominated {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α} {P : Measure Ω} {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Ω → α → ℝ} {Y : ι → Ω → α → V}
    {f₀ : Ω → α → ℝ} {Y₀ : Ω → α → V} {B : Ω → ℝ}
    (hm : ∀ᶠ q in l, AEStronglyMeasurable (fun ω => ∫ x, Y q ω x ∂μ.tilted (f q ω)) P)
    (hB : Integrable B P) (hYB : ∀ᶠ q in l, ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, ‖Y q ω x‖ ≤ B ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun q => ∫ x, Y q ω x ∂μ.tilted (f q ω)) l
      (𝓝 (∫ x, Y₀ ω x ∂μ.tilted (f₀ ω)))) :
    Tendsto (fun q => ∫ ω, ∫ x, Y q ω x ∂μ.tilted (f q ω) ∂P) l
      (𝓝 (∫ ω, ∫ x, Y₀ ω x ∂μ.tilted (f₀ ω) ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => |B ω|) hm
    (hYB.mono fun q hq => hq.mono fun ω hω => ?_) hB.abs hlim
  refine (norm_integral_le_of_norm_le_const (C := |B ω|)
    ((tilted_absolutelyContinuous μ _).ae_le (hω.mono fun x hx => hx.trans (le_abs_self _)))).trans
    (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)

/-- **Limits of tilted averages of bounded observables** for a finite measure: if `f q → f₀` and
`Y q → Y₀` almost everywhere along a countably generated filter, with `f q ≤ C` and `‖Y q‖ ≤ G`
eventually, then `⟨Y q⟩_{f q} → ⟨Y₀⟩_{f₀}`. No lower bound on the potentials is needed. -/
theorem tendsto_integral_tilted_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure α} [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → ℝ} {f₀ : α → ℝ} {Y : ι → α → V} {Y₀ : α → V} {C G : ℝ}
    (hf : ∀ᶠ q in l, AEMeasurable (f q) μ) (hY : ∀ᶠ q in l, AEStronglyMeasurable (Y q) μ)
    (hfC : ∀ᶠ q in l, ∀ᵐ a ∂μ, f q a ≤ C) (hYG : ∀ᶠ q in l, ∀ᵐ a ∂μ, ‖Y q a‖ ≤ G)
    (hft : ∀ᵐ a ∂μ, Tendsto (fun q => f q a) l (𝓝 (f₀ a)))
    (hYt : ∀ᵐ a ∂μ, Tendsto (fun q => Y q a) l (𝓝 (Y₀ a))) :
    Tendsto (fun q => ∫ a, Y q a ∂(μ.tilted (f q))) l (𝓝 (∫ a, Y₀ a ∂(μ.tilted f₀))) := by
  refine tendsto_integral_tilted_of_dominated (g := fun _ => Real.exp C)
    (h := fun _ => Real.exp C * G) (hf.mono fun q hq => hq.exp.aestronglyMeasurable) hY
    (integrable_const _) (integrable_const _)
    (hfC.mono fun q hq => hq.mono fun x hx => Real.exp_le_exp.2 hx) ?_ hft hYt
  filter_upwards [hYG, hfC] with q h1 h2
  filter_upwards [h1, h2] with x h1 h2
  exact mul_le_mul (Real.exp_le_exp.2 h2) h1 (norm_nonneg _) (Real.exp_pos _).le

/-- **A tilted average is near the value `a`** if the observable is near `a` in the mean with the
weight `exp k`, where the potential is between `c - k` and `c + k`. -/
theorem norm_integral_tilted_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {μ : Measure α} [NeZero μ] {f k : α → ℝ} {Y : α → V} {c C : ℝ}
    (hf : AEMeasurable f μ) (hY : AEStronglyMeasurable Y μ)
    (hk : Integrable (fun x => Real.exp (k x)) μ) (hfk : ∀ᵐ x ∂μ, |f x - c| ≤ k x)
    (hC : ∀ᵐ x ∂μ, ‖Y x‖ ≤ C) (a : V) :
    ‖(∫ x, Y x ∂μ.tilted f) - a‖ ≤
      (∫ x, Real.exp (-k x) ∂μ)⁻¹ * ∫ x, Real.exp (k x) * ‖Y x - a‖ ∂μ := by
  have hkm : AEMeasurable k μ := by simpa using hk.aemeasurable.log
  have hi : Integrable (fun x => Real.exp (-k x)) μ :=
    hk.mono' hkm.neg.exp.aestronglyMeasurable (hfk.mono fun x hx => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (neg_le_self ((abs_nonneg _).trans hx)))
  have hi' : Integrable (fun x => Real.exp (f x - c)) μ :=
    hk.mono' (hf.sub_const _).exp.aestronglyMeasurable (hfk.mono fun x hx => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (abs_le.1 hx).2)
  have hP : IsProbabilityMeasure (μ.tilted fun x => f x - c) := isProbabilityMeasure_tilted hi'
  have hYi : Integrable Y (μ.tilted fun x => f x - c) :=
    .of_bound (hY.mono_ac (tilted_absolutelyContinuous _ _)) C
      ((tilted_absolutelyContinuous _ _).ae_le hC)
  have hsub : (∫ x, Y x ∂μ.tilted f) - a = ∫ x, (Y x - a) ∂μ.tilted fun x => f x - c := by
    rw [integral_sub hYi (integrable_const a), integral_const, probReal_univ, one_smul]
    simp only [sub_eq_add_neg, Measure.tilted_add_const]
  have hint : Integrable (fun x => Real.exp (k x) * ‖Y x - a‖) μ := by
    refine (hk.mul_const (C + ‖a‖)).mono' (hk.aestronglyMeasurable.mul
      (hY.sub aestronglyMeasurable_const).norm) (hC.mono fun x hx => ?_)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hx _))
      (Real.exp_pos _).le
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_tilted_eq_inv_smul, smul_eq_mul]
  refine mul_le_mul (inv_anti₀ (integral_exp_pos hi) (integral_mono_ae hi hi' ?_))
    (integral_mono_of_nonneg (.of_forall fun x => by positivity) hint ?_)
    (integral_nonneg fun x => by positivity) (inv_nonneg.2 (integral_nonneg fun x => by positivity))
  · exact hfk.mono fun x hx => Real.exp_le_exp.2 (abs_le.1 hx).1
  · exact hfk.mono fun x hx =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 hx).2) (norm_nonneg _)

/-- **Tilted averages of observables with a constant limit.** Let `‖Y q‖ ≤ C` and let `Y q → a`
almost everywhere, with a constant `a`. Then the averages of `Y q` for the tilts `f q` tend to `a`.
The potentials need not converge. They only have to be between `c q - k` and `c q + k` for constants
`c q` and a function `k` such that `exp k` is integrable. -/
theorem tendsto_integral_tilted_of_tendsto_const {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure α} [NeZero μ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → ℝ} {Y : ι → α → V} {k : α → ℝ} {c : ι → ℝ} {a : V} {C : ℝ}
    (hf : ∀ᶠ q in l, AEMeasurable (f q) μ) (hY : ∀ᶠ q in l, AEStronglyMeasurable (Y q) μ)
    (hk : Integrable (fun x => Real.exp (k x)) μ) (hfk : ∀ᶠ q in l, ∀ᵐ x ∂μ, |f q x - c q| ≤ k x)
    (hC : ∀ᶠ q in l, ∀ᵐ x ∂μ, ‖Y q x‖ ≤ C) (hYt : ∀ᵐ x ∂μ, Tendsto (fun q => Y q x) l (𝓝 a)) :
    Tendsto (fun q => ∫ x, Y q x ∂μ.tilted (f q)) l (𝓝 a) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun q => (∫ x, Real.exp (-k x) ∂μ)⁻¹ * ∫ x, Real.exp (k x) * ‖Y q x - a‖ ∂μ) ?_ ?_)
  · filter_upwards [hf, hY, hfk, hC] with q hf hY hfk hC
    exact norm_integral_tilted_sub_le hf hY hk hfk hC a
  rw [← mul_zero (∫ x, Real.exp (-k x) ∂μ)⁻¹, ← integral_zero α ℝ]
  refine (tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp (k x) * (C + ‖a‖))
    (F := fun q x => Real.exp (k x) * ‖Y q x - a‖)
    (hY.mono fun q hq => hk.aestronglyMeasurable.mul (hq.sub aestronglyMeasurable_const).norm)
    (hC.mono fun q hq => hq.mono fun x hx => ?_) (hk.mul_const (C + ‖a‖))
      (hYt.mono fun x hx => ?_)).const_mul _
  · rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hx _))
      (Real.exp_pos _).le
  · simpa using (hx.sub_const a).norm.const_mul (Real.exp (k x))

end MeasureTheory

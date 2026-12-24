/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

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

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBound

/-!
# Hölder bounds for pair-dominated replica averages

An environment-averaged Gibbs average over several replicas whose integrand is dominated by pair
terms `|f(σ)| (d(σ_i, σ_j) + ε)` at distinct replicas is bounded, through Hölder's inequality, by
the total weight of the pairs times `(𝔼⟨|f|^p⟩)^{1/p} (𝔼⟨d^q⟩)^{1/q} + ε 𝔼⟨|f|⟩`. Applied to the
cross-replica part of a second field derivative, this gives the bound used in Talagrand's
Lemma 5.3.2, Eq. (5.37).

## Main statements

* `MeasureTheory.abs_integral_integral_pi_tilted_le_of_pairs`: the bound for a general
  pair-dominated integrand.
* `MeasureTheory.abs_integral_fieldCrossTerm_tilted_le`: the bound for `fieldCrossTerm` when the
  observable and its field partials are dominated by `A |f|`, the one-replica speed is bounded and
  the kernel is dominated by a distance plus a constant.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace MeasureTheory

/-- **Hölder bound for a pair-dominated double average.** Let `T ω τ` be a jointly measurable
function of the environment and of replicas indexed by `ι`, dominated by a nonnegative
combination `∑_x w_x |f(τ ∘ e)| (d(τ_{i x}, τ_{j x}) + ε)` of pair terms at distinct replicas
`i x ≠ j x`, where `f` is a bounded observable of the replicas `e(R) ⊆ ι` (it may also depend on
the environment) and `d` a bounded nonnegative "distance". Then for conjugate exponents `p`, `q`,
`|𝔼 ⟨T⟩| ≤ (∑_x w_x) ((𝔼⟨|f|^p⟩)^{1/p} (𝔼⟨d^q⟩)^{1/q} + ε 𝔼⟨|f|⟩)`. -/
theorem abs_integral_integral_pi_tilted_le_of_pairs {α Ω R ι κ : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype R] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {e : R → ι} (he : Injective e) {f : Ω → (R → α) → ℝ}
    (hf : Measurable fun z : Ω × (R → α) => f z.1 z.2) {B : ℝ} (hfb : ∀ ω σ, |f ω σ| ≤ B)
    {d : α → α → ℝ} (hd : Measurable (uncurry d))
    (hd0 : ∀ a b, 0 ≤ d a b) {L : ℝ} (hdL : ∀ a b, d a b ≤ L) {ε : ℝ} (hε : 0 ≤ ε)
    {p q : ℝ} (hpq : p.HolderConjugate q) (s : Finset κ) {w : κ → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    {i j : κ → ι} (hij : ∀ x ∈ s, i x ≠ j x) {T : Ω → (ι → α) → ℝ}
    (hTb : ∀ ω τ, |T ω τ| ≤
      ∑ x ∈ s, w x * (|f ω (fun r => τ (e r))| * (d (τ (i x)) (τ (j x)) + ε))) :
    |∫ ω, ∫ τ, T ω τ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P| ≤
      (∑ x ∈ s, w x) *
        ((∫ ω, ∫ σ, |f ω σ| ^ p ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) ^ (1 / p) *
          (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
            ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) ∂P) ^ (1 / q) +
          ε * ∫ ω, ∫ σ, |f ω σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) := by
  set ν : Ω → Measure α := fun ω => μ.tilted (E ω) with hν
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H =
      (∫ ω, ∫ σ, |f ω σ| ^ p ∂(Measure.pi fun _ : R => ν ω) ∂P) ^ (1 / p) *
        (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q ∂(Measure.pi fun _ : Fin 2 => ν ω) ∂P) ^ (1 / q) +
        ε * ∫ ω, ∫ σ, |f ω σ| ∂(Measure.pi fun _ : R => ν ω) ∂P := ⟨_, rfl⟩
  rw [← hH]
  have hp := hpq.pos
  have hq := hpq.symm.pos
  -- the Hölder bound for one pair of distinct replicas
  have hfω (ω : Ω) : Measurable (f ω) :=
    hf.comp (f := fun σ : R → α => (ω, σ)) (measurable_const.prodMk measurable_id)
  have hFabs : Measurable fun z : Ω × (R → α) => |f z.1 z.2| :=
    continuous_abs.measurable.comp hf
  have hf₁ : Integrable (fun ω => ∫ σ, |f ω σ| ∂(Measure.pi fun _ : R => ν ω)) P :=
    integrable_integral_pi_tilted hE (G := fun ω σ => |f ω σ|) hFabs
      fun ω σ => by rw [abs_abs]; exact hfb ω σ
  have hfp_mem : ∀ᵐ ω ∂P, MemLp (f ω) (ENNReal.ofReal p) (Measure.pi fun _ : R => ν ω) :=
    ae_of_all _ fun ω => by
      exact MemLp.of_bound (hfω ω).aestronglyMeasurable B (ae_of_all _ fun σ => by
        simpa only [Real.norm_eq_abs] using hfb ω σ)
  have hfp_int : Integrable (fun ω => ∫ a, |f ω a| ^ p ∂(Measure.pi fun _ : R => ν ω)) P :=
    integrable_integral_pi_tilted hE (G := fun ω a => |f ω a| ^ p) (hFabs.pow_const p)
      fun ω a => by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hfb ω a) hp.le
  have hd2 : Measurable fun z : Ω × (Fin 2 → α) => d (z.2 0) (z.2 1) :=
    hd.comp (f := fun z : Ω × (Fin 2 → α) => (z.2 0, z.2 1))
      (((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd))
  have hdq_mem : ∀ᵐ ω ∂P, MemLp (fun τ : Fin 2 → α => d (τ 0) (τ 1)) (ENNReal.ofReal q)
      (Measure.pi fun _ : Fin 2 => ν ω) := ae_of_all _ fun ω => by
    exact MemLp.of_bound (hd2.comp (f := fun τ : Fin 2 → α => (ω, τ))
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable L (ae_of_all _ fun τ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hd0 _ _)]; exact hdL _ _)
  have hdq_int : Integrable (fun ω => ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
      ∂(Measure.pi fun _ : Fin 2 => ν ω)) P :=
    integrable_integral_pi_tilted hE (G := fun _ τ => d (τ 0) (τ 1) ^ q) (hd2.pow_const q)
      fun _ τ => by
        rw [abs_of_nonneg (Real.rpow_nonneg (hd0 _ _) _)]
        exact Real.rpow_le_rpow (hd0 _ _) (hdL _ _) hq.le
  have hpairm (a b : ι) : Measurable fun z : Ω × (ι → α) =>
      |f z.1 (fun r => z.2 (e r))| * (d (z.2 a) (z.2 b) + ε) :=
    (continuous_abs.measurable.comp (hf.comp (f := fun z : Ω × (ι → α) =>
      (z.1, fun r => z.2 (e r))) (measurable_fst.prodMk (measurable_pi_iff.2 fun r =>
      (measurable_pi_apply (e r)).comp measurable_snd)))).mul
      ((hd.comp (f := fun z : Ω × (ι → α) => (z.2 a, z.2 b))
        (((measurable_pi_apply a).comp measurable_snd).prodMk
          ((measurable_pi_apply b).comp measurable_snd))).add measurable_const)
  have hpairb (a b : ι) (ω : Ω) (τ : ι → α) :
      |(|f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε))| ≤ B * (L + ε) := by
    rw [abs_mul, abs_abs, abs_of_nonneg (add_nonneg (hd0 _ _) hε)]
    exact mul_le_mul (hfb _ _) (add_le_add (hdL _ _) le_rfl) (add_nonneg (hd0 _ _) hε)
      ((abs_nonneg _).trans (hfb ω fun r => τ (e r)))
  have hpair (a b : ι) (hab : a ≠ b) : ∫ ω, ∫ τ, |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε)
      ∂(Measure.pi fun _ : ι => ν ω) ∂P ≤ H := by
    have : Nonempty ι := ⟨a⟩
    have hmd_int : Integrable (fun ω => ∫ σ : ι → α,
        |f ω (fun r => σ (e r))| * d (σ a) (σ b) ∂(Measure.pi fun _ => ν ω)) P :=
      integrable_integral_pi_tilted hE
        (G := fun (ω : Ω) (σ : ι → α) => |f ω (fun r => σ (e r))| * d (σ a) (σ b))
        ((continuous_abs.measurable.comp
          (hf.comp (f := fun z : Ω × (ι → α) => (z.1, fun r => z.2 (e r)))
            (measurable_fst.prodMk (measurable_pi_iff.2 fun r =>
            (measurable_pi_apply (e r)).comp measurable_snd)))).mul
          (hd.comp (f := fun z : Ω × (ι → α) => (z.2 a, z.2 b))
            (((measurable_pi_apply a).comp measurable_snd).prodMk
              ((measurable_pi_apply b).comp measurable_snd)))) (M := B * L) fun ω σ => by
          rw [abs_mul, abs_abs, abs_of_nonneg (hd0 _ _)]
          exact mul_le_mul (hfb _ _) (hdL _ _) (hd0 _ _)
            ((abs_nonneg _).trans (hfb ω fun r => σ (e r)))
    have hsplit : ∀ ω, ∫ τ : ι → α, |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε)
          ∂(Measure.pi fun _ => ν ω) ≤
        (∫ τ : ι → α, |f ω (fun r => τ (e r))| * d (τ a) (τ b) ∂(Measure.pi fun _ => ν ω)) +
          ε * ∫ σ : R → α, |f ω σ| ∂(Measure.pi fun _ => ν ω) := fun ω => by
      rcases eq_zero_or_isProbabilityMeasure (ν ω) with h0 | _
      · simp only [h0, pi_const_zero_eq_zero, integral_zero_measure, zero_add]
        exact mul_nonneg hε (integral_nonneg fun _ => abs_nonneg _)
      · have h1 : Integrable (fun τ : ι → α => |f ω (fun r => τ (e r))| * d (τ a) (τ b))
            (Measure.pi fun _ => ν ω) :=
          integrable_of_measurable_bound (M := B * L)
            ((continuous_abs.measurable.comp ((hfω ω).comp (measurable_pi_iff.2 fun r =>
              measurable_pi_apply (e r)))).mul (hd.comp (f := fun τ : ι → α => (τ a, τ b))
              ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))) fun τ => by
            rw [abs_mul, abs_abs, abs_of_nonneg (hd0 _ _)]
            exact mul_le_mul (hfb _ _) (hdL _ _) (hd0 _ _)
              ((abs_nonneg _).trans (hfb ω fun r => τ (e r)))
        have h2 : Integrable (fun τ : ι → α => |f ω (fun r => τ (e r))| * ε)
            (Measure.pi fun _ => ν ω) :=
          integrable_of_measurable_bound (M := B * ε)
            ((continuous_abs.measurable.comp ((hfω ω).comp (measurable_pi_iff.2 fun r =>
              measurable_pi_apply (e r)))).mul measurable_const) fun τ => by
            rw [abs_mul, abs_abs, abs_of_nonneg hε]
            exact mul_le_mul_of_nonneg_right (hfb _ _) hε
        have hcomp : ∫ τ : ι → α, |f ω (fun r => τ (e r))| ∂(Measure.pi fun _ => ν ω) =
            ∫ σ : R → α, |f ω σ| ∂(Measure.pi fun _ => ν ω) :=
          integral_pi_comp_injective (ν ω) he (fun σ => |f ω σ|)
            (continuous_abs.measurable.comp (hfω ω)).aestronglyMeasurable
        simp_rw [mul_add]
        rw [integral_add h1 h2, integral_mul_const, hcomp, mul_comm _ ε]
    have hgo_ab : Integrable (fun ω => ∫ τ, |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε)
        ∂(Measure.pi fun _ : ι => ν ω)) P :=
      integrable_integral_pi_tilted hE (hpairm a b) (hpairb a b)
    have hh := integral_integral_pair_holder_prob P ν he hab (f := f) hd0 hpq hfp_mem
      hfp_int hdq_mem hdq_int
    rw [hH]
    calc ∫ ω, ∫ τ, |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε)
            ∂(Measure.pi fun _ : ι => ν ω) ∂P
        ≤ ∫ ω, ((∫ τ : ι → α, |f ω (fun r => τ (e r))| * d (τ a) (τ b)
            ∂(Measure.pi fun _ => ν ω)) +
            ε * ∫ σ : R → α, |f ω σ| ∂(Measure.pi fun _ => ν ω)) ∂P :=
          integral_mono hgo_ab (hmd_int.add (hf₁.const_mul ε)) hsplit
      _ = (∫ ω, ∫ τ : ι → α, |f ω (fun r => τ (e r))| * d (τ a) (τ b)
            ∂(Measure.pi fun _ => ν ω) ∂P) +
            ε * ∫ ω, ∫ σ : R → α, |f ω σ| ∂(Measure.pi fun _ => ν ω) ∂P := by
          rw [integral_add hmd_int (hf₁.const_mul ε), integral_const_mul]
      _ ≤ _ := add_le_add hh le_rfl
  -- integrability of the dominating terms
  have hgi (a b : ι) (ω : Ω) : Integrable (fun τ => |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε))
      (Measure.pi fun _ : ι => ν ω) := by
    exact integrable_of_measurable_bound ((hpairm a b).comp (f := fun τ : ι → α => (ω, τ))
      (measurable_const.prodMk measurable_id)) (hpairb a b ω)
  have hgo (a b : ι) : Integrable (fun ω => ∫ τ, |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε)
      ∂(Measure.pi fun _ : ι => ν ω)) P :=
    integrable_integral_pi_tilted hE (hpairm a b) (hpairb a b)
  have hinner (ω : Ω) : (∫ τ, ∑ x ∈ s, w x *
      (|f ω (fun r => τ (e r))| * (d (τ (i x)) (τ (j x)) + ε)) ∂(Measure.pi fun _ : ι => ν ω)) =
      ∑ x ∈ s, w x * ∫ τ, |f ω (fun r => τ (e r))| *
        (d (τ (i x)) (τ (j x)) + ε) ∂(Measure.pi fun _ : ι => ν ω) := by
    rw [integral_finsetSum _ fun x _ => (hgi _ _ ω).const_mul (w x)]
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
  have hSo : Integrable (fun ω => ∫ τ, ∑ x ∈ s, w x * (|f ω (fun r => τ (e r))| *
      (d (τ (i x)) (τ (j x)) + ε)) ∂(Measure.pi fun _ : ι => ν ω)) P :=
    (integrable_finsetSum s fun x _ => (hgo (i x) (j x)).const_mul (w x)).congr
      (ae_of_all _ fun ω => (hinner ω).symm)
  have hb : ∀ᵐ ω ∂P, ‖∫ τ, T ω τ ∂(Measure.pi fun _ : ι => ν ω)‖ ≤
      ∫ τ, ∑ x ∈ s, w x * (|f ω (fun r => τ (e r))| * (d (τ (i x)) (τ (j x)) + ε))
        ∂(Measure.pi fun _ : ι => ν ω) := ae_of_all _ fun ω =>
    norm_integral_le_of_norm_le (integrable_finsetSum s fun x _ => (hgi _ _ ω).const_mul (w x))
      (ae_of_all _ fun τ => by simpa only [Real.norm_eq_abs] using hTb ω τ)
  have h := norm_integral_le_of_norm_le hSo hb
  rw [Real.norm_eq_abs, integral_congr_ae (ae_of_all _ hinner),
    integral_finsetSum _ fun x _ => (hgo (i x) (j x)).const_mul (w x)] at h
  refine h.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hpair _ _ (hij x hx)) (hw x hx)

/-- The bound on one product of a field factor with a kernel value, for the pair terms of
`fieldCrossTerm` with two observed replicas. -/
private theorem abs_fieldCross_pair_le {A D κ a c x y z w v₁ v₂ u : ℝ} (hx : |x| ≤ A * a)
    (hy : |y| ≤ A * a) (hz : |z| ≤ A * a) (hw : |w| ≤ A * a) (hv₁ : |v₁| ≤ D) (hv₂ : |v₂| ≤ D)
    (hu : |u| ≤ κ * c) :
    |(x + y * v₁ + z * v₂ + w * v₁ * v₂) * u| ≤ A * (1 + D) ^ 2 * κ * (a * c) := by
  have hAa : 0 ≤ A * a := (abs_nonneg _).trans hx
  have hD : 0 ≤ D := (abs_nonneg _).trans hv₁
  have h1 : |y * v₁| ≤ A * a * D := by
    rw [abs_mul]; exact mul_le_mul hy hv₁ (abs_nonneg _) hAa
  have h2 : |z * v₂| ≤ A * a * D := by
    rw [abs_mul]; exact mul_le_mul hz hv₂ (abs_nonneg _) hAa
  have h3 : |w * v₁ * v₂| ≤ A * a * D * D := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hw hv₁ (abs_nonneg _) hAa) hv₂ (abs_nonneg _)
      (mul_nonneg hAa hD)
  have hs : |x + y * v₁ + z * v₂ + w * v₁ * v₂| ≤ A * a * (1 + D) ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hx h1)) h2)) h3)).trans_eq (by ring)
  rw [abs_mul]
  exact (mul_le_mul hs hu (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The bound on one product of a field factor with a kernel value, for the pair terms of
`fieldCrossTerm` with a fresh replica. -/
private theorem abs_fieldCross_fresh_le {A D κ a c y w v₁ v₀ u : ℝ} (hy : |y| ≤ A * a)
    (hw : |w| ≤ A * a) (hv₁ : |v₁| ≤ D) (hv₀ : |v₀| ≤ D) (hu : |u| ≤ κ * c) :
    |(y + w * v₁) * v₀ * u| ≤ A * (1 + D) ^ 2 * κ * (a * c) := by
  have hAa : 0 ≤ A * a := (abs_nonneg _).trans hy
  have hD : 0 ≤ D := (abs_nonneg _).trans hv₁
  have h1 : |y + w * v₁| ≤ A * a * (1 + D) := by
    have h : |w * v₁| ≤ A * a * D := by
      rw [abs_mul]; exact mul_le_mul hw hv₁ (abs_nonneg _) hAa
    exact ((abs_add_le _ _).trans (add_le_add hy h)).trans_eq (by ring)
  have h2 : |(y + w * v₁) * v₀| ≤ A * a * (1 + D) ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul h1 (hv₀.trans (le_add_of_nonneg_left zero_le_one : D ≤ 1 + D))
      (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [abs_mul]
  exact (mul_le_mul h2 hu (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The bound on the pair terms of `fieldCrossTerm` with one observed and one fresh replica, in
both orders. -/
private theorem abs_fieldCross_fresh_sub_le {A D κ a c₁ c₂ n y w v₁ v₀ u₁ u₂ : ℝ} (hn : 0 ≤ n)
    (hy : |y| ≤ A * a) (hw : |w| ≤ A * a) (hv₁ : |v₁| ≤ D) (hv₀ : |v₀| ≤ D)
    (hu₁ : |u₁| ≤ κ * c₁) (hu₂ : |u₂| ≤ κ * c₂) :
    |(y + w * v₁) * v₀ * (u₁ - n * u₂)| ≤
      A * (1 + D) ^ 2 * κ * (a * c₁) + A * (1 + D) ^ 2 * κ * n * (a * c₂) := by
  rw [mul_sub, show (y + w * v₁) * v₀ * (n * u₂) = n * ((y + w * v₁) * v₀ * u₂) by ring]
  refine (abs_sub _ _).trans (add_le_add (abs_fieldCross_fresh_le hy hw hv₁ hv₀ hu₁) ?_)
  rw [abs_mul, abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (abs_fieldCross_fresh_le hy hw hv₁ hv₀ hu₂) hn).trans_eq
    (by ring)

/-- The bound on the doubly fresh pair term of `fieldCrossTerm`. -/
private theorem abs_fieldCross_two_fresh_le {A D κ a c w v₁ v₀ u : ℝ} (hw : |w| ≤ A * a)
    (hv₁ : |v₁| ≤ D) (hv₀ : |v₀| ≤ D) (hu : |u| ≤ κ * c) :
    |w * v₁ * v₀ * u| ≤ A * (1 + D) ^ 2 * κ * (a * c) := by
  have h := abs_fieldCross_fresh_le (y := 0) (abs_zero.trans_le ((abs_nonneg _).trans hw)) hw hv₁
    hv₀ hu
  rwa [zero_add] at h

/-- **Hölder bound for the cross-replica field term.** Let the observable `F`, its field partials
`F' r` and second partials `F'' r r'` be dominated by `A |f|` for a bounded observable `f`
(which may depend on the environment), let the
one-replica speed satisfy `|v₁| ≤ D₁`, and let the kernel satisfy `|U| ≤ κ (d + ε)` for a bounded
nonnegative "distance" `d`. Then for conjugate exponents `p`, `q`,
`|𝔼 fieldCrossTerm| ≤ 2n(2n+1) A (1 + D₁)² κ ((𝔼⟨|f|^p⟩)^{1/p} (𝔼⟨d^q⟩)^{1/q} + ε 𝔼⟨|f|⟩)`,
where `n` is the number of replicas and `d` is averaged over two replicas. -/
theorem abs_integral_fieldCrossTerm_tilted_le {α Ω R : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → (R → α) → ℝ} (hf : Measurable fun z : Ω × (R → α) => f z.1 z.2) {B : ℝ}
    (hfb : ∀ ω σ, |f ω σ| ≤ B)
    {F : Ω → (R → α) → ℝ} {F' : Ω → R → (R → α) → ℝ} {F'' : Ω → R → R → (R → α) → ℝ}
    {v₁ : Ω → α → ℝ} {U : Ω → α → α → ℝ} {A D₁ κ : ℝ} (hA : 0 ≤ A)
    (hF : ∀ ω σ, |F ω σ| ≤ A * |f ω σ|) (hF' : ∀ ω r σ, |F' ω r σ| ≤ A * |f ω σ|)
    (hF'' : ∀ ω r r' σ, |F'' ω r r' σ| ≤ A * |f ω σ|) (hv₁ : ∀ ω a, |v₁ ω a| ≤ D₁)
    {d : α → α → ℝ} (hd : Measurable (uncurry d)) (hd0 : ∀ a b, 0 ≤ d a b) {L : ℝ}
    (hdL : ∀ a b, d a b ≤ L) {ε : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hU : ∀ ω a b, |U ω a b| ≤ κ * (d a b + ε)) {p q : ℝ} (hpq : p.HolderConjugate q) :
    |∫ ω, fieldCrossTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω) (U ω) ∂P| ≤
      2 * (Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) + 1) * (A * (1 + D₁) ^ 2 * κ) *
        ((∫ ω, ∫ σ, |f ω σ| ^ p ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) ^ (1 / p) *
          (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
            ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) ∂P) ^ (1 / q) +
          ε * ∫ ω, ∫ σ, |f ω σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card R := ⟨_, rfl⟩
  rw [← hn]
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A * (1 + D₁) ^ 2 * κ := ⟨_, rfl⟩
  rw [← hK]
  have hK0 : 0 ≤ K := hK ▸ by positivity
  let ss : R → Option (Option R) := fun r => some (some r)
  let sn : Option (Option R) := some none
  let s : Finset ((Σ _ : R, R) ⊕ ((R ⊕ R) ⊕ (R ⊕ Unit))) :=
    (univ.sigma fun r => univ.erase r).disjSum ((univ.disjSum univ).disjSum (univ.disjSum univ))
  let w : ((Σ _ : R, R) ⊕ ((R ⊕ R) ⊕ (R ⊕ Unit))) → ℝ :=
    Sum.elim (fun _ => K) (Sum.elim (Sum.elim (fun _ => K) (fun _ => K * n))
      (Sum.elim (fun _ => K * (n + 1)) (fun _ => K * (n * (n + 1)))))
  let i : ((Σ _ : R, R) ⊕ ((R ⊕ R) ⊕ (R ⊕ Unit))) → Option (Option R) :=
    Sum.elim (fun x => ss x.2) (Sum.elim (Sum.elim (fun _ => sn) ss)
      (Sum.elim (fun _ => none) (fun _ => none)))
  let j : ((Σ _ : R, R) ⊕ ((R ⊕ R) ⊕ (R ⊕ Unit))) → Option (Option R) :=
    Sum.elim (fun x => ss x.1) (Sum.elim (Sum.elim ss (fun _ => sn))
      (Sum.elim ss (fun _ => sn)))
  have hw : ∀ x ∈ s, 0 ≤ w x := by
    rintro ((x | ((x | x) | (x | x)))) - <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;>
      positivity
  have hij : ∀ x ∈ s, i x ≠ j x := by
    rintro (⟨r, r'⟩ | ((x | x) | (x | x))) hx
    · simpa [i, j, ss, s] using hx
    all_goals simp [i, j, ss, sn]
  have hsum : ∑ x ∈ s, w x = 2 * n * (2 * n + 1) * K := by
    have hc : ((#(univ.sigma fun r : R => univ.erase r) : ℕ) : ℝ) = n * (n - 1) := by
      have he (r : R) : ((#(univ.erase r) : ℕ) : ℝ) = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r),
          Nat.cast_sub (Finset.card_pos.2 ⟨r, Finset.mem_univ r⟩), Finset.card_univ, ← hn,
          Nat.cast_one]
      rw [Finset.card_sigma, Nat.cast_sum]
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
    simp only [s, w, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_unit, nsmul_eq_mul, hc, ← hn, Nat.cast_one]
    ring
  simp only [fieldCrossTerm]
  rw [← hn, ← hsum]
  refine abs_integral_integral_pi_tilted_le_of_pairs hE (e := ss)
    ((Option.some_injective _).comp (Option.some_injective R)) hf hfb hd hd0 hdL hε hpq s hw hij
    fun ω τ => ?_
  simp only [s, w, i, j, Finset.sum_disjSum, Finset.sum_sigma, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  have h1 := (Finset.abs_sum_le_sum_abs _ (univ : Finset R)).trans (Finset.sum_le_sum fun r _ =>
    (Finset.abs_sum_le_sum_abs _ (univ.erase r)).trans (Finset.sum_le_sum fun r' _ =>
      hK ▸ abs_fieldCross_pair_le (hF'' ω r r' fun j => τ (ss j)) (hF' ω r' fun j => τ (ss j))
        (hF' ω r fun j => τ (ss j)) (hF ω fun j => τ (ss j)) (hv₁ ω (τ (ss r)))
        (hv₁ ω (τ (ss r'))) (hU ω (τ (ss r')) (τ (ss r)))))
  have h2 := (Finset.abs_sum_le_sum_abs _ (univ : Finset R)).trans ((Finset.sum_le_sum fun r _ =>
    hK ▸ abs_fieldCross_fresh_sub_le hn0 (hF' ω r fun j => τ (ss j)) (hF ω fun j => τ (ss j))
      (hv₁ ω (τ (ss r))) (hv₁ ω (τ sn)) (hU ω (τ sn) (τ (ss r)))
      (hU ω (τ (ss r)) (τ sn))).trans_eq Finset.sum_add_distrib)
  have h3 : |(n + 1) * ∑ r, (F' ω r (fun j => τ (ss j)) + F ω (fun j => τ (ss j)) *
      v₁ ω (τ (ss r))) * v₁ ω (τ none) * U ω (τ none) (τ (ss r))| ≤
      ∑ r, K * (n + 1) * (|f ω fun j => τ (ss j)| * (d (τ none) (τ (ss r)) + ε)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    exact (mul_le_mul_of_nonneg_left (hK ▸ abs_fieldCross_fresh_le (hF' ω r fun j => τ (ss j))
      (hF ω fun j => τ (ss j)) (hv₁ ω (τ (ss r))) (hv₁ ω (τ none))
      (hU ω (τ none) (τ (ss r)))) (by positivity)).trans_eq (by ring)
  have h4 : |n * (n + 1) * (F ω (fun j => τ (ss j)) * v₁ ω (τ sn) * v₁ ω (τ none) *
      U ω (τ none) (τ sn))| ≤
      K * (n * (n + 1)) * (|f ω fun j => τ (ss j)| * (d (τ none) (τ sn) + ε)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hK ▸ abs_fieldCross_two_fresh_le (hF ω fun j => τ (ss j))
      (hv₁ ω (τ sn)) (hv₁ ω (τ none)) (hU ω (τ none) (τ sn))) (by positivity)).trans_eq
      (by ring)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)).trans_eq (by ring)

end MeasureTheory

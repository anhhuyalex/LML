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

* `MeasureTheory.integral_integral_pi_tilted_abs_mul_add_le`: the bound for one pair term.
* `MeasureTheory.abs_integral_integral_pi_tilted_le_of_pairs`: the bound for a general
  pair-dominated integrand.
* `MeasureTheory.abs_integral_replicaPairAverage_tilted_mul_le`: the bound for
  `replicaPairAverage`, for a kernel dominated by a distance plus a constant.
* `MeasureTheory.abs_integral_fieldCrossTerm_tilted_le`: the bound for `fieldCrossTerm` when the
  observable and its field partials are dominated by `A |f|`, the one-replica speed is bounded and
  the kernel is dominated by a distance plus a constant.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace MeasureTheory

/-- A bounded jointly measurable observable of the environment and of the replicas is integrable
over the replicas, and its Gibbs average is integrable over the environment. -/
private theorem integrable_and_integrable_integral_pi_tilted {α Ω ι : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {P : Measure Ω} [IsFiniteMeasure P]
    {G : Ω → (ι → α) → ℝ} (hG : Measurable fun z : Ω × (ι → α) => G z.1 z.2) {M : ℝ}
    (hGb : ∀ ω τ, |G ω τ| ≤ M) :
    (∀ ω, Integrable (G ω) (Measure.pi fun _ : ι => μ.tilted (E ω))) ∧
      Integrable (fun ω => ∫ τ, G ω τ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P :=
  ⟨fun ω => integrable_of_measurable_bound (hG.comp measurable_prodMk_left) (hGb ω),
    integrable_integral_pi_tilted hE hG hGb⟩

/-- **Hölder bound for one pair of replicas.** For a bounded observable `f` of the replicas
`e(R) ⊆ ι`, which may depend on the environment, a bounded nonnegative "distance" `d` of two
distinct replicas `a ≠ b`, a constant `ε ≥ 0` and conjugate exponents `p`, `q`,
`𝔼 ⟨|f| (d(τ_a, τ_b) + ε)⟩ ≤ (𝔼⟨|f|^p⟩)^{1/p} (𝔼⟨d^q⟩)^{1/q} + ε 𝔼⟨|f|⟩`. -/
theorem integral_integral_pi_tilted_abs_mul_add_le {α Ω R ι : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype R] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {e : R → ι} (he : Injective e) {f : Ω → (R → α) → ℝ}
    (hf : Measurable fun z : Ω × (R → α) => f z.1 z.2) {B : ℝ} (hfb : ∀ ω σ, |f ω σ| ≤ B)
    {d : α → α → ℝ} (hd : Measurable (uncurry d))
    (hd0 : ∀ a b, 0 ≤ d a b) {L : ℝ} (hdL : ∀ a b, d a b ≤ L) {ε : ℝ} (hε : 0 ≤ ε)
    {p q : ℝ} (hpq : p.HolderConjugate q) {a b : ι} (hab : a ≠ b) :
    ∫ ω, ∫ τ, |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε)
        ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P ≤
      (∫ ω, ∫ σ, |f ω σ| ^ p ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) ^ (1 / p) *
        (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
          ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) ∂P) ^ (1 / q) +
        ε * ∫ ω, ∫ σ, |f ω σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  have hfabs : Measurable fun z : Ω × (R → α) => |f z.1 z.2| := hf.norm
  have hfe : Measurable fun z : Ω × (ι → α) => |f z.1 (fun r => z.2 (e r))| :=
    hfabs.comp (by fun_prop : Measurable fun z : Ω × (ι → α) => (z.1, fun r => z.2 (e r)))
  have hdm : Measurable fun z : Ω × (ι → α) => d (z.2 a) (z.2 b) :=
    hd.comp (by fun_prop : Measurable fun z : Ω × (ι → α) => (z.2 a, z.2 b))
  have hd2 : Measurable fun z : Ω × (Fin 2 → α) => d (z.2 0) (z.2 1) :=
    hd.comp (by fun_prop : Measurable fun z : Ω × (Fin 2 → α) => (z.2 0, z.2 1))
  -- the Hölder bound for the product with `d`
  obtain ⟨hfp, hfpi⟩ := integrable_and_integrable_integral_pi_tilted (P := P) (μ := μ) hE
    (G := fun ω (σ : R → α) => |f ω σ| ^ p) (hfabs.pow_const p) (M := B ^ p) fun ω σ => by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hfb ω σ) hpq.pos.le
  obtain ⟨hdq, hdqi⟩ := integrable_and_integrable_integral_pi_tilted (P := P) (μ := μ) hE
    (G := fun _ (τ : Fin 2 → α) => d (τ 0) (τ 1) ^ q) (hd2.pow_const q) (M := L ^ q)
    fun _ τ => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hd0 _ _) _)]
      exact Real.rpow_le_rpow (hd0 _ _) (hdL _ _) hpq.symm.pos.le
  have hholder := integral_integral_pair_holder_prob P (fun ω => μ.tilted (E ω)) he hab (f := f)
    hd0 hpq (ae_of_all _ fun ω => MemLp.of_bound
      (hf.comp measurable_prodMk_left).aestronglyMeasurable B (ae_of_all _ (hfb ω))) hfpi
    (ae_of_all _ fun ω => MemLp.of_bound
      (hd2.comp (measurable_prodMk_left (x := ω))).aestronglyMeasurable L
        (ae_of_all _ fun τ => (Real.norm_of_nonneg (hd0 _ _)).trans_le (hdL _ _))) hdqi
  -- the integrand is the sum of the product with `d` and of the product with `ε`
  obtain ⟨h1, h1i⟩ := integrable_and_integrable_integral_pi_tilted (P := P) (μ := μ) hE
    (G := fun ω (τ : ι → α) => |f ω (fun r => τ (e r))| * d (τ a) (τ b)) (hfe.mul hdm)
    (M := B * L) fun ω τ => abs_mul_le_mul_of_abs_le ((abs_abs _).trans_le (hfb _ _))
      ((abs_of_nonneg (hd0 _ _)).trans_le (hdL _ _))
  obtain ⟨h2, h2i⟩ := integrable_and_integrable_integral_pi_tilted (P := P) (μ := μ) hE
    (G := fun ω (τ : ι → α) => |f ω (fun r => τ (e r))|) hfe
    (M := B) fun ω τ => (abs_abs _).trans_le (hfb _ _)
  have hsplit (ω : Ω) : ∫ τ : ι → α, |f ω (fun r => τ (e r))| * (d (τ a) (τ b) + ε)
        ∂(Measure.pi fun _ => μ.tilted (E ω)) =
      (∫ τ : ι → α, |f ω (fun r => τ (e r))| * d (τ a) (τ b)
        ∂(Measure.pi fun _ => μ.tilted (E ω))) +
        (∫ τ : ι → α, |f ω (fun r => τ (e r))| ∂(Measure.pi fun _ => μ.tilted (E ω))) * ε := by
    simp only [mul_add]
    rw [integral_add (h1 ω) ((h2 ω).mul_const ε), integral_mul_const]
  simp only [hsplit]
  rw [integral_add h1i (h2i.mul_const ε), integral_mul_const, mul_comm _ ε]
  refine add_le_add hholder (mul_le_mul_of_nonneg_left (integral_mono h2i
    (integrable_and_integrable_integral_pi_tilted (μ := μ) hE hfabs (M := B) fun ω σ =>
      (abs_abs _).trans_le (hfb _ _)).2 fun ω => ?_) hε)
  -- the additional replicas integrate out
  rcases eq_zero_or_isProbabilityMeasure (μ.tilted (E ω)) with h0 | _
  · have : Nonempty ι := ⟨a⟩
    simp only [h0, pi_const_zero_eq_zero, integral_zero_measure]
    exact integral_nonneg fun _ => abs_nonneg _
  · exact (integral_pi_comp_injective _ he (fun σ => |f ω σ|)
      (hfabs.comp measurable_prodMk_left).aestronglyMeasurable).le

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
  have hG (x : κ) := integrable_and_integrable_integral_pi_tilted (P := P) (μ := μ) hE
    (G := fun ω (τ : ι → α) => |f ω (fun r => τ (e r))| * (d (τ (i x)) (τ (j x)) + ε))
    ((hf.comp (by fun_prop : Measurable fun z : Ω × (ι → α) =>
      (z.1, fun r => z.2 (e r)))).norm.mul ((hd.comp (by fun_prop :
        Measurable fun z : Ω × (ι → α) => (z.2 (i x), z.2 (j x)))).add_const ε))
    (M := B * (L + ε)) fun ω τ => abs_mul_le_mul_of_abs_le ((abs_abs _).trans_le (hfb _ _))
      ((abs_of_nonneg (add_nonneg (hd0 _ _) hε)).trans_le (add_le_add (hdL _ _) le_rfl))
  have hsum (ω : Ω) : (∫ τ, ∑ x ∈ s, w x * (|f ω (fun r => τ (e r))| *
        (d (τ (i x)) (τ (j x)) + ε)) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) =
      ∑ x ∈ s, w x * ∫ τ, |f ω (fun r => τ (e r))| * (d (τ (i x)) (τ (j x)) + ε)
        ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) := by
    rw [integral_finsetSum _ fun x _ => ((hG x).1 ω).const_mul (w x)]
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
  have h := norm_integral_le_of_norm_le
    (integrable_finsetSum s fun x _ => (hG x).2.const_mul (w x)) (ae_of_all P fun ω =>
      (norm_integral_le_of_norm_le (f := T ω)
        (integrable_finsetSum s fun x _ => ((hG x).1 ω).const_mul (w x))
          (ae_of_all _ (hTb ω))).trans_eq (hsum ω))
  rw [integral_finsetSum _ fun x _ => (hG x).2.const_mul (w x)] at h
  refine h.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_integral_pi_tilted_abs_mul_add_le hE he hf hfb hd hd0
    hdL hε hpq (hij x hx)) (hw x hx)

/-- **Hölder bound for an environment-averaged pair average.** Let the kernel be
`C a b * W ω a b` with `|W| ≤ K` and `|C a b| ≤ d a b + ε` for a bounded nonnegative "distance"
`d`. For a bounded observable `F` of the replicas and conjugate exponents `p`, `q`,
`|𝔼 ⟨F · pd(C W)⟩| ≤ 2 n² K ((𝔼⟨|F|^p⟩)^{1/p} (𝔼⟨d^q⟩)^{1/q} + ε 𝔼⟨|F|⟩)`, where `d` is
averaged over two replicas. -/
theorem abs_integral_replicaPairAverage_tilted_mul_le {α Ω R : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype R] [LinearOrder R] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {F : (R → α) → ℝ} (hF : Measurable F) {B : ℝ} (hFb : ∀ σ, |F σ| ≤ B)
    {C : α → α → ℝ} (hC : Measurable (Function.uncurry C)) {W : Ω → α → α → ℝ}
    (hW : Measurable fun p : Ω × (α × α) => W p.1 p.2.1 p.2.2) {K : ℝ}
    (hWb : ∀ ω a b, |W ω a b| ≤ K) {d : α → α → ℝ} (hd : Measurable (Function.uncurry d))
    (hd0 : ∀ a b, 0 ≤ d a b) {L : ℝ} (hdL : ∀ a b, d a b ≤ L) {ε : ℝ} (hε : 0 ≤ ε)
    (hCd : ∀ a b, |C a b| ≤ d a b + ε) (hK : 0 ≤ K) {p q : ℝ} (hpq : p.HolderConjugate q) :
    |∫ ω, replicaPairAverage (μ.tilted (E ω)) F (fun a b => C a b * W ω a b) ∂P| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * K *
        ((∫ ω, ∫ σ, |F σ| ^ p ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) ^ (1 / p) *
          (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
            ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) ∂P) ^ (1 / q) +
          ε * ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) := by
  have hpair (i j : Option (Option R)) :
      Measurable fun z : Ω × (Option (Option R) → α) => (z.2 i, z.2 j) := by fun_prop
  have hi (i j : Option (Option R)) :=
    integrable_and_integrable_integral_pi_tilted (P := P) (μ := μ) hE
      (G := fun ω (τ : Option (Option R) → α) =>
        F (fun r => τ (some (some r))) * (C (τ i) (τ j) * W ω (τ i) (τ j)))
      ((hF.comp (by fun_prop : Measurable fun z : Ω × (Option (Option R) → α) =>
        fun r => z.2 (some (some r)))).mul ((hC.comp (hpair i j)).mul
          (hW.comp (measurable_fst.prodMk (hpair i j)))))
      (M := B * ((L + ε) * K)) fun ω τ => abs_mul_le_mul_of_abs_le (hFb _)
        (abs_mul_le_mul_of_abs_le ((hCd _ _).trans (add_le_add (hdL _ _) le_rfl)) (hWb _ _ _))
  have h := integral_replicaPairAverage_eq_combination P (fun ω => μ.tilted (E ω)) F
    (fun ω a b => C a b * W ω a b) (fun i j => (hi i j).1) fun i j => (hi i j).2
  dsimp only at h
  rw [h]
  refine (abs_replicaPairCombination_scalar_le
    (fun i j => ∫ ω, ∫ τ, F (fun r => τ (some (some r))) * (C (τ i) (τ j) * W ω (τ i) (τ j))
      ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P) fun i j hij =>
    abs_integral_integral_pi_tilted_le_of_pairs (μ := μ) (P := P) hE
      ((Option.some_injective (Option R)).comp (Option.some_injective R)) (f := fun _ => F)
      (hF.comp measurable_snd) (fun _ => hFb) hd hd0 hdL hε hpq {()} (w := fun _ => K)
      (fun _ _ => hK) (i := fun _ => i) (j := fun _ => j) (fun _ _ => hij) fun ω τ => ?_).trans_eq
    (by rw [Finset.sum_singleton, ← mul_assoc])
  rw [Finset.sum_singleton, mul_left_comm K, mul_comm K, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_mul_le_mul_of_abs_le (hCd _ _) (hWb _ _ _)) (abs_nonneg _)

/-- The bound on one product of a field factor with a kernel value, for the pair terms of
`fieldCrossTerm` with two observed replicas. -/
private theorem abs_fieldCross_pair_le {A D κ a c x y z w v₁ v₂ u : ℝ} (hx : |x| ≤ A * a)
    (hy : |y| ≤ A * a) (hz : |z| ≤ A * a) (hw : |w| ≤ A * a) (hv₁ : |v₁| ≤ D) (hv₂ : |v₂| ≤ D)
    (hu : |u| ≤ κ * c) :
    |(x + y * v₁ + z * v₂ + w * v₁ * v₂) * u| ≤ A * (1 + D) ^ 2 * κ * (a * c) := by
  have hAa : 0 ≤ A * a := (abs_nonneg _).trans hx
  have hD : 0 ≤ D := (abs_nonneg _).trans hv₁
  have h1 : |y * v₁| ≤ A * a * D :=
    abs_mul_le_mul_of_abs_le hy hv₁
  have h2 : |z * v₂| ≤ A * a * D :=
    abs_mul_le_mul_of_abs_le hz hv₂
  have h3 : |w * v₁ * v₂| ≤ A * a * D * D := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hw hv₁ (abs_nonneg _) hAa) hv₂ (abs_nonneg _)
      (mul_nonneg hAa hD)
  have hs : |x + y * v₁ + z * v₂ + w * v₁ * v₂| ≤ A * a * (1 + D) ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hx h1)) h2)) h3)).trans_eq (by ring)
  exact (abs_mul_le_mul_of_abs_le hs hu).trans_eq (by ring)

/-- The bound on one product of a field factor with a kernel value, for the pair terms of
`fieldCrossTerm` with a fresh replica. -/
private theorem abs_fieldCross_fresh_le {A D κ a c y w v₁ v₀ u : ℝ} (hy : |y| ≤ A * a)
    (hw : |w| ≤ A * a) (hv₁ : |v₁| ≤ D) (hv₀ : |v₀| ≤ D) (hu : |u| ≤ κ * c) :
    |(y + w * v₁) * v₀ * u| ≤ A * (1 + D) ^ 2 * κ * (a * c) := by
  have hAa : 0 ≤ A * a := (abs_nonneg _).trans hy
  have hD : 0 ≤ D := (abs_nonneg _).trans hv₁
  have h1 : |y + w * v₁| ≤ A * a * (1 + D) := by
    have h : |w * v₁| ≤ A * a * D :=
      abs_mul_le_mul_of_abs_le hw hv₁
    exact ((abs_add_le _ _).trans (add_le_add hy h)).trans_eq (by ring)
  have h2 : |(y + w * v₁) * v₀| ≤ A * a * (1 + D) ^ 2 :=
    (abs_mul_le_mul_of_abs_le h1
      (hv₀.trans (le_add_of_nonneg_left zero_le_one : D ≤ 1 + D))).trans_eq
      (by ring)
  exact (abs_mul_le_mul_of_abs_le h2 hu).trans_eq (by ring)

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

/-- The number of ordered pairs of two different replicas. -/
private theorem cast_card_sigma_erase (R : Type*) [Fintype R] [DecidableEq R] :
    ((#(univ.sigma fun r : R => univ.erase r) : ℕ) : ℝ) =
      Fintype.card R * ((Fintype.card R : ℝ) - 1) := by
  have h (r : R) : ((#(univ.erase r) : ℕ) : ℝ) = (Fintype.card R : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Nat.cast_pred (Fintype.card_pos_iff.2 ⟨r⟩)]
  simp only [Finset.card_sigma, Nat.cast_sum, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The pointwise bound on the integrand of `fieldCrossTerm`: the terms with zero, one and two
fresh replicas, for factors `x`, `y`, `z` at most `A a`, speeds `v` at most `D` and a kernel `u`
at most `κ c`. -/
private theorem abs_fieldCross_sum_le {R : Type*} [Fintype R] [DecidableEq R] {A D κ a n x : ℝ}
    {y : R → ℝ} {z : R → R → ℝ} {v : Option (Option R) → ℝ}
    {u c : Option (Option R) → Option (Option R) → ℝ} (hn : 0 ≤ n) (hx : |x| ≤ A * a)
    (hy : ∀ r, |y r| ≤ A * a) (hz : ∀ r r', |z r r'| ≤ A * a) (hv : ∀ i, |v i| ≤ D)
    (hu : ∀ i j, |u i j| ≤ κ * c i j) :
    |(∑ r, ∑ r' ∈ univ.erase r, (z r r' + y r' * v (some (some r)) + y r * v (some (some r')) +
          x * v (some (some r)) * v (some (some r'))) * u (some (some r')) (some (some r))) +
        (∑ r, (y r + x * v (some (some r))) * v (some none) *
          (u (some none) (some (some r)) - n * u (some (some r)) (some none))) -
        (n + 1) * (∑ r, (y r + x * v (some (some r))) * v none * u none (some (some r))) +
        n * (n + 1) * (x * v (some none) * v none * u none (some none))| ≤
      (∑ r, ∑ r' ∈ univ.erase r,
          A * (1 + D) ^ 2 * κ * (a * c (some (some r')) (some (some r)))) +
        ((∑ r, A * (1 + D) ^ 2 * κ * (a * c (some none) (some (some r)))) +
          ∑ r, A * (1 + D) ^ 2 * κ * n * (a * c (some (some r)) (some none))) +
        (∑ r, A * (1 + D) ^ 2 * κ * (n + 1) * (a * c none (some (some r)))) +
        A * (1 + D) ^ 2 * κ * (n * (n + 1)) * (a * c none (some none)) := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · exact Finset.abs_sum_le_sum_of_abs_le _ fun r _ => Finset.abs_sum_le_sum_of_abs_le _
      fun r' _ => abs_fieldCross_pair_le (hz r r') (hy r') (hy r) hx (hv _) (hv _) (hu _ _)
  · exact (Finset.abs_sum_le_sum_of_abs_le _ fun r _ => abs_fieldCross_fresh_sub_le hn (hy r) hx
      (hv _) (hv _) (hu _ _) (hu _ _)).trans_eq Finset.sum_add_distrib
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_of_abs_le _ fun r _ =>
      abs_fieldCross_fresh_le (hy r) hx (hv _) (hv _) (hu _ _)) (by positivity)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_fieldCross_two_fresh_le hx (hv _) (hv _) (hu _ _))
      (by positivity)).trans_eq (by ring)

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
    simp only [s, w, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_unit, nsmul_eq_mul, cast_card_sigma_erase, ← hn, Nat.cast_one]
    ring
  simp only [fieldCrossTerm]
  rw [← hsum]
  refine abs_integral_integral_pi_tilted_le_of_pairs hE (e := ss)
    ((Option.some_injective _).comp (Option.some_injective R)) hf hfb hd hd0 hdL hε hpq s hw hij
    fun ω τ => ?_
  refine (abs_fieldCross_sum_le (v := fun i => v₁ ω (τ i)) (u := fun i j => U ω (τ i) (τ j))
    (c := fun i j => d (τ i) (τ j) + ε) (Nat.cast_nonneg _) (hF ω _) (fun r => hF' ω r _)
    (fun r r' => hF'' ω r r' _) (fun i => hv₁ ω _) fun i j => hU ω _ _).trans_eq ?_
  simp only [s, w, i, j, ss, sn, Finset.sum_disjSum, Finset.sum_sigma, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton, ← hn, ← hK]
  ring

end MeasureTheory

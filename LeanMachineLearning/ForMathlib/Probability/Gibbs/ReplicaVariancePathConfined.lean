/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariancePathConfined
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedPair

/-!
# The derivative of a quenched replica average in the variances, for confined energies

`ProbabilityTheory.hasDerivAt_integral_log_integral_exp_of_gaussianCoord_of_confining` is the
derivative of a mean log-partition function when the energy depends on a parameter through the
coefficients of independent standard Gaussian coordinates. This file proves the same formula for the
average `𝔼 ⟨F⟩` of an observable `F` of finitely many replicas. The energy is confined
quadratically, with constants that are proportional to a size `S ≥ 1` of the disorder, and `F` has
polynomial growth.

## Main results

* `MeasureTheory.exists_abs_replicaDiff_tilted_le_mul_pow` and
  `MeasureTheory.exists_abs_replicaPairAverage_tilted_le_mul_pow`: replica differences and averages
  over two fresh replicas are bounded by powers of the size of the disorder.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_replicaDiff_tilted_of_confining`: integration
  by parts for a replica difference.
* `ProbabilityTheory.hasDerivAt_integral_integral_pi_tilted_of_gaussianCoord_of_confining`: the
  derivative of `𝔼 ⟨F⟩`.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype R]

namespace MeasureTheory

/-- If the energy is at most `C S ‖x‖ - κ ‖x‖²` and at least `-C S` on the unit ball, with `S ≥ 1`,
then the replica difference of `F` and an observable of size `L (1 + ‖x‖) ^ n` is at most `L` times
a power of `S`. -/
theorem exists_abs_replicaDiff_tilted_le_mul_pow (μ : Measure E) [μ.IsAddHaarMeasure] {κ C : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) {F : (R → E) → ℝ} {A : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ A * ∏ i, (1 + ‖σ i‖) ^ m) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e : E → ℝ, Measurable e → ∀ S : ℝ, 1 ≤ S →
      (∀ x, e x ≤ C * S * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -(C * S) ≤ e x) →
      ∀ (φ : E → ℝ) (L : ℝ), (∀ x, |φ x| ≤ L * (1 + ‖x‖) ^ n) →
        |replicaDiff (μ.tilted e) F φ| ≤ K * L * S ^ ((m + n) * (Fintype.card R + 1)) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hFb 0))
    (Finset.prod_pos fun _ _ => by positivity)
  obtain ⟨K, hK, h⟩ :=
    ProbabilityTheory.exists_integral_one_add_norm_pow_tilted_le_mul_pow μ hκ hC (m + n)
  refine ⟨2 * Fintype.card R * (A * K ^ (Fintype.card R + 1)), by positivity,
    fun e he S hS h1 h2 φ L hφ => ?_⟩
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hφ 0)) (by positivity)
  have h3 := pow_le_pow_left₀ (integral_nonneg fun _ => by positivity) (h e he S hS h1 h2)
    (Fintype.card R + 1)
  rw [mul_pow, ← pow_mul] at h3
  exact ((abs_replicaDiff_le_of_confining hκ he (A := 0) (fun x => by
    simpa only [zero_add] using h1 x) hFb hφ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg hA hL)) (by positivity))).trans_eq (by ring)

/-- The same bound for the average over two fresh replicas. -/
theorem exists_abs_replicaPairAverage_tilted_le_mul_pow [LinearOrder R] (μ : Measure E)
    [μ.IsAddHaarMeasure] {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) {F : (R → E) → ℝ} {A : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ A * ∏ i, (1 + ‖σ i‖) ^ m) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e : E → ℝ, Measurable e → ∀ S : ℝ, 1 ≤ S →
      (∀ x, e x ≤ C * S * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -(C * S) ≤ e x) →
      ∀ (φ : E → ℝ) (L : ℝ), (∀ x, |φ x| ≤ L * (1 + ‖x‖) ^ n) →
        |replicaPairAverage (μ.tilted e) F (fun a b => φ a * φ b)| ≤
          K * L ^ 2 * S ^ ((m + (n + n)) * (Fintype.card R + 2)) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hFb 0))
    (Finset.prod_pos fun _ _ => by positivity)
  obtain ⟨K, hK, h⟩ :=
    ProbabilityTheory.exists_integral_one_add_norm_pow_tilted_le_mul_pow μ hκ hC (m + (n + n))
  refine ⟨3 * (Fintype.card R + 1) ^ 2 * (A * K ^ (Fintype.card R + 2)), by positivity,
    fun e he S hS h1 h2 φ L hφ => ?_⟩
  have h3 := pow_le_pow_left₀ (integral_nonneg fun _ => by positivity) (h e he S hS h1 h2)
    (Fintype.card R + 2)
  rw [mul_pow, ← pow_mul] at h3
  exact ((abs_replicaPairAverage_le_of_confining hκ he (A := 0) (fun x => by
    simpa only [zero_add] using h1 x) hFb hφ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg hA (sq_nonneg L))) (by positivity))).trans_eq
        (by ring)

end MeasureTheory

namespace ProbabilityTheory

/-- **Integration by parts in a Gaussian coordinate, for a replica difference of a confined
energy.** Let `c` be a standard Gaussian coordinate of the disorder, and let `S ≥ 1` be a size of
the disorder with moments of all orders, which bounds `|c|` and grows at most by `|τ|` when `c` is
replaced by `τ`. The energy `e` is at most `C S ‖x‖ - κ ‖x‖²` and at least `-C S` on the unit ball.
Along the lines of `c` it has the derivative `b * a`, and `a` has the derivative `b * a'`. If `a`,
`a'` and `F` have polynomial growth in the states, then
`𝔼 [c D a] = b * (𝔼 [D (a' + a ^ 2)] + 2 𝔼 [P (a ⊗ a)])`, where `D` is the replica difference and
`P` the average over two fresh replicas. -/
theorem IsStdGaussianCoord.integral_mul_replicaDiff_tilted_of_confining {Ω : Type*}
    [MeasurableSpace Ω] [LinearOrder R] (μ : Measure E) [μ.IsAddHaarMeasure] {P : Measure Ω}
    {c : Ω → ℝ} {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd) {κ : ℝ} (hκ : 0 < κ)
    {S : Ω → ℝ} (hS1 : ∀ ω, 1 ≤ S ω) (hSi : ∀ n : ℕ, Integrable (fun ω => S ω ^ n) P)
    (hcm : Measurable c) (hupd : ∀ ω, upd ω (c ω) = ω) (hcS : ∀ ω, |c ω| ≤ S ω)
    (hSu : ∀ ω τ, S (upd ω τ) ≤ S ω + |τ|) {e a a' : Ω → E → ℝ} {b : ℝ}
    (he : Measurable (uncurry e)) (ha : Measurable (uncurry a)) (ha' : Measurable (uncurry a'))
    (hed : ∀ ω x τ, HasDerivAt (fun q => e (upd ω q) x) (b * a (upd ω τ) x) τ)
    (had : ∀ ω x τ, HasDerivAt (fun q => a (upd ω q) x) (b * a' (upd ω τ) x) τ)
    {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (haC : ∀ ω x, |a ω x| ≤ C * (1 + ‖x‖) ^ n)
    (ha'C : ∀ ω x, |a' ω x| ≤ C * (1 + ‖x‖) ^ n)
    (hconf : ∀ ω x, e ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e ω x) {F : (R → E) → ℝ} (hF : Measurable F) {A : ℝ}
    {m : ℕ} (hFb : ∀ σ, |F σ| ≤ A * ∏ i, (1 + ‖σ i‖) ^ m) :
    Integrable (fun ω => c ω * replicaDiff (μ.tilted (e ω)) F (a ω)) P ∧
      Integrable (fun ω => replicaDiff (μ.tilted (e ω)) F fun x => a' ω x + a ω x ^ 2) P ∧
      Integrable (fun ω => replicaPairAverage (μ.tilted (e ω)) F fun x y => a ω x * a ω y) P ∧
      ∫ ω, c ω * replicaDiff (μ.tilted (e ω)) F (a ω) ∂P =
        b * ((∫ ω, replicaDiff (μ.tilted (e ω)) F (fun x => a' ω x + a ω x ^ 2) ∂P) +
          2 * ∫ ω, replicaPairAverage (μ.tilted (e ω)) F (fun x y => a ω x * a ω y) ∂P) := by
  have hm (ω) : Measurable (e ω) := he.of_uncurry_left
  have hint {Φ : Ω → ℝ} (hΦ : Measurable Φ) {K : ℝ} {k : ℕ} (h : ∀ ω, |Φ ω| ≤ K * S ω ^ k) :
      Integrable Φ P := ((hSi k).const_mul K).mono' hΦ.aestronglyMeasurable (ae_of_all _ h)
  obtain ⟨K₁, -, hD⟩ := exists_abs_replicaDiff_tilted_le_mul_pow μ hκ hC hFb n
  obtain ⟨K₂, -, hD₂⟩ := exists_abs_replicaDiff_tilted_le_mul_pow μ hκ hC hFb (n + n)
  obtain ⟨K₃, -, hP₃⟩ := exists_abs_replicaPairAverage_tilted_le_mul_pow μ hκ hC hFb n
  have hDm {φ : Ω → E → ℝ} (hφ : Measurable (uncurry φ)) :
      Measurable fun ω => replicaDiff (μ.tilted (e ω)) F (φ ω) :=
    measurable_replicaDiff_tilted he hφ hF
  have h2b (ω x) : |a' ω x + a ω x ^ 2| ≤ (C + C ^ 2) * (1 + ‖x‖) ^ (n + n) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (haC ω x) 2
    have h2 : C * (1 + ‖x‖) ^ n ≤ C * (1 + ‖x‖) ^ (n + n) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) (Nat.le_add_left n n)) hC
    rw [mul_pow, ← pow_mul, mul_two] at h1
    refine (abs_add_le _ _).trans ((add_le_add ((ha'C ω x).trans h2) ?_).trans_eq
      (add_mul _ _ _).symm)
    rwa [abs_pow]
  have hi₁ : Integrable (fun ω => c ω * replicaDiff (μ.tilted (e ω)) F (a ω)) P := by
    refine hint ((hcm).mul (hDm (ha))) (K := K₁ * C)
      (k := (m + n) * (Fintype.card R + 1) + 1) fun ω => ?_
    have h1 := hD _ (hm ω) _ (hS1 ω) (hconf ω) (hlow ω) _ _ (haC ω)
    rw [abs_mul, pow_succ, ← mul_assoc, mul_comm]
    exact mul_le_mul h1 (hcS ω) (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hi₂ : Integrable (fun ω => replicaDiff (μ.tilted (e ω)) F
      fun x => a' ω x + a ω x ^ 2) P :=
    hint (hDm (ha'.add ((ha).pow_const 2))) fun ω =>
      hD₂ _ (hm ω) _ (hS1 ω) (hconf ω) (hlow ω) _ _ (h2b ω)
  have hi₃ : Integrable (fun ω => replicaPairAverage (μ.tilted (e ω)) F
      fun x y => a ω x * a ω y) P :=
    hint (measurable_replicaPairAverage_tilted (he)
      (((ha).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((ha).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) hF)
      fun ω => hP₃ _ (hm ω) _ (hS1 ω) (hconf ω) (hlow ω) _ _ (haC ω)
  -- integration by parts in the coordinate `c j`
  have hstein : ∫ ω, c ω * replicaDiff (μ.tilted (e ω)) F (a ω) ∂P =
      b * ((∫ ω, replicaDiff (μ.tilted (e ω)) F (fun x => a' ω x + a ω x ^ 2) ∂P) +
        2 * ∫ ω, replicaPairAverage (μ.tilted (e ω)) F (fun x y => a ω x * a ω y) ∂P) := by
    rw [← integral_const_mul 2, ← integral_add (hi₂) ((hi₃).const_mul 2), ← integral_const_mul]
    refine hP _ _ (hi₁) (((hi₂).add ((hi₃).const_mul 2)).const_mul _) fun ω => ?_
    have h := hasDerivAt_replicaDiff_tilted_of_confining (μ := μ) hκ (t := c ω) (c := b)
      (e := fun q => e (upd ω q)) (h := fun q => a (upd ω q))
      (h₂ := fun q => a' (upd ω q)) (s := {τ | |τ| < |c ω| + 1})
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (lt_add_one _))
      (fun q _ => hm _) (fun q _ => (ha).of_uncurry_left) ha'.of_uncurry_left
      (A := 0) (B := C * (S ω + (|c ω| + 1)))
      (fun q hq x => ((hconf _ x).trans_eq (by rw [zero_add])).trans
        (sub_le_sub_right (add_le_add_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hSu ω q).trans
          (add_le_add_right (le_of_lt hq) _)) hC) (norm_nonneg x)) _) _))
      (fun q _ => haC _) (fun q _ => ha'C _) (fun x q _ => hed ω x q)
      (fun x q _ => had ω x q) hF hFb
    simpa only [hupd] using h
  exact ⟨hi₁, hi₂, hi₃, hstein⟩

/-- **The derivative of a quenched replica average in the variances.** Let `c j` be standard
Gaussian coordinates of the disorder, and let `S ≥ 1` be a size of the disorder with moments of all
orders, which bounds `|c j|` and grows at most by `|τ|` when `c j` is replaced by `τ`. The energy is
at most `C S ‖x‖ - κ ‖x‖²` with `κ > 0`, and at least `-C S` on the unit ball. Near `t` it has the
derivative `v + ∑ j, b' j * c j * a j` in the parameter, and at `t` the derivative `b j * a j` along
the lines of `c j`, where `a j` has the derivative `b j * a' j`. If `v`, `a j`, `a' j` and the
observable `F` have polynomial growth in the states, then, with the replica difference `D` and the
average `P` over two fresh replicas, the derivative of `𝔼 ⟨F⟩` is
`𝔼 [D v] + ∑ j, b' j * b j * (𝔼 [D (a' j + a j ^ 2)] + 2 𝔼 [P (a j ⊗ a j)])`. -/
theorem hasDerivAt_integral_integral_pi_tilted_of_gaussianCoord_of_confining {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] [LinearOrder R] (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : Measure Ω} {κ : ℝ} (hκ : 0 < κ) {S : Ω → ℝ} (hS1 : ∀ ω, 1 ≤ S ω)
    (hSi : ∀ n : ℕ, Integrable (fun ω => S ω ^ n) P) {c : J → Ω → ℝ} {upd : J → Ω → ℝ → Ω}
    (hP : ∀ j, IsStdGaussianCoord P (c j) (upd j)) (hcm : ∀ j, Measurable (c j))
    (hupd : ∀ j ω, upd j ω (c j ω) = ω) (hcS : ∀ j ω, |c j ω| ≤ S ω)
    (hSu : ∀ j ω τ, S (upd j ω τ) ≤ S ω + |τ|) {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    {e v : ℝ → Ω → E → ℝ} {a : ℝ → J → Ω → E → ℝ} {a' : J → Ω → E → ℝ}
    {b : J → ℝ} {b' : ℝ → J → ℝ} (he : ∀ r ∈ s, Measurable (uncurry (e r)))
    (hv : ∀ r ∈ s, Measurable (uncurry (v r))) (ha : ∀ r ∈ s, ∀ j, Measurable (uncurry (a r j)))
    (ha' : ∀ j, Measurable (uncurry (a' j)))
    (hd : ∀ ω x, ∀ r ∈ s,
      HasDerivAt (fun q => e q ω x) (v r ω x + ∑ j, b' r j * c j ω * a r j ω x) r)
    (hed : ∀ j ω x τ, HasDerivAt (fun q => e t (upd j ω q) x) (b j * a t j (upd j ω τ) x) τ)
    (had : ∀ j ω x τ, HasDerivAt (fun q => a t j (upd j ω q) x) (b j * a' j (upd j ω τ) x) τ)
    {B : ℝ} (hB : ∀ r ∈ s, ∀ j, |b' r j| ≤ B) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (hvC : ∀ r ∈ s, ∀ ω x, |v r ω x| ≤ C * (1 + ‖x‖) ^ n)
    (haC : ∀ r ∈ s, ∀ j ω x, |a r j ω x| ≤ C * (1 + ‖x‖) ^ n)
    (ha'C : ∀ j ω x, |a' j ω x| ≤ C * (1 + ‖x‖) ^ n)
    (hconf : ∀ r ∈ s, ∀ ω x, e r ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ r ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e r ω x)
    {F : (R → E) → ℝ} (hF : Measurable F) {A : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ A * ∏ i, (1 + ‖σ i‖) ^ m) :
    Integrable (fun ω => replicaDiff (μ.tilted (e t ω)) F (v t ω)) P ∧
      (∀ j, Integrable (fun ω => replicaDiff (μ.tilted (e t ω)) F
        fun x => a' j ω x + a t j ω x ^ 2) P) ∧
      (∀ j, Integrable (fun ω => replicaPairAverage (μ.tilted (e t ω)) F
        fun x y => a t j ω x * a t j ω y) P) ∧
      HasDerivAt (fun r => ∫ ω, ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted (e r ω)) ∂P)
        ((∫ ω, replicaDiff (μ.tilted (e t ω)) F (v t ω) ∂P) + ∑ j, b' t j * b j *
          ((∫ ω, replicaDiff (μ.tilted (e t ω)) F (fun x => a' j ω x + a t j ω x ^ 2) ∂P) +
            2 * ∫ ω, replicaPairAverage (μ.tilted (e t ω)) F
              (fun x y => a t j ω x * a t j ω y) ∂P)) t := by
  obtain ⟨U, hUs, hUo, htU⟩ := mem_nhds_iff.1 hs
  have ht := hUs htU
  have hm (r) (hr : r ∈ s) (ω) : Measurable (e r ω) := (he r hr).of_uncurry_left
  have hconf' (r) (hr : r ∈ s) (ω x) : e r ω x ≤ 0 + C * S ω * ‖x‖ - κ * ‖x‖ ^ 2 := by
    simpa only [zero_add] using hconf r hr ω x
  have hF0 : ∀ σ : R → E, |(0 : ℝ)| ≤ A * ∏ i, (1 + ‖σ i‖) ^ m := fun σ => by
    rw [abs_zero]
    exact (abs_nonneg _).trans (hFb σ)
  -- a measurable function of the disorder below a power of its size is integrable
  have hint {Φ : Ω → ℝ} (hΦ : Measurable Φ) {K : ℝ} {k : ℕ} (h : ∀ ω, |Φ ω| ≤ K * S ω ^ k) :
      Integrable Φ P := ((hSi k).const_mul K).mono' hΦ.aestronglyMeasurable (ae_of_all _ h)
  obtain ⟨K₁, hK₁, hD⟩ := exists_abs_replicaDiff_tilted_le_mul_pow μ hκ hC hFb n
  -- the derivative of the energy in the parameter
  let V (r : ℝ) (ω : Ω) (x : E) : ℝ := v r ω x + ∑ j, b' r j * c j ω * a r j ω x
  have hsum {r} (hr : r ∈ s) (j ω x) :
      |b' r j * c j ω * a r j ω x| ≤ |b' r j * c j ω| * C * (1 + ‖x‖) ^ n := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (haC r hr j ω x) (abs_nonneg _)
  have hVb (r) (hr : r ∈ s) (ω x) :
      |V r ω x| ≤ (C * (1 + Fintype.card J * |B|)) * S ω * (1 + ‖x‖) ^ n := by
    have h1 (j) : |b' r j * c j ω| * C ≤ |B| * S ω * C := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((hB r hr j).trans (le_abs_self B)) (hcS j ω)
        (abs_nonneg _) (abs_nonneg _)) hC
    refine (abs_add_le _ _).trans ((add_le_add (hvC r hr ω x) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ (|B| * S ω * C * (1 + ‖x‖) ^ n) fun j _ => (hsum hr j ω x).trans
        (mul_le_mul_of_nonneg_right (h1 j) (by positivity))))).trans ?_)
    rw [Finset.card_univ, nsmul_eq_mul]
    have h2 : C * (1 + ‖x‖) ^ n ≤ C * S ω * (1 + ‖x‖) ^ n :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (hS1 ω)) (by positivity)
    linarith only [h2]
  have hVm (r) (hr : r ∈ s) : Measurable (uncurry (V r)) :=
    (hv r hr).add (Finset.measurable_sum _ fun j _ =>
      (((hcm j).comp measurable_fst).const_mul _).mul (ha r hr j))
  have hDm {r} (hr : r ∈ s) {φ : Ω → E → ℝ} (hφ : Measurable (uncurry φ)) :
      Measurable fun ω => replicaDiff (μ.tilted (e r ω)) F (φ ω) :=
    measurable_replicaDiff_tilted (he r hr) hφ hF
  have hi₀ : Integrable (fun ω => replicaDiff (μ.tilted (e t ω)) F (v t ω)) P :=
    hint (hDm ht (hv t ht)) fun ω => hD _ (hm t ht ω) _ (hS1 ω) (hconf t ht ω) (hlow t ht ω) _ _
      (hvC t ht ω)
  have hj (j) := (hP j).integral_mul_replicaDiff_tilted_of_confining μ hκ hS1 hSi (hcm j)
    (hupd j) (hcS j) (hSu j) (he t ht) (ha t ht j) (ha' j) (hed j) (had j) hC (haC t ht j)
    (ha'C j) (hconf t ht) (hlow t ht) hF hFb
  -- the derivative under the disorder average
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (x₀ := t)
    (F := fun r ω => ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted (e r ω)))
    (F' := fun r ω => replicaDiff (μ.tilted (e r ω)) F (V r ω)) (hUo.mem_nhds htU)
    (Filter.eventually_of_mem (hUo.mem_nhds htU) fun r hr => (measurable_integral_pi_tilted
      (he r (hUs hr)) (hF.comp measurable_snd)).aestronglyMeasurable) ?_
    (hDm ht (hVm t ht)).aestronglyMeasurable
    (ae_of_all _ fun ω r hr => hD _ (hm r (hUs hr) ω) _ (hS1 ω) (hconf r (hUs hr) ω)
      (hlow r (hUs hr) ω) _ _ (hVb r (hUs hr) ω)) ?_ (ae_of_all _ fun ω r hr => ?_)).2
  · refine ⟨hi₀, fun j => (hj j).2.1, fun j => (hj j).2.2.1, hmain.congr_deriv ?_⟩
    have hsplit (ω) : replicaDiff (μ.tilted (e t ω)) F (V t ω) =
        replicaDiff (μ.tilted (e t ω)) F (v t ω) +
          ∑ j, b' t j * (c j ω * replicaDiff (μ.tilted (e t ω)) F (a t j ω)) := by
      have ham (j) : Measurable fun x => b' t j * c j ω * a t j ω x :=
        (ha t ht j).of_uncurry_left.const_mul _
      rw [replicaDiff_add_of_confining hκ (hm t ht ω) (hconf' t ht ω) hF hFb
          (hv t ht).of_uncurry_left (Finset.measurable_sum _ fun j _ => ham j) (hvC t ht ω)
          (L' := ∑ j, |b' t j * c j ω| * C) (n' := n) (fun x => ?_),
        replicaDiff_finsetSum_of_confining hκ (hm t ht ω) (hconf' t ht ω) hF hFb _ ham
          (hsum ht · ω)]
      · simp only [replicaDiff_const_mul, mul_assoc]
      · rw [Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hsum ht j ω x)
    simp only [hsplit]
    rw [integral_add hi₀ (integrable_finsetSum _ fun j _ => (hj j).1.const_mul _),
      integral_finsetSum _ fun j _ => (hj j).1.const_mul _]
    simp only [integral_const_mul, (hj _).2.2.2, mul_assoc]
  · obtain ⟨K, -, hK⟩ := exists_integral_one_add_norm_pow_tilted_le_mul_pow μ hκ hC m
    have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hFb 0))
      (Finset.prod_pos fun _ _ => by positivity)
    refine hint (measurable_integral_pi_tilted (he t ht) (hF.comp measurable_snd))
      (K := A * K ^ Fintype.card R) (k := m * Fintype.card R) fun ω => ?_
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ => by positivity)
      (hK _ (hm t ht ω) _ (hS1 ω) (hconf t ht ω) (hlow t ht ω)) (Fintype.card R)
    rw [mul_pow, ← pow_mul] at h1
    exact (abs_integral_pi_tilted_le_of_confining hκ (hm t ht ω) (hconf' t ht ω) hFb).trans
      ((mul_le_mul_of_nonneg_left h1 hA).trans_eq (mul_assoc _ _ _).symm)
  · refine ((hSi ((m + n) * (Fintype.card R + 1) + 1)).const_mul
      (K₁ * (C * (1 + Fintype.card J * |B|)))).congr (ae_of_all _ fun ω => ?_)
    ring
  · simpa only [integral_zero, zero_add] using
      hasDerivAt_integral_pi_tilted_of_confining_replicaDiff (μ := μ) hκ (hUo.mem_nhds hr)
        (fun q hq => hm q (hUs hq) ω) (hVm r (hUs hr)).of_uncurry_left
        (fun q hq => hconf' q (hUs hq) ω) (fun q hq => hVb q (hUs hq) ω)
        (fun x q hq => hd ω x q (hUs hq)) (Ψ := fun _ => F) (Ψ' := fun _ _ => 0) (fun _ _ => hF)
        measurable_const (fun _ _ => hFb) (fun _ _ => hF0) (fun _ q _ => hasDerivAt_const q _)

end ProbabilityTheory

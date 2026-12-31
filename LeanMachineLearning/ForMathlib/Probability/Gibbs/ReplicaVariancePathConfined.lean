/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariancePathConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedPair
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The derivative of a quenched replica average in the variances, for confined energies

`ProbabilityTheory.hasDerivAt_integral_log_integral_exp_of_gaussianCoord_of_confining` is the
derivative of a mean log-partition function when the energy depends on a parameter through the
coefficients of independent standard Gaussian coordinates. This file proves the same formula for the
average `𝔼 ⟨F⟩` of an observable `F` of finitely many replicas. The energy is confined
quadratically, with constants that are proportional to a size `S ≥ 1` of the disorder, and `F` has
polynomial growth.

## Main results

* `MeasureTheory.exists_abs_integral_pi_tilted_le_mul_pow`,
  `MeasureTheory.exists_abs_replicaDiff_tilted_le_mul_pow` and
  `MeasureTheory.exists_abs_replicaPairAverage_tilted_le_mul_pow`: replica averages, replica
  differences and averages over two fresh replicas are bounded by powers of the size of the
  disorder.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_replicaDiff_tilted_of_confining`: integration
  by parts for a replica difference.
* `ProbabilityTheory.hasDerivAt_integral_integral_pi_tilted_of_confining`: the derivative of
  `𝔼 ⟨F⟩` along any path of confined energies.
* `ProbabilityTheory.hasDerivAt_integral_integral_pi_tilted_of_gaussianCoord_of_confining`: the
  derivative of `𝔼 ⟨F⟩` when the parameter enters through the coefficients of Gaussian coordinates.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype R]

namespace MeasureTheory

/-- If the energy is at most `C S ‖x‖ - κ ‖x‖²` and at least `-C S` on the unit ball, with `S ≥ 1`,
then the replica average of `F` is at most a power of `S`, up to a constant. -/
theorem exists_abs_integral_pi_tilted_le_mul_pow (μ : Measure E) [μ.IsAddHaarMeasure] {κ C : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) {F : (R → E) → ℝ} {A : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ A * ∏ i, (1 + ‖σ i‖) ^ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e : E → ℝ, Measurable e → ∀ S : ℝ, 1 ≤ S →
      (∀ x, e x ≤ C * S * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -(C * S) ≤ e x) →
        |∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted e)| ≤ K * S ^ (m * Fintype.card R) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hFb 0))
    (Finset.prod_pos fun _ _ => by positivity)
  obtain ⟨K, hK, h⟩ :=
    ProbabilityTheory.exists_integral_one_add_norm_pow_tilted_le_mul_pow μ hκ hC m
  refine ⟨A * K ^ Fintype.card R, by positivity, fun e he S hS h1 h2 => ?_⟩
  have h3 := pow_le_pow_left₀ (integral_nonneg fun _ => by positivity) (h e he S hS h1 h2)
    (Fintype.card R)
  rw [mul_pow, ← pow_mul] at h3
  exact (abs_integral_pi_tilted_le_of_confining hκ he (A := 0) (fun x => by
    simpa only [zero_add] using h1 x) hFb).trans
      ((mul_le_mul_of_nonneg_left h3 hA).trans_eq (mul_assoc _ _ _).symm)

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

/-- If `|x|` and `|y|` are at most `C T ^ n`, with `C ≥ 0` and `T ≥ 1`, then `|y + x ^ 2|` is at
most `(C + C ^ 2) T ^ (n + n)`. -/
private theorem abs_add_sq_le_of_abs_le_mul_pow {C T x y : ℝ} {n : ℕ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hx : |x| ≤ C * T ^ n) (hy : |y| ≤ C * T ^ n) :
    |y + x ^ 2| ≤ (C + C ^ 2) * T ^ (n + n) := by
  have h : C * T ^ n ≤ C * T ^ (n + n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.le_add_left n n)) hC
  calc |y + x ^ 2| ≤ |y| + |x| ^ 2 := (abs_add_le _ _).trans_eq (by rw [abs_pow])
    _ ≤ C * T ^ (n + n) + (C * T ^ n) ^ 2 :=
        add_le_add (hy.trans h) (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    _ = (C + C ^ 2) * T ^ (n + n) := by ring

/-- A bound for `v + ∑ j, b j * c j * a j`, when `|b j| ≤ B`, `|c j| ≤ S` with `S ≥ 1`, and `|v|`
and `|a j|` are at most `C T`. -/
private theorem abs_add_sum_mul_mul_le {J : Type*} [Fintype J] {v B C S T : ℝ} {b c a : J → ℝ}
    (hC : 0 ≤ C) (hS : 1 ≤ S) (hT : 0 ≤ T) (hv : |v| ≤ C * T) (hb : ∀ j, |b j| ≤ B)
    (hc : ∀ j, |c j| ≤ S) (ha : ∀ j, |a j| ≤ C * T) :
    |v + ∑ j, b j * c j * a j| ≤ C * (1 + Fintype.card J * |B|) * S * T := by
  have h1 (j : J) : |b j * c j * a j| ≤ |B| * S * (C * T) := abs_mul_le_mul_of_abs_le
    (abs_mul_le_mul_of_abs_le ((hb j).trans (le_abs_self B)) (hc j)) (ha j)
  calc |v + ∑ j, b j * c j * a j| ≤ |v| + ∑ j, |b j * c j * a j| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ C * T * S + Fintype.card J * (|B| * S * (C * T)) :=
        add_le_add (hv.trans (le_mul_of_one_le_right (mul_nonneg hC hT) hS))
          ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans_eq
            (by rw [Finset.card_univ, nsmul_eq_mul]))
    _ = C * (1 + Fintype.card J * |B|) * S * T := by ring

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
  have h2b (ω : Ω) (x : E) := abs_add_sq_le_of_abs_le_mul_pow hC
    (le_add_of_nonneg_right (norm_nonneg x) : 1 ≤ 1 + ‖x‖) (haC ω x) (ha'C ω x)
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

/-- **The derivative of a quenched replica average along a confined energy.** Let `S ≥ 1` be a size
of the disorder with moments of all orders. Near `t` the energy is at most `C S ‖x‖ - κ ‖x‖²` with
`κ > 0`, and at least `-C S` on the unit ball, and it has a derivative `v` in the parameter with
`|v| ≤ L S (1 + ‖x‖) ^ n`. If the observable `F` has polynomial growth, then the derivative of
`𝔼 ⟨F⟩` is the mean of the replica difference of `F` and `v`. -/
theorem hasDerivAt_integral_integral_pi_tilted_of_confining {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure E) [μ.IsAddHaarMeasure] {P : Measure Ω} {κ : ℝ} (hκ : 0 < κ) {S : Ω → ℝ}
    (hS1 : ∀ ω, 1 ≤ S ω) (hSi : ∀ n : ℕ, Integrable (fun ω => S ω ^ n) P) {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) {e v : ℝ → Ω → E → ℝ} (he : ∀ r ∈ s, Measurable (uncurry (e r)))
    (hd : ∀ ω x, ∀ r ∈ s, HasDerivAt (fun q => e q ω x) (v r ω x) r) {C : ℝ} (hC : 0 ≤ C)
    {L : ℝ} {n : ℕ} (hvL : ∀ r ∈ s, ∀ ω x, |v r ω x| ≤ L * S ω * (1 + ‖x‖) ^ n)
    (hconf : ∀ r ∈ s, ∀ ω x, e r ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ r ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e r ω x)
    {F : (R → E) → ℝ} (hF : Measurable F) {A : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ A * ∏ i, (1 + ‖σ i‖) ^ m) :
    HasDerivAt (fun r => ∫ ω, ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted (e r ω)) ∂P)
      (∫ ω, replicaDiff (μ.tilted (e t ω)) F (v t ω) ∂P) t := by
  obtain ⟨U, hUs, hUo, htU⟩ := mem_nhds_iff.1 hs
  have ht := hUs htU
  have hm (r) (hr : r ∈ s) (ω) : Measurable (e r ω) := (he r hr).of_uncurry_left
  have hv : Measurable (uncurry (v t)) := measurable_of_hasDerivAt_param_of_eventually
    (G := fun p q => uncurry (e q) p) (fun p => hd p.1 p.2 t ht)
    (eventually_of_mem hs he)
  have hav (r) (hr : r ∈ s) := measurable_integral_pi_tilted (ι := R) (μ := μ) (he r hr)
    (G := fun _ => F) (hF.comp measurable_snd)
  obtain ⟨K₁, -, hD⟩ := exists_abs_replicaDiff_tilted_le_mul_pow μ hκ hC hFb n
  obtain ⟨K, -, hK⟩ := exists_abs_integral_pi_tilted_le_mul_pow μ hκ hC hFb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (x₀ := t)
    (F := fun r ω => ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted (e r ω)))
    (F' := fun r ω => replicaDiff (μ.tilted (e r ω)) F (v r ω)) (hUo.mem_nhds htU)
    (Filter.eventually_of_mem (hUo.mem_nhds htU) fun r hr =>
      (hav r (hUs hr)).aestronglyMeasurable)
    (((hSi (m * Fintype.card R)).const_mul K).mono' (hav t ht).aestronglyMeasurable
      (ae_of_all _ fun ω => hK _ (hm t ht ω) _ (hS1 ω) (hconf t ht ω) (hlow t ht ω)))
    (measurable_replicaDiff_tilted (he t ht) hv hF).aestronglyMeasurable
    (ae_of_all _ fun ω r hr => hD _ (hm r (hUs hr) ω) _ (hS1 ω) (hconf r (hUs hr) ω)
      (hlow r (hUs hr) ω) _ _ (hvL r (hUs hr) ω)) ?_ (ae_of_all _ fun ω r hr => ?_)).2
  · refine ((hSi ((m + n) * (Fintype.card R + 1) + 1)).const_mul (K₁ * L)).congr
      (ae_of_all _ fun ω => ?_)
    ring
  · simpa only [integral_zero, zero_add] using
      hasDerivAt_integral_pi_tilted_of_confining_replicaDiff (μ := μ) hκ (hUo.mem_nhds hr)
        (fun q hq => hm q (hUs hq) ω) (A := 0)
        (fun q hq x => (hconf q (hUs hq) ω x).trans_eq (by rw [zero_add]))
        (fun q hq => hvL q (hUs hq) ω)
        (fun x q hq => hd ω x q (hUs hq)) (Ψ := fun _ => F) (Ψ' := fun _ _ => 0) (fun _ _ => hF)
        (fun _ _ => hFb)
        (fun _ _ σ => abs_zero.trans_le ((abs_nonneg _).trans (hFb σ)))
        (fun _ q _ => hasDerivAt_const q _)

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
    (ha : ∀ j, Measurable (uncurry (a t j))) (ha' : ∀ j, Measurable (uncurry (a' j)))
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
  have ht : t ∈ s := mem_of_mem_nhds hs
  -- the derivative of the energy in the parameter
  let V (r : ℝ) (ω : Ω) (x : E) : ℝ := v r ω x + ∑ j, b' r j * c j ω * a r j ω x
  have hVb (r) (hr : r ∈ s) (ω x) :
      |V r ω x| ≤ (C * (1 + Fintype.card J * |B|)) * S ω * (1 + ‖x‖) ^ n :=
    abs_add_sum_mul_mul_le hC (hS1 ω) (by positivity) (hvC r hr ω x) (hB r hr) (hcS · ω)
      (haC r hr · ω x)
  have hv : Measurable (uncurry (v t)) := by
    have hVm : Measurable (uncurry (V t)) := measurable_of_hasDerivAt_param_of_eventually
      (G := fun p q => uncurry (e q) p) (fun p => hd p.1 p.2 t ht)
      (eventually_of_mem hs he)
    have h : uncurry (v t) = fun p => uncurry (V t) p - ∑ j, b' t j * c j p.1 * uncurry (a t j) p :=
      funext fun p => (add_sub_cancel_right _ _).symm
    rw [h]
    exact hVm.sub (Finset.measurable_sum _ fun j _ =>
      (((hcm j).comp measurable_fst).const_mul _).mul (ha j))
  have hmain := hasDerivAt_integral_integral_pi_tilted_of_confining μ hκ hS1 hSi hs he hd hC
    hVb hconf hlow hF hFb
  obtain ⟨K, -, hD⟩ := exists_abs_replicaDiff_tilted_le_mul_pow μ hκ hC hFb n
  have hm (ω) : Measurable (e t ω) := (he t ht).of_uncurry_left
  have hi₀ : Integrable (fun ω => replicaDiff (μ.tilted (e t ω)) F (v t ω)) P :=
    ((hSi _).const_mul (K * C)).mono'
      (measurable_replicaDiff_tilted (he t ht) hv hF).aestronglyMeasurable
      (ae_of_all _ fun ω => hD _ (hm ω) _ (hS1 ω) (hconf t ht ω) (hlow t ht ω) _ _ (hvC t ht ω))
  have hj (j) := (hP j).integral_mul_replicaDiff_tilted_of_confining μ hκ hS1 hSi (hcm j)
    (hupd j) (hcS j) (hSu j) (he t ht) (ha j) (ha' j) (hed j) (had j) hC (haC t ht j)
    (ha'C j) (hconf t ht) (hlow t ht) hF hFb
  refine ⟨hi₀, fun j => (hj j).2.1, fun j => (hj j).2.2.1, hmain.congr_deriv ?_⟩
  have hsplit (ω) := replicaDiff_add_sum_mul_of_confining (μ := μ) hκ (hm ω) (A := 0)
    (fun x => (hconf t ht ω x).trans_eq (by rw [zero_add])) hF hFb
    hv.of_uncurry_left (hvC t ht ω) Finset.univ (fun j => (ha j).of_uncurry_left)
    (haC t ht · ω) fun j => b' t j * c j ω
  simp only [hsplit]
  simp only [mul_assoc]
  rw [integral_add hi₀ (integrable_finsetSum _ fun j _ => (hj j).1.const_mul _),
    integral_finsetSum _ fun j _ => (hj j).1.const_mul _]
  simp only [integral_const_mul, (hj _).2.2.2]

end ProbabilityTheory

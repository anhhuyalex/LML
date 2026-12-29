/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductTensor
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.OverlapNotation
import LeanMachineLearning.SpinGlasses.Panchenko.AizenmanSimsStarr.OneCoordinateIncrement
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbationFamily
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Aizenman–Sims–Starr representation of a perturbed mixed model

For Ising spins, the increment `𝔼 log Z_{N+1} - 𝔼 log Z_N` of the free energy of a mixed model with
the perturbation that gives the Ghirlanda–Guerra identities is, up to `o(1)`, a difference of two
averages with one Gibbs measure. This is the limit of the estimate for one step in
`OneCoordinateIncrement.lean`. The error is uniform in the parameters of the perturbation.

## Main declarations

* `SpinGlasses.eventually_abs_integral_log_sum_exp_perturbed_increment_sub_le`: Theorem 3.6 of the
  book.
* `SpinGlasses.tendsto_integral_log_sum_exp_increment_sub`: the same without a perturbation.

## Notation

In the namespace `SpinGlasses.IsingPerturbation`:
* `overlap[N, σ, τ]` is the overlap `N⁻¹ σ ⬝ τ`;
* `tensor[N, σ, q]` is the tensor power of order `q + 1` of the unit vector `N^{-1/2} σ`;
* `tensorField[N]` is the law of the disorder of the perturbation;
* `perturbation[N, s, y, σ, ω]` is the perturbation with the weight `s` and the parameters `y`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.5 and 3.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

namespace IsingPerturbation

/-- The tensor powers of `N^{-1/2} σ`: the scalar products are the powers of the overlap. -/
scoped notation "tensor[" N ", " σ ", " q "]" =>
  fun i : Fin (q + 1) → Fin N => ∏ k, (√((N : ℕ) : ℝ))⁻¹ * ((σ (i k) : ℤ) : ℝ)

/-- The disorder of the perturbation: one Gaussian tensor of every order. -/
scoped notation "tensorField[" N "]" =>
  Measure.infinitePi fun q : ℕ => Measure.pi fun _ : Fin (q + 1) → Fin N => gaussianReal 0 1

/-- The perturbation `∑' q, s 2^{-(q + 1)} y q (tensor σ q ⬝ ω q)`. -/
scoped notation "perturbation[" N ", " s ", " y ", " σ ", " ω "]" =>
  ∑' q : ℕ, ((s * (1 / 2) ^ (q + 1) * y q) • tensor[N, σ, q]) ⬝ᵥ ω q

end IsingPerturbation

open scoped IsingPerturbation

/-- The covariance function of the perturbation is bounded and Lipschitz on `[-1, 1]`, with a
constant that does not depend on the parameters in `[-2, 2]`. -/
theorem exists_forall_abs_tsum_perturbation_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
    (∀ x ∈ Icc (-1 : ℝ) 1, |∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1)| ≤ L) ∧
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1) -
        ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x' ^ (q + 1)| ≤ L * |x - x'| := by
  have hu : Summable fun q : ℕ => ((q : ℝ) + 1) * (1 / 4) ^ q := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num)).add
      (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    exact h.congr fun q => by ring
  refine ⟨∑' q : ℕ, ((q : ℝ) + 1) * (1 / 4) ^ q, tsum_nonneg fun q => by positivity,
    fun y hy => ?_⟩
  have ha : ∀ q : ℕ, |((1 / 2) ^ (q + 1) * y q) ^ 2| ≤ (1 / 4) ^ q := fun q => by
    rw [abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (y q)]
    calc ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 * |y q| ^ 2 ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 * 2 ^ 2 := by
          gcongr
          exact hy q
      _ = (1 / 4) ^ q := by
          rw [← pow_mul, mul_comm (q + 1) 2, pow_mul, pow_succ]
          norm_num
          ring
  have ha' : ∀ q : ℕ, |((1 / 2) ^ (q + 1) * y q) ^ 2| ≤ ((q : ℝ) + 1) * (1 / 4) ^ q := fun q =>
    (ha q).trans (le_mul_of_one_le_left (by positivity) (by linarith [q.cast_nonneg (α := ℝ)]))
  exact ⟨fun x hx => abs_tsum_mul_pow_le _ hu ha' hx, fun x hx x' hx' =>
    abs_tsum_mul_pow_sub_tsum_mul_pow_le hu (fun q => by
      push_cast
      exact mul_le_mul_of_nonneg_left (ha q) (by positivity))
      (.of_nonneg_of_le (fun _ => abs_nonneg _) ha' hu) hx hx'⟩

/-- The scalar products of the tensor powers are the powers of the overlap. -/
theorem tensor_dotProduct_tensor {N : ℕ} (σ τ : Fin N → ℤˣ) (q : ℕ) :
    tensor[N, σ, q] ⬝ᵥ tensor[N, τ, q] = overlap[N, σ, τ] ^ (q + 1) :=
  (dotProduct_prod_inv_sqrt_mul (κ := Fin (q + 1)) N.cast_nonneg (fun i => ((σ i : ℤ) : ℝ)) fun i =>
    ((τ i : ℤ) : ℝ)).trans (by rw [Fintype.card_fin])

/-- The overlap after one more spin. -/
theorem overlap_snoc {N : ℕ} (σ τ : Fin N → ℤˣ) (ε ε' : ℤˣ) :
    overlap[N + 1, Fin.snoc (α := fun _ => ℤˣ) σ ε, Fin.snoc (α := fun _ => ℤˣ) τ ε'] =
      (N * overlap[N, σ, τ] + ((ε : ℤ) : ℝ) * ((ε' : ℤ) : ℝ)) / (N + 1) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [dotProduct, Fin.snoc]
  · have : (N : ℝ) ≠ 0 := by positivity
    simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add,
      Nat.cast_one]
    field_simp

/-- **One more spin changes the overlap by at most `2 / (N + 1)`.** -/
theorem abs_overlap_snoc_sub_le {N : ℕ} (a b : (Fin N → ℤˣ) × ℤˣ) :
    |overlap[N + 1, Fin.snoc (α := fun _ => ℤˣ) a.1 a.2, Fin.snoc (α := fun _ => ℤˣ) b.1 b.2] -
      overlap[N, a.1, b.1]| ≤ 2 / (N + 1) := by
  have hx' : overlap[N, a.1, b.1] ∈ Icc (-1 : ℝ) 1 := overlap_mem_Icc _ _
  rw [overlap_snoc]
  have h1 : ((N : ℝ) * overlap[N, a.1, b.1] + ((a.2 : ℤ) : ℝ) * ((b.2 : ℤ) : ℝ)) / (N + 1) -
      overlap[N, a.1, b.1] = (((a.2 : ℤ) : ℝ) * ((b.2 : ℤ) : ℝ) - overlap[N, a.1, b.1]) /
        (N + 1) := by field_simp; ring
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1)]
  gcongr
  refine (abs_sub _ _).trans ?_
  have h2 : |((a.2 : ℤ) : ℝ) * ((b.2 : ℤ) : ℝ)| = 1 := by
    rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]
  linarith [abs_le.2 hx']

/-- **The perturbation is a centered Gaussian field** with the covariance `s² ∑' q, (2^{-(q + 1)}
y q)² R^{q + 1}`, also after a change of variables `φ` in the configurations. -/
theorem hasGaussianLaw_perturbation {N : ℕ} (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) {S : Type*} [Finite S] (φ : S → Fin N → ℤˣ) :
    HasGaussianLaw (fun ω a => perturbation[N, s, y, φ a, ω]) tensorField[N] ∧
      (∀ a, ∫ ω, perturbation[N, s, y, φ a, ω] ∂tensorField[N] = 0) ∧
      ∀ a b, ∫ ω, perturbation[N, s, y, φ a, ω] * perturbation[N, s, y, φ b, ω]
        ∂tensorField[N] =
          s ^ 2 * ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * overlap[N, φ a, φ b] ^ (q + 1) := by
  obtain ⟨h1, h2, h3⟩ := hasGaussianLaw_perturbation_field (c := fun a q => tensor[N, φ a, q])
    (((summable_nat_add_iff 1).2 summable_geometric_two).mul_left s)
    (fun q => mul_nonneg hs (by positivity)) (fun a b => tensor_dotProduct_tensor (φ a) (φ b))
    (fun a => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) (φ a)) hy
  refine ⟨h1, h2, fun a b => (h3 a b).trans ?_⟩
  rw [← tsum_mul_left]
  exact tsum_congr fun q => by ring

/-- The perturbation is a measurable function of the disorder. -/
theorem measurable_perturbation {N : ℕ} (s : ℝ) (y : ℕ → ℝ) (σ : Fin N → ℤˣ) :
    Measurable fun ω : ∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ => perturbation[N, s, y, σ, ω] :=
  measurable_tsum_dotProduct _

/-- The perturbation is integrable. -/
theorem integrable_perturbation {N : ℕ} (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) (σ : Fin N → ℤˣ) :
    Integrable (fun ω => perturbation[N, s, y, σ, ω]) tensorField[N] :=
  ((hasGaussianLaw_perturbation hN hs hy (id : (Fin N → ℤˣ) → _)).1.eval σ).integrable

/-- **The perturbation changes the mean free energy by at most `s²`**, on average over independent
parameters with the uniform law on `[1, 2]`. The Hamiltonian `H` is any integrable random energy. -/
theorem integrable_and_integral_perturbed_free_energy_le {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → (Fin N → ℤˣ) → ℝ} (hH : ∀ σ, Integrable (fun ω => H ω σ) P) :
    Integrable (fun y => ∫ ω, Real.log (∑ σ, Real.exp (H ω.1 σ + perturbation[N, s, y, σ, ω.2]))
      ∂(P.prod tensorField[N])) uniformParameters[ℕ] ∧
    ∫ y, ∫ ω, Real.log (∑ σ, Real.exp (H ω.1 σ + perturbation[N, s, y, σ, ω.2]))
      ∂(P.prod tensorField[N]) ∂uniformParameters[ℕ] ≤
        ∫ ω, Real.log (∑ σ, Real.exp (H ω σ)) ∂P + s ^ 2 := by
  have hy : ∀ᵐ y ∂uniformParameters[ℕ], ∀ q, |y q| ≤ 2 :=
    ae_forall_abs_le_two_uniformParameters
  obtain ⟨h1, h2, -⟩ := integral_integral_log_sum_exp_perturbation_mem_Icc (P₀ := P)
    (c := fun σ q => tensor[N, σ, q]) (fun σ q => by
      rw [tensor_dotProduct_tensor, inv_mul_units_dotProduct_self (by simp) (by positivity),
        one_pow])
    (((summable_nat_add_iff 1).2 summable_geometric_two).mul_left s)
    (fun q => mul_nonneg hs (by positivity)) hy (W := fun σ ω => H ω σ) hH
  rw [(hasSum_sq_mul_half_pow_succ s).tsum_eq] at h2
  exact ⟨h1, h2.2.trans (by linarith [sq_nonneg s])⟩

/-- If the squares of the weights `s N` have increments that converge to `0`, then the weight of the
perturbation hardly matters for one more spin: this is the error of the comparison. -/
private lemma tendsto_abs_sq_sub_sq_mul_add_sq_mul_div {s : ℕ → ℝ}
    (hs : Tendsto (fun N => s (N + 1) ^ 2 - s N ^ 2) atTop (𝓝 0)) (L : ℝ) :
    Tendsto (fun N : ℕ => |s (N + 1) ^ 2 - s N ^ 2| * L +
      s N ^ 2 * (L * (2 / ((N : ℝ) + 1)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => s N ^ 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun N => by positivity) ?_
      (Tendsto.div_natCast_of_tendsto_sub (u := fun N => s N ^ 2) hs)
    filter_upwards [eventually_gt_atTop 0] with N hN
    gcongr
    linarith
  have h2 := ((abs_zero (α := ℝ) ▸ hs.abs).mul_const L).add (h1.const_mul (2 * L))
  simp only [zero_mul, mul_zero, add_zero] at h2
  exact h2.congr fun N => by ring

/-- **The Aizenman–Sims–Starr representation of a perturbed mixed model** (Panchenko, Theorem 3.6).
Let `ξ` be differentiable on `[-1, 1]` with a continuous derivative `ξ'`. For every `N` let `H N` be
a centered Gaussian Hamiltonian on `{-1, 1}^N` with the covariance `N ξ(R)`, let `H' N` be one with
the covariance `(N + 1) ξ(N R / (N + 1))`, and let `z N`, `w N` be centered Gaussian processes with
the covariances `ξ'(R)` and `R ξ'(R) - ξ(R)`. The Hamiltonians are perturbed with the weight `s N`
and the parameters `y`. If `s (N + 1)² - s N² → 0`, then the increment of the mean free energy is `𝔼
log ⟨2 cosh z⟩' - 𝔼 log ⟨exp w⟩' + o(1)`, where `⟨·⟩'` is the Gibbs average of the perturbed `H'`,
uniformly in the parameters `y q ∈ [1, 2]`. -/
theorem eventually_abs_integral_log_sum_exp_perturbed_increment_sub_le {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1)) {s : ℕ → ℝ} (hs0 : ∀ N, 0 ≤ s N)
    (hs : Tendsto (fun N => s (N + 1) ^ 2 - s N ^ 2) atTop (𝓝 0)) {Ω Ω' Ωz Ωw : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)] [∀ N, MeasurableSpace (Ωz N)]
    [∀ N, MeasurableSpace (Ωw N)] {P : ∀ N, Measure (Ω N)} {P' : ∀ N, Measure (Ω' N)}
    {Pz : ∀ N, Measure (Ωz N)} {Pw : ∀ N, Measure (Ωw N)} {H : ∀ N, (Fin N → ℤˣ) → Ω N → ℝ}
    {H' : ∀ N, (Fin N → ℤˣ) → Ω' N → ℝ} {z : ∀ N, (Fin N → ℤˣ) → Ωz N → ℝ}
    {w : ∀ N, (Fin N → ℤˣ) → Ωw N → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N σ ω) (P N))
    (hH' : ∀ N, HasGaussianLaw (fun ω σ => H' N σ ω) (P' N))
    (hz : ∀ N, HasGaussianLaw (fun ω σ => z N σ ω) (Pz N))
    (hw : ∀ N, HasGaussianLaw (fun ω σ => w N σ ω) (Pw N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N σ ω ∂P N = 0)
    (hH'0 : ∀ N σ, ∫ ω, H' N σ ω ∂P' N = 0) (hz0 : ∀ N σ, ∫ ω, z N σ ω ∂Pz N = 0)
    (hw0 : ∀ N σ, ∫ ω, w N σ ω ∂Pw N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N σ ω * H N τ ω ∂P N = N * ξ overlap[N, σ, τ])
    (hH'c : ∀ N σ τ, ∫ ω, H' N σ ω * H' N τ ω ∂P' N =
      (N + 1) * ξ (N * overlap[N, σ, τ] / (N + 1)))
    (hzc : ∀ N σ τ, ∫ ω, z N σ ω * z N τ ω ∂Pz N = ξ' overlap[N, σ, τ])
    (hwc : ∀ N σ τ, ∫ ω, w N σ ω * w N τ ω ∂Pw N =
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ y : ℕ → ℝ, (∀ q, y q ∈ Icc (1 : ℝ) 2) →
      |∫ ω, Real.log (∑ σ, Real.exp (H (N + 1) σ ω.1 +
            perturbation[N + 1, s (N + 1), y, σ, ω.2])) ∂((P (N + 1)).prod tensorField[N + 1]) -
        ∫ ω, Real.log (∑ σ, Real.exp (H N σ ω.1 + perturbation[N, s N, y, σ, ω.2]))
          ∂((P N).prod tensorField[N]) -
        ∫ ω', ((∫ ω, Real.log (∫ σ, 2 * Real.cosh (z N σ ω) ∂(Measure.count.tilted fun σ =>
            H' N σ ω'.1 + perturbation[N, s N, y, σ, ω'.2])) ∂Pz N) -
          ∫ ω, Real.log (∫ σ, Real.exp (w N σ ω) ∂(Measure.count.tilted fun σ =>
            H' N σ ω'.1 + perturbation[N, s N, y, σ, ω'.2])) ∂Pw N)
              ∂((P' N).prod tensorField[N])| ≤ ε := by
  obtain ⟨L, hL0, hL⟩ := exists_forall_abs_tsum_perturbation_le
  have hN1 : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨d, hd, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hξ') (ε / 4) (by positivity)
  have hη := tendsto_abs_sq_sub_sq_mul_add_sq_mul_div hs L
  filter_upwards [hN1.eventually_lt_const hd, hη.eventually_le_const (half_pos hε),
    eventually_gt_atTop 0] with N hNd hNη hN y hy
  have hy2 : ∀ q, |y q| ≤ 2 := fun q => abs_le.2 ⟨by linarith [(hy q).1], (hy q).2⟩
  have hb : ∀ N, Summable fun q : ℕ => s N * (1 / 2 : ℝ) ^ (q + 1) := fun N =>
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _
  have hb0 : ∀ N q, 0 ≤ s N * (1 / 2 : ℝ) ^ (q + 1) := fun N q =>
    mul_nonneg (hs0 N) (by positivity)
  have hR1 : ∀ {N : ℕ}, 0 < N → ∀ σ : Fin N → ℤˣ, overlap[N, σ, σ] = 1 := fun hN =>
    inv_mul_units_dotProduct_self (by simp) (by positivity)
  have hg : ∀ (t : ℝ) (x : ℝ), ∑' q : ℕ, (t * (1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1) =
      t ^ 2 * ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1) := fun t x => by
    rw [← tsum_mul_left]
    exact tsum_congr fun q => by ring
  obtain ⟨g₁, m₁, c₁⟩ := hasGaussianLaw_add_perturbation (hH (N + 1) N.succ_pos)
    (hH0 _ N.succ_pos) (hb _) (hb0 _) tensor_dotProduct_tensor (hR1 N.succ_pos) hy2
  obtain ⟨g₀, m₀, c₀⟩ := hasGaussianLaw_add_perturbation (hH N hN) (hH0 _ hN) (hb _) (hb0 _)
    tensor_dotProduct_tensor (hR1 hN) hy2
  obtain ⟨g', m', c'⟩ := hasGaussianLaw_add_perturbation (hH' N) (hH'0 _) (hb _) (hb0 _)
    tensor_dotProduct_tensor (hR1 hN) hy2
  simp only [hg] at c₁ c₀ c'
  have key := abs_integral_log_sum_exp_increment_sub_le
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv (u := fun ε : ℤˣ => ((ε : ℤ) : ℝ)) (n := N)
    (δ := ε / 4) (η := ε / 2) overlap_mem_Icc Int.abs_units_cast_le_one (Nat.cast_nonneg N) hξ
    (fun x hx x' hx' h => (hδ x hx x' hx' (h.trans_lt hNd)).le)
    (g₀ := fun x => s N ^ 2 * ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1))
    (g₁ := fun x => s (N + 1) ^ 2 * ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1))
    (fun x hx x' hx' h => ?_) g₁ g₀ g' (hz N) (hw N) m₁ m₀ m' (hz0 N) (hw0 N) (fun a b => ?_)
    (fun σ τ => by rw [c₀, hHc N hN]) (fun σ τ => by rw [c', hH'c]) (hzc N) (hwc N)
  · simp only [Real.sum_units_int_exp_mul] at key
    exact key.trans_eq (by ring)
  · refine le_trans ?_ hNη
    have h1 := (hL y hy2).1 x hx
    have h2 := ((hL y hy2).2 x hx x' hx').trans (mul_le_mul_of_nonneg_left h hL0)
    calc _ = |(s (N + 1) ^ 2 - s N ^ 2) * ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1) +
          s N ^ 2 * (∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1) -
            ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x' ^ (q + 1))| := congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul (s N ^ 2), abs_of_nonneg (sq_nonneg (s N))]
          gcongr)
  · simp only [MeasurableEquiv.coe_toEquiv, MeasurableEquiv.finSuccProd_symm_apply]
    rw [c₁, hHc _ N.succ_pos, overlap_snoc]
    push_cast
    rfl

/-- **The Aizenman–Sims–Starr representation of a mixed model without a perturbation** (Panchenko,
Eq. (3.109)). This is `eventually_abs_integral_log_sum_exp_perturbed_increment_sub_le` with the
weight `0` of the perturbation. -/
theorem tendsto_integral_log_sum_exp_increment_sub {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1)) {Ω Ω' Ωz Ωw : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)] [∀ N, MeasurableSpace (Ωz N)]
    [∀ N, MeasurableSpace (Ωw N)] {P : ∀ N, Measure (Ω N)} {P' : ∀ N, Measure (Ω' N)}
    {Pz : ∀ N, Measure (Ωz N)} {Pw : ∀ N, Measure (Ωw N)} {H : ∀ N, (Fin N → ℤˣ) → Ω N → ℝ}
    {H' : ∀ N, (Fin N → ℤˣ) → Ω' N → ℝ} {z : ∀ N, (Fin N → ℤˣ) → Ωz N → ℝ}
    {w : ∀ N, (Fin N → ℤˣ) → Ωw N → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N σ ω) (P N))
    (hH' : ∀ N, HasGaussianLaw (fun ω σ => H' N σ ω) (P' N))
    (hz : ∀ N, HasGaussianLaw (fun ω σ => z N σ ω) (Pz N))
    (hw : ∀ N, HasGaussianLaw (fun ω σ => w N σ ω) (Pw N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N σ ω ∂P N = 0)
    (hH'0 : ∀ N σ, ∫ ω, H' N σ ω ∂P' N = 0) (hz0 : ∀ N σ, ∫ ω, z N σ ω ∂Pz N = 0)
    (hw0 : ∀ N σ, ∫ ω, w N σ ω ∂Pw N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N σ ω * H N τ ω ∂P N = N * ξ overlap[N, σ, τ])
    (hH'c : ∀ N σ τ, ∫ ω, H' N σ ω * H' N τ ω ∂P' N =
      (N + 1) * ξ (N * overlap[N, σ, τ] / (N + 1)))
    (hzc : ∀ N σ τ, ∫ ω, z N σ ω * z N τ ω ∂Pz N = ξ' overlap[N, σ, τ])
    (hwc : ∀ N σ τ, ∫ ω, w N σ ω * w N τ ω ∂Pw N =
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]) :
    Tendsto (fun N => ∫ ω, Real.log (∑ σ, Real.exp (H (N + 1) σ ω)) ∂P (N + 1) -
        ∫ ω, Real.log (∑ σ, Real.exp (H N σ ω)) ∂P N -
        ∫ ω', ((∫ ω, Real.log (∫ σ, 2 * Real.cosh (z N σ ω)
            ∂(Measure.count.tilted fun σ => H' N σ ω')) ∂Pz N) -
          ∫ ω, Real.log (∫ σ, Real.exp (w N σ ω)
            ∂(Measure.count.tilted fun σ => H' N σ ω')) ∂Pw N) ∂P' N) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_abs_integral_log_sum_exp_perturbed_increment_sub_le hξ hξ'
    (s := fun _ => 0) (fun _ => le_rfl) (by simp) hH hH' hz hw hH0 hH'0 hz0 hw0 hHc hH'c hzc hwc
    (half_pos hε), eventually_gt_atTop 0] with N hN hN0
  have := (hH N hN0).isProbabilityMeasure
  have := (hH _ N.succ_pos).isProbabilityMeasure
  have := (hH' N).isProbabilityMeasure
  have h := hN (fun _ => 1) fun _ => by norm_num
  simp only [zero_mul, zero_smul, zero_dotProduct, tsum_zero, add_zero] at h
  rw [integral_fun_fst fun ω => Real.log (∑ σ, Real.exp (H (N + 1) σ ω)),
    integral_fun_fst fun ω => Real.log (∑ σ, Real.exp (H N σ ω)),
    integral_fun_fst fun ω' => (∫ ω, Real.log (∫ σ, 2 * Real.cosh (z N σ ω)
        ∂(Measure.count.tilted fun σ => H' N σ ω')) ∂Pz N) -
      ∫ ω, Real.log (∫ σ, Real.exp (w N σ ω) ∂(Measure.count.tilted fun σ => H' N σ ω')) ∂Pw N]
    at h
  simp only [probReal_univ, one_smul] at h
  rw [Real.dist_eq, sub_zero]
  exact h.trans_lt (half_lt_self hε)

end SpinGlasses

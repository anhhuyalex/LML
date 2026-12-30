/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.OrnsteinUhlenbeck.Hermite
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Hypercontractivity
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Analysis.OrthogonalPolynomials.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Moments of polynomials in Gaussian variables

For a polynomial `f` of total degree at most `k` in jointly Gaussian variables and `q ≥ 2`,
`‖f‖_q ≤ (q - 1)^(k / 2) ‖f‖_2`. The number of variables does not enter, and the variables may be
correlated, degenerate and not centered.

The proof writes `f` as a combination of multivariate Hermite polynomials `H_a` of total degree
`|a| ≤ k`. As `P_t H_a = e^(-|a| t) H_a` for the Ornstein–Uhlenbeck semigroup, `f = P_t g` for the
combination `g` with the coefficients multiplied by `e^(|a| t)`. Nelson's theorem with
`e^(2t) = q - 1` gives `‖f‖_q ≤ ‖g‖_2`, and `‖g‖_2 ≤ e^(k t) ‖f‖_2` by orthogonality. The source
uses the central limit theorem and the inequality on the discrete cube instead.

## Main results

* `ProbabilityTheory.eLpNorm_sum_hermiteProd_le`: the bound for combinations of Hermite polynomials.
* `ProbabilityTheory.eLpNorm_eval_stdGaussian_le`: polynomials of a standard Gaussian vector.
* `ProbabilityTheory.IsGaussianProcess.eLpNorm_eval_le`: polynomials in the variables of a
  Gaussian process.
* `ProbabilityTheory.HasGaussianLaw.eLpNorm_eval_le`: one variable.
* `ProbabilityTheory.HasGaussianLaw.eLpNorm_eval_restrict_le`: the norm in `L²` on an event.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 5.21, for one standard Gaussian variable.
-/

public section

open MeasureTheory Polynomial Real Set TauCeti.Probability
open scoped ENNReal MatrixOrder Nat

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The orthogonality relations of the multivariate Hermite polynomials. -/
theorem integral_hermiteProd_mul_hermiteProd (a b : ι → ℕ) [Decidable (a = b)] :
    ∫ x, hermiteProd a x * hermiteProd b x ∂stdGaussian (EuclideanSpace ℝ ι) =
      if a = b then ∏ i, ((a i)! : ℝ) else 0 := by
  have h := (measurePreserving_ofLp_stdGaussian (ι := ι)).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
    fun z ↦ ∏ i, aeval (z i) (hermite (a i)) * aeval (z i) (hermite (b i))
  simp only [hermiteProd_def, ← Finset.prod_mul_distrib]
  rw [h, integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun i z ↦ aeval z (hermite (a i)) * aeval z (hermite (b i)))]
  simp only [TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with hab
  · simp [hab]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The second moment of a combination of Hermite polynomials. -/
private theorem integral_sq_sum_hermiteProd (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    ∫ x, (∑ a ∈ s, c a * hermiteProd a x) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∑ a ∈ s, c a ^ 2 * ∏ i, ((a i)! : ℝ) := by
  classical
  have hi (a b : ι → ℕ) : Integrable (fun x ↦ c a * hermiteProd a x * (c b * hermiteProd b x))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    MemLp.integrable_mul (p := 2) (q := 2) ((memLp_hermiteProd a (by simp)).const_mul (c a))
      ((memLp_hermiteProd b (by simp)).const_mul (c b))
  simp only [sq (∑ a ∈ s, _), Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hi a b]
  simp only [mul_mul_mul_comm (c a), integral_const_mul, integral_hermiteProd_mul_hermiteProd]
  rw [Finset.sum_eq_single_of_mem a ha fun b _ hb ↦ by rw [ite_eq_right hb.symm, mul_zero],
    ite_eq_left rfl, sq]

/-- **Moments of combinations of Hermite polynomials.** If all multi-indices have total degree at
most `k` and `q ≥ 2`, the norm in `L^q` is at most `(q - 1)^(k / 2)` times the norm in `L²`. -/
theorem eLpNorm_sum_hermiteProd_le {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {s : Finset (ι → ℕ)}
    (hs : ∀ a ∈ s, ∑ i, a i ≤ k) (c : (ι → ℕ) → ℝ) :
    eLpNorm (fun x ↦ ∑ a ∈ s, c a * hermiteProd a x) (ENNReal.ofReal q)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) *
        eLpNorm (fun x ↦ ∑ a ∈ s, c a * hermiteProd a x) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  have hq0 : 0 < q - 1 := by linarith
  set t : ℝ := log (q - 1) / 2
  have ht : 0 ≤ t := div_nonneg (log_nonneg (by linarith)) zero_le_two
  let d (a : ι → ℕ) : ℝ := exp ((∑ i, (a i : ℝ)) * t) * c a
  -- The combination is the image of the one with coefficients `d` under the semigroup.
  have hsemi : (fun x ↦ ∑ a ∈ s, c a * hermiteProd a x) =
      ouSemigroup t fun x ↦ ∑ a ∈ s, d a * hermiteProd a x := by
    ext x
    rw [ouSemigroup_def, integral_finsetSum _ fun a _ ↦ by
      rw [ouKernel_apply]
      exact ((hasTemperateGrowth_hermiteProd a).integrable_of_isGaussian _).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul, ← ouSemigroup_def, ouSemigroup_hermiteProd ht]
    simp only [d]
    rw [mul_mul_mul_comm, ← exp_add, ← add_mul, add_neg_cancel]
    simp only [zero_mul, exp_zero, one_mul]
  have hmem (e : (ι → ℕ) → ℝ) : MemLp (fun x ↦ ∑ a ∈ s, e a * hermiteProd a x) 2
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    memLp_finsetSum _ fun a _ ↦ (memLp_hermiteProd a (by simp)).const_mul (e a)
  have hnel : eLpNorm (fun x ↦ ∑ a ∈ s, c a * hermiteProd a x) (ENNReal.ofReal q)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
        eLpNorm (fun x ↦ ∑ a ∈ s, d a * hermiteProd a x) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
    have h := eLpNorm_ouSemigroup_le_eLpNorm_of_le ht one_le_two (q := q) (by
      rw [mul_div_cancel₀ _ two_ne_zero, exp_log hq0]
      linarith) fun x : EuclideanSpace ℝ ι ↦ ∑ a ∈ s, d a * hermiteProd a x
    rwa [← hsemi, ENNReal.ofReal_ofNat] at h
  refine hnel.trans ?_
  rw [(hmem d).eLpNorm_two_eq_ofReal_sqrt_integral, (hmem c).eLpNorm_two_eq_ofReal_sqrt_integral,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (sqrt_le_left (by positivity) |>.2 ?_)
  simp only [norm_eq_abs, sq_abs, mul_pow]
  rw [sq_sqrt (by positivity), integral_sq_sum_hermiteProd, integral_sq_sum_hermiteProd,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hexp : exp ((∑ i, (a i : ℝ)) * t) ^ 2 ≤ ((q - 1) ^ ((k : ℝ) / 2)) ^ 2 := by
    gcongr
    rw [rpow_def_of_pos hq0]
    refine exp_le_exp.2 ?_
    have h1 : ∑ i, (a i : ℝ) ≤ k := by exact_mod_cast hs a ha
    calc (∑ i, (a i : ℝ)) * t ≤ k * t := by gcongr
      _ = log (q - 1) * (k / 2) := by simp only [t]; ring
  simp only [d, mul_pow]
  rw [mul_assoc]
  gcongr

/-- A power is a combination of the Hermite polynomials of at most the same degree. -/
private theorem exists_pow_eq_sum_hermite (n : ℕ) :
    ∃ b : ℕ → ℝ, ∀ x : ℝ, x ^ n = ∑ m ∈ Finset.range (n + 1), b m * aeval x (hermite m) := by
  have h : (X ^ n : ℝ[X]) ∈ Submodule.span ℝ
      ((fun m ↦ (hermite m).map (Int.castRingHom ℝ)) '' Set.Iio (n + 1)) := by
    rw [TauCeti.OrthogonalPolynomials.isOrthogonal_map_hermite_gaussianReal.span_image_Iio,
      mem_degreeLT, degree_X_pow]
    exact_mod_cast n.lt_succ_self
  rw [← Finset.coe_range, Submodule.mem_span_image_finset_iff_exists_fun'] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x ↦ ?_⟩
  have := congrArg (eval x) hb
  simpa [eval_finsetSum, eval_map, aeval_def] using this.symm

/-- A polynomial of total degree at most `k` is a combination of the multivariate Hermite
polynomials of total degree at most `k`. -/
private theorem exists_eval_eq_sum_hermiteProd (p : MvPolynomial ι ℝ) {k : ℕ}
    (hp : p.totalDegree ≤ k) :
    ∃ (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ), (∀ a ∈ s, ∑ i, a i ≤ k) ∧
      ∀ x : EuclideanSpace ℝ ι, MvPolynomial.eval x p = ∑ a ∈ s, c a * hermiteProd a x := by
  classical
  choose b hb using exists_pow_eq_sum_hermite
  let S (m : ι →₀ ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun i ↦ Finset.range (m i + 1)
  refine ⟨p.support.biUnion S, fun a ↦ ∑ m ∈ p.support,
    if a ∈ S m then p.coeff m * ∏ i, b (m i) (a i) else 0, fun a ha ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨m, hm, ham⟩ := Finset.mem_biUnion.1 ha
    have h1 : ∑ i, a i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ ↦
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ham i))
    have h2 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at h2
    exact (h1.trans h2).trans hp
  · rw [MvPolynomial.eval_eq']
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem S hm)]
    simp only [hb, Finset.prod_univ_sum, Finset.mul_sum, hermiteProd_def,
      Finset.prod_mul_distrib, mul_assoc, S]

/-- **Moments of polynomials of a standard Gaussian vector.** For a polynomial of total degree at
most `k` and `q ≥ 2`, the norm in `L^q` is at most `(q - 1)^(k / 2)` times the norm in `L²`. -/
theorem eLpNorm_eval_stdGaussian_le {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (p : MvPolynomial ι ℝ)
    (hp : p.totalDegree ≤ k) :
    eLpNorm (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x p) (ENNReal.ofReal q)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) *
        eLpNorm (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x p) 2
          (stdGaussian (EuclideanSpace ℝ ι)) := by
  obtain ⟨s, c, hs, hc⟩ := exists_eval_eq_sum_hermiteProd p hp
  simp only [hc]
  exact eLpNorm_sum_hermiteProd_le hq hs c

/-- An affine substitution does not increase the total degree of a polynomial. -/
private theorem exists_eval_affine_eq {ι : Type*} [Finite ι] (p : MvPolynomial ι ℝ)
    (m : EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ∃ p' : MvPolynomial ι ℝ, p'.totalDegree ≤ p.totalDegree ∧
      ∀ x : EuclideanSpace ℝ ι,
        MvPolynomial.eval (m + A x : EuclideanSpace ℝ ι) p = MvPolynomial.eval x p' := by
  classical
  have := Fintype.ofFinite ι
  let f (i : ι) : MvPolynomial ι ℝ :=
    .C (m i) + ∑ j, .C (A (EuclideanSpace.single j 1) i) * .X j
  have hf (i : ι) : (f i).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  refine ⟨MvPolynomial.aeval f p, ?_, fun x ↦ ?_⟩
  · simpa using MvPolynomial.totalDegree_aeval_le p fun i _ ↦ hf i
  · have hx : A x = ∑ j, x j • A (EuclideanSpace.single j 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
      simp
    have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.aeval f).toRingHom =
        MvPolynomial.eval (m + A x : EuclideanSpace ℝ ι) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
      simp [f, hx, mul_comm]
    exact (DFunLike.congr_fun hcomp p).symm

/-- Moments of polynomials of the coordinates under any Gaussian law on a Euclidean space. -/
private theorem eLpNorm_eval_le_of_isGaussian {ι : Type*} [Finite ι] {q : ℝ} (hq : 2 ≤ q)
    (p : MvPolynomial ι ℝ) (ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian ν] :
    eLpNorm (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x p) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal ((q - 1) ^ ((p.totalDegree : ℝ) / 2)) *
        eLpNorm (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x p) 2 ν := by
  classical
  have := Fintype.ofFinite ι
  have hc : Continuous fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x p :=
    (MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 _)
  rw [eq_multivariateGaussian_covMatrix ν, multivariateGaussian,
    eLpNorm_map_measure hc.aestronglyMeasurable (by fun_prop),
    eLpNorm_map_measure hc.aestronglyMeasurable (by fun_prop)]
  obtain ⟨p', hp', h⟩ := exists_eval_affine_eq p (∫ x, x ∂ν)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (TauCeti.covMatrix ν)))
  simp only [Function.comp_def, h]
  exact eLpNorm_eval_stdGaussian_le hq p' hp'

/-- **Moments of polynomials in Gaussian variables** (Gaussian hypercontractivity). Let `X` be a
Gaussian process on any index set and let `p` be a polynomial in the variables `X t`, of total
degree at most `k`. For `q ≥ 2` the norm of `p` in `L^q` is at most `(q - 1)^(k / 2)` times its
norm in `L²`. The variables may be correlated, degenerate and not centered. -/
theorem IsGaussianProcess.eLpNorm_eval_le {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {q : ℝ} (hq : 2 ≤ q) {k : ℕ}
    (p : MvPolynomial T ℝ) (hp : p.totalDegree ≤ k) :
    eLpNorm (fun ω ↦ MvPolynomial.eval (X · ω) p) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) *
        eLpNorm (fun ω ↦ MvPolynomial.eval (X · ω) p) 2 P := by
  obtain ⟨s, r, rfl⟩ := MvPolynomial.exists_finset_rename p
  let Y (ω : Ω) : EuclideanSpace ℝ s := WithLp.toLp 2 (s.restrict (X · ω))
  have hY : HasGaussianLaw Y P :=
    (hX.hasGaussianLaw s).map (EuclideanSpace.equiv s ℝ).symm.toContinuousLinearMap
  have := hY.isGaussian_map
  have hc : Continuous fun x : EuclideanSpace ℝ s ↦ MvPolynomial.eval x r :=
    (MvPolynomial.continuous_eval r).comp (PiLp.continuous_ofLp 2 _)
  have heq : (fun ω ↦ MvPolynomial.eval (X · ω) (MvPolynomial.rename (↑) r)) =
      (fun x : EuclideanSpace ℝ s ↦ MvPolynomial.eval x r) ∘ Y := by
    ext ω
    rw [MvPolynomial.eval_rename]
    rfl
  have hdeg : r.totalDegree ≤ k := by
    rwa [MvPolynomial.totalDegree_rename_of_injective Subtype.val_injective] at hp
  rw [heq, ← eLpNorm_map_measure hc.aestronglyMeasurable hY.aemeasurable,
    ← eLpNorm_map_measure hc.aestronglyMeasurable hY.aemeasurable]
  refine (eLpNorm_eval_le_of_isGaussian hq r _).trans ?_
  gcongr
  linarith

/-- **Moments of a polynomial in one Gaussian variable.** For a polynomial of degree at most `k`
and `q ≥ 2` the norm in `L^q` is at most `(q - 1)^(k / 2)` times the norm in `L²`. -/
theorem HasGaussianLaw.eLpNorm_eval_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (p : ℝ[X])
    (hp : p.natDegree ≤ k) :
    eLpNorm (fun ω ↦ p.eval (X ω)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) * eLpNorm (fun ω ↦ p.eval (X ω)) 2 P := by
  have hproc : IsGaussianProcess (fun (_ : Unit) ↦ X) P :=
    ⟨fun I ↦ hX.map_fun (ContinuousLinearMap.pi fun _ : I ↦ .id ℝ ℝ)⟩
  let p' : MvPolynomial Unit ℝ := aeval (MvPolynomial.X ()) p
  have hdeg : p'.totalDegree ≤ k := by
    simp only [p', aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    exact (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hp
  have heval (ω : Ω) : MvPolynomial.eval (fun _ ↦ X ω) p' = p.eval (X ω) := by
    simp [p', aeval_eq_sum_range, eval_eq_sum_range, MvPolynomial.smul_eval]
  simpa only [heval] using hproc.eLpNorm_eval_le hq p' hdeg

/-- **A polynomial in one Gaussian variable on an event.** On an event `B` the norm in `L²` of a
polynomial of degree at most `k` is at most `(q - 1)^(k / 2) P(B)^(1 / 2 - 1 / q)` times its norm
on the whole space, for all `q ≥ 2`. The event need not be measurable. -/
theorem HasGaussianLaw.eLpNorm_eval_restrict_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (p : ℝ[X])
    (hp : p.natDegree ≤ k) (B : Set Ω) :
    eLpNorm (fun ω ↦ p.eval (X ω)) 2 (P.restrict B) ≤
      ENNReal.ofReal ((q - 1) ^ ((k : ℝ) / 2)) * eLpNorm (fun ω ↦ p.eval (X ω)) 2 P *
        P B ^ (1 / 2 - 1 / q) := by
  have hm : AEStronglyMeasurable (fun ω ↦ p.eval (X ω)) P :=
    p.continuous.comp_aestronglyMeasurable hX.aemeasurable.aestronglyMeasurable
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hq
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2 hm.restrict).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofNat]
  gcongr
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hX.eLpNorm_eval_le hq p hp)

end ProbabilityTheory

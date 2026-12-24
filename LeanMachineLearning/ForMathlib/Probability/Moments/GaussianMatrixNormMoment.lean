/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpMoment
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ExpSq
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianMatrixNorm

/-!
# Moments of the operator norm of a Gaussian matrix

The tail bound for the operator norm of a Gaussian matrix comes from a union bound over two nets of
the unit balls. The same argument bounds the exponential moment of the squared norm, and therefore
all its moments.

* `ProbabilityTheory.integral_exp_mul_opNorm_sq_le`: if `𝔼 exp (l ⟪y, G x⟫²) ≤ C` for all `x`, `y`
  in the unit balls, then `𝔼 exp (l ‖G‖² / 16) ≤ 5 ^ (dim E + dim F) C`.
* `ProbabilityTheory.integral_l2_opNorm_sq_pow_gaussian_le`: `𝔼 ‖G‖ ^ (2 k)` is at most a constant,
  depending on `k`, times `1 + (m + n) ^ k` for a standard Gaussian `m × n` matrix.
-/

public section

open MeasureTheory Module Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- **Exponential moment of the squared norm of a random operator** (union bound over two nets). -/
theorem integral_exp_mul_opNorm_sq_le {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {G : Ω → E →L[ℝ] F}
    (hGm : AEStronglyMeasurable (fun ω => ‖G ω‖) P) {l C : ℝ} (hl : 0 ≤ l)
    (hG : ∀ (x : E) (y : F), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      Integrable (fun ω => Real.exp (l * ⟪y, G ω x⟫ ^ 2)) P ∧
        ∫ ω, Real.exp (l * ⟪y, G ω x⟫ ^ 2) ∂P ≤ C) :
    Integrable (fun ω => Real.exp (l / 16 * ‖G ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp (l / 16 * ‖G ω‖ ^ 2) ∂P ≤ 5 ^ (finrank ℝ E + finrank ℝ F) * C := by
  obtain ⟨A, hA1, hAc, hAn⟩ := exists_finset_unitBall_net E
  obtain ⟨B, hB1, hBc, hBn⟩ := exists_finset_unitBall_net F
  obtain ⟨a₀, ha₀, -⟩ := hAn 0 (by simp)
  obtain ⟨b₀, hb₀, -⟩ := hBn 0 (by simp)
  have hle (ω : Ω) : Real.exp (l / 16 * ‖G ω‖ ^ 2) ≤
      ∑ p ∈ A ×ˢ B, Real.exp (l * ⟪p.2, G ω p.1⟫ ^ 2) := by
    obtain ⟨p, hp, hpm⟩ := (A ×ˢ B).exists_max_image (fun p => |⟪p.2, G ω p.1⟫|)
      ⟨(a₀, b₀), Finset.mk_mem_product ha₀ hb₀⟩
    have h1 : ‖G ω‖ ≤ 4 * |⟪p.2, G ω p.1⟫| := (G ω).opNorm_le_four_mul_of_net hAn hBn
      fun a ha b hb => hpm (a, b) (Finset.mk_mem_product ha hb)
    refine le_trans ?_ (Finset.single_le_sum (fun p _ => (Real.exp_pos _).le) hp)
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (by positivity : 0 ≤ l / 16)
    rw [mul_pow, sq_abs] at h2
    linarith only [h2]
  have hpi {p : E × F} (hp : p ∈ A ×ˢ B) := hG p.1 p.2 (hA1 _ (Finset.mem_product.1 hp).1)
    (hB1 _ (Finset.mem_product.1 hp).2)
  have hi := integrable_finsetSum (A ×ˢ B) fun p hp => (hpi hp).1
  have hi' : Integrable (fun ω => Real.exp (l / 16 * ‖G ω‖ ^ 2)) P :=
    hi.mono' (Real.continuous_exp.comp_aestronglyMeasurable ((hGm.pow 2).const_mul _))
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hle ω)
  have hC : 0 ≤ C := (integral_nonneg fun _ => (Real.exp_pos _).le).trans
    (hG 0 0 (by simp) (by simp)).2
  refine ⟨hi', (integral_mono hi' hi hle).trans ?_⟩
  rw [integral_finsetSum _ fun p hp => (hpi hp).1]
  refine (Finset.sum_le_card_nsmul _ _ C fun p hp => (hpi hp).2).trans ?_
  rw [nsmul_eq_mul, Finset.card_product, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ hC
  exact_mod_cast Nat.mul_le_mul hAc hBc

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A bilinear form of a standard Gaussian matrix at two points of the unit balls is a centred
Gaussian variable `Z` of variance at most one, so `𝔼 exp (Z² / 4) ≤ 2`. -/
theorem integral_exp_mul_sq_bilinear_gaussian_le {y : κ → ℝ} {x : ι → ℝ} (hy : y ⬝ᵥ y ≤ 1)
    (hx : x ⬝ᵥ x ≤ 1) :
    Integrable (fun g : κ → ι → ℝ => Real.exp (1 / 4 * (y ⬝ᵥ (Matrix.of g *ᵥ x)) ^ 2))
        (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ g : κ → ι → ℝ, Real.exp (1 / 4 * (y ⬝ᵥ (Matrix.of g *ᵥ x)) ^ 2)
          ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ≤ 2 := by
  set P := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1
  set Z : (κ → ι → ℝ) → ℝ := fun g => y ⬝ᵥ (Matrix.of g *ᵥ x)
  have hZG : HasGaussianLaw Z P :=
    HasGaussianLaw.eval (X := fun (_ : Unit) (g : κ → ι → ℝ) => y ⬝ᵥ (Matrix.of g *ᵥ x))
      (hasGaussianLaw_bilinear_family (A := Unit) (fun _ => y) fun _ => x) ()
  have h0 : ∫ g, Z g ∂P = 0 := integral_linearForm_gaussianInit y x
  have h2 : ∫ g, Z g ^ 2 ∂P ≤ 1 := by
    have := integral_gaussianMatrix_bilinear_mul_bilinear y y x x
    simp only [← sq] at this
    refine this.trans_le ?_
    have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact (mul_le_mul hy hx hx0 zero_le_one).trans_eq (one_mul 1)
  have hv : Var[Z; P] ≤ 1 :=
    (variance_le_expectation_sq hZG.aemeasurable.aestronglyMeasurable).trans h2
  have hmap := hZG.map_eq_gaussianReal
  rw [h0] at hmap
  obtain ⟨h3, h4⟩ := integral_exp_mul_sq_gaussianReal_le_two (l := 1 / 4) (v := Var[Z; P].toNNReal)
    (by rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; linarith only [hv])
  rw [← hmap] at h3 h4
  have hm : AEStronglyMeasurable (fun z : ℝ => Real.exp (1 / 4 * z ^ 2)) (P.map Z) := by fun_prop
  exact ⟨(integrable_map_measure hm hZG.aemeasurable).1 h3, by
    rwa [integral_map hZG.aemeasurable hm] at h4⟩

variable [DecidableEq ι]

/-- **Moments of the operator norm of a standard Gaussian matrix:** `𝔼 (‖G‖² / 64) ^ k` is at most
`2 ^ k (k ^ k + (1 + 2 (n + m)) ^ k)` for a matrix with `m` rows and `n` columns. -/
theorem integral_l2_opNorm_sq_pow_gaussian_le (k : ℕ) :
    Integrable (fun g : κ → ι → ℝ => (1 / 64 * ‖Matrix.of g‖ ^ 2) ^ k)
        (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ g : κ → ι → ℝ, (1 / 64 * ‖Matrix.of g‖ ^ 2) ^ k
          ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ k) := by
  set P := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1
  set G : (κ → ι → ℝ) → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    fun g => (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (Matrix.of g)
  have hGn (g : κ → ι → ℝ) : ‖G g‖ = ‖Matrix.of g‖ := (Matrix.l2_opNorm_def _).symm
  have hc : Continuous fun g : κ → ι → ℝ => ‖Matrix.of g‖ :=
    continuous_norm.comp (continuous_matrix fun k i => (continuous_apply i).comp
      (continuous_apply k))
  have hbil (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      Integrable (fun g => Real.exp (1 / 4 * ⟪y, G g x⟫ ^ 2)) P ∧
        ∫ g, Real.exp (1 / 4 * ⟪y, G g x⟫ ^ 2) ∂P ≤ 2 := by
    have hx' : x.ofLp ⬝ᵥ x.ofLp ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (norm_nonneg _) hx
      rw [EuclideanSpace.real_norm_sq_eq] at h
      simpa only [dotProduct, ← sq] using h
    have hy' : y.ofLp ⬝ᵥ y.ofLp ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (norm_nonneg _) hy
      rw [EuclideanSpace.real_norm_sq_eq] at h
      simpa only [dotProduct, ← sq] using h
    have e (g : κ → ι → ℝ) : ⟪y, G g x⟫ = y.ofLp ⬝ᵥ (Matrix.of g *ᵥ x.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    simp only [e]
    exact integral_exp_mul_sq_bilinear_gaussian_le hy' hx'
  obtain ⟨h1, h2⟩ := integral_exp_mul_opNorm_sq_le (P := P) (G := G)
    (by simpa only [hGn] using hc.aestronglyMeasurable) (by norm_num) hbil
  have e (g : κ → ι → ℝ) : (1 / 4 : ℝ) / 16 * ‖G g‖ ^ 2 = 1 / 64 * ‖Matrix.of g‖ ^ 2 := by
    rw [hGn]
    ring
  simp only [e, finrank_euclideanSpace] at h1 h2
  refine integral_pow_le_of_integral_exp_le (.of_forall fun g => by positivity) h1
    (h2.trans ?_) k
  rw [Real.exp_add, mul_comm ((5 : ℝ) ^ _)]
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)
    linarith only [this]
  have h6 : (5 : ℝ) ^ (Fintype.card ι + Fintype.card κ) ≤
      Real.exp (2 * (Fintype.card ι + Fintype.card κ)) := by
    refine (pow_le_pow_left₀ (by norm_num) h5 _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  exact mul_le_mul (by linarith only [Real.add_one_le_exp 1]) h6 (by positivity)
    (Real.exp_pos _).le

end ProbabilityTheory

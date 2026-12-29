/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PerronGrowth
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.TransferMatrix
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.WalshTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCylinderLimit

/-!
# The largest eigenvalue of the row transfer matrix of the square-lattice Ising model

The symmetric transfer matrix of periodic rows of `2 q` spins has a positive eigenvector, whose
eigenvalue is the exponential of the free energy per row of the infinitely long cylinder, that is
Onsager's product over the antiperiodic momenta.

## Main results

* `Ising.exists_pos_mulVec_rowTransfer`: the largest eigenvalue and its positive eigenvector.
* `Ising.exists_walsh_top_eigenvector`: that eigenvector is the fermion pair state of the Walsh
  basis, and the two-point functions of the row are matrix elements of its coefficients.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117–149.
* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
-/

public section

open Finset Matrix Filter ProbabilityTheory
open scoped Topology symmDiff

namespace Ising

/-- **The largest eigenvalue of the row transfer matrix** (Onsager). For periodic rows of `2 q`
spins, the symmetric transfer matrix has an eigenvector with positive entries, and its eigenvalue is
`(2 cosh K₂) ^ (2 q)` times the product over the antiperiodic momenta `θ` of
`(T + √(T² - 4 tanh² K₂)) / 2`, with `T` the trace of the matrix of the momentum `θ`. -/
theorem exists_pos_mulVec_rowTransfer (q : ℕ) (K₁ K₂ : ℝ) :
    let w : (Fin (q + q) → ℤˣ) → ℝ := fun s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : Matrix (Fin (q + q) → ℤˣ) (Fin (q + q) → ℤˣ) ℝ := .of fun s s' ↦
      √(w s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w s')
    ∃ u : (Fin (q + q) → ℤˣ) → ℝ, (∀ s, 0 < u s) ∧ A *ᵥ u =
      Real.exp ((q + q : ℕ) * Real.log (2 * Real.cosh K₂) +
        ∑ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let T := (1 + Real.tanh K₂ ^ 2) * Real.cosh (2 * K₁) -
            (1 - Real.tanh K₂ ^ 2) * Real.sinh (2 * K₁) * Real.cos θ
          Real.log ((T + √(T ^ 2 - 4 * Real.tanh K₂ ^ 2)) / 2)) • u := by
  intro w A
  have hw (s) : 0 < √(w s) := Real.sqrt_pos.2 (Real.exp_pos _)
  obtain ⟨r, hr, u, hu, hAu, hlim⟩ := exists_pos_mulVec_eq_smul_tendsto_log (A := A)
    fun s s' ↦ mul_pos (mul_pos (hw s) (Real.exp_pos _)) (hw s')
  have h := (tendsto_log_sum_exp_cylinder_div K₁ K₂ q).congr fun m : ℕ ↦
    congrArg (fun Z ↦ Real.log Z / (m + 1)) (dotProduct_symmetric_pow_mulVec w
      (fun s ↦ (Real.exp_pos _).le)
      (fun s s' ↦ Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ))) m).symm
  refine ⟨u, hu, ?_⟩
  rw [hAu, ← tendsto_nhds_unique (hlim _ hw) h, Real.exp_log hr]

/-- The real or the imaginary part of a complex eigenvector of a real matrix with a real
eigenvalue is a real eigenvector; one of the two keeps a given entry nonzero. -/
private lemma exists_real_eigenvector {n : Type*} [Fintype n] {M : Matrix n n ℝ} {μ : ℝ}
    {v : n → ℂ} (h : M.map Complex.ofReal *ᵥ v = (μ : ℂ) • v) {i : n} (hi : v i ≠ 0) :
    ∃ x : n → ℝ, x i ≠ 0 ∧ M *ᵥ x = μ • x := by
  have key (f : ℂ →ₗ[ℝ] ℝ) : M *ᵥ (f ∘ v) = μ • (f ∘ v) := by
    funext j
    have hj := congrArg f (congrFun h j)
    simpa [mulVec, dotProduct, map_sum, ← Complex.real_smul] using hj
  by_cases hre : (v i).re = 0
  · exact ⟨Complex.imLm ∘ v, fun him ↦ hi (Complex.ext hre him), key _⟩
  · exact ⟨Complex.reLm ∘ v, hre, key _⟩

/-- The eigenvalue of the fermion pair state, with the factor of the coupling between the rows, is
the exponential of the free energy per row. -/
private lemma exp_freeEnergy_eq_prod (q : ℕ) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) :
    Real.exp ((q + q : ℕ) * Real.log (2 * Real.cosh K₂) +
        ∑ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let T := (1 + Real.tanh K₂ ^ 2) * Real.cosh (2 * K₁) -
            (1 - Real.tanh K₂ ^ 2) * Real.sinh (2 * K₁) * Real.cos θ
          Real.log ((T + √(T ^ 2 - 4 * Real.tanh K₂ ^ 2)) / 2)) =
      (2 * Real.cosh K₂) ^ (q + q) * ∏ p : Fin q,
        let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
        let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
        let b := Real.tanh K₂ * (Real.sinh (2 * K₁) * Real.sin θ)
        let c := Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)
        (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2 := by
  have hc : 0 < 2 * Real.cosh K₂ := mul_pos two_pos (Real.cosh_pos _)
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hc, Real.exp_sum]
  refine congrArg _ (prod_congr rfl fun p _ ↦ ?_)
  dsimp only
  set θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
  set t := Real.tanh K₂
  have hsinh : 0 < Real.sinh (2 * K₁) := Real.sinh_pos_iff.2 (by positivity)
  have hlt : Real.sinh (2 * K₁) < Real.cosh (2 * K₁) := Real.sinh_lt_cosh _
  have h1 : Real.sinh (2 * K₁) * Real.cos θ ≤ Real.sinh (2 * K₁) :=
    mul_le_of_le_one_right hsinh.le (Real.cos_le_one _)
  have h2 : -Real.sinh (2 * K₁) ≤ Real.sinh (2 * K₁) * Real.cos θ := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hsinh.le
    linarith
  set a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ with ha
  set c := t ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ) with hc'
  have hT : (1 + t ^ 2) * Real.cosh (2 * K₁) -
      (1 - t ^ 2) * Real.sinh (2 * K₁) * Real.cos θ = a + c := by
    rw [ha, hc']
    ring
  have hdisc : (a - c) ^ 2 + 4 * (t * (Real.sinh (2 * K₁) * Real.sin θ)) ^ 2 =
      (a + c) ^ 2 - 4 * t ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq (2 * K₁)
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [ha, hc']
    linear_combination (-4 * t ^ 2) * hcs + (4 * t ^ 2 * Real.sinh (2 * K₁) ^ 2) * hsc
  have ha0 : 0 < a := by linarith
  have hc0 : 0 ≤ c := mul_nonneg (sq_nonneg _) (by linarith)
  rw [hT, hdisc, Real.exp_log]
  have := Real.sqrt_nonneg ((a + c) ^ 2 - 4 * t ^ 2)
  linarith

/-- An eigenvector of the Walsh-basis transfer operator `H D H` gives the eigenvector
`√w · W (H v)` of the symmetric transfer matrix of the spin basis. -/
private lemma rowTransfer_mulVec_walsh {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ)
    (w : (ι → ℤˣ) → ℝ) (hw : ∀ s, 0 ≤ w s) (D : Matrix (Finset ι) (Finset ι) ℝ)
    (hD : diagonal w * walshMatrix ι = walshMatrix ι * D) {t : ℝ}
    (ht' : Real.tanh K = t ^ 2) {v : Finset ι → ℝ} {μ : ℝ}
    (hv : (diagonal (fun S ↦ t ^ #S) * D * diagonal fun S ↦ t ^ #S) *ᵥ v = μ • v) :
    let u := fun s ↦ √(w s) * (walshMatrix ι *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ v)) s
    (.of fun s s' ↦ √(w s) * Real.exp (∑ i, K * (s i : ℝ) * (s' i : ℝ)) * √(w s')) *ᵥ u =
      ((2 * Real.cosh K) ^ Fintype.card ι * μ) • u := by
  intro u
  set H : Matrix (Finset ι) (Finset ι) ℝ := diagonal fun S ↦ t ^ #S with hH
  set E : Matrix (ι → ℤˣ) (ι → ℤˣ) ℝ :=
    .of fun s s' ↦ Real.exp (∑ i, K * (s i : ℝ) * (s' i : ℝ))
  have hE : E * walshMatrix ι =
      walshMatrix ι * ((2 * Real.cosh K) ^ Fintype.card ι • (H * H)) := by
    refine (of_exp_mul_walshMatrix fun _ : ι ↦ K).trans (congrArg _ ?_)
    rw [hH, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg _ (funext fun S ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, prod_const, prod_const, card_univ, ht', ← pow_mul,
      mul_comm 2, pow_mul, sq, mul_pow, mul_pow]
  have hwu : (fun s ↦ √(w s) * u s) = walshMatrix ι *ᵥ (D *ᵥ (H *ᵥ v)) := by
    have h : (fun s ↦ √(w s) * u s) = diagonal w *ᵥ (walshMatrix ι *ᵥ (H *ᵥ v)) := by
      funext s
      rw [mulVec_diagonal]
      simp only [u, ← mul_assoc, Real.mul_self_sqrt (hw s)]
      rfl
    rw [h, mulVec_mulVec, hD, ← mulVec_mulVec]
  funext s
  have h : (.of fun s s' ↦ √(w s) * Real.exp (∑ i, K * (s i : ℝ) * (s' i : ℝ)) * √(w s') :
      Matrix (ι → ℤˣ) (ι → ℤˣ) ℝ) *ᵥ u = fun s ↦ √(w s) * (E *ᵥ fun s' ↦ √(w s') * u s') s := by
    funext s
    simp only [mulVec, dotProduct, of_apply, E, mul_sum, mul_assoc]
  have hmu : H *ᵥ (D *ᵥ (H *ᵥ v)) = μ • v := by
    rw [mulVec_mulVec, mulVec_mulVec, hv]
  rw [h]
  dsimp only
  rw [hwu, mulVec_mulVec, hE, ← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec, hmu,
    ← mulVec_smul, smul_smul, mulVec_smul, mulVec_smul]
  simp only [u, Pi.smul_apply, smul_eq_mul]
  ring

/-- The two-point functions of an eigenvector `√w · W (H v)`, in terms of the coefficients `v`. -/
private lemma sum_walsh_mul_sq_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → ℤˣ) → ℝ) (hw : ∀ s, 0 ≤ w s) (D : Matrix (Finset ι) (Finset ι) ℝ)
    (hD : diagonal w * walshMatrix ι = walshMatrix ι * D) {t : ℝ} (ht : 0 < t)
    {v : Finset ι → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hv : (diagonal (fun S ↦ t ^ #S) * D * diagonal fun S ↦ t ^ #S) *ᵥ v = μ • v)
    (B : Finset ι) :
    let u := fun s ↦ √(w s) * (walshMatrix ι *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ v)) s
    (∑ s, walsh B s * u s ^ 2) / ∑ s, u s ^ 2 =
      (∑ S, t ^ #(B ∆ S) * v (B ∆ S) * ((t ^ #S)⁻¹ * v S)) / ∑ S, v S ^ 2 := by
  intro u
  set g : Finset ι → ℝ := diagonal (fun S ↦ t ^ #S) *ᵥ v with hg
  set g' : Finset ι → ℝ := fun S ↦ (t ^ #S)⁻¹ * v S with hg'
  have hgS (S : Finset ι) : g S = t ^ #S * v S := mulVec_diagonal _ _ _
  have hDg : D *ᵥ g = μ • g' := by
    funext S
    have h := congrFun hv S
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, ← hg] at h
    simp only [hg', Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← mul_assoc, mul_comm μ, mul_assoc, ← h, inv_mul_cancel_left₀ (pow_pos ht _).ne']
  have husq (s : ι → ℤˣ) : u s ^ 2 = (walshMatrix ι *ᵥ g) s * (μ * (walshMatrix ι *ᵥ g') s) := by
    have h : w s * (walshMatrix ι *ᵥ g) s = (walshMatrix ι *ᵥ (D *ᵥ g)) s := by
      rw [← mulVec_diagonal w, mulVec_mulVec, hD, ← mulVec_mulVec]
    rw [hDg, mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
    simp only [u, ← hg]
    rw [mul_pow, Real.sq_sqrt (hw s), ← h]
    ring
  have hsum (B : Finset ι) : ∑ s, walsh B s * u s ^ 2 =
      (μ * 2 ^ Fintype.card ι) * ∑ S, g (B ∆ S) * g' S := by
    rw [mul_assoc, ← sum_walsh_mul_walshMatrix_mulVec, mul_sum]
    exact sum_congr rfl fun s _ ↦ by rw [husq]; ring
  have h0 : ∑ s, u s ^ 2 = (μ * 2 ^ Fintype.card ι) * ∑ S, v S ^ 2 := by
    have h := hsum ∅
    have he (S : Finset ι) : ∅ ∆ S = S := by rw [← bot_eq_empty, bot_symmDiff]
    simp only [walsh, prod_empty, one_mul, he] at h
    rw [h]
    refine congrArg _ (sum_congr rfl fun S _ ↦ ?_)
    rw [hgS]
    simp only [hg']
    field_simp
  rw [hsum, h0, mul_div_mul_left _ _ (mul_ne_zero hμ (pow_ne_zero _ two_ne_zero))]
  simp only [hgS, hg']

/-- **The top eigenvector of the row transfer matrix is a fermion pair state**, and the
correlations of the spins of one row in it are matrix elements of its Walsh coefficients `v`.
Here `v` is the eigenvector of the Walsh-basis operator `H D H` with a nonzero vacuum component, and
`t = tanh K₂`. -/
theorem exists_walsh_top_eigenvector {q : ℕ} (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) :
    let w : (Fin (q + q) → ℤˣ) → ℝ := fun s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : Matrix (Fin (q + q) → ℤˣ) (Fin (q + q) → ℤˣ) ℝ := .of fun s s' ↦
      √(w s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w s')
    let t := √(Real.tanh K₂)
    ∃ v : Finset (Fin (q + q)) → ℝ, v ∅ ≠ 0 ∧
      let u := fun s ↦
        √(w s) * (walshMatrix (Fin (q + q)) *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ v)) s
      A *ᵥ u = ((2 * Real.cosh K₂) ^ (q + q) * ∏ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
          let b := Real.tanh K₂ * (Real.sinh (2 * K₁) * Real.sin θ)
          let c := Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)
          (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2) • u ∧
      (∀ s, 0 < u s) ∧ ∀ B : Finset (Fin (q + q)),
        (∑ s, walsh B s * u s ^ 2) / ∑ s, u s ^ 2 =
          (∑ S, t ^ #(B ∆ S) * v (B ∆ S) * ((t ^ #S)⁻¹ * v S)) / ∑ S, v S ^ 2 := by
  intro w A t
  have ht0 : 0 < Real.tanh K₂ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK₂) (Real.cosh_pos _)
  have ht : 0 < t := Real.sqrt_pos.2 ht0
  have hw (s) : 0 < w s := Real.exp_pos _
  obtain ⟨z, hz, hzv⟩ := exists_transfer_eigenvector hq hK₁ hK₂
  obtain ⟨x, hx, hxv⟩ := exists_real_eigenvector hzv hz
  obtain ⟨uP, huP, hAP⟩ := exists_pos_mulVec_rowTransfer q K₁ K₂
  rw [exp_freeEnergy_eq_prod q hK₁] at hAP
  set D := ((List.finRange (q + q)).map fun j ↦ Real.cosh K₁ • (1 : Matrix _ _ ℝ) +
    Real.sinh K₁ • (Function.Involutive.toPerm _
      (symmDiff_left_involutive ({j, finRotate _ j} : Finset (Fin (q + q))))).permMatrix ℝ).prod
  have hD : diagonal w * walshMatrix (Fin (q + q)) = walshMatrix (Fin (q + q)) * D :=
    rowWeight_mul_walshMatrix hq K₁
  have hAu := rowTransfer_mulVec_walsh K₂ w (fun s ↦ (hw s).le) D hD
    (Real.sq_sqrt ht0.le).symm hxv
  rw [Fintype.card_fin] at hAu
  obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul (A := A)
    (fun s s' ↦ mul_pos (mul_pos (Real.sqrt_pos.2 (hw s)) (Real.exp_pos _))
      (Real.sqrt_pos.2 (hw s'))) huP hAP hAu
  set u₀ := fun s ↦ √(w s) * (walshMatrix (Fin (q + q)) *ᵥ
    (diagonal (fun S ↦ t ^ #S) *ᵥ x)) s with hu₀
  have hc0 : c ≠ 0 := fun h ↦ hx <| by
    have hW : diagonal (fun S ↦ t ^ #S) *ᵥ x = 0 :=
      walshMatrix_mulVec_injective <| funext fun s ↦ by
        have := congrFun hc s
        rw [h, zero_smul] at this
        rw [mulVec_zero]
        exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_pos.2 (hw s)).ne'
    have h1 := congrFun hW ∅
    rwa [mulVec_diagonal, card_empty, pow_zero, one_mul] at h1
  have hu : (fun s ↦ √(w s) * (walshMatrix (Fin (q + q)) *ᵥ
      (diagonal (fun S ↦ t ^ #S) *ᵥ (c⁻¹ • x))) s) = uP := by
    funext s
    rw [mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    change c⁻¹ * u₀ s = uP s
    rw [congrFun hc s, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc0]
  have hxv' := congrArg (c⁻¹ • ·) hxv
  simp only [← mulVec_smul, smul_comm c⁻¹] at hxv'
  refine ⟨c⁻¹ • x, mul_ne_zero (inv_ne_zero hc0) hx, ?_⟩
  refine ⟨hu ▸ hAP, fun s ↦ (huP s).trans_eq (congrFun hu s).symm, fun B ↦ ?_⟩
  exact sum_walsh_mul_sq_div w (fun s ↦ (hw s).le) D hD ht
    (right_ne_zero_of_mul (exp_freeEnergy_eq_prod q hK₁ ▸ Real.exp_ne_zero _)) hxv' B

end Ising

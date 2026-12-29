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
  basis, and the two-point functions of the row are matrix elements of flips in its symmetric form.
* `Ising.exists_row_correlation_eq_det`: the two-point function of a row is a determinant.

## References

* E. W. Montroll, R. B. Potts, J. C. Ward, *Correlations and spontaneous magnetization of the
  two-dimensional Ising model*, J. Math. Phys. 4 (1963), 308–322.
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
    rw [mulVec_linearMap_comp, Complex.coe_algebraMap, h]
    funext j
    exact (congrArg f Complex.real_smul.symm).trans (map_smul f μ (v j))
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

/-- The two-point functions of the square of a Walsh expansion. -/
private lemma sum_walsh_mul_sq_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℤˣ) → ℝ} {x : Finset ι → ℝ} (h : ∀ s, u s = (walshMatrix ι *ᵥ x) s)
    (B : Finset ι) :
    (∑ s, walsh B s * u s ^ 2) / ∑ s, u s ^ 2 = (∑ S, x (B ∆ S) * x S) / ∑ S, x S ^ 2 := by
  have hsum (B : Finset ι) :
      ∑ s, walsh B s * u s ^ 2 = 2 ^ Fintype.card ι * ∑ S, x (B ∆ S) * x S := by
    rw [← sum_walsh_mul_walshMatrix_mulVec]
    exact sum_congr rfl fun s _ ↦ by rw [h, sq, mul_assoc]
  have h0 : ∑ s, u s ^ 2 = 2 ^ Fintype.card ι * ∑ S, x S ^ 2 := by
    have he (S : Finset ι) : ∅ ∆ S = S := by rw [← bot_eq_empty, bot_symmDiff]
    have h := hsum ∅
    simp only [walsh, prod_empty, one_mul, he] at h
    simpa only [sq] using h
  rw [hsum, h0, mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]

/-- **A complex eigenvector carried into the Perron line is a multiple of a real one.** An
injective linear map `G` sends real eigenvectors of `M` to eigenvectors of the positive matrix `A`
for its Perron eigenvalue. Then every complex eigenvector of `M` for `μ` is a multiple of the
preimage of the Perron eigenvector. -/
private lemma exists_eq_smul_ofReal_of_perron {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} (hA : ∀ i j, 0 < A i j) {u : m → ℝ} (hu : ∀ i, 0 < u i) {r : ℝ}
    (hAu : A *ᵥ u = r • u) {M : Matrix n n ℝ} {μ : ℝ} (G : (n → ℝ) →ₗ[ℝ] (m → ℝ))
    (hG : Function.Injective G) (hM : ∀ y, M *ᵥ y = μ • y → A *ᵥ G y = r • G y)
    {v : n → ℝ} (hv : G v = u) {z : n → ℂ} (hz : M.map Complex.ofReal *ᵥ z = (μ : ℂ) • z) :
    ∃ κ : ℂ, z = κ • (Complex.ofReal ∘ v) := by
  have key (f : ℂ →ₗ[ℝ] ℝ) : ∃ a : ℝ, f ∘ z = a • v := by
    have hf : M *ᵥ (f ∘ z) = μ • (f ∘ z) := by
      rw [mulVec_linearMap_comp, Complex.coe_algebraMap, hz]
      funext j
      exact (congrArg f Complex.real_smul.symm).trans (map_smul f μ (z j))
    obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hA hu hAu (hM _ hf)
    exact ⟨c, hG <| by rw [hc, map_smul, hv]⟩
  obtain ⟨a, ha⟩ := key Complex.reLm
  obtain ⟨b, hb⟩ := key Complex.imLm
  refine ⟨⟨a, b⟩, funext fun i ↦ Complex.ext ?_ ?_⟩
  · simpa [Complex.mul_re] using congrFun ha i
  · simpa [Complex.mul_im] using congrFun hb i

/-- A matrix annihilating the image of a nonzero complex multiple of a real vector annihilates the
image of the real vector. -/
private lemma annihilate_ofReal_of_smul {n : Type*} [Fintype n] (B : Matrix n n ℝ) {κ : ℂ}
    {v : n → ℝ} {a : n} (hz : (κ • (Complex.ofReal ∘ v)) a ≠ 0) (Φ : Matrix n n ℂ)
    (h : Φ *ᵥ (B.map Complex.ofReal *ᵥ (κ • (Complex.ofReal ∘ v))) = 0) :
    Φ *ᵥ (Complex.ofRealHom ∘ (B *ᵥ v)) = 0 := by
  have hκ : κ ≠ 0 := fun h0 ↦ hz <| by rw [h0, zero_smul, Pi.zero_apply]
  have hmap : B.map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) = Complex.ofRealHom ∘ (B *ᵥ v) :=
    funext fun i ↦ (Complex.ofRealHom.map_mulVec B v i).symm
  rw [mulVec_smul, mulVec_smul, hmap] at h
  exact (smul_eq_zero.1 h).resolve_left hκ

/-- The linear map `y ↦ √w · W (H y)` from the Walsh basis to the spin basis is injective. -/
private lemma sqrt_mul_walshMatrix_mul_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : (ι → ℤˣ) → ℝ} (hw : ∀ s, 0 < w s) {t : ℝ} (ht : 0 < t) :
    Function.Injective
      (diagonal (fun s ↦ √(w s)) * walshMatrix ι * diagonal fun S ↦ t ^ #S).mulVecLin := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have hW : diagonal (fun S ↦ t ^ #S) *ᵥ y = 0 :=
    walshMatrix_mulVec_injective <| funext fun s ↦ by
      have h := congrFun hy s
      rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal] at h
      rw [mulVec_zero]
      exact (mul_eq_zero.1 h).resolve_left (Real.sqrt_pos.2 (hw s)).ne'
  funext S
  have h := congrFun hW S
  rw [mulVec_diagonal] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ ht.ne')

/-- A vector `x` with a nonzero vacuum component whose image `√w · W (H x)` is an eigenvector of a
positive matrix for its Perron eigenvalue has a nonzero multiple whose image is the Perron
eigenvector. -/
private lemma exists_smul_sqrt_mul_walshMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : (ι → ℤˣ) → ℝ} (hw : ∀ s, 0 < w s) {t : ℝ} (ht : 0 < t)
    {A : Matrix (ι → ℤˣ) (ι → ℤˣ) ℝ} (hA : ∀ i j, 0 < A i j) {u : (ι → ℤˣ) → ℝ}
    (hu : ∀ s, 0 < u s) {r : ℝ} (hAu : A *ᵥ u = r • u) {x : Finset ι → ℝ} (hx : x ∅ ≠ 0)
    (hAx : A *ᵥ (fun s ↦ √(w s) * (walshMatrix ι *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ x)) s) =
      r • fun s ↦ √(w s) * (walshMatrix ι *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ x)) s) :
    ∃ d : ℝ, d ≠ 0 ∧ (fun s ↦
      √(w s) * (walshMatrix ι *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ (d • x))) s) = u := by
  obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hA hu hAu hAx
  have hc0 : c ≠ 0 := fun h ↦ hx <| by
    have hG := sqrt_mul_walshMatrix_mul_injective hw ht
    refine congrFun (hG (a₁ := x) (a₂ := 0) ?_) ∅
    rw [map_zero]
    funext s
    have := congrFun hc s
    rw [h, zero_smul] at this
    rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
    exact this
  refine ⟨c⁻¹, inv_ne_zero hc0, funext fun s ↦ ?_⟩
  have h := congrFun hc s
  rw [Pi.smul_apply, smul_eq_mul] at h
  rw [mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, h,
    inv_mul_cancel_left₀ hc0]

/-- The fermion pair state of the Walsh basis gives a positive eigenvector of the largest
eigenvalue of the row transfer matrix, and the symmetric form of the state has `2 q`
annihilators. -/
private lemma exists_row_pairState {q : ℕ} (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) :
    let w : (Fin (q + q) → ℤˣ) → ℝ := fun s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : Matrix (Fin (q + q) → ℤˣ) (Fin (q + q) → ℤˣ) ℝ := .of fun s s' ↦
      √(w s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w s')
    let t := √(Real.tanh K₂)
    let D := ((List.finRange (q + q)).map fun j ↦
      Real.cosh (K₁ / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K₁ / 2) •
        (Function.Involutive.toPerm _
          (symmDiff_left_involutive ({j, finRotate _ j} : Finset (Fin (q + q))))).permMatrix ℝ).prod
    ∃ v : Finset (Fin (q + q)) → ℝ, v ∅ ≠ 0 ∧
      let x := D *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ v)
      let u := fun s ↦
        √(w s) * (walshMatrix (Fin (q + q)) *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ v)) s
      A *ᵥ u = ((2 * Real.cosh K₂) ^ (q + q) * ∏ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
          let b := Real.tanh K₂ * (Real.sinh (2 * K₁) * Real.sin θ)
          let c := Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)
          (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2) • u ∧
      (∀ s, 0 < u s) ∧ ∃ l : Fin (q + q) → (Fin (q + q) → ℂ) × (Fin (q + q) → ℂ),
        LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)) ∧
          ∀ i, (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).1 +
            (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).2)ᵀ) *ᵥ
              (Complex.ofRealHom ∘ x) = 0 := by
  intro w A t D'
  have ht0 : 0 < Real.tanh K₂ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK₂) (Real.cosh_pos _)
  have ht : 0 < t := Real.sqrt_pos.2 ht0
  have hw (s) : 0 < w s := Real.exp_pos _
  obtain ⟨z, hz, hzv, l, hl, hann⟩ := exists_transfer_eigenvector hq hK₁ hK₂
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
  obtain ⟨d, hd, hu⟩ := exists_smul_sqrt_mul_walshMatrix_eq hw ht
    (fun s s' ↦ mul_pos (mul_pos (Real.sqrt_pos.2 (hw s)) (Real.exp_pos _))
      (Real.sqrt_pos.2 (hw s')) : ∀ s s', 0 < A s s') huP hAP hx hAu
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, z = κ • (Complex.ofReal ∘ (d • x)) := by
    have hG (y : Finset (Fin (q + q)) → ℝ) :
        (diagonal (fun s ↦ √(w s)) * walshMatrix (Fin (q + q)) *
          diagonal fun S ↦ t ^ #S).mulVecLin y = fun s ↦
            √(w s) * (walshMatrix (Fin (q + q)) *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ y)) s :=
      funext fun s ↦ by
        rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
    refine exists_eq_smul_ofReal_of_perron (A := A)
      (fun s s' ↦ mul_pos (mul_pos (Real.sqrt_pos.2 (hw s)) (Real.exp_pos _))
        (Real.sqrt_pos.2 (hw s'))) huP hAP _ (sqrt_mul_walshMatrix_mul_injective hw ht)
      (fun y hy ↦ ?_) ((hG _).trans hu) hzv
    rw [hG]
    have h := rowTransfer_mulVec_walsh K₂ w (fun s ↦ (hw s).le) D hD (Real.sq_sqrt ht0.le).symm hy
    rwa [Fintype.card_fin] at h
  refine ⟨d • x, mul_ne_zero (hd) hx, hu ▸ hAP,
    fun s ↦ (huP s).trans_eq (congrFun hu s).symm, l, hl, fun i ↦ ?_⟩
  rw [mulVec_mulVec]
  exact annihilate_ofReal_of_smul _ (hκ ▸ hz) _ (hκ ▸ hann i)

/-- **The top eigenvector of the row transfer matrix is a fermion pair state**, and the
correlations of the spins of one row in it are matrix elements of the flips in the vector
`x = D H v`. Here `v` is the eigenvector of the Walsh-basis operator with a nonzero vacuum
component, `H = diag (√(tanh K₂) ^ #S)`, and `D` is the square root of the row weight in the Walsh
basis, so `x` is the symmetric form of the eigenvector. -/
theorem exists_walsh_top_eigenvector {q : ℕ} (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) :
    let w : (Fin (q + q) → ℤˣ) → ℝ := fun s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : Matrix (Fin (q + q) → ℤˣ) (Fin (q + q) → ℤˣ) ℝ := .of fun s s' ↦
      √(w s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w s')
    let t := √(Real.tanh K₂)
    let D := ((List.finRange (q + q)).map fun j ↦
      Real.cosh (K₁ / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K₁ / 2) •
        (Function.Involutive.toPerm _
          (symmDiff_left_involutive ({j, finRotate _ j} : Finset (Fin (q + q))))).permMatrix ℝ).prod
    ∃ v : Finset (Fin (q + q)) → ℝ, v ∅ ≠ 0 ∧
      let x := D *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ v)
      let u := fun s ↦
        √(w s) * (walshMatrix (Fin (q + q)) *ᵥ (diagonal (fun S ↦ t ^ #S) *ᵥ v)) s
      A *ᵥ u = ((2 * Real.cosh K₂) ^ (q + q) * ∏ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
          let b := Real.tanh K₂ * (Real.sinh (2 * K₁) * Real.sin θ)
          let c := Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)
          (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2) • u ∧
      (∀ s, 0 < u s) ∧ (∀ B : Finset (Fin (q + q)),
        (∑ s, walsh B s * u s ^ 2) / ∑ s, u s ^ 2 = (∑ S, x (B ∆ S) * x S) / ∑ S, x S ^ 2) ∧
      ∃ l : Fin (q + q) → (Fin (q + q) → ℂ) × (Fin (q + q) → ℂ),
        LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)) ∧
          ∀ i, (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).1 +
            (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).2)ᵀ) *ᵥ
              (Complex.ofRealHom ∘ x) = 0 := by
  intro w A t D'
  obtain ⟨v, hv, hA, hu, l, hl, hann⟩ := exists_row_pairState hq hK₁ hK₂
  refine ⟨v, hv, hA, hu, fun B ↦ ?_, l, hl, hann⟩
  refine sum_walsh_mul_sq_div (fun s ↦ ?_) B
  have hsqrt : diagonal (fun s ↦ √(w s)) * walshMatrix (Fin (q + q)) =
      walshMatrix (Fin (q + q)) * D' := by
    refine Eq.trans (congrArg (diagonal · * _) (funext fun s ↦ ?_))
      (rowWeight_mul_walshMatrix hq (K₁ / 2))
    rw [← Real.exp_half, sum_div]
    exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)
  rw [← mulVec_diagonal (fun s ↦ √(w s)), mulVec_mulVec, hsqrt, ← mulVec_mulVec]

/-- **The two-point function of a row as a determinant.** For periodic rows of `2 q` spins, the
largest eigenvalue of the transfer matrix has a positive eigenvector `u`, and there is a real vector
`x` of the Fock space such that for all consecutive sites `i 0 ⋖ ⋯ ⋖ i N` of the row, the
correlation of the spins at the two ends in the state `u ^ 2` is the determinant of the nearest
two-point functions in `x` of the Majorana operators `c† - c` and `c† + c`. (E. W. Montroll,
R. B. Potts, J. C. Ward, J. Math. Phys. 4, 1963, 308–322, by Pfaffians.) -/
theorem exists_row_correlation_eq_det {q : ℕ} (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) :
    let w : (Fin (q + q) → ℤˣ) → ℝ := fun s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : Matrix (Fin (q + q) → ℤˣ) (Fin (q + q) → ℤˣ) ℝ := .of fun s s' ↦
      √(w s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w s')
    ∃ (r : ℝ) (u : (Fin (q + q) → ℤˣ) → ℝ) (x : Finset (Fin (q + q)) → ℝ),
      (∀ s, 0 < u s) ∧ A *ᵥ u = r • u ∧ x ⬝ᵥ x ≠ 0 ∧
      ∀ (N : ℕ) (i : Fin (N + 1) → Fin (q + q)), (∀ k : Fin N, i k.castSucc ⋖ i k.succ) →
        (∑ s, (s (i 0) : ℝ) * (s (i (Fin.last N)) : ℝ) * u s ^ 2) / ∑ s, u s ^ 2 =
          (Matrix.of fun j k : Fin N ↦ x ⬝ᵥ
            ((fermionCreation ℝ (i j.castSucc) - (fermionCreation ℝ (i j.castSucc))ᵀ) *ᵥ
              ((fermionCreation ℝ (i k.succ) + (fermionCreation ℝ (i k.succ))ᵀ) *ᵥ x)) /
            (x ⬝ᵥ x)).det := by
  intro w A
  obtain ⟨v, -, hA, hu, hcorr, l, hl, hann⟩ := exists_walsh_top_eigenvector hq hK₁ hK₂
  set x := ((List.finRange (q + q)).map fun j ↦
    Real.cosh (K₁ / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K₁ / 2) •
      (Function.Involutive.toPerm _
        (symmDiff_left_involutive ({j, finRotate _ j} : Finset (Fin (q + q))))).permMatrix ℝ).prod
    *ᵥ (diagonal (fun S ↦ √(Real.tanh K₂) ^ #S) *ᵥ v) with hx
  have hsq : ∑ S, x S ^ 2 = x ⬝ᵥ x := sum_congr rfl fun S _ ↦ sq _
  have hx0 : x ⬝ᵥ x ≠ 0 := fun h0 ↦ by
    have h1 := hcorr ∅
    have he (S : Finset (Fin (q + q))) : ∅ ∆ S = S := by rw [← bot_eq_empty, bot_symmDiff]
    simp only [walsh, prod_empty, one_mul, he] at h1
    have hpos : 0 < ∑ s, (√(w s) * (walshMatrix (Fin (q + q)) *ᵥ
        (diagonal (fun S ↦ √(Real.tanh K₂) ^ #S) *ᵥ v)) s) ^ 2 :=
      sum_pos (fun s _ ↦ pow_pos (hu s) 2) univ_nonempty
    rw [div_self hpos.ne'] at h1
    simp only [← sq] at h1
    rw [hsq, h0, div_zero] at h1
    exact one_ne_zero h1
  refine ⟨_, _, x, hu, hA, hx0, fun N i hi ↦ ?_⟩
  have hmono : StrictMono i := Fin.strictMono_iff_lt_succ.2 fun k ↦ (hi k).lt
  rcases N.eq_zero_or_pos with rfl | hN
  · have h1 (s : Fin (q + q) → ℤˣ) : (s (i 0) : ℝ) * (s (i (Fin.last 0)) : ℝ) = 1 := by
      rw [Fin.last_zero, ← sq, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
      simp
    rw [det_isEmpty]
    simp only [h1, one_mul]
    exact div_self (sum_pos (fun s _ ↦ pow_pos (hu s) 2) univ_nonempty).ne'
  have hne : i 0 ≠ i (Fin.last N) := (hmono (Fin.pos_iff_ne_zero.2 fun h ↦ hN.ne'
    (congrArg Fin.val h))).ne
  have hwalsh (s : Fin (q + q) → ℤˣ) : (s (i 0) : ℝ) * (s (i (Fin.last N)) : ℝ) =
      walsh ({i 0} ∆ {i (Fin.last N)}) s := by
    have h : ({i 0} : Finset (Fin (q + q))) ∆ {i (Fin.last N)} = {i 0, i (Fin.last N)} := by
      rw [(disjoint_singleton.2 hne).symmDiff_eq_sup, ← insert_eq]
    rw [h, walsh, prod_pair hne]
  simp only [hwalsh]
  rw [hcorr, hsq]
  exact sum_symmDiff_mul_div_eq_det hx0 hl hann i hi

end Ising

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
import Mathlib.RingTheory.RootsOfUnity.Complex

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
* `Ising.exists_row_correlation_eq_det_momentum`: its entries as sums over the momenta, a Toeplitz
  determinant at finite width.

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

/- The entries `a`, `b` of the matrix of the momentum `θ`, the difference `d` between its largest
eigenvalue and `a`, and the ratio `𝜌` of the two coefficients of the pair of momenta `± θ` in the
symmetric row state. -/
local notation "𝒶[" K₁ ", " θ "]" =>
  (Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ)
local notation "𝒷[" K₁ ", " K₂ ", " θ "]" =>
  (Real.tanh K₂ * (Real.sinh (2 * K₁) * Real.sin θ))
local notation "𝒸[" K₁ ", " K₂ ", " θ "]" =>
  (Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ))
local notation "𝒹[" K₁ ", " K₂ ", " θ "]" =>
  ((𝒶[K₁, θ] + 𝒸[K₁, K₂, θ] +
    √((𝒶[K₁, θ] - 𝒸[K₁, K₂, θ]) ^ 2 + 4 * 𝒷[K₁, K₂, θ] ^ 2)) / 2 - 𝒶[K₁, θ])
local notation "𝜌[" K₁ ", " K₂ ", " θ "]" =>
  ((Real.sinh K₁ * Real.sin θ * 𝒷[K₁, K₂, θ] +
      (Real.cosh K₁ + Real.sinh K₁ * Real.cos θ) * (Real.tanh K₂ * 𝒹[K₁, K₂, θ])) /
    ((Real.cosh K₁ - Real.sinh K₁ * Real.cos θ) * 𝒷[K₁, K₂, θ] +
      Real.sinh K₁ * Real.sin θ * (Real.tanh K₂ * 𝒹[K₁, K₂, θ])))
local notation "𝛉[" q ", " p "]" => ((2 * (Fin.val (n := q) p : ℕ) + 1) * Real.pi / (q + q : ℕ))
/- McCoy and Wu's function `(1 - α₁ e^{iθ}) (1 - α₂ e^{-iθ})`, with `α₁ = tanh K₁ e^{-2 K₂}` and
`α₂ = e^{-2 K₂} / tanh K₁`. -/
local notation "𝐏[" K₁ ", " K₂ ", " θ "]" =>
  ((1 - ((Real.tanh K₁ * Real.exp (-(2 * K₂)) : ℝ) : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)) *
    (1 - ((Real.exp (-(2 * K₂)) / Real.tanh K₁ : ℝ) : ℂ) *
      Complex.exp (-((θ : ℝ) * Complex.I))))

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

/-- A linear relation between two operators on the image of a nonzero complex multiple of a real
vector holds on the image of the real vector. -/
private lemma relation_ofReal_of_smul {n : Type*} [Fintype n] (B : Matrix n n ℝ) {κ : ℂ}
    (hκ : κ ≠ 0) {v : n → ℝ} {Φ Φ' : Matrix n n ℂ} {s : ℂ}
    (h : Φ *ᵥ (B.map Complex.ofReal *ᵥ (κ • (Complex.ofReal ∘ v))) =
      s • (Φ' *ᵥ (B.map Complex.ofReal *ᵥ (κ • (Complex.ofReal ∘ v))))) :
    Φ *ᵥ (Complex.ofRealHom ∘ (B *ᵥ v)) = s • (Φ' *ᵥ (Complex.ofRealHom ∘ (B *ᵥ v))) := by
  have hmap : B.map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) = Complex.ofRealHom ∘ (B *ᵥ v) :=
    funext fun i ↦ (Complex.ofRealHom.map_mulVec B v i).symm
  rw [mulVec_smul, mulVec_smul, mulVec_smul, hmap, smul_comm] at h
  exact smul_right_injective _ hκ h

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

/-- A complex eigenvector of the Walsh-basis operator for the eigenvalue of the fermion pair state,
with a nonzero vacuum component, is a multiple of a real vector whose image `√w · W (H v)` is the
positive eigenvector of the row transfer matrix. -/
private lemma exists_row_realVector {q : ℕ} (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) {z : Finset (Fin (q + q)) → ℂ} (hz : z ∅ ≠ 0)
    (hzv : ((diagonal fun S : Finset (Fin (q + q)) ↦ √(Real.tanh K₂) ^ #S) *
        ((List.finRange (q + q)).map fun j ↦ Real.cosh K₁ • (1 : Matrix _ _ ℝ) +
          Real.sinh K₁ • (Function.Involutive.toPerm _
            (symmDiff_left_involutive ({j, finRotate _ j} :
              Finset (Fin (q + q))))).permMatrix ℝ).prod *
        diagonal fun S : Finset (Fin (q + q)) ↦ √(Real.tanh K₂) ^ #S).map Complex.ofReal *ᵥ z =
      ((∏ p : Fin q,
        let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
        let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
        let b := Real.tanh K₂ * (Real.sinh (2 * K₁) * Real.sin θ)
        let c := Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)
        (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2 : ℝ) : ℂ) • z) :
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
      (∀ s, 0 < u s) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ z = κ • (Complex.ofReal ∘ v) := by
  intro w A t
  have ht0 : 0 < Real.tanh K₂ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK₂) (Real.cosh_pos _)
  have ht : 0 < t := Real.sqrt_pos.2 ht0
  have hw (s) : 0 < w s := Real.exp_pos _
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
  refine ⟨d • x, mul_ne_zero hd hx, hu ▸ hAP,
    fun s ↦ (huP s).trans_eq (congrFun hu s).symm, κ, ?_, hκ⟩
  exact fun h0 ↦ hz <| by rw [hκ, h0, zero_smul, Pi.zero_apply]

/-- The top eigenvector of the row transfer matrix, with the annihilators of its symmetric form
and the relations of its momentum modes. -/
private lemma exists_row_fermionState {q : ℕ} (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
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
      (∃ l : Fin (q + q) → (Fin (q + q) → ℂ) × (Fin (q + q) → ℂ),
        LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)) ∧
          ∀ i, (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).1 +
            (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).2)ᵀ) *ᵥ
              (Complex.ofRealHom ∘ x) = 0) ∧
      ∀ p : Fin q,
        let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
        let W : Fin (q + q) → Fin (q + q) → ℂ := fun k j ↦ z ^ ((2 * (k : ℕ) + 1) * j)
        let C := Fintype.linearCombination ℂ (fermionCreation ℂ (ι := Fin (q + q)))
        (C (W (p.castAdd q)))ᵀ *ᵥ (Complex.ofRealHom ∘ x) =
            (-(((𝜌[K₁, K₂, 𝛉[q, p]] : ℝ) : ℂ) * Complex.I)) •
              (C (W (p.castAdd q)) *ᵥ (Complex.ofRealHom ∘ x)) ∧
          (C (W (p.castAdd q).rev))ᵀ *ᵥ (Complex.ofRealHom ∘ x) =
            (((𝜌[K₁, K₂, 𝛉[q, p]] : ℝ) : ℂ) * Complex.I) •
              (C (W (p.castAdd q).rev) *ᵥ (Complex.ofRealHom ∘ x)) := by
  intro w A t D'
  obtain ⟨z, hz, hzv, ⟨l, hl, hann⟩, hrel⟩ := exists_transfer_eigenvector hq hK₁ hK₂
  obtain ⟨v, hv, hA, hu, κ, hκ, rfl⟩ := exists_row_realVector hq hK₁ hK₂ hz hzv
  refine ⟨v, hv, hA, hu, fun B ↦ ?_, ⟨l, hl, fun i ↦ ?_⟩, fun p ↦ ?_⟩
  rotate_left
  · rw [mulVec_mulVec]
    have h := relation_ofReal_of_smul _ hκ (Φ' := 0) (s := 0) ((hann i).trans (zero_smul ℂ _).symm)
    rwa [zero_smul] at h
  · intro z' W C
    simp only [mulVec_mulVec]
    exact ⟨relation_ofReal_of_smul _ hκ (hrel p).1, relation_ofReal_of_smul _ hκ (hrel p).2⟩
  refine sum_walsh_mul_sq_div (fun s ↦ ?_) B
  have hsqrt : diagonal (fun s ↦ √(w s)) * walshMatrix (Fin (q + q)) =
      walshMatrix (Fin (q + q)) * D' := by
    refine Eq.trans (congrArg (diagonal · * _) (funext fun s ↦ ?_))
      (rowWeight_mul_walshMatrix hq (K₁ / 2))
    rw [← Real.exp_half, sum_div]
    exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)
  rw [← mulVec_diagonal (fun s ↦ √(w s)), mulVec_mulVec, hsqrt, ← mulVec_mulVec]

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
  obtain ⟨v, hv, hA, hu, hcorr, hl, -⟩ := exists_row_fermionState hq hK₁ hK₂
  exact ⟨v, hv, hA, hu, hcorr, hl⟩

/-- The plane waves at the momentum `θ` of a pair and at the reflected momentum `-θ`. -/
private lemma planeWave_pair_apply {q : ℕ} (hq : q ≠ 0) (p : Fin q) (c : Fin (q + q)) :
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
    z ^ ((2 * (p.castAdd q : ℕ) + 1) * c) =
        Complex.exp (((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * (c : ℕ) : ℝ) * Complex.I) ∧
      z ^ ((2 * ((p.castAdd q).rev : ℕ) + 1) * c) =
        Complex.exp (-(((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * (c : ℕ) : ℝ) *
          Complex.I)) := by
  intro z
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hz : z ^ (2 * (q + q)) = 1 := (Complex.isPrimitiveRoot_exp _ (by omega)).pow_eq_one
  have hw : z ^ ((2 * (p.castAdd q : ℕ) + 1) * c) =
      Complex.exp (((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * (c : ℕ) : ℝ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    simp only [Fin.val_castAdd]
    push_cast
    field_simp
  refine ⟨hw, ?_⟩
  rw [Complex.exp_neg, ← hw]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, ← add_mul]
  have : 2 * ((p.castAdd q).rev : ℕ) + 1 + (2 * (p.castAdd q : ℕ) + 1) = 2 * (q + q) := by
    rw [Fin.val_rev]
    simp only [Fin.val_castAdd]
    omega
  rw [this, pow_mul, hz, one_pow]

/-- **A circulant of the antiperiodic momenta.** A matrix diagonal on the plane waves of the `2 q`
antiperiodic momenta, with conjugate eigenvalues `α ± β i` at `± θ`, is real, with the entry
`q⁻¹ ∑ (α cos (θ (a - b)) - β sin (θ (a - b)))` over the momenta `θ ∈ (0, π)`. -/
private lemma planeWave_mul_diagonal_mul_apply {q : ℕ} (hq : q ≠ 0) {h : Fin (q + q) → ℂ}
    {α β : Fin q → ℝ} (h₁ : ∀ p : Fin q, h (p.castAdd q) = α p + β p * Complex.I)
    (h₂ : ∀ p : Fin q, h (p.castAdd q).rev = α p - β p * Complex.I) (a b : Fin (q + q)) :
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
    ((of fun (a k : Fin (q + q)) ↦ z ^ ((2 * (k : ℕ) + 1) * a)) * diagonal h *
        of fun (k a : Fin (q + q)) ↦
          ((q + q : ℕ) : ℂ)⁻¹ * z ^ ((2 * (k.rev : ℕ) + 1) * a)) a b =
      (((q : ℝ)⁻¹ * ∑ p : Fin q,
        (α p * Real.cos ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * ((a : ℕ) - (b : ℕ))) -
          β p * Real.sin ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * ((a : ℕ) - (b : ℕ)))) : ℝ) :
            ℂ) := by
  intro z
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hz : z ^ (2 * (q + q)) = 1 := (Complex.isPrimitiveRoot_exp _ (by omega)).pow_eq_one
  have hw (p : Fin q) (c : Fin (q + q)) : z ^ ((2 * (p.castAdd q : ℕ) + 1) * c) =
      Complex.exp (((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * (c : ℕ) : ℝ) * Complex.I) :=
    (planeWave_pair_apply hq p c).1
  have hr (p : Fin q) (c : Fin (q + q)) : z ^ ((2 * ((p.castAdd q).rev : ℕ) + 1) * c) =
      Complex.exp (-(((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * (c : ℕ) : ℝ) * Complex.I)) :=
    (planeWave_pair_apply hq p c).2
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, of_apply]
  rw [Fin.sum_univ_eq_sum_add_rev, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  set x : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * (a : ℕ) with hx
  set y : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * (b : ℕ) with hy
  have hxy : (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * ((a : ℕ) - (b : ℕ)) = x - y := by
    rw [hx, hy, mul_sub]
  have e₁ : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-((y : ℂ) * Complex.I)) =
      Complex.cos (x - y : ℝ) + Complex.sin (x - y : ℝ) * Complex.I := by
    rw [← Complex.exp_add, ← Complex.exp_mul_I]
    push_cast
    ring_nf
  have e₂ : Complex.exp (-((x : ℂ) * Complex.I)) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.cos (x - y : ℝ) - Complex.sin (x - y : ℝ) * Complex.I := by
    have h : Complex.exp (-((x : ℂ) * Complex.I)) * Complex.exp ((y : ℂ) * Complex.I) =
        Complex.exp (((-(x - y) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [h, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, neg_mul,
      ← sub_eq_add_neg]
  have hn : ((q + q : ℕ) : ℂ) = 2 * q := by push_cast; ring
  simp only [Fin.rev_rev, hw, hr, h₁, h₂, ← hx, ← hy, hxy, hn, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_sin]
  rw [← Complex.ofReal_sub x y]
  linear_combination ((α p + β p * Complex.I) * (2 * q : ℂ)⁻¹) * e₁ +
    ((α p - β p * Complex.I) * (2 * q : ℂ)⁻¹) * e₂ +
    ((β p : ℂ) * Complex.sin (x - y : ℝ) * (q : ℂ)⁻¹) * Complex.I_sq

/-- A positive vector `u` whose correlations are the flip matrix elements of a real quasi-free
state `x` has two-point functions given by determinants. -/
private lemma row_correlation_eq_det_of_state {n : ℕ} {u : (Fin n → ℤˣ) → ℝ}
    {x : Finset (Fin n) → ℝ} (hu : ∀ s, 0 < u s)
    (hcorr : ∀ B : Finset (Fin n),
      (∑ s, walsh B s * u s ^ 2) / ∑ s, u s ^ 2 = (∑ S, x (B ∆ S) * x S) / ∑ S, x S ^ 2)
    {l : Fin n → (Fin n → ℂ) × (Fin n → ℂ)}
    (hl : LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)))
    (hann : ∀ i, (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).1 +
      (Fintype.linearCombination ℂ (fermionCreation ℂ) (l i).2)ᵀ) *ᵥ (Complex.ofRealHom ∘ x) = 0) :
    x ⬝ᵥ x ≠ 0 ∧
      ∀ (N : ℕ) (i : Fin (N + 1) → Fin n), (∀ k : Fin N, i k.castSucc ⋖ i k.succ) →
        (∑ s, (s (i 0) : ℝ) * (s (i (Fin.last N)) : ℝ) * u s ^ 2) / ∑ s, u s ^ 2 =
          (Matrix.of fun j k : Fin N ↦ x ⬝ᵥ
            ((fermionCreation ℝ (i j.castSucc) - (fermionCreation ℝ (i j.castSucc))ᵀ) *ᵥ
              ((fermionCreation ℝ (i k.succ) + (fermionCreation ℝ (i k.succ))ᵀ) *ᵥ x)) /
            (x ⬝ᵥ x)).det := by
  have hsq : ∑ S, x S ^ 2 = x ⬝ᵥ x := sum_congr rfl fun S _ ↦ sq _
  have hx0 : x ⬝ᵥ x ≠ 0 := fun h0 ↦ by
    have h1 := hcorr ∅
    have he (S : Finset (Fin n)) : ∅ ∆ S = S := by rw [← bot_eq_empty, bot_symmDiff]
    simp only [walsh, prod_empty, one_mul, he] at h1
    have hpos : 0 < ∑ s, u s ^ 2 :=
      sum_pos (fun s _ ↦ pow_pos (hu s) 2) univ_nonempty
    rw [div_self hpos.ne'] at h1
    simp only [← sq] at h1
    rw [hsq, h0, div_zero] at h1
    exact one_ne_zero h1
  refine ⟨hx0, fun N i hi ↦ ?_⟩
  have hmono : StrictMono i := Fin.strictMono_iff_lt_succ.2 fun k ↦ (hi k).lt
  rcases N.eq_zero_or_pos with rfl | hN
  · have h1 (s : Fin n → ℤˣ) : (s (i 0) : ℝ) * (s (i (Fin.last 0)) : ℝ) = 1 := by
      rw [Fin.last_zero, ← sq, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
      simp
    rw [det_isEmpty]
    simp only [h1, one_mul]
    exact div_self (sum_pos (fun s _ ↦ pow_pos (hu s) 2) univ_nonempty).ne'
  have hne : i 0 ≠ i (Fin.last N) := (hmono (Fin.pos_iff_ne_zero.2 fun h ↦ hN.ne'
    (congrArg Fin.val h))).ne
  have hwalsh (s : Fin n → ℤˣ) : (s (i 0) : ℝ) * (s (i (Fin.last N)) : ℝ) =
      walsh ({i 0} ∆ {i (Fin.last N)}) s := by
    have h : ({i 0} : Finset (Fin n)) ∆ {i (Fin.last N)} = {i 0, i (Fin.last N)} := by
      rw [(disjoint_singleton.2 hne).symmDiff_eq_sup, ← insert_eq]
    rw [h, walsh, prod_pair hne]
  simp only [hwalsh]
  rw [hcorr, hsq]
  exact sum_symmDiff_mul_div_eq_det hx0 hl hann i hi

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
  obtain ⟨hx0, h⟩ := row_correlation_eq_det_of_state hu hcorr hl hann
  exact ⟨_, _, _, hu, hA, hx0, h⟩

/-- The Cayley transform of the imaginary number `-ρ i`. -/
private lemma cayley_neg_mul_I (ρ : ℝ) :
    -(1 + -((ρ : ℂ) * Complex.I)) / (1 - -((ρ : ℂ) * Complex.I)) =
      (((ρ ^ 2 - 1) / (1 + ρ ^ 2) : ℝ) : ℂ) + ((2 * ρ / (1 + ρ ^ 2) : ℝ) : ℂ) * Complex.I := by
  have h : (1 : ℂ) + ρ ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + ρ ^ 2 ≠ 0)
  have h' : (1 : ℂ) + ρ * Complex.I ≠ 0 := fun h0 ↦ by
    simpa using congrArg Complex.re h0
  rw [sub_neg_eq_add]
  push_cast
  field_simp
  linear_combination (-2 * (ρ : ℂ) ^ 2) * Complex.I_sq

/-- The momentum relations of a state, mode by mode: the annihilation of the plane wave `k` is
`g k` times its creation, with `g = ∓ρ i` at the two momenta of a pair. -/
private lemma exists_mode_ratios {q : ℕ} {y : Finset (Fin (q + q)) → ℂ} {ρ : Fin q → ℝ}
    {W : Fin (q + q) → Fin (q + q) → ℂ}
    (hrel : ∀ p : Fin q,
      let C := Fintype.linearCombination ℂ (fermionCreation ℂ (ι := Fin (q + q)))
      (C (W (p.castAdd q)))ᵀ *ᵥ y = (-((ρ p : ℂ) * Complex.I)) • (C (W (p.castAdd q)) *ᵥ y) ∧
        (C (W (p.castAdd q).rev))ᵀ *ᵥ y =
          ((ρ p : ℂ) * Complex.I) • (C (W (p.castAdd q).rev) *ᵥ y)) :
    ∃ g : Fin (q + q) → ℂ, (∀ p : Fin q, g (p.castAdd q) = -((ρ p : ℂ) * Complex.I)) ∧
      (∀ p : Fin q, g (p.castAdd q).rev = (ρ p : ℂ) * Complex.I) ∧ (∀ k, g k ≠ 1) ∧
      ∀ k, (Fintype.linearCombination ℂ (fermionCreation ℂ) (W k))ᵀ *ᵥ y =
        g k • (Fintype.linearCombination ℂ (fermionCreation ℂ) (W k) *ᵥ y) := by
  set g : Fin (q + q) → ℂ :=
    Fin.append (fun p ↦ -((ρ p : ℂ) * Complex.I)) (fun p ↦ (ρ p.rev : ℂ) * Complex.I) with hg
  have hrev (p : Fin q) : (p.castAdd q).rev = Fin.natAdd q p.rev := by
    rw [Fin.rev_castAdd]
    exact Fin.ext (by simp [add_comm])
  have g₁ (p : Fin q) : g (p.castAdd q) = -((ρ p : ℂ) * Complex.I) := Fin.append_left ..
  have g₂ (p : Fin q) : g (p.castAdd q).rev = (ρ p : ℂ) * Complex.I := by
    rw [hrev, hg, Fin.append_right, Fin.rev_rev]
  have hpair (k : Fin (q + q)) : ∃ p : Fin q, k = p.castAdd q ∨ k = (p.castAdd q).rev := by
    refine Fin.addCases (motive := fun k ↦
      ∃ p : Fin q, k = p.castAdd q ∨ k = (p.castAdd q).rev) (fun p ↦ ⟨p, .inl rfl⟩)
      (fun p ↦ ⟨p.rev, .inr ?_⟩) k
    rw [hrev, Fin.rev_rev]
  refine ⟨g, g₁, g₂, fun k h ↦ ?_, fun k ↦ ?_⟩
  · have hre : (g k).re = 0 := by
      obtain ⟨p, rfl | rfl⟩ := hpair k
      · simp [g₁]
      · simp [g₂]
    rw [h, Complex.one_re] at hre
    exact one_ne_zero hre
  · obtain ⟨p, rfl | rfl⟩ := hpair k
    · rw [g₁]
      exact (hrel p).1
    · rw [g₂]
      exact (hrel p).2

/-- **The Majorana two-point functions of a real state with prescribed momentum relations.** -/
private lemma majorana_div_eq_sum {q : ℕ} (hq : q ≠ 0) {x : Finset (Fin (q + q)) → ℝ}
    {ρ : Fin q → ℝ} (hx : x ⬝ᵥ x ≠ 0)
    (hrel : ∀ p : Fin q,
      let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
      let W : Fin (q + q) → Fin (q + q) → ℂ := fun k j ↦ z ^ ((2 * (k : ℕ) + 1) * j)
      let C := Fintype.linearCombination ℂ (fermionCreation ℂ (ι := Fin (q + q)))
      (C (W (p.castAdd q)))ᵀ *ᵥ (Complex.ofRealHom ∘ x) =
          (-((ρ p : ℂ) * Complex.I)) • (C (W (p.castAdd q)) *ᵥ (Complex.ofRealHom ∘ x)) ∧
        (C (W (p.castAdd q).rev))ᵀ *ᵥ (Complex.ofRealHom ∘ x) =
          ((ρ p : ℂ) * Complex.I) • (C (W (p.castAdd q).rev) *ᵥ (Complex.ofRealHom ∘ x)))
    (a b : Fin (q + q)) :
    x ⬝ᵥ ((fermionCreation ℝ a - (fermionCreation ℝ a)ᵀ) *ᵥ
        ((fermionCreation ℝ b + (fermionCreation ℝ b)ᵀ) *ᵥ x)) / (x ⬝ᵥ x) =
      (q : ℝ)⁻¹ * ∑ p : Fin q,
        let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
        let d : ℝ := ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)
        ((ρ p ^ 2 - 1) * Real.cos (θ * d) - 2 * ρ p * Real.sin (θ * d)) / (1 + ρ p ^ 2) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ)) with hz
  set P : Matrix (Fin (q + q)) (Fin (q + q)) ℂ :=
    of fun (a k : Fin (q + q)) ↦ z ^ ((2 * (k : ℕ) + 1) * a) with hP
  set Q : Matrix (Fin (q + q)) (Fin (q + q)) ℂ := of fun (k a : Fin (q + q)) ↦
    ((q + q : ℕ) : ℂ)⁻¹ * z ^ ((2 * (k.rev : ℕ) + 1) * a) with hQ
  have hQP : Q * P = 1 :=
    (Complex.isPrimitiveRoot_exp (2 * (q + q)) (by omega)).inv_smul_pow_odd_rev_mul_pow_odd
  have hP' (k : Fin (q + q)) : (fun a ↦ P a k) = fun j : Fin (q + q) ↦
      z ^ ((2 * (k : ℕ) + 1) * j) := rfl
  obtain ⟨g, g₁, g₂, hg1, hann'⟩ :=
    exists_mode_ratios (W := fun (k j : Fin (q + q)) ↦ z ^ ((2 * (k : ℕ) + 1) * j)) hrel
  have hann (k : Fin (q + q)) :
      (Fintype.linearCombination ℂ (fermionCreation ℂ) fun a ↦ P a k)ᵀ *ᵥ
          (Complex.ofRealHom ∘ x) = g k •
        ((Fintype.linearCombination ℂ (fermionCreation ℂ) fun a ↦ P a k) *ᵥ
          (Complex.ofRealHom ∘ x)) := by
    rw [hP']
    exact hann' k
  set G : Matrix (Fin (q + q)) (Fin (q + q)) ℝ := of fun a b ↦ -((q : ℝ)⁻¹ * ∑ p : Fin q,
    ρ p * Real.sin ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) * ((a : ℕ) - (b : ℕ)))) with hG
  have hGt : Gᵀ = -G := by
    ext a b
    simp only [hG, transpose_apply, of_apply, Matrix.neg_apply, neg_neg]
    rw [← mul_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
    rw [← mul_neg, ← Real.sin_neg, ← mul_neg, neg_sub]
  have hGc : G.map Complex.ofRealHom = -(P * diagonal g * Q) := by
    ext a b
    have h := planeWave_mul_diagonal_mul_apply hq (h := g) (α := 0) (β := fun p ↦ -ρ p)
      (fun p ↦ by simp [g₁]) (fun p ↦ by simp [g₂]) a b
    rw [Matrix.neg_apply, h, map_apply, hG, of_apply, map_neg]
    refine congrArg _ (congrArg Complex.ofReal (congrArg _ (sum_congr rfl fun p _ ↦ ?_)))
    rw [Pi.zero_apply]
    ring
  have h := congrFun (congrFun (map_of_dotProduct_majorana_eq_of_mode_annihilate
    (mul_eq_one_comm.1 hQP) hQP hg1 hann hGt hGc) a) b
  have hm := planeWave_mul_diagonal_mul_apply hq (h := fun k ↦ -(1 + g k) / (1 - g k))
    (α := fun p ↦ (ρ p ^ 2 - 1) / (1 + ρ p ^ 2)) (β := fun p ↦ 2 * ρ p / (1 + ρ p ^ 2))
    (fun p ↦ by rw [g₁]; exact cayley_neg_mul_I (ρ p))
    (fun p ↦ by
      rw [g₂]
      have := cayley_neg_mul_I (-ρ p)
      simp only [Complex.ofReal_neg, neg_mul, neg_neg, neg_sq, mul_neg, neg_div] at this ⊢
      rw [this, ← sub_eq_add_neg]) a b
  rw [map_apply, Matrix.smul_apply, hm, smul_eq_mul, of_apply] at h
  rw [div_eq_iff hx, mul_comm _ (x ⬝ᵥ x)]
  refine Complex.ofReal_injective (h.trans ?_)
  rw [← Complex.ofReal_mul]
  refine congrArg Complex.ofReal (congrArg _ (congrArg _ (sum_congr rfl fun p _ ↦ ?_)))
  ring

/-- Along consecutive elements of `Fin n` the value increases by one. -/
private lemma val_eq_val_zero_add {n N : ℕ} {i : Fin (N + 1) → Fin n}
    (hi : ∀ k : Fin N, i k.castSucc ⋖ i k.succ) (m : Fin (N + 1)) :
    (i m : ℕ) = i 0 + m := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih =>
    have h := Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 (hi k))
    rw [← h, ih, Fin.val_castSucc, Fin.val_succ, add_assoc]

/-- The real part of `-(1 - i ρ)² / (1 + ρ²) e^{ix}`. -/
private lemma re_neg_sq_div_mul_exp (ρ x : ℝ) :
    (-(1 - (ρ : ℂ) * Complex.I) ^ 2 / ((1 + ρ ^ 2 : ℝ) : ℂ) *
        Complex.exp ((x : ℝ) * Complex.I)).re =
      ((ρ ^ 2 - 1) * Real.cos x - 2 * ρ * Real.sin x) / (1 + ρ ^ 2) := by
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  congr 1
  simp [pow_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

/-- If `μ (r₀ - i r₁)² = -k e P (r₀² + r₁²)` with `μ, k > 0` and `|e| = 1`, then the unit complex
number `-(r₀ - i r₁)² / (r₀² + r₁²)` is `e P / |P|`. -/
private lemma eq_unit_mul_of_mul_sq_eq {k μ r₀ r₁ ρ : ℝ} {e P : ℂ} (hr : 0 < r₀) (hμ : 0 < μ)
    (hk : 0 < k) (he : ‖e‖ = 1)
    (h : (μ : ℂ) * (r₀ - r₁ * Complex.I) ^ 2 =
      ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) * -((k : ℂ) * (e * P)))
    (hρ : ρ = r₁ / r₀) :
    -(1 - (ρ : ℂ) * Complex.I) ^ 2 / ((1 + ρ ^ 2 : ℝ) : ℂ) = e * (P / ((‖P‖ : ℝ) : ℂ)) := by
  have hr' : (r₀ : ℂ) ≠ 0 := mod_cast hr.ne'
  have hμ' : (μ : ℂ) ≠ 0 := mod_cast hμ.ne'
  have hN : ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg _)).ne'
  have h1 : -(1 - (ρ : ℂ) * Complex.I) ^ 2 / ((1 + ρ ^ 2 : ℝ) : ℂ) =
      -(r₀ - r₁ * Complex.I) ^ 2 / ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) := by
    have hN' : (r₀ : ℂ) ^ 2 + (r₁ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hN
    rw [hρ]
    push_cast
    field_simp
  have h2 : -(r₀ - r₁ * Complex.I) ^ 2 / ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) =
      ((k / μ : ℝ) : ℂ) * (e * P) := by
    rw [div_eq_iff hN, Complex.ofReal_div]
    field_simp
    linear_combination -h
  have hn : k / μ * ‖P‖ = 1 := by
    have hw : ‖(r₀ : ℂ) - r₁ * Complex.I‖ ^ 2 = r₀ ^ 2 + r₁ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    have := congrArg norm h2
    rw [norm_div, norm_neg, norm_pow, hw, Complex.norm_real, norm_mul, norm_mul, he, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), div_self (Complex.ofReal_ne_zero.1 hN)] at this
    exact this.symm
  rw [h1, h2, eq_inv_of_mul_eq_one_left hn, Complex.ofReal_inv]
  ring

/-- The traceless part of `M diag(1, t²) M`, for `M = C + S (-c σ_z + s σ_x)`, applied to the
image `(r₀, r₁) = M diag(1, t) (b, d)` of an eigenvector `(b, d)` of `diag(1, t) M² diag(1, t)`. -/
private lemma traceless_mulVec_eq {C S c s t b d l : ℝ} (hC : C ^ 2 - S ^ 2 = 1)
    (hc : c ^ 2 + s ^ 2 = 1) (e₁ : (C ^ 2 + S ^ 2 - 2 * S * C * c) * b + b * d = l * b)
    (e₂ : b * b + t ^ 2 * (C ^ 2 + S ^ 2 + 2 * S * C * c) * d = l * d) :
    let r₀ := (C - S * c) * b + S * s * (t * d)
    let r₁ := S * s * b + (C + S * c) * (t * d)
    let u := (1 - t ^ 2) / 2 * (1 + 2 * S ^ 2 * c ^ 2) - (1 + t ^ 2) * (S * C * c)
    let v := (1 + t ^ 2) * (S * C * s) - (1 - t ^ 2) * (S ^ 2 * c * s)
    let μ := l - (C ^ 2 + S ^ 2 - 2 * S * C * c +
      t ^ 2 * (C ^ 2 + S ^ 2 + 2 * S * C * c)) / 2
    b = t * (2 * S * C * s) → u * r₀ + v * r₁ = μ * r₀ ∧ v * r₀ - u * r₁ = μ * r₁ := by
  intro r₀ r₁ u v μ hb
  subst hb
  constructor
  · linear_combination (C - S * c) * e₁ + S * s * t * e₂ +
      S ^ 2 * ((C - S * c) * (t * (2 * S * C * s)) + S * s * t ^ 3 * d) * hc -
      r₀ / 2 * ((1 - t ^ 2) * hC + 2 * t ^ 2 * S ^ 2 * hc)
  · linear_combination S * s * e₁ + (C + S * c) * t * e₂ +
      S ^ 2 * (S * s * (t * (2 * S * C * s)) + (C + S * c) * t ^ 3 * d) * hc -
      r₁ / 2 * (2 * S ^ 2 * hc - (1 - t ^ 2) * hC)

/-- The same traceless part as a complex number factorizes, with `e = c + i s` and
`z = (1 - t) / (1 + t)`. -/
private lemma traceless_eq_mul {C S c s t z : ℝ} (hC : C ^ 2 - S ^ 2 = 1) (hc : c ^ 2 + s ^ 2 = 1)
    (hC0 : C ≠ 0) (hS0 : S ≠ 0) (hz : z * (1 + t) = 1 - t) :
    (((1 - t ^ 2) / 2 * (1 + 2 * S ^ 2 * c ^ 2) - (1 + t ^ 2) * (S * C * c) : ℝ) : ℂ) -
        (((1 + t ^ 2) * (S * C * s) - (1 - t ^ 2) * (S ^ 2 * c * s) : ℝ) : ℂ) * Complex.I =
      -(((S * C * (1 + t) ^ 2 / 2 : ℝ) : ℂ) * ((c + s * Complex.I) *
        ((1 - ((S / C * z : ℝ) : ℂ) * (c + s * Complex.I)) *
          (1 - ((z / (S / C) : ℝ) : ℂ) * (c - s * Complex.I))))) := by
  set e : ℂ := c + s * Complex.I with he
  set e' : ℂ := c - s * Complex.I with he'
  have hee : e * e' = 1 := by
    have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := mod_cast hc
    rw [he, he']
    linear_combination h - (s : ℂ) ^ 2 * Complex.I_sq
  have hsq : (((1 - t ^ 2) / 2 * (1 + 2 * S ^ 2 * c ^ 2) - (1 + t ^ 2) * (S * C * c) : ℝ) : ℂ) -
        (((1 + t ^ 2) * (S * C * s) - (1 - t ^ 2) * (S ^ 2 * c * s) : ℝ) : ℂ) * Complex.I =
      ((C - S * e) ^ 2 - (t : ℂ) ^ 2 * (C + S * e) ^ 2) / 2 := by
    have h₁ : (C : ℂ) ^ 2 - (S : ℂ) ^ 2 = 1 := mod_cast hC
    have h₂ : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := mod_cast hc
    rw [he]
    push_cast
    linear_combination (-(1 - (t : ℂ) ^ 2) / 2) * h₁ + ((1 - (t : ℂ) ^ 2) * (S : ℂ) ^ 2 / 2) * h₂ -
      ((1 - (t : ℂ) ^ 2) * (S : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2) * Complex.I_sq
  have hC' : (C : ℂ) ≠ 0 := mod_cast hC0
  have hS' : (S : ℂ) ≠ 0 := mod_cast hS0
  have hz' : (z : ℂ) * (1 + t) = 1 - t := mod_cast hz
  have hprod : ((S * C * (1 + t) ^ 2 / 2 : ℝ) : ℂ) * (e *
        ((1 - ((S / C * z : ℝ) : ℂ) * e) * (1 - ((z / (S / C) : ℝ) : ℂ) * e'))) =
      ((C : ℂ) * (1 + t) - S * (z * (1 + t)) * e) *
        ((S : ℂ) * (1 + t) * e - C * (z * (1 + t)) * (e * e')) / 2 := by
    push_cast
    field_simp
  rw [hsq, hprod, hz', hee]
  ring

/-- **McCoy and Wu's symbol.** The ratio `ρ` of the row state at a momentum `θ ∈ (0, π)` satisfies
`-(1 - i ρ) / (1 + i ρ) = e^{iθ} P(θ) / |P(θ)|`. -/
private lemma neg_sq_div_eq_symbol {K₁ K₂ θ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hθ : 0 < Real.sin θ) :
    let ρ : ℝ := 𝜌[K₁, K₂, θ];
    -(1 - (ρ : ℂ) * Complex.I) ^ 2 / ((1 + ρ ^ 2 : ℝ) : ℂ) =
      Complex.exp ((θ : ℝ) * Complex.I) *
        (𝐏[K₁, K₂, θ] / ((‖𝐏[K₁, K₂, θ]‖ : ℝ) : ℂ)) := by
  intro ρ
  set C := Real.cosh K₁ with hCdef
  set S := Real.sinh K₁ with hSdef
  set c := Real.cos θ with hcdef
  set s := Real.sin θ with hsdef
  set t := Real.tanh K₂ with htdef
  set a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * c with ha
  set b := t * (Real.sinh (2 * K₁) * s) with hbdef
  set g := t ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * c) with hg
  set R := √((a - g) ^ 2 + 4 * b ^ 2) with hR
  set d := (a + g + R) / 2 - a with hd
  set r₀ := (C - S * c) * b + S * s * (t * d) with hr₀
  set r₁ := S * s * b + (C + S * c) * (t * d) with hr₁
  have hS0 : 0 < S := Real.sinh_pos_iff.2 hK₁
  have hSC : S < C := Real.sinh_lt_cosh K₁
  have ht0 : 0 < t := by
    rw [htdef, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK₂) (Real.cosh_pos _)
  have hC1 : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq K₁
  have hc1 : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2c : Real.cosh (2 * K₁) = C ^ 2 + S ^ 2 := Real.cosh_two_mul K₁
  have h2s : Real.sinh (2 * K₁) = 2 * S * C := Real.sinh_two_mul K₁
  have hb0 : 0 < b :=
    mul_pos ht0 (mul_pos (Real.sinh_pos_iff.2 (by positivity)) hθ)
  have hRsq : R ^ 2 = (a - g) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hRlt : |a - g| < R := by
    rw [hR, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  have hd0 : 0 < d := by
    have := le_abs_self (a - g)
    rw [hd]
    linarith
  have hr0 : 0 < r₀ := by
    have h : 0 < C - S * c := by
      nlinarith [mul_le_of_le_one_right hS0.le (Real.cos_le_one θ)]
    exact add_pos (mul_pos h hb0) (mul_pos (mul_pos hS0 hθ) (mul_pos ht0 hd0))
  have hρ : ρ = r₁ / r₀ := rfl
  have e₁ : (C ^ 2 + S ^ 2 - 2 * S * C * c) * b + b * d = (a + g + R) / 2 * b := by
    rw [← h2c, ← h2s, ← ha, hd]
    ring
  have e₂ : b * b + t ^ 2 * (C ^ 2 + S ^ 2 + 2 * S * C * c) * d = (a + g + R) / 2 * d := by
    rw [← h2c, ← h2s, ← hg, hd]
    linear_combination (-(1 : ℝ) / 4) * hRsq
  obtain ⟨e₃, e₄⟩ := traceless_mulVec_eq hC1 hc1 e₁ e₂ (by rw [hbdef, h2s])
  rw [← hr₀, ← hr₁] at e₃ e₄
  have hμ : (a + g + R) / 2 - (C ^ 2 + S ^ 2 - 2 * S * C * c +
      t ^ 2 * (C ^ 2 + S ^ 2 + 2 * S * C * c)) / 2 = R / 2 := by
    rw [← h2c, ← h2s, ← ha, ← hg]
    ring
  rw [hμ] at e₃ e₄
  have hz : Real.exp (-(2 * K₂)) * (1 + t) = 1 - t := by
    have h : Real.exp (-(2 * K₂)) = Real.exp (-K₂) / Real.exp K₂ := by
      rw [← Real.exp_sub]
      ring_nf
    rw [h, htdef, Real.tanh_eq]
    field_simp
    ring
  have htanh : Real.tanh K₁ = S / C := Real.tanh_eq_sinh_div_cosh K₁
  have hexp : Complex.exp ((θ : ℝ) * Complex.I) = c + s * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp' : Complex.exp (-((θ : ℝ) * Complex.I)) = c - s * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, neg_mul, sub_eq_add_neg]
  have hP := traceless_eq_mul hC1 hc1 (Real.cosh_pos K₁).ne' hS0.ne' hz
  rw [← htanh, ← hexp, ← hexp'] at hP
  refine eq_unit_mul_of_mul_sq_eq (k := S * C * (1 + t) ^ 2 / 2) (μ := R / 2) (r₀ := r₀)
    (r₁ := r₁) hr0 ((abs_nonneg _).trans_lt hRlt |> half_pos)
    (div_pos (mul_pos (mul_pos hS0 (Real.cosh_pos _)) (by positivity)) two_pos)
    (by rw [Complex.norm_exp_ofReal_mul_I]) ?_ hρ
  rw [← hP]
  have h₃ := congrArg Complex.ofReal e₃
  have h₄ := congrArg Complex.ofReal e₄
  set u : ℝ := (1 - t ^ 2) / 2 * (1 + 2 * S ^ 2 * c ^ 2) - (1 + t ^ 2) * (S * C * c)
  set v : ℝ := (1 + t ^ 2) * (S * C * s) - (1 - t ^ 2) * (S ^ 2 * c * s)
  push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin] at h₃ h₄ ⊢
  linear_combination ((r₁ : ℂ) * Complex.I - r₀) * h₃ + ((r₁ : ℂ) + r₀ * Complex.I) * h₄ +
    (R : ℂ) / 2 * r₁ ^ 2 * Complex.I_sq

/-- **The row correlation as a Toeplitz determinant over the momenta.** In the infinitely long
cylinder of width `2 q`, the correlation of `N + 1` consecutive sites of a row, that is of its two
end points at distance `N`, is the determinant of the matrix with entries
`q⁻¹ ∑ Re (e^{iθ (j - k)} P(θ) / |P(θ)|)` over the momenta `θ ∈ (0, π)`, where
`P(θ) = (1 - α₁ e^{iθ}) (1 - α₂ e^{-iθ})`, `α₁ = tanh K₁ e^{-2 K₂}` and
`α₂ = e^{-2 K₂} / tanh K₁`. (B. M. McCoy, T. T. Wu, *The two-dimensional Ising model*, Harvard
University Press, 1973, Chapter VIII, for the symbol in the infinite volume.) -/
theorem exists_row_correlation_eq_det_momentum {q : ℕ} (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) :
    let w : (Fin (q + q) → ℤˣ) → ℝ := fun s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : Matrix (Fin (q + q) → ℤˣ) (Fin (q + q) → ℤˣ) ℝ := .of fun s s' ↦
      √(w s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w s')
    ∃ (r : ℝ) (u : (Fin (q + q) → ℤˣ) → ℝ), (∀ s, 0 < u s) ∧ A *ᵥ u = r • u ∧
      ∀ (N : ℕ) (i : Fin (N + 1) → Fin (q + q)), (∀ k : Fin N, i k.castSucc ⋖ i k.succ) →
        (∑ s, (s (i 0) : ℝ) * (s (i (Fin.last N)) : ℝ) * u s ^ 2) / ∑ s, u s ^ 2 =
          (Matrix.of fun j k : Fin N ↦ (q : ℝ)⁻¹ * ∑ p : Fin q,
            let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
            (𝐏[K₁, K₂, θ] / ((‖𝐏[K₁, K₂, θ]‖ : ℝ) : ℂ) *
              Complex.exp ((θ * (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) : ℝ) * Complex.I)).re).det := by
  intro w A
  obtain ⟨v, -, hA, hu, hcorr, ⟨l, hl, hann⟩, hrel⟩ := exists_row_fermionState hq hK₁ hK₂
  obtain ⟨hx0, h⟩ := row_correlation_eq_det_of_state hu hcorr hl hann
  refine ⟨_, _, hu, hA, fun N i hi ↦ ?_⟩
  rw [h N i hi]
  refine congrArg det (Matrix.ext fun j k ↦ ?_)
  refine (majorana_div_eq_sum hq (ρ := fun p ↦ 𝜌[K₁, K₂, 𝛉[q, p]]) hx0 hrel _ _).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
  have hd : (((i j.castSucc : ℕ) : ℝ) - ((i k.succ : ℕ) : ℝ)) =
      ((j : ℕ) : ℝ) - ((k : ℕ) : ℝ) - 1 := by
    rw [val_eq_val_zero_add hi, val_eq_val_zero_add hi k.succ, Fin.val_castSucc,
      Fin.val_succ]
    push_cast
    ring
  have hθ : 0 < Real.sin 𝛉[q, p] := by
    have hp : (p : ℝ) + 1 ≤ q := mod_cast p.isLt
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
    refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
    push_cast
    linarith
  refine (re_neg_sq_div_mul_exp _ _).symm.trans (congrArg Complex.re ?_)
  rw [neg_sq_div_eq_symbol hK₁ hK₂ hθ, hd, mul_comm (Complex.exp _), mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Ising

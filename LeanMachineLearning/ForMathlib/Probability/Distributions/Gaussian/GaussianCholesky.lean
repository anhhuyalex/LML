/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CholeskyInfinite
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import Mathlib.MeasureTheory.Constructions.Projective
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian sequences with a prescribed (infinite) covariance

Let `A : ℕ → ℕ → ℝ` have positive semidefinite finite principal submatrices and let `c` be an
i.i.d. sequence of standard Gaussians.  Then
`l ↦ ∑_{k ≤ l} (cholInf A) l k * c k` is a centered Gaussian sequence with covariance `A`: each
coordinate is a *finite* sum, so no Kolmogorov extension theorem is needed, and the construction
is measurable in `A` (`Matrix.measurable_cholInf`).

## Main declarations

* `ProbabilityTheory.map_inner_eq_of_gram_eq`: linear forms of standard Gaussian vectors with
  the same Gram matrix have the same law; `map_dotProduct_eq_of_gram_eq` is the coordinate case.
* `ProbabilityTheory.map_mul_pi_pi_gaussianReal_eq_of_gram_eq`: the law of `Z A`, `Z` a standard
  Gaussian matrix, depends only on `Aᵀ A`, and `map_mul_pi_gaussianReal_eq_of_gram_eq` for a family
  of independent such matrices (the mechanism of Lemma 12.2.1 of Zavatone-Veth's thesis).
* `ProbabilityTheory.map_cholInf_comp_equiv`: the law of the Gaussian sequence with covariance
  `A` composed with a permutation `e` of the coordinates is the law of the sequence with
  covariance `(A (e l) (e l'))`: the law depends on `A` only, not on the chosen factorization.
-/

@[expose] public section

open MeasureTheory Matrix Finset
open TauCeti.Probability (measurePreserving_ofLp_stdGaussian)
open scoped Matrix

namespace ProbabilityTheory

section Finite

variable {I K : Type*} [Finite I] [Fintype K] {E F : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- A finite family of linear forms of a standard Gaussian vector is jointly Gaussian. -/
theorem hasGaussianLaw_inner_family_stdGaussian (a : I → E) :
    HasGaussianLaw (fun (x : E) (p : I) => inner ℝ (a p) x) (stdGaussian E) :=
  have := Fintype.ofFinite I
  (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
    (ContinuousLinearMap.pi fun p => innerSL ℝ (a p))

/-- **Linear forms of standard Gaussian vectors with the same Gram matrix have the same law,**
even when the two vectors live in different spaces. -/
theorem map_inner_eq_of_gram_eq (a : I → E) (b : I → F)
    (h : ∀ p q, inner ℝ (a p) (a q) = inner ℝ (b p) (b q)) :
    (stdGaussian E).map (fun x p => inner ℝ (a p) x) =
      (stdGaussian F).map (fun y p => inner ℝ (b p) y) :=
  map_eq_of_integral_mul_eq (X := fun p (x : E) => inner ℝ (a p) x)
    (Y := fun p (y : F) => inner ℝ (b p) y) (hasGaussianLaw_inner_family_stdGaussian a)
    (hasGaussianLaw_inner_family_stdGaussian b)
    (fun _ => integral_strongDual_stdGaussian (innerSL ℝ _))
    (fun _ => integral_strongDual_stdGaussian (innerSL ℝ _)) fun p q => by
      rw [integral_inner_mul_inner_stdGaussian, integral_inner_mul_inner_stdGaussian, h]

omit [Finite I] in
private lemma map_dotProduct_eq_map_inner_stdGaussian {L : Type*} [Fintype L] (c : I → L → ℝ) :
    (Measure.pi fun _ : L => gaussianReal 0 1).map (fun ζ p => c p ⬝ᵥ ζ) =
      (stdGaussian (EuclideanSpace ℝ L)).map fun x p => inner ℝ (WithLp.toLp 2 (c p)) x := by
  have hm : Measurable fun (ζ : L → ℝ) (p : I) => c p ⬝ᵥ ζ :=
    measurable_pi_iff.2 fun p => by simp only [dotProduct]; fun_prop
  rw [← measurePreserving_ofLp_stdGaussian.map_eq, Measure.map_map hm (by fun_prop)]
  congr 1
  funext x p
  simp [dotProduct, PiLp.inner_apply, mul_comm]

/-- **Linear forms of i.i.d. Gaussians with the same Gram matrix have the same law,** even when
the two numbers of Gaussians differ. -/
theorem map_dotProduct_eq_of_gram_eq {K' : Type*} [Fintype K'] (a : I → K → ℝ) (b : I → K' → ℝ)
    (h : ∀ p q, a p ⬝ᵥ a q = b p ⬝ᵥ b q) :
    (Measure.pi fun _ : K => gaussianReal 0 1).map (fun ζ p => a p ⬝ᵥ ζ) =
      (Measure.pi fun _ : K' => gaussianReal 0 1).map (fun ζ p => b p ⬝ᵥ ζ) := by
  rw [map_dotProduct_eq_map_inner_stdGaussian a, map_dotProduct_eq_map_inner_stdGaussian b]
  refine map_inner_eq_of_gram_eq _ _ fun p q => ?_
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [dotProduct_comm, h, dotProduct_comm]

end Finite

/-- **The Gaussian sequence with covariance `A` composed with a permutation `e`** has the law
of the Gaussian sequence with covariance `(A (e l) (e l'))`, although the Cholesky factors of the
two covariances differ. -/
theorem map_cholInf_comp_equiv {A : ℕ → ℕ → ℝ}
    (hA : ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef) (e : ℕ ≃ ℕ) :
    (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
        (fun c (l : ℕ) => ∑ k ∈ range (e l + 1), cholInf A (e l) k * c k) =
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
        (fun c (l : ℕ) => ∑ k ∈ range (l + 1), cholInf (fun a b => A (e a) (e b)) l k * c k) := by
  set ν := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1 with hν
  have hA' := posSemidef_comp hA e
  refine IsProjectiveLimit.unique (P := fun I => (ν.map fun c (l : ℕ) =>
    ∑ k ∈ range (e l + 1), cholInf A (e l) k * c k).map I.restrict) (fun I => rfl)
    fun I => ?_
  set N := (I.sup fun l => max l (e l)) + 1 with hN
  have hlt : ∀ l ∈ I, l < N ∧ e l < N := fun l hl => by
    have := Finset.le_sup (f := fun l => max l (e l)) hl
    simp only [hN]
    exact ⟨by have := le_max_left l (e l); omega, by have := le_max_right l (e l); omega⟩
  have hr : MeasurePreserving (fun (c : ℕ → ℝ) (j : Fin N) => c j) ν
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    Measure.measurePreserving_prefixMap (gaussianReal 0 1) N
  have hfac : ∀ (B : ℕ → ℕ → ℝ) (σ : ℕ → ℕ), (∀ l ∈ I, σ l < N) →
      (I.restrict ∘ fun c (l : ℕ) => ∑ k ∈ range (σ l + 1), cholInf B (σ l) k * c k) =
        (fun ζ (l : I) => (fun j : Fin N => cholInf B (σ l) j) ⬝ᵥ ζ) ∘
          fun (c : ℕ → ℝ) (j : Fin N) => c j := by
    intro B σ hσ
    funext c l
    exact sum_cholInf_mul_eq_dotProduct B (hσ l l.property) c
  have hF1 : Measurable fun (c : ℕ → ℝ) (l : ℕ) =>
      ∑ k ∈ range (e l + 1), cholInf A (e l) k * c k := by fun_prop
  have hF2 : Measurable fun (c : ℕ → ℝ) (l : ℕ) =>
      ∑ k ∈ range (l + 1), cholInf (fun a b => A (e a) (e b)) l k * c k := by fun_prop
  have hrI : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) := by fun_prop
  have hG : ∀ a : I → Fin N → ℝ, Measurable fun (ζ : Fin N → ℝ) (l : I) => a l ⬝ᵥ ζ := fun a =>
    measurable_pi_iff.2 fun l => by simp only [dotProduct]; fun_prop
  have h2 : (I.restrict ∘ fun (c : ℕ → ℝ) (l : ℕ) =>
        ∑ k ∈ range (l + 1), cholInf (fun a b => A (e a) (e b)) l k * c k) =
      (fun ζ (l : I) => (fun j : Fin N => cholInf (fun a b => A (e a) (e b)) l j) ⬝ᵥ ζ) ∘
        fun (c : ℕ → ℝ) (j : Fin N) => c j :=
    hfac (fun a b => A (e a) (e b)) id (fun l hl => (hlt l hl).1)
  beta_reduce
  rw [Measure.map_map hrI hF2, Measure.map_map hrI hF1, h2,
    hfac A e (fun l hl => (hlt l hl).2),
    (hr.identDistrib_comp (hG _)).map_eq, (hr.identDistrib_comp (hG _)).map_eq]
  refine (map_dotProduct_eq_of_gram_eq _ _ fun p q => ?_).symm
  have h1 := sum_cholInf_mul_eq hA (e p) (e q) N ((min_le_left _ _).trans_lt (hlt p p.property).2)
  have h2 := sum_cholInf_mul_eq (A := fun a b => A (e a) (e b)) hA' p q N
    ((min_le_left _ _).trans_lt (hlt p p.property).1)
  simp only [dotProduct]
  rw [Fin.sum_univ_eq_sum_range (fun j => cholInf A (e p) j * cholInf A (e q) j) N,
    Fin.sum_univ_eq_sum_range (fun j => cholInf (fun a b => A (e a) (e b)) p j *
      cholInf (fun a b => A (e a) (e b)) q j) N, h1, h2]

/-- **Second moments of the Gaussian sequence with covariance `A`:** the products of two
coordinates are integrable, with mean `A l l'`. -/
theorem integrable_integral_cholInf_mul {A : ℕ → ℕ → ℝ}
    (hA : ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef) (l l' : ℕ) :
    Integrable (fun c : ℕ → ℝ => (∑ k ∈ range (l + 1), cholInf A l k * c k) *
        ∑ k ∈ range (l' + 1), cholInf A l' k * c k)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ∧
    ∫ c : ℕ → ℝ, (∑ k ∈ range (l + 1), cholInf A l k * c k) *
        ∑ k ∈ range (l' + 1), cholInf A l' k * c k
      ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) = A l l' := by
  set ν := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1 with hν
  set N := max l l' + 1 with hN
  have hr : MeasurePreserving (fun (c : ℕ → ℝ) (j : Fin N) => c j) ν
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    Measure.measurePreserving_prefixMap (gaussianReal 0 1) N
  have hl : l < N := by omega
  have hl' : l' < N := by omega
  have hrewrite : (fun c : ℕ → ℝ => (∑ k ∈ range (l + 1), cholInf A l k * c k) *
      ∑ k ∈ range (l' + 1), cholInf A l' k * c k) =
      (fun ζ : Fin N → ℝ => ((fun j : Fin N => cholInf A l j) ⬝ᵥ ζ) *
        ((fun j : Fin N => cholInf A l' j) ⬝ᵥ ζ)) ∘ fun (c : ℕ → ℝ) (j : Fin N) => c j := by
    funext c
    simp only [Function.comp_apply, sum_cholInf_mul_eq_dotProduct A hl c,
      sum_cholInf_mul_eq_dotProduct A hl' c]
  have hF : Measurable fun ζ : Fin N → ℝ => ((fun j : Fin N => cholInf A l j) ⬝ᵥ ζ) *
      ((fun j : Fin N => cholInf A l' j) ⬝ᵥ ζ) := by
    simp only [dotProduct]; fun_prop
  rw [hrewrite]
  refine ⟨hr.hasLaw.integrable_comp ?_, ?_⟩
  · exact (memLp_dotProduct_pi_gaussianReal _).integrable_mul (memLp_dotProduct_pi_gaussianReal _)
  · rw [hr.hasLaw.integral_comp hF.aestronglyMeasurable,
      integral_dotProduct_mul_dotProduct_pi_gaussianReal]
    simp only [dotProduct]
    rw [Fin.sum_univ_eq_sum_range (fun j => cholInf A l j * cholInf A l' j) N]
    exact sum_cholInf_mul_eq hA l l' N (by omega)

section MatrixMul

private lemma measurable_of_mul {ρ L Q : Type*} [Fintype L] (C : Matrix L Q ℝ) :
    Measurable fun (Z : ρ → L → ℝ) i q => (Matrix.of Z * C) i q := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  fun_prop

private lemma map_mul_pi_pi_gaussianReal_eq_pi {ρ K Q : Type*} [Fintype ρ] [Fintype K]
    (C : Matrix K Q ℝ) :
    Measure.map (fun (Z : ρ → K → ℝ) i q => (Matrix.of Z * C) i q)
        (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) =
      Measure.pi fun _ : ρ => Measure.map (fun (ζ : K → ℝ) q => C.transpose q ⬝ᵥ ζ)
        (Measure.pi fun _ => gaussianReal 0 1) := by
  have hmul : (fun (Z : ρ → K → ℝ) i q => (Matrix.of Z * C) i q) =
      fun Z i => (fun (ζ : K → ℝ) q => C.transpose q ⬝ᵥ ζ) (Z i) := by
    funext Z i q
    exact dotProduct_comm _ _
  have hm : Measurable fun (ζ : K → ℝ) q => C.transpose q ⬝ᵥ ζ := by
    unfold dotProduct
    fun_prop
  rw [hmul]
  exact Measure.pi_map_pi fun _ => hm.aemeasurable

/-- **The law of `Z A` depends only on `Aᵀ A`**, for `Z` a standard Gaussian matrix. The two
matrices may have different inner dimensions. -/
theorem map_mul_pi_pi_gaussianReal_eq_of_gram_eq {ρ K K' Q : Type*} [Fintype ρ] [Fintype K]
    [Fintype K'] [Finite Q] {A : Matrix K Q ℝ} {B : Matrix K' Q ℝ}
    (h : A.transpose * A = B.transpose * B) :
    Measure.map (fun (Z : ρ → K → ℝ) i q => (Matrix.of Z * A) i q)
        (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) =
      Measure.map (fun (Z : ρ → K' → ℝ) i q => (Matrix.of Z * B) i q)
        (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) := by
  rw [map_mul_pi_pi_gaussianReal_eq_pi A, map_mul_pi_pi_gaussianReal_eq_pi B,
    map_dotProduct_eq_of_gram_eq A.transpose B.transpose fun p q => congrFun₂ h p q]

/-- **Independent Gaussian matrices times fixed matrices**: the joint law of `(Z l A l)_l` depends
only on the Gram matrices `(A l)ᵀ (A l)`. Any function of the products, such as the error of a
deep random feature regression, therefore only sees these. -/
theorem map_mul_pi_gaussianReal_eq_of_gram_eq {I : Type*} [Fintype I] {ρ K K' Q : I → Type*}
    [∀ l, Fintype (ρ l)] [∀ l, Fintype (K l)] [∀ l, Fintype (K' l)] [∀ l, Finite (Q l)]
    {A : ∀ l, Matrix (K l) (Q l) ℝ} {B : ∀ l, Matrix (K' l) (Q l) ℝ}
    (h : ∀ l, (A l).transpose * A l = (B l).transpose * B l) :
    Measure.map (fun (Z : ∀ l, ρ l → K l → ℝ) l i q => (Matrix.of (Z l) * A l) i q)
        (Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) =
      Measure.map (fun (Z : ∀ l, ρ l → K' l → ℝ) l i q => (Matrix.of (Z l) * B l) i q)
        (Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) := by
  refine (Measure.pi_map_pi (f := fun l (Z : ρ l → K l → ℝ) i q => (Matrix.of Z * A l) i q)
    fun l => (measurable_of_mul (A l)).aemeasurable).trans ?_
  refine Eq.trans ?_ (Measure.pi_map_pi (f := fun l (Z : ρ l → K' l → ℝ) i q => (Matrix.of Z *
    B l) i q)
    fun l => (measurable_of_mul (B l)).aemeasurable).symm
  exact congrArg _ (funext fun l => map_mul_pi_pi_gaussianReal_eq_of_gram_eq (h l))

end MatrixMul

end ProbabilityTheory

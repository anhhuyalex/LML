/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.TorusGaussianDomination
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# The infrared bound

Let a finite set of bonds have enough reflections for Gaussian domination, and consider spins with
weight `exp (-∑_bonds ‖φ (σ x) - φ (σ y)‖² / 2)`. Gaussian domination says precisely that the
linear statistic `∑_b ⟪∇_b φ, g b⟫` is sub-Gaussian with variance proxy `∑_b ‖g b‖²`. Testing
with `g = ∇f` for an eigenfunction `f` of the Laplacian with eigenvalue `λ` gives the infrared
bound: the component of the spin field along `f` has second moment at most `‖f‖² / λ`. On a
Cayley graph of a finite abelian group the eigenfunctions are the characters.

## Main results

* `SimpleGraph.hasSubgaussianMGF_sum_inner_of_bondReflection`: the bond statistic is
  sub-Gaussian.
* `SimpleGraph.integral_sq_sum_inner_le_of_bondReflection`: the bound for an eigenfunction.
* `SimpleGraph.integral_sq_add_sq_le_of_addChar`: the infrared bound for a character.
* `TauCeti.integral_sq_add_sq_le_torus`: the infrared bound on the discrete torus.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79-95.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Chapter 10.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

namespace SimpleGraph

variable {V K S E : Type*} [Fintype V] [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S]
  (ν : Measure S) [IsFiniteMeasure ν] [NeZero ν] {φ : S → E} {b : K → V × V}

/-- The spin measure with the weight of the bonds. -/
local notation "γ[" b "]" =>
  (Measure.tilted (Measure.pi fun _ : V ↦ ν) fun σ ↦
    -(∑ k, ‖φ (σ (Prod.fst (b k))) - φ (σ (Prod.snd (b k)))‖ ^ 2) / 2)

omit [Fintype K] in
private lemma neZero_pi : NeZero (Measure.pi fun _ : V ↦ ν) := ⟨fun h ↦ by
  have h1 : (Measure.pi fun _ : V ↦ ν) Set.univ = 0 := by simp [h]
  rw [Measure.pi_univ, Finset.prod_eq_zero_iff] at h1
  obtain ⟨_, _, h2⟩ := h1
  exact NeZero.ne ν (Measure.measure_univ_eq_zero.1 h2)⟩

/-- **Gaussian domination as sub-Gaussianity**: under the spin measure the statistic
`∑_b ⟪∇_b φ, g b⟫` is sub-Gaussian with variance proxy `∑_b ‖g b‖²`. -/
theorem hasSubgaussianMGF_sum_inner_of_bondReflection (hφ : Measurable φ) {J : Type*}
    (r : J → BondReflection b) (hcut : ∀ k, ∃ j n, (r j).bond k = .inr n) (g : K → E) :
    HasSubgaussianMGF
      (fun σ : V → S ↦ ∑ k, ⟪φ (σ (b k).1) - φ (σ (b k).2), g k⟫_ℝ)
      (∑ k, ‖g k‖ ^ 2).toNNReal γ[b] := by
  set H : (K → E) → (V → S) → ℝ := fun h σ ↦
    -(∑ k, ‖φ (σ (b k).1) - φ (σ (b k).2) - h k‖ ^ 2) / 2 with hH
  set X : (V → S) → ℝ := fun σ ↦ ∑ k, ⟪φ (σ (b k).1) - φ (σ (b k).2), g k⟫_ℝ with hX
  set c : ℝ := ∑ k, ‖g k‖ ^ 2 with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h0 : (fun σ : V → S ↦ -(∑ k, ‖φ (σ (b k).1) - φ (σ (b k).2)‖ ^ 2) / 2) = H 0 := by
    simp only [hH, Pi.zero_apply, sub_zero]
  have hsplit (t : ℝ) (σ : V → S) : H 0 σ + t * X σ = H (t • g) σ + c * t ^ 2 / 2 := by
    have h1 : ∑ k, ‖φ (σ (b k).1) - φ (σ (b k).2) - t • g k‖ ^ 2 =
        ∑ k, ‖φ (σ (b k).1) - φ (σ (b k).2)‖ ^ 2 - 2 * (t * X σ) + t ^ 2 * c := by
      simp only [hX, hc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hH, Pi.zero_apply, sub_zero, Pi.smul_apply, h1]
    ring
  have hm (h : K → E) : Measurable (H h) := by
    simp only [hH]
    refine (Finset.measurable_sum _ fun k _ ↦ ?_).neg.div_const 2
    exact (((hφ.comp (measurable_pi_apply _)).sub (hφ.comp (measurable_pi_apply _))).sub_const
      _).norm.pow_const 2
  have hint (h : K → E) : Integrable (fun σ ↦ exp (H h σ)) (Measure.pi fun _ : V ↦ ν) := by
    refine .of_bound (measurable_exp.comp (hm h)).aestronglyMeasurable 1
      (.of_forall fun σ ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) zero_le_two
  have hexp (t : ℝ) : (fun σ ↦ exp (H 0 σ + t * X σ)) =
      fun σ ↦ exp (c * t ^ 2 / 2) * exp (H (t • g) σ) := by
    funext σ
    rw [hsplit, exp_add, mul_comm]
  have := neZero_pi (V := V) ν
  rw [h0]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [integrable_tilted_iff (hint 0)]
    simp only [smul_eq_mul, ← exp_add]
    rw [hexp]
    exact (hint _).const_mul _
  have hZ : 0 < ∫ σ, exp (H 0 σ) ∂Measure.pi fun _ : V ↦ ν := integral_exp_pos (hint 0)
  have hdom : ∫ σ, exp (H (t • g) σ) ∂(Measure.pi fun _ : V ↦ ν) ≤
      ∫ σ, exp (H 0 σ) ∂Measure.pi fun _ : V ↦ ν := by
    refine (integral_exp_neg_sum_norm_sq_le_of_bondReflection ν hφ r hcut (t • g)).trans_eq ?_
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    simp only [hH, Pi.zero_apply]
  have hc' : ((c.toNNReal : NNReal) : ℝ) = c := Real.coe_toNNReal _ hc0
  rw [mgf, integral_tilted, hc']
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← exp_add]
  rw [integral_div, hexp, integral_const_mul, div_le_iff₀ hZ]
  exact mul_le_mul_of_nonneg_left hdom (exp_pos _).le

/-- **The infrared bound for an eigenfunction** (Fröhlich–Simon–Spencer): if `f` is an
eigenfunction of the Laplacian of the bonds with eigenvalue `lam > 0`, then the component
`∑_x ⟪φ (σ x), f x⟫` of the spin field along `f` has second moment at most `‖f‖² / lam`. -/
theorem integral_sq_sum_inner_le_of_bondReflection (hφ : Measurable φ) {J : Type*}
    (r : J → BondReflection b) (hcut : ∀ k, ∃ j n, (r j).bond k = .inr n) {f : V → E} {lam : ℝ}
    (hlam : 0 < lam) (heig : ∀ u : V → E,
      ∑ k, ⟪u (b k).1 - u (b k).2, f (b k).1 - f (b k).2⟫_ℝ = lam * ∑ x, ⟪u x, f x⟫_ℝ) :
    ∫ σ, (∑ x, ⟪φ (σ x), f x⟫_ℝ) ^ 2 ∂γ[b] ≤ (∑ x, ‖f x‖ ^ 2) / lam := by
  have h := (hasSubgaussianMGF_sum_inner_of_bondReflection ν hφ r hcut
    fun k ↦ f (b k).1 - f (b k).2).integral_sq_le
  have hnorm : ∑ k, ‖f (b k).1 - f (b k).2‖ ^ 2 = lam * ∑ x, ‖f x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using heig f
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hnorm] at h
  simp only [fun σ : V → S ↦ heig (fun x ↦ φ (σ x)), mul_pow] at h
  rw [integral_const_mul, sq, mul_assoc] at h
  rw [le_div_iff₀' hlam]
  exact le_of_mul_le_mul_left h hlam

end SimpleGraph

namespace SimpleGraph

variable {G ι S E : Type*} [AddCommGroup G] [Fintype G] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The bond `(x, i)` of the Cayley graph of `G` with the steps `s`. -/
local notation "β[" s "]" => (fun k : G × ι ↦ (Prod.fst k, Prod.fst k + s (Prod.snd k)))

/-- **Summation by parts** on a finite abelian group: a function with `2 f x - f (x + s i) -
f (x - s i)` summing to `lam • f x` is an eigenfunction of the Laplacian of the bonds. -/
private lemma sum_inner_bond_eq (s : ι → G) {f : G → E} {lam : ℝ}
    (hf : ∀ x, ∑ i, ((2 : ℝ) • f x - f (x + s i) - f (x - s i)) = lam • f x) (u : G → E) :
    ∑ k : G × ι, ⟪u (β[s] k).1 - u (β[s] k).2, f (β[s] k).1 - f (β[s] k).2⟫_ℝ =
      lam * ∑ x, ⟪u x, f x⟫_ℝ := by
  have hshift (i : ι) : ∑ x, ⟪u (x + s i), f x - f (x + s i)⟫_ℝ =
      ∑ x, ⟪u x, f (x - s i) - f x⟫_ℝ := by
    rw [← Equiv.sum_comp (Equiv.addRight (s i)) (fun x ↦ ⟪u x, f (x - s i) - f x⟫_ℝ)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have h1 (i : ι) : ∑ x, ⟪u x - u (x + s i), f x - f (x + s i)⟫_ℝ =
      ∑ x, ⟪u x, (2 : ℝ) • f x - f (x + s i) - f (x - s i)⟫_ℝ := by
    simp only [inner_sub_left (𝕜 := ℝ) (x := u _), Finset.sum_sub_distrib]
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← inner_sub_right, two_smul]
    congr 1
    abel
  rw [Fintype.sum_prod_type_right]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← inner_sum, hf, inner_smul_right]

omit [Fintype G] in
/-- The real and imaginary parts of a character are eigenfunctions. -/
private lemma sum_laplacian_addChar [Finite G] (s : ι → G) (χ : AddChar G ℂ) (L : ℂ →L[ℝ] ℝ) (v : E)
    (x : G) : ∑ i, ((2 : ℝ) • (L (χ x) • v) - L (χ (x + s i)) • v - L (χ (x - s i)) • v) =
      (∑ i, (2 - 2 * (χ (s i)).re)) • (L (χ x) • v) := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : χ (x + s i) + χ (x - s i) = (2 * (χ (s i)).re : ℝ) • χ x := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← mul_add,
      AddChar.map_neg_eq_conj, Complex.add_conj, mul_comm, Complex.real_smul]
  have h' := congrArg L h
  rw [map_add, map_smul, smul_eq_mul] at h'
  rw [smul_smul, smul_smul, ← sub_smul, ← sub_smul]
  congr 1
  linear_combination -h'

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S]
  (ν : Measure S) [IsFiniteMeasure ν] [NeZero ν] {φ : S → E}

/-- **The infrared bound** (Fröhlich–Simon–Spencer) on a Cayley graph of a finite abelian group
with enough reflections: for a character `χ` with `lam = ∑ i, (2 - 2 Re χ (s i)) > 0`, the Fourier
component of the spin field, in the direction `v`, satisfies `E |φ̂(χ)|² ≤ |G| ‖v‖² / lam`. -/
theorem integral_sq_add_sq_le_of_addChar (hφ : Measurable φ) {s : ι → G} {J : Type*}
    (r : J → BondReflection (β[s])) (hcut : ∀ k, ∃ j n, (r j).bond k = .inr n) (χ : AddChar G ℂ)
    (hχ : 0 < ∑ i, (2 - 2 * (χ (s i)).re)) (v : E) :
    let μ := (Measure.pi fun _ : G ↦ ν).tilted fun σ ↦
      -(∑ k : G × ι, ‖φ (σ k.1) - φ (σ (k.1 + s k.2))‖ ^ 2) / 2
    (∫ σ, (∑ x, (χ x).re * ⟪φ (σ x), v⟫_ℝ) ^ 2 ∂μ) +
        ∫ σ, (∑ x, (χ x).im * ⟪φ (σ x), v⟫_ℝ) ^ 2 ∂μ ≤
      Fintype.card G * ‖v‖ ^ 2 / ∑ i, (2 - 2 * (χ (s i)).re) := by
  intro μ
  have key (L : ℂ →L[ℝ] ℝ) : ∫ σ, (∑ x, L (χ x) * ⟪φ (σ x), v⟫_ℝ) ^ 2 ∂μ ≤
      (∑ x, L (χ x) ^ 2) * ‖v‖ ^ 2 / ∑ i, (2 - 2 * (χ (s i)).re) := by
    have h := integral_sq_sum_inner_le_of_bondReflection ν hφ r hcut hχ
      (sum_inner_bond_eq s (sum_laplacian_addChar s χ L v))
    simpa only [inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_mul] using h
  refine (add_le_add (key Complex.reCLM) (key Complex.imCLM)).trans_eq ?_
  have h1 (x : G) : (χ x).re ^ 2 + (χ x).im ^ 2 = 1 := by
    have h := Complex.sq_norm (χ x)
    rw [AddChar.norm_apply, one_pow, Complex.normSq_apply] at h
    rw [h, sq, sq]
  have hsum : ∑ x, (χ x).re ^ 2 + ∑ x, (χ x).im ^ 2 = Fintype.card G := by
    simp [← Finset.sum_add_distrib, h1]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  rw [← add_div, ← add_mul, hsum]

end SimpleGraph

namespace TauCeti

variable {n : ℕ} {ι S E : Type*} [NeZero n] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace S]

/-- **The infrared bound on the torus** `(ℤ / 2 n ℤ)^ι`. -/
theorem integral_sq_add_sq_le_torus (ν : Measure S) [IsFiniteMeasure ν] [NeZero ν] {φ : S → E}
    (hφ : Measurable φ) (χ : AddChar (ι → ZMod (2 * n)) ℂ)
    (hχ : 0 < ∑ i : ι, (2 - 2 * (χ (Pi.single i 1)).re)) (v : E) :
    let μ := (Measure.pi fun _ : ι → ZMod (2 * n) ↦ ν).tilted fun σ ↦
      -(∑ k : (ι → ZMod (2 * n)) × ι,
        ‖φ (σ k.1) - φ (σ (k.1 + Pi.single k.2 1))‖ ^ 2) / 2
    (∫ σ, (∑ x, (χ x).re * ⟪φ (σ x), v⟫_ℝ) ^ 2 ∂μ) +
        ∫ σ, (∑ x, (χ x).im * ⟪φ (σ x), v⟫_ℝ) ^ 2 ∂μ ≤
      (2 * n) ^ Fintype.card ι * ‖v‖ ^ 2 / ∑ i : ι, (2 - 2 * (χ (Pi.single i 1)).re) := by
  obtain ⟨r, hcut⟩ := exists_bondReflection_torus (ι := ι) (n := n)
  have h := SimpleGraph.integral_sq_add_sq_le_of_addChar ν hφ
    (s := fun i : ι ↦ (Pi.single i 1 : ι → ZMod (2 * n))) r hcut χ hχ v
  have hcard : (Fintype.card (ι → ZMod (2 * n)) : ℝ) = (2 * n) ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rwa [hcard] at h

end TauCeti

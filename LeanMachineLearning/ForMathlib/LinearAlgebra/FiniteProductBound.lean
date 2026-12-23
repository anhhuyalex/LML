/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.QuadraticDiscriminant
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights

/-!
# Extending bounds on monomials to products of linear combinations

A bound for a linear functional on each monomial extends to a product of finite linear
combinations. The loss is the product of the sums of the absolute coefficients. The factor
index and each summand index may be different finite types, including empty types.

All statements hold for linear functionals over any linearly ordered commutative ring `R`; the
domination `|L f| ≤ L |f|` only uses additivity and holds for values in any linearly ordered
additive group.
-/

@[expose] public section

open scoped BigOperators

namespace LinearMap

/-- A positive linear functional is dominated by its value on the pointwise absolute value.
Only additivity is used: `L` may be linear over any semiring `S`, with values in any linearly
ordered additive group `G`. -/
theorem abs_apply_le_apply_abs {Ω S G : Type*} [Semiring S] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Module S G] (L : (Ω → G) →ₗ[S] G)
    (hmono : ∀ f g : Ω → G, (∀ x, f x ≤ g x) → L f ≤ L g) (f : Ω → G) :
    |L f| ≤ L (fun x => |f x|) := by
  refine abs_le.mpr ⟨?_, hmono _ _ fun x => le_abs_self (f x)⟩
  have hn := hmono (-f) (fun x => |f x|) fun x => neg_le_abs (f x)
  rw [map_neg] at hn
  exact neg_le.mp hn

/-- **Comparison of the values of a positive linear functional.** If `|f - g| ≤ h` pointwise, then
`|L f - L g| ≤ L h`. -/
theorem abs_sub_apply_le {Ω S G : Type*} [Semiring S] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Module S G] (L : (Ω → G) →ₗ[S] G)
    (hmono : ∀ f g : Ω → G, (∀ x, f x ≤ g x) → L f ≤ L g) {f g h : Ω → G}
    (hfg : ∀ x, |f x - g x| ≤ h x) : |L f - L g| ≤ L h := by
  rw [← map_sub]
  exact (L.abs_apply_le_apply_abs hmono _).trans (hmono _ _ hfg)

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Jensen's square inequality for a positive linear functional of mass at most one
(`L 1 ≤ 1`, for example a normalized or a sub-normalized average).
Neither a measure nor finiteness of the underlying space is needed. -/
theorem sq_apply_le_apply_sq {Ω : Type*} (L : (Ω → R) →ₗ[R] R)
    (hmono : ∀ f g : Ω → R, (∀ x, f x ≤ g x) → L f ≤ L g)
    (h1 : L (fun _ => 1) ≤ 1) (f : Ω → R) :
    (L f) ^ 2 ≤ L (fun x => f x ^ 2) := by
  have hc (c : R) : L (fun _ => c) = c * L (fun _ => 1) := by
    calc
      _ = L (c • (fun _ => (1 : R))) := by congr 1; funext x; simp
      _ = c * L (fun _ => 1) := L.map_smul c _
  have hp := hmono (fun _ => 0) (fun x => (f x - L f) ^ 2) (fun _ => sq_nonneg _)
  have he : (fun x => (f x - L f) ^ 2) =
      (fun x => f x ^ 2) + (-2 * L f) • f + (fun _ => (L f) ^ 2) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hc 0, zero_mul, he, map_add, map_add, map_smul, hc] at hp
  change 0 ≤ L (fun x => f x ^ 2) + (-2 * L f) * L f + (L f) ^ 2 * L (fun _ => 1) at hp
  nlinarith only [hp, mul_le_mul_of_nonneg_left h1 (sq_nonneg (L f))]

/-- **Cauchy-Schwarz for a positive linear functional:** `L(f g)² ≤ L(f²) L(g²)`, over any
linearly ordered field. Neither a measure nor normalization is needed. -/
theorem apply_mul_sq_le {Ω K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : (Ω → K) →ₗ[K] K)
    (hmono : ∀ f g : Ω → K, (∀ x, f x ≤ g x) → L f ≤ L g) (f g : Ω → K) :
    (L fun x => f x * g x) ^ 2 ≤ (L fun x => f x ^ 2) * L fun x => g x ^ 2 := by
  have hnn : ∀ c : K, 0 ≤ (L fun x => f x ^ 2) * (c * c) + 2 * (L fun x => f x * g x) * c +
      L fun x => g x ^ 2 := fun c => by
    have hp := hmono (fun _ => 0) (fun x => (c * f x + g x) ^ 2) fun x => sq_nonneg _
    have he : (fun x => (c * f x + g x) ^ 2) = (c * c) • (fun x => f x ^ 2) +
        (2 * c) • (fun x => f x * g x) + (fun x => g x ^ 2) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h0 : L (fun _ : Ω => (0 : K)) = 0 := L.map_zero
    rw [h0, he, map_add, map_add, map_smul, map_smul] at hp
    simp only [smul_eq_mul] at hp
    linarith only [hp]
  have hd := discrim_le_zero hnn
  simp only [discrim] at hd
  nlinarith only [hd]

/-- A uniform monomial bound extends to products of finite linear combinations. No
independence, positivity of the coefficients, or nonemptiness of the index types is needed. -/
theorem abs_apply_prod_sum_le {Ω J : Type*} [Fintype J]
    {ι : J → Type*} [∀ j, Fintype (ι j)] (L : (Ω → R) →ₗ[R] R)
    (c : ∀ j, ι j → R) (f : ∀ j, ι j → Ω → R) {E : R}
    (h : ∀ t : ∀ j, ι j, |L (fun ω => ∏ j, f j (t j) ω)| ≤ E) :
    |L (fun ω => ∏ j, ∑ i, c j i * f j i ω)| ≤ (∏ j, ∑ i, |c j i|) * E := by
  classical
  have he : (fun ω => ∏ j, ∑ i, c j i * f j i ω) =
      ∑ t : ∀ j, ι j, (∏ j, c j (t j)) • (fun ω => ∏ j, f j (t j) ω) := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_sum,
      Finset.prod_mul_distrib]
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine (Weights.abs_weighted_sum_le (fun t : ∀ j, ι j => ∏ j, c j (t j))
    (fun t : ∀ j, ι j => L (fun ω => ∏ j, f j (t j) ω)) h).trans_eq ?_
  rw [Fintype.prod_sum]
  congr 1
  exact Finset.sum_congr rfl fun t _ => Finset.abs_prod Finset.univ (fun j => c j (t j))

/-- A positive linear functional transfers a uniform square bound to any signed finite
linear combination. The coefficient loss is the square of the total absolute mass. -/
theorem apply_sq_sum_le {Ω I : Type*} [Fintype I] (L : (Ω → R) →ₗ[R] R)
    (hmono : ∀ f g : Ω → R, (∀ ω, f ω ≤ g ω) → L f ≤ L g)
    (c : I → R) (f : I → Ω → R) {E : R}
    (h : ∀ i, L (fun ω => f i ω ^ 2) ≤ E) :
    L (fun ω => (∑ i, c i * f i ω) ^ 2) ≤ (∑ i, |c i|) ^ 2 * E := by
  have hcross (i j : I) : |L (fun ω => f i ω * f j ω)| ≤ E := by
    have hp : 2 * L (fun ω => f i ω * f j ω) ≤
        L (fun ω => f i ω ^ 2) + L (fun ω => f j ω ^ 2) := by
      calc
        _ = L (2 • (fun ω => f i ω * f j ω)) := (L.map_smul 2 _).symm
        _ ≤ L ((fun ω => f i ω ^ 2) + (fun ω => f j ω ^ 2)) :=
          hmono _ _ fun ω => by
            change 2 * (f i ω * f j ω) ≤ f i ω ^ 2 + f j ω ^ 2
            simpa only [mul_assoc] using two_mul_le_add_sq (f i ω) (f j ω)
        _ = _ := L.map_add _ _
    have hn : -2 * L (fun ω => f i ω * f j ω) ≤
        L (fun ω => f i ω ^ 2) + L (fun ω => f j ω ^ 2) := by
      calc
        _ = L ((-2 : R) • (fun ω => f i ω * f j ω)) := (L.map_smul (-2) _).symm
        _ ≤ L ((fun ω => f i ω ^ 2) + (fun ω => f j ω ^ 2)) :=
          hmono _ _ fun ω => by
            change -2 * (f i ω * f j ω) ≤ f i ω ^ 2 + f j ω ^ 2
            simpa only [neg_mul, mul_neg, neg_sq, mul_assoc] using
              two_mul_le_add_sq (-f i ω) (f j ω)
        _ = _ := L.map_add _ _
    exact abs_le.mpr ⟨by linarith [h i, h j], by linarith [h i, h j]⟩
  have he : (fun ω => (∑ i, c i * f i ω) ^ 2) =
      ∑ i, ∑ j, (c i * c j) • (fun ω => f i ω * f j ω) := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ i, ∑ j, |c i| * |c j| * E := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        calc
          _ ≤ |c i * c j * L (fun ω => f i ω * f j ω)| := le_abs_self _
          _ ≤ |c i| * |c j| * E := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hcross i j) (by positivity)
    _ = _ := by rw [sq, Finset.sum_mul_sum, Finset.sum_mul]; simp_rw [Finset.sum_mul]

/-- The square-bound extension for a product of finite linear combinations. -/
theorem apply_sq_prod_sum_le {Ω J : Type*} [Fintype J]
    {ι : J → Type*} [∀ j, Fintype (ι j)] (L : (Ω → R) →ₗ[R] R)
    (hmono : ∀ f g : Ω → R, (∀ ω, f ω ≤ g ω) → L f ≤ L g)
    (c : ∀ j, ι j → R) (f : ∀ j, ι j → Ω → R) {E : R}
    (h : ∀ t : ∀ j, ι j, L (fun ω => (∏ j, f j (t j) ω) ^ 2) ≤ E) :
    L (fun ω => (∏ j, ∑ i, c j i * f j i ω) ^ 2) ≤
      (∏ j, ∑ i, |c j i|) ^ 2 * E := by
  classical
  have he (ω : Ω) : (∏ j, ∑ i, c j i * f j i ω) =
      ∑ t : ∀ j, ι j, (∏ j, c j (t j)) * ∏ j, f j (t j) ω := by
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [he]
  refine (L.apply_sq_sum_le hmono (fun t : ∀ j, ι j => ∏ j, c j (t j))
    (fun t ω => ∏ j, f j (t j) ω) h).trans_eq ?_
  rw [Fintype.prod_sum]
  congr 2
  exact Finset.sum_congr rfl fun t _ => Finset.abs_prod Finset.univ (fun j => c j (t j))

end LinearMap

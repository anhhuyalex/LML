/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# The MacWilliams identity with a weight on each coordinate

The Poisson summation formula for a linear code (Tau Ceti,
`Submodule.sum_sum_addChar_dotProduct_smul`; MacWilliams and Sloane, *The Theory of
Error-Correcting Codes*, 1977, chapter 5) applied to a product of functions of the coordinates.
The weight function may differ from coordinate to coordinate, as the bond weights of a lattice
model do; the MacWilliams identities for weight enumerators are the case of equal monomial
weights.
-/

public section

open Finset

/-- **MacWilliams identity with coordinate weights**: the sum over a linear code of the products
of the Fourier transforms of the weights `g i` is `#C` times the sum over the Euclidean dual of the
products of the weights. -/
theorem Submodule.sum_prod_sum_addChar_mul {ι R S : Type*} [Fintype ι]
    [CommRing R] [Fintype R] [CommRing S] [IsDomain S] {ψ : AddChar R S} (hψ : ψ.IsPrimitive)
    (C : Submodule R (ι → R)) [Fintype C] [Fintype (euclideanDual C)] (g : ι → R → S) :
    ∑ c : C, ∏ i, ∑ a, ψ ((c : ι → R) i * a) * g i a =
      Fintype.card C * ∑ y : euclideanDual C, ∏ i, g i ((y : ι → R) i) := by
  classical
  have hmap (z : ι → R) : ψ (∑ i, z i) = ∏ i, ψ (z i) :=
    map_prod ψ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (z i)) univ
  rw [← nsmul_eq_mul,
    ← Submodule.sum_sum_addChar_dotProduct_smul hψ (C := C) (fun y ↦ ∏ i, g i (y i))]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [prod_mul_distrib, smul_eq_mul, dotProduct, hmap]

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.LinearIndependent
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import TauCeti.FieldTheory.RatFunc.Specialization

/-!
# Rational functions over a field extension

## Main results

* `RatFunc.coe_sum_neg_one_pow_mul`: the expansion of a signed sum.
* `PowerSeries.exists_polynomial_mul_eq_of_map`, `RatFunc.exists_eq_map_of_coe_eq_map`: a rational
  function over a field extension whose Laurent expansion has coefficients in the base field is
  defined over the base field.
* `RatFunc.map_mem_regularSubring_of_isPrimitiveRoot`: a rational function over `ℚ` which is
  regular at a primitive root of unity is regular at all of them, and similarly for a nonzero value
  (`RatFunc.regularEval_map_ne_zero_of_isPrimitiveRoot`).

## Implementation notes

These are standard facts. The descent is the case of the pair `(s, 1)` of
`PowerSeries.linearIndependent_map_of_free`.
-/

public section

open Polynomial TauCeti.RationalSpecialization
open scoped RatFunc LaurentSeries PowerSeries nonZeroDivisors

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

-- the map of rational functions induced by the extension
local macro "ι[" k:term ", " K:term "]" : term =>
  `(RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap $k $K))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap $k $K).injective)))

/-- If `h * s = g` with polynomials `g` and `h ≠ 0` over an extension, for a power series `s` over
the base field, then there are such polynomials over the base field. -/
theorem PowerSeries.exists_polynomial_mul_eq_of_map {s : k⟦X⟧} {g h : K[X]} (hh : h ≠ 0)
    (e : (h : K⟦X⟧) * s.map (algebraMap k K) = g) :
    ∃ g' h' : k[X], h' ≠ 0 ∧ (h' : k⟦X⟧) * s = g' := by
  by_contra! hn
  have hli : LinearIndependent k[X] ![s, 1] := by
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    simp only [PowerSeries.polynomial_smul_eq_coe_mul, mul_one] at hab
    have ha : a = 0 := by_contra fun ha ↦ hn (-b) a ha
      (by rw [Polynomial.coe_neg]; exact eq_neg_of_add_eq_zero_left hab)
    refine ⟨ha, ?_⟩
    simpa [ha] using hab
  have hK := PowerSeries.linearIndependent_map_of_free (S := K) hli
  have h1 : (fun i ↦ (![s, 1] i).map (algebraMap k K)) = ![s.map (algebraMap k K), 1] := by
    ext1 i
    fin_cases i <;> simp
  rw [h1, LinearIndependent.pair_iff] at hK
  refine hh (hK h (-g) ?_).1
  rw [PowerSeries.polynomial_smul_eq_coe_mul, PowerSeries.polynomial_smul_eq_coe_mul, mul_one, e,
    Polynomial.coe_neg, add_neg_cancel]

namespace RatFunc

private lemma coe_algebraMap_polynomial {F : Type*} [Field F] (p : F[X]) :
    ((algebraMap F[X] (RatFunc F) p : RatFunc F) : F⸨X⸩) = ((p : F⟦X⟧) : F⸨X⸩) :=
  (RatFunc.coe_coe p).symm

/-- A signed sum of rational functions expands to the signed sum of their expansions. -/
theorem coe_sum_neg_one_pow_mul {F α : Type*} [Field F] (s : Finset α) (e : α → ℕ)
    (f : α → RatFunc F) (g : α → ℕ → F)
    (h : ∀ i ∈ s, (f i : F⸨X⸩) = (PowerSeries.mk (g i) : F⟦X⟧)) :
    ((∑ i ∈ s, (-1) ^ e i * f i : RatFunc F) : F⸨X⸩) =
      (PowerSeries.mk fun n ↦ ∑ i ∈ s, (-1) ^ e i * g i n : F⟦X⟧) := by
  have hmk : (PowerSeries.mk fun n ↦ ∑ i ∈ s, (-1) ^ e i * g i n : F⟦X⟧) =
      ∑ i ∈ s, (-1) ^ e i * PowerSeries.mk (g i) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mk, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((-1 : F⟦X⟧) ^ e i) = PowerSeries.C ((-1) ^ e i) by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
  change algebraMap (RatFunc F) F⸨X⸩ _ = HahnSeries.ofPowerSeries ℤ F _
  simp only [hmk, map_sum, map_mul, map_pow, map_neg, map_one]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg _ (h i hi)

/-- A quotient of polynomials expands to a series which solves the linear equation. -/
private lemma coe_div_eq_of_mul_eq {F : Type*} [Field F] (p q : F[X]) (hq : q ≠ 0) (t : F⟦X⟧)
    (e : (q : F⟦X⟧) * t = p) :
    ((algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q : RatFunc F) : F⸨X⸩) =
      (t : F⸨X⸩) := by
  have h0 : ((algebraMap F[X] (RatFunc F) q : RatFunc F) : F⸨X⸩) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc F) F⸨X⸩).injective).2
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hq)
  change algebraMap (RatFunc F) F⸨X⸩ _ = _
  rw [map_div₀]
  refine (div_eq_iff h0).2 ?_
  change ((algebraMap F[X] (RatFunc F) p : RatFunc F) : F⸨X⸩) =
    (t : F⸨X⸩) * ((algebraMap F[X] (RatFunc F) q : RatFunc F) : F⸨X⸩)
  rw [coe_algebraMap_polynomial, coe_algebraMap_polynomial, ← e, PowerSeries.coe_mul, mul_comm]

/-- **Descent of rational functions**: if the Laurent expansion of a rational function over an
extension is a power series with coefficients in the base field, the function is defined over the
base field. -/
theorem exists_eq_map_of_coe_eq_map {f : RatFunc K} {s : k⟦X⟧}
    (hf : (f : K⸨X⸩) = (s.map (algebraMap k K) : K⟦X⟧)) :
    ∃ g : RatFunc k, (g : k⸨X⸩) = (s : k⸨X⸩) ∧ f = ι[k, K] g := by
  have e : (f.denom : K⟦X⟧) * s.map (algebraMap k K) = f.num := by
    refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
    rw [map_mul]
    change ((f.denom : K⟦X⟧) : K⸨X⸩) * ((s.map (algebraMap k K) : K⟦X⟧) : K⸨X⸩) =
      ((f.num : K⟦X⟧) : K⸨X⸩)
    rw [← hf, ← coe_algebraMap_polynomial, ← coe_algebraMap_polynomial]
    change algebraMap (RatFunc K) K⸨X⸩ _ * algebraMap (RatFunc K) K⸨X⸩ _ =
      algebraMap (RatFunc K) K⸨X⸩ _
    rw [← map_mul]
    refine congrArg _ ?_
    conv_lhs => enter [2]; rw [← f.num_div_denom]
    exact mul_div_cancel₀ _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 f.denom_ne_zero)
  obtain ⟨p, q, hq, hpq⟩ := PowerSeries.exists_polynomial_mul_eq_of_map f.denom_ne_zero e
  refine ⟨algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q,
    coe_div_eq_of_mul_eq p q hq s hpq,
    (algebraMap (RatFunc K) K⸨X⸩).injective ?_⟩
  change (f : K⸨X⸩) = ((ι[k, K] (algebraMap k[X] (RatFunc k) p /
    algebraMap k[X] (RatFunc k) q) : RatFunc K) : K⸨X⸩)
  rw [hf, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  refine (coe_div_eq_of_mul_eq _ _
    ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hq) _ ?_).symm
  have := congrArg (PowerSeries.map (algebraMap k K)) hpq
  rwa [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at this

/-- The denominator of a rational function does not change under a field extension. -/
private lemma eval_denom_map_eq_zero_iff (g : RatFunc k) (t : K) :
    (ι[k, K] g).denom.eval t = 0 ↔ aeval t g.denom = 0 := by
  set N := g.num.map (algebraMap k K)
  set D := g.denom.map (algebraMap k K)
  have hD : D ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 g.denom_ne_zero
  have hg : ι[k, K] g = algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D := by
    conv_lhs => rw [← g.num_div_denom]
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
    rfl
  have h1 : (ι[k, K] g).denom ∣ D := (denom_dvd hD).2 ⟨N, hg⟩
  have h2 : D ∣ (ι[k, K] g).denom := by
    have hcop : IsCoprime D N :=
      (isCoprime_num_denom g).symm.map (Polynomial.mapRingHom (algebraMap k K))
    refine hcop.dvd_of_dvd_mul_left ⟨(ι[k, K] g).num, ?_⟩
    have h0 := (ι[k, K] g).num_div_denom.trans hg
    rw [div_eq_div_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2
        (ι[k, K] g).denom_ne_zero)
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hD), ← map_mul, ← map_mul] at h0
    linear_combination -RatFunc.algebraMap_injective K h0
  rw [aeval_def, ← eval_map]
  exact ⟨fun h ↦ eval_eq_zero_of_dvd_of_eval_eq_zero h1 h,
    fun h ↦ eval_eq_zero_of_dvd_of_eval_eq_zero h2 h⟩

variable [CharZero K] {n : ℕ} {ζ ζ' : K}

/-- A rational function over `ℚ` which is regular at a primitive root of unity is regular at the
others. -/
theorem map_mem_regularSubring_of_isPrimitiveRoot (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hζ' : IsPrimitiveRoot ζ' n) {g : RatFunc ℚ} (hg : ι[ℚ, K] g ∈ regularSubring ζ) :
    ι[ℚ, K] g ∈ regularSubring ζ' := by
  rw [mem_regularSubring_iff, Ne, eval_denom_map_eq_zero_iff] at hg ⊢
  rwa [← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hζ' hn, cyclotomic_eq_minpoly_rat hζ hn,
    minpoly.dvd_iff]

/-- A rational function over `ℚ` with a nonzero value at a primitive root of unity has nonzero
values at the others. -/
theorem regularEval_map_ne_zero_of_isPrimitiveRoot (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hζ' : IsPrimitiveRoot ζ' n) {g : RatFunc ℚ} (hg : ι[ℚ, K] g ∈ regularSubring ζ)
    (h0 : regularEval ζ ⟨ι[ℚ, K] g, hg⟩ ≠ 0) :
    regularEval ζ' ⟨ι[ℚ, K] g, map_mem_regularSubring_of_isPrimitiveRoot hn hζ hζ' hg⟩ ≠ 0 := by
  have hunit := isUnit_iff_regularEval_ne_zero.2 h0
  obtain ⟨u, hu⟩ := hunit.exists_right_inv
  have hmul : ι[ℚ, K] g * (u : RatFunc K) = 1 := congrArg Subtype.val hu
  have hinv : (u : RatFunc K) = ι[ℚ, K] g⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right hmul
  have hreg' : ι[ℚ, K] g⁻¹ ∈ regularSubring ζ' :=
    map_mem_regularSubring_of_isPrimitiveRoot hn hζ hζ' (hinv ▸ u.property)
  refine isUnit_iff_regularEval_ne_zero.1 (.of_mul_eq_one ⟨_, hreg'⟩ (Subtype.ext ?_))
  change ι[ℚ, K] g * ι[ℚ, K] g⁻¹ = 1
  rw [← hinv, hmul]

end RatFunc

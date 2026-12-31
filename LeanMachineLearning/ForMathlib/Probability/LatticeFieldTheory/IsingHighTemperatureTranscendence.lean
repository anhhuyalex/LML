/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.FieldTheory.RatFuncBaseChange
public import LeanMachineLearning.ForMathlib.FieldTheory.RatFuncSimpleRoot
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingBulkPole
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.DifferentialJets
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.PoleTranscendence
public import TauCeti.RingTheory.Derivation.Localization

/-!
# Differential transcendence of the high temperature series of the three-dimensional Ising model

Take one coupling along the first direction of `ℤ ^ 3` and another one along the two others, with
`p` and `x` their hyperbolic tangents. The bulk free energy of the even subgraphs is
`∑ n, T n * x ^ (2 * n)` with `T n` a rational function of `p` over `ℚ`, and the series
`(x² ∂_{x²}) ^ a (∂_p) ^ b` of it are algebraically independent over `ℂ(p)[x²]`.

## Main results

* `Ising.exists_differentiallyTranscendental_high_temperature`
* `Ising.exists_differentiallyTranscendental_exp_high_temperature`: the same for the exponential.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Theorem 2.1 for the reduced pressure. The
  source differentiates in `q = p ^ 2`; independence of the derivatives in `p` implies that form.
  The coefficients `T n` are defined here by the four box difference (A.3) of the source.
-/

public section

open Finset Matrix MvPowerSeries TauCeti.RationalSpecialization
open scoped LaurentSeries RatFunc

namespace Ising

-- the sites of the cross section of sides `m`
local macro "V[" m:term "]" : term =>
  `((Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (Nat.cast ($m i)) : Finset (Fin 2 → ℤ)))

-- the bonds of the cross section of sides `m`
local macro "E[" m:term "]" : term =>
  `((Finset.filter (fun e : (Fin 2 → ℤ) × Fin 2 ↦
      Prod.fst e + Pi.single (Prod.snd e) (1 : ℤ) ∈ V[$m])
    (Finset.product V[$m] Finset.univ) : Finset ((Fin 2 → ℤ) × Fin 2)))

-- the transfer matrix over `R` with both transverse directions carrying the variable `X 1`
local macro "𝕌[" R:term ", " m:term "]" : term =>
  `(Matrix.of fun s s' : V[$m] → ZMod 2 ↦
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) $R) ^ hammingNorm s *
    ∑ A : Finset E[$m] with ∑ e ∈ A, (fun x : V[$m] ↦ (Pi.single (Prod.fst (Subtype.val e)) 1 +
        Pi.single (Prod.fst (Subtype.val e) + Pi.single (Prod.snd (Subtype.val e)) (1 : ℤ)) 1 :
          (Fin 2 → ℤ) → ZMod 2) (Subtype.val x)) = s' - s,
      ∏ e ∈ A, MvPowerSeries.X (Fin.succ (0 : Fin 1)))

-- the alternating sum over four cross sections of the coefficients of `log (ν m)` in `x ^ (2 * j)`
local macro "𝒮[" ν:term ", " j:term ", " m:term "]" : term =>
  `(PowerSeries.mk fun N ↦ ∑ T : Finset (Fin 2), (-1) ^ Finset.card T *
    MvPowerSeries.coeff (Finsupp.cons N (Finsupp.single (0 : Fin 1) (2 * $j)))
      (MvPowerSeries.logOf ($ν fun i ↦ $m i - if i ∈ T then 1 else 0)))

-- the rational functions over `ℂ` induced by those over `ℚ`
local macro "ι" : term =>
  `(RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)))

-- the root of unity `exp (π i / (n + 1))`
local macro "ζ[" n:term "]" : term =>
  `(Complex.exp (Real.pi * Complex.I / (($n + 1 : ℕ) : ℂ)))

/-- A change of the variables and coefficients of the transfer matrix maps the vacuum eigenvalue to
an eigenvalue. -/
private lemma exists_eigenvector_map {R : Type*} [CommRing R] (m : Fin 2 → ℕ)
    (φ : MvPowerSeries (Fin 3) ℚ →+* MvPowerSeries (Fin 2) R) (h0 : φ (X 0) = X 0)
    (h1 : ∀ i : Fin 2, φ (X i.succ) = X (Fin.succ (0 : Fin 1))) {μ : MvPowerSeries (Fin 3) ℚ}
    {v : (V[m] → ZMod 2) → MvPowerSeries (Fin 3) ℚ} (hv0 : v 0 = 1)
    (hv : (Matrix.of fun s s' : V[m] → ZMod 2 ↦
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ hammingNorm s *
      ∑ A : Finset E[m] with ∑ e ∈ A, (fun x : V[m] ↦ (Pi.single (Prod.fst (Subtype.val e)) 1 +
          Pi.single (Prod.fst (Subtype.val e) + Pi.single (Prod.snd (Subtype.val e)) (1 : ℤ)) 1 :
            (Fin 2 → ℤ) → ZMod 2) (Subtype.val x)) = s' - s,
        ∏ e ∈ A, MvPowerSeries.X (Fin.succ (Prod.snd (Subtype.val e)))).mulVec v = μ • v) :
    ∃ w : (V[m] → ZMod 2) → MvPowerSeries (Fin 2) R, w 0 = 1 ∧ 𝕌[R, m].mulVec w = φ μ • w := by
  refine ⟨φ ∘ v, by simp [hv0], funext fun s ↦ ?_⟩
  have h := congrArg φ (congrFun hv s)
  rw [RingHom.map_mulVec, Pi.smul_apply, smul_eq_mul, map_mul] at h
  rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← h]
  refine congrArg (· ⬝ᵥ φ ∘ v) (funext fun s' ↦ ?_)
  simp only [Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_sum, map_prod, h0, h1]

/-- Merging the two transverse variables, the four box difference is the same for all large cross
sections. -/
private lemma fourBox_eq_of_lt {μ : (Fin 2 → ℕ) → MvPowerSeries (Fin 3) ℚ}
    (hμ : ∀ m, constantCoeff (μ m) = 1)
    (hconst : ∀ d : Fin 3 →₀ ℕ, ∃ c : ℚ, ∀ m : Fin 2 → ℕ, (∀ i, d i.succ < m i) →
      ∑ T : Finset (Fin 2), (-1) ^ #T *
        MvPowerSeries.coeff d (logOf (μ fun i ↦ m i - if i ∈ T then 1 else 0)) = c)
    (j : ℕ) {m m' : Fin 2 → ℕ} (hm : ∀ i, 2 * j < m i) (hm' : ∀ i, 2 * j < m' i) :
    𝒮[fun n ↦ rename ![0, 1, 1] (μ n), j, m] = 𝒮[fun n ↦ rename ![0, 1, 1] (μ n), j, m'] := by
  have hlog (n : Fin 2 → ℕ) :
      logOf (rename ![(0 : Fin 2), 1, 1] (μ n)) = rename ![0, 1, 1] (logOf (μ n)) := by
    rw [rename_eq_subst, rename_eq_subst, MvPowerSeries.logOf_subst (HasSubst.X_comp _) (hμ n)]
  refine PowerSeries.ext fun N ↦ ?_
  simp only [PowerSeries.coeff_mk, hlog, coeff_rename, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [Set.Finite.mem_toFinset] at hd
  have h1 := DFunLike.congr_fun (show Finsupp.mapDomain ![(0 : Fin 2), 1, 1] d =
    Finsupp.cons N (Finsupp.single (0 : Fin 1) (2 * j)) from hd) 1
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h1
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Finsupp.cons_succ] at h1
  replace h1 : d 1 + d 2 = 2 * j := by simpa using h1
  have hle (n : Fin 2 → ℕ) (hn : ∀ i, 2 * j < n i) (i : Fin 2) : d i.succ < n i := by
    have := hn i
    fin_cases i
    · change d 1 < n 0
      change 2 * j < n 0 at this
      omega
    · change d 2 < n 1
      change 2 * j < n 1 at this
      omega
  obtain ⟨c, hc⟩ := hconst d
  exact (hc m (hle m hm)).trans (hc m' (hle m' hm')).symm

/-- Below the order `2 * n + 1` the four box difference is rational over `ℚ` and regular at
`exp (π i / (n + 1))`. -/
private lemma exists_ratFunc_fourBox {ν : (Fin 2 → ℕ) → MvPowerSeries (Fin 2) ℚ}
    (hν : ∀ m : Fin 2 → ℕ, ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin 2) ℂ,
      v 0 = 1 ∧ 𝕌[ℂ, m].mulVec v = MvPowerSeries.map (algebraMap ℚ ℂ) (ν m) • v)
    (hν1 : ∀ m : Fin 2 → ℕ, constantCoeff (ν m) = 1) {n j : ℕ} (hj : j < 2 * n + 1)
    (m : Fin 2 → ℕ) :
    ∃ g : RatFunc ℚ, (g : ℚ⸨X⸩) = (𝒮[ν, j, m] : PowerSeries ℚ) ∧ ι g ∈ regularSubring ζ[n] := by
  have hbox (T : Finset (Fin 2)) := exists_coeff_logOf_box_regular (k := 2 * n + 1)
    (fun _ ↦ (0 : Fin 1)) (fun i ↦ m i - if i ∈ T then 1 else 0) (hν _) (by omega)
    (ζ := ζ[n]) (show IsPrimitiveRoot ζ[n] (2 * n + 1 + 1) from isPrimitiveRoot_exp_pi_div n)
    (D := Finsupp.single 0 (2 * j))
    (by rw [Finsupp.degree_single]; omega)
  choose f hf using hbox
  set F : regularSubring ζ[n] := ∑ T : Finset (Fin 2), (-1) ^ #T * f T with hF
  have hcoe : ((F : RatFunc ℂ) : ℂ⸨X⸩) =
      ((𝒮[ν, j, m] : PowerSeries ℚ).map (algebraMap ℚ ℂ) : PowerSeries ℂ) := by
    have h := RatFunc.coe_sum_neg_one_pow_mul (univ : Finset (Finset (Fin 2))) card
      (fun T ↦ (f T : RatFunc ℂ)) _ fun T _ ↦ hf T
    simp only [hF, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      NegMemClass.coe_neg, OneMemClass.coe_one]
    refine h.trans (congrArg _ (PowerSeries.ext fun N ↦ ?_))
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [← map_logOf _ (hν1 _), MvPowerSeries.coeff_map, map_mul, map_pow, map_neg, map_one]
  obtain ⟨g, hg, hFg⟩ := RatFunc.exists_eq_map_of_coe_eq_map hcoe
  exact ⟨g, hg, hFg ▸ F.property⟩

/-- A simple pole of `T` at a root of `1 - X ^ k`, from the regularity of `(1 - X ^ k) * T`. -/
private lemma exists_simple_pole {k : ℕ} (hk : k ≠ 0) {ζ : ℂ} (hζ : ζ ^ k = 1) (hζ0 : ζ ≠ 0)
    {T : RatFunc ℂ} (F : regularSubring ζ) (hF : (F : RatFunc ℂ) = (1 - RatFunc.X ^ k) * T)
    (hF0 : regularEval ζ F ≠ 0) :
    ((RatFunc.X - RatFunc.C ζ) ^ 1 * T).denom.eval ζ ≠ 0 ∧
      ((RatFunc.X - RatFunc.C ζ) ^ 1 * T).eval (RingHom.id ℂ) ζ ≠ 0 := by
  obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.2
    (show Polynomial.IsRoot (1 - Polynomial.X ^ k) ζ by simp [hζ])
  have hh0 : h.eval ζ ≠ 0 := by
    intro h0
    have := congrArg (fun p ↦ p.derivative.eval ζ) hh
    simp [Polynomial.derivative_mul, Polynomial.derivative_X_pow, h0, hζ0, hk] at this
  have hunit : IsUnit (⟨algebraMap _ (RatFunc ℂ) h, algebraMap_mem_regularSubring ζ h⟩ :
      regularSubring ζ) :=
    isUnit_iff_regularEval_ne_zero.2 (by rwa [regularEval_algebraMap])
  obtain ⟨u, hu⟩ := hunit.exists_right_inv
  have hu' : algebraMap _ (RatFunc ℂ) h * (u : RatFunc ℂ) = 1 := congrArg Subtype.val hu
  have heq : (RatFunc.X - RatFunc.C ζ) ^ 1 * T = ((F * u : regularSubring ζ) : RatFunc ℂ) := by
    have hp : (1 - RatFunc.X ^ k : RatFunc ℂ) =
        (RatFunc.X - RatFunc.C ζ) * algebraMap _ (RatFunc ℂ) h := by
      have := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hh
      simpa only [map_sub, map_one, map_pow, map_mul, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C] using this
    rw [pow_one, MulMemClass.coe_mul, hF, hp]
    linear_combination -((RatFunc.X - RatFunc.C ζ) * T) * hu'
  have hu0 : regularEval ζ u ≠ 0 := by
    have := congrArg (regularEval ζ) hu
    rw [map_mul, map_one] at this
    exact right_ne_zero_of_mul_eq_one this
  rw [heq]
  refine ⟨mem_regularSubring_iff.1 (F * u).property, ?_⟩
  rw [← regularEval_apply, map_mul]
  exact mul_ne_zero hF0 hu0

/-- The four box difference of order `2 * N + 1` has a simple pole at every primitive root of unity
of order `2 * N + 2`. -/
private lemma exists_pole_fourBox {ν : (Fin 2 → ℕ) → MvPowerSeries (Fin 2) ℚ}
    (hC : ∀ m : Fin 2 → ℕ, ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin 2) ℂ,
      v 0 = 1 ∧ 𝕌[ℂ, m].mulVec v = MvPowerSeries.map (algebraMap ℚ ℂ) (ν m) • v)
    (hν1 : ∀ m : Fin 2 → ℕ, constantCoeff (ν m) = 1) {N : ℕ} (hN : 1 ≤ N) {T : RatFunc ℚ}
    (hT : (T : ℚ⸨X⸩) =
      (𝒮[ν, 2 * N + 1, fun _ ↦ 2 * (2 * N + 1) + 1] : PowerSeries ℚ))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * N + 1 + 1)) :
    ((RatFunc.X - RatFunc.C ζ) ^ 1 * ι T).denom.eval ζ ≠ 0 ∧
      ((RatFunc.X - RatFunc.C ζ) ^ 1 * ι T).eval (RingHom.id ℂ) ζ ≠ 0 := by
  have hk : 2 * N + 1 + 1 = 2 * (N + 1) := by ring
  have hinj : Function.Injective fun g : RatFunc ℚ ↦ (g : ℚ⸨X⸩) :=
    (algebraMap (RatFunc ℚ) ℚ⸨X⸩).injective
  obtain ⟨f, hf, hf0⟩ := exists_bulk_coeff_pole (n := N) hN (fun _ ↦ (0 : Fin 1)) hC
    (fun _ ↦ 2 * (2 * N + 1) + 1) (by omega) (by omega)
  have hF : (f : RatFunc ℂ) = (1 - RatFunc.X ^ (2 * (N + 1))) * ι T := by
    have hcoe : (((f : RatFunc ℂ) / (1 - RatFunc.X ^ (2 * (N + 1))) : RatFunc ℂ) : ℂ⸨X⸩) =
        ((𝒮[ν, 2 * N + 1, fun _ ↦ 2 * (2 * N + 1) + 1] : PowerSeries ℚ).map (algebraMap ℚ ℂ) :
          PowerSeries ℂ) := by
      refine hf.trans (congrArg _ (PowerSeries.ext fun n ↦ ?_))
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [← Finsupp.single_add, show 2 * N + 2 + 2 * N = 2 * (2 * N + 1) by ring,
        ← map_logOf _ (hν1 _), MvPowerSeries.coeff_map, map_mul, map_pow, map_neg, map_one]
    obtain ⟨g, hg, hfg⟩ := RatFunc.exists_eq_map_of_coe_eq_map hcoe
    rw [hinj (hg.trans hT.symm)] at hfg
    have h0 : (1 - RatFunc.X ^ (2 * (N + 1)) : RatFunc ℂ) ≠ 0 :=
      (RatFunc.isUnit_one_sub_X_pow (by omega)).ne_zero
    rw [← hfg, mul_div_cancel₀ _ h0]
  have hιF : ι ((1 - RatFunc.X ^ (2 * (N + 1))) * T) = (f : RatFunc ℂ) := by
    rw [hF, map_mul, map_sub, map_one, map_pow]
    congr 3
    rw [← RatFunc.algebraMap_X, RatFunc.coe_mapRingHom_eq_coe_map, ← div_one (algebraMap _ _ _),
      ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), RatFunc.map_apply_div]
    simp
  have hroot : IsPrimitiveRoot ζ[N] (2 * N + 1 + 1) := isPrimitiveRoot_exp_pi_div N
  have hmem : ι ((1 - RatFunc.X ^ (2 * (N + 1))) * T) ∈ regularSubring ζ[N] :=
    hιF ▸ f.property
  have hmem' := RatFunc.map_mem_regularSubring_of_isPrimitiveRoot (by omega) hroot hζ hmem
  have hne := RatFunc.regularEval_map_ne_zero_of_isPrimitiveRoot (by omega) hroot hζ hmem
    (by simpa only [hιF, Subtype.coe_eta] using hf0)
  exact exists_simple_pole (k := 2 * (N + 1)) (by omega) (hk ▸ hζ.pow_eq_one)
    (hζ.ne_zero (by omega)) ⟨_, hmem'⟩ (hιF.trans hF) hne

/-- The criterion from new poles, for rational functions over `ℚ` with simple poles at the
primitive roots of unity of growing orders. -/
private lemma exists_derivation_algebraicIndependent (T : ℕ → RatFunc ℚ)
    (hreg : ∀ n j : ℕ, j < 2 * n + 1 → ι (T j) ∈ regularSubring ζ[n])
    (hpole : ∀ N : ℕ, 1 ≤ N → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * N + 1 + 1) →
      ((RatFunc.X - RatFunc.C ζ) ^ 1 * ι (T (2 * N + 1))).denom.eval ζ ≠ 0 ∧
        ((RatFunc.X - RatFunc.C ζ) ^ 1 * ι (T (2 * N + 1))).eval (RingHom.id ℂ) ζ ≠ 0) :
    ∃ D : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ),
      (∀ p : Polynomial ℂ, D (algebraMap _ _ p) = algebraMap _ _ p.derivative) ∧
      ∀ A B : ℕ, AlgebraicIndependent (Polynomial (RatFunc ℂ)) fun i : Fin A × Fin B ↦
        PowerSeries.mk fun n ↦ (n : RatFunc ℂ) ^ (i.1 : ℕ) * (⇑D)^[(i.2 : ℕ)] (ι (T n)) := by
  set D0 : Derivation ℂ (Polynomial ℂ) (RatFunc ℂ) :=
    (Algebra.linearMap (Polynomial ℂ) (RatFunc ℂ)).compDer Polynomial.derivative'
  set D := Derivation.extendOfIsLocalization (T := RatFunc ℂ)
    (nonZeroDivisors (Polynomial ℂ)) D0
  have hD (p : Polynomial ℂ) : D (algebraMap _ _ p) = algebraMap _ _ p.derivative :=
    Derivation.extendOfIsLocalization_algebraMap _ D0 p
  refine ⟨D, hD, fun A B ↦ RatFunc.algebraicIndependent_of_forall_exists_pole D hD _
    (fun M ↦ ?_) A B⟩
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 3)
  obtain ⟨N, rfl⟩ : ∃ N, p = N + 1 := ⟨p - 1, by omega⟩
  have hk : 2 * N + 1 + 1 = 2 * (N + 1) := by ring
  have hcard : M ≤ #(primitiveRoots (2 * N + 1 + 1) ℂ) := by
    rw [Complex.card_primitiveRoots, hk, Nat.totient_mul
      ((Nat.coprime_primes Nat.prime_two hp).2 (by omega)), Nat.totient_two, Nat.totient_prime hp]
    omega
  refine ⟨2 * N + 1, by omega, primitiveRoots (2 * N + 1 + 1) ℂ, hcard, fun ζ hζ ↦ ?_⟩
  rw [mem_primitiveRoots (by omega)] at hζ
  refine ⟨fun j hj ↦ ?_, 1, one_pos, hpole N (by omega) ζ hζ⟩
  exact mem_regularSubring_iff.1 (RatFunc.map_mem_regularSubring_of_isPrimitiveRoot (by omega)
    (show IsPrimitiveRoot ζ[N] (2 * N + 1 + 1) from isPrimitiveRoot_exp_pi_div N) hζ
    (hreg N j hj))

/-- **Differential transcendence of the high temperature series** (Li, Li, Qi and Sun, Theorem 2.1,
for the reduced pressure). There are vacuum eigenvalues `μ m` of the transfer matrices and rational
functions `T j` of the longitudinal variable over `ℚ` such that `T j` is the bulk coefficient of
`x ^ (2 * j)`, and the series `(u d/du) ^ a (d/dp) ^ b (∑ T n u ^ n)` are algebraically
independent over `ℂ(p)[u]`. -/
theorem exists_differentiallyTranscendental_high_temperature :
    ∃ (μ : (Fin 2 → ℕ) → MvPowerSeries (Fin 2) ℚ) (T : ℕ → RatFunc ℚ),
      (∀ m : Fin 2 → ℕ, ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin 2) ℚ,
        v 0 = 1 ∧ 𝕌[ℚ, m].mulVec v = μ m • v) ∧
      (∀ (j : ℕ) (m : Fin 2 → ℕ), (∀ i, 2 * j < m i) →
        (T j : ℚ⸨X⸩) = (𝒮[μ, j, m] : PowerSeries ℚ)) ∧
      ∃ D : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ),
        (∀ p : Polynomial ℂ, D (algebraMap _ _ p) = algebraMap _ _ p.derivative) ∧
        ∀ A B : ℕ, AlgebraicIndependent (Polynomial (RatFunc ℂ)) fun i : Fin A × Fin B ↦
          PowerSeries.mk fun n ↦ (n : RatFunc ℂ) ^ (i.1 : ℕ) * (⇑D)^[(i.2 : ℕ)] (ι (T n)) := by
  classical
  obtain ⟨μ, a, h1, hμ, -, hconst⟩ := exists_transverse_stabilization (r := 2) (K := ℚ)
  set ν : (Fin 2 → ℕ) → MvPowerSeries (Fin 2) ℚ := fun m ↦ rename ![0, 1, 1] (μ m) with hνdef
  have hν1 (m : Fin 2 → ℕ) : constantCoeff (ν m) = 1 := by
    rw [hνdef, constantCoeff_rename, (h1 m).1]
  have hmerge (m : Fin 2 → ℕ) : ∃ w : (V[m] → ZMod 2) → MvPowerSeries (Fin 2) ℚ,
      w 0 = 1 ∧ 𝕌[ℚ, m].mulVec w = ν m • w := by
    obtain ⟨v, hv0, hv⟩ := hμ m
    exact exists_eigenvector_map m (rename ![0, 1, 1]).toRingHom (by simp)
      (fun i ↦ by fin_cases i <;> simp) hv0 hv
  have hC (m : Fin 2 → ℕ) : ∃ w : (V[m] → ZMod 2) → MvPowerSeries (Fin 2) ℂ,
      w 0 = 1 ∧ 𝕌[ℂ, m].mulVec w = MvPowerSeries.map (algebraMap ℚ ℂ) (ν m) • w := by
    obtain ⟨v, hv0, hv⟩ := hμ m
    exact exists_eigenvector_map m
      ((MvPowerSeries.map (algebraMap ℚ ℂ)).comp (rename ![0, 1, 1]).toRingHom) (by simp)
      (fun i ↦ by fin_cases i <;> simp) hv0 hv
  have hstab (j : ℕ) {m m' : Fin 2 → ℕ} (hm : ∀ i, 2 * j < m i) (hm' : ∀ i, 2 * j < m' i) :
      𝒮[ν, j, m] = 𝒮[ν, j, m'] := fourBox_eq_of_lt (fun m ↦ (h1 m).1) hconst j hm hm'
  have hrat (j : ℕ) := exists_ratFunc_fourBox hC hν1 (n := j) (j := j) (by omega)
    fun _ ↦ 2 * j + 1
  choose T hT _ using hrat
  have hTm (j : ℕ) (m : Fin 2 → ℕ) (hm : ∀ i, 2 * j < m i) :
      (T j : ℚ⸨X⸩) = (𝒮[ν, j, m] : PowerSeries ℚ) := by
    rw [hT j, hstab j (fun _ ↦ by omega) hm]
  have hinj : Function.Injective fun g : RatFunc ℚ ↦ (g : ℚ⸨X⸩) :=
    (algebraMap (RatFunc ℚ) ℚ⸨X⸩).injective
  have hreg (n j : ℕ) (hj : j < 2 * n + 1) : ι (T j) ∈ regularSubring ζ[n] := by
    obtain ⟨g, hg, hgr⟩ := exists_ratFunc_fourBox hC hν1 hj fun _ ↦ 2 * j + 1
    rwa [hinj (hg.trans (hT j).symm)] at hgr
  exact ⟨ν, T, hmerge, hTm, exists_derivation_algebraicIndependent T hreg fun N hN ζ hζ ↦
    exists_pole_fourBox hC hν1 hN (hTm _ _ fun _ ↦ by omega) hζ⟩

open PowerSeries in
/-- Independence of the mixed derivatives, written with iterates of `X d/dX` and of the
coefficientwise derivation. -/
private lemma algebraicIndependent_iterate_of_forall_fin {R A : Type*} [CommRing R] [Field A]
    [Algebra R A] (D : Derivation R A A) (f : ℕ → A)
    (h : ∀ a b : ℕ, AlgebraicIndependent (Polynomial A) fun i : Fin a × Fin b ↦
      PowerSeries.mk fun n ↦ (n : A) ^ (i.1 : ℕ) * (⇑D)^[(i.2 : ℕ)] (f n)) :
    AlgebraicIndependent (Polynomial A) fun γ : ℕ × ℕ ↦
      (fun g ↦ PowerSeries.X * derivative g)^[γ.1]
        (D.mapCoeffsPowerSeries^[γ.2] (PowerSeries.mk f)) := by
  have hD (b : ℕ) : D.mapCoeffsPowerSeries^[b] (PowerSeries.mk f) =
      PowerSeries.mk fun n ↦ (⇑D)^[b] (f n) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      ext n
      simp [Function.iterate_succ_apply', ih]
  have hθ (a : ℕ) (g : ℕ → A) : (fun g ↦ PowerSeries.X * derivative g)^[a] (PowerSeries.mk g) =
      PowerSeries.mk fun n ↦ (n : A) ^ a * g n := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply', ih]
      ext (_ | n)
      · simp
      · rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_mk, pow_succ]
        push_cast
        ring
  refine algebraicIndependent_iff.2 fun p hp ↦ ?_
  obtain ⟨s, q, rfl⟩ := MvPolynomial.exists_finset_rename p
  set g : s → Fin (s.sup Prod.fst + 1) × Fin (s.sup Prod.snd + 1) := fun γ ↦
    (⟨γ.val.1, Nat.lt_succ_of_le (le_sup (f := Prod.fst) γ.property)⟩,
      ⟨γ.val.2, Nat.lt_succ_of_le (le_sup (f := Prod.snd) γ.property)⟩)
  have hg : Function.Injective g := fun γ δ hγδ ↦ by
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at hγδ
    exact Subtype.ext (Prod.ext hγδ.1 hγδ.2)
  have hs := (h _ _).comp g hg
  rw [MvPolynomial.aeval_rename] at hp
  have hq : q = 0 := by
    refine algebraicIndependent_iff.1 hs q ?_
    convert hp using 3
    funext γ
    simp [g, hD, hθ]
  rw [hq, map_zero]

open PowerSeries in
/-- **The exponential of the high temperature series is differentially transcendental.** For the
series `F = ∑ n, T n * u ^ n` of `exists_differentiallyTranscendental_high_temperature`, the mixed
derivatives in `p` and `u ∂_u` of `exp (F - T 0)` are algebraically independent over `ℂ(p)[u]`,
and so are those of `F`. -/
theorem exists_differentiallyTranscendental_exp_high_temperature :
    ∃ (μ : (Fin 2 → ℕ) → MvPowerSeries (Fin 2) ℚ) (T : ℕ → RatFunc ℚ),
      (∀ m : Fin 2 → ℕ, ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin 2) ℚ,
        v 0 = 1 ∧ 𝕌[ℚ, m].mulVec v = μ m • v) ∧
      (∀ (j : ℕ) (m : Fin 2 → ℕ), (∀ i, 2 * j < m i) →
        (T j : ℚ⸨X⸩) = (𝒮[μ, j, m] : PowerSeries ℚ)) ∧
      ∃ D : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ),
        (∀ p : Polynomial ℂ, D (algebraMap _ _ p) = algebraMap _ _ p.derivative) ∧
        (AlgebraicIndependent (Polynomial (RatFunc ℂ)) fun γ : ℕ × ℕ ↦
          (fun g ↦ PowerSeries.X * derivative g)^[γ.1]
            (D.mapCoeffsPowerSeries^[γ.2] (PowerSeries.mk fun n ↦ ι (T n)))) ∧
        AlgebraicIndependent (Polynomial (RatFunc ℂ)) fun γ : ℕ × ℕ ↦
          (fun g ↦ PowerSeries.X * derivative g)^[γ.1] (D.mapCoeffsPowerSeries^[γ.2]
            ((exp (RatFunc ℂ)).subst
              (PowerSeries.mk (fun n ↦ ι (T n)) - PowerSeries.C (ι (T 0))))) := by
  obtain ⟨μ, T, hμ, hT, D, hD, h⟩ := exists_differentiallyTranscendental_high_temperature
  have hF := algebraicIndependent_iterate_of_forall_fin D (fun n ↦ ι (T n)) h
  refine ⟨μ, T, hμ, hT, D, hD, hF, ?_⟩
  have := algebraicIndependent_jets_exp D hF
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mk] at this

end Ising

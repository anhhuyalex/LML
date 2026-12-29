/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.FermionWick
public import LeanMachineLearning.ForMathlib.Algebra.FermionPair
public import LeanMachineLearning.ForMathlib.Data.Finset.NoncommProdSmul
public import LeanMachineLearning.ForMathlib.Analysis.Matrix.ExpInvolution
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.FermionPairState
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.FermionRow
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.WalshTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The square-lattice Ising cylinder of finite size

The partition function of the Ising model on `m + 1` periodic rows of `q + q` spins, with couplings
`K₁` in the rows and `K₂` between them, is a product over the `q` pairs of antiperiodic momenta
`θ_p = (2 p + 1) π / (q + q)` of one entry of a `2 × 2` matrix power. The formula is exact, for
every size and all real couplings.

## Main results

* `Ising.sum_exp_cylinder_eq_prod`: the partition function of the cylinder.
* `Ising.exists_transfer_eigenvector`: a quasi-free fermion pair state is an eigenvector of the
  symmetrized
  transfer operator of a periodic row.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117–149.
* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
* The statement corresponds to `p2U_amp_prod` and `p2U_cyl_amp` of
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
  `3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, files `Ising/PaperII/Planar/Onsager/Fermi.lean` and
  `Cyl.lean`, whose authors agreed to the reuse.
-/

public section

open Finset Matrix NormedSpace ProbabilityTheory

namespace Ising

/-- Products of two anticommuting pairs commute. -/
private lemma commute_mul_mul_of_anticommute {A : Type*} [Ring A] {x y z w : A}
    (hxz : x * z = -(z * x)) (hxw : x * w = -(w * x)) (hyz : y * z = -(z * y))
    (hyw : y * w = -(w * y)) : Commute (x * y) (z * w) := by
  have h (u v s : A) (h1 : u * s = -(s * u)) (h2 : v * s = -(s * v)) :
      u * v * s = s * (u * v) := by
    rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]
  change x * y * (z * w) = z * w * (x * y)
  rw [← mul_assoc, h x y z hxz hyz, mul_assoc, h x y w hxw hyw, mul_assoc]

private lemma map_ofReal_exp {l : Type*} [Fintype l] [DecidableEq l] (A : Matrix l l ℝ) :
    (exp A).map Complex.ofReal = exp (A.map Complex.ofReal) := by
  ext i j
  refine ((exp_series_hasSum_exp_apply A i j).map Complex.ofRealHom
    Complex.continuous_ofReal).unique
    ((exp_series_hasSum_exp_apply (A.map Complex.ofReal) i j).congr_fun fun k ↦ ?_)
  have h : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal :=
    (map_pow Complex.ofRealHom.mapMatrix A k).symm
  rw [h]
  exact map_rat_smul Complex.ofRealHom ((k.factorial : ℚ)⁻¹) ((A ^ k) i j)

variable {q : ℕ}

local notation "n" => q + q
local notation "C† " => Fintype.linearCombination ℂ (fermionCreation ℂ (ι := Fin (q + q)))
local notation "Mat" => Matrix (Finset (Fin (q + q))) (Finset (Fin (q + q))) ℂ

/-- The bond `{j, j + 1}` of the periodic row. -/
local notation "bnd" j => ({j, finRotate _ j} : Finset (Fin (q + q)))

/-- The antiperiodic fermion bilinear flips the two spins of a bond, up to the parity sign on the
closing bond. -/
private lemma bilinear_mulVec_single (j : Fin (q + q)) (S : Finset (Fin (q + q))) :
    let s : Fin (q + q) → ℂ := if h : (j : ℕ) + 1 < n then Pi.single ⟨j + 1, h⟩ 1
      else -Pi.single ⟨0, j.pos⟩ 1
    ((C† (Pi.single j 1) - (C† (Pi.single j 1))ᵀ) * (C† s + (C† s)ᵀ)) *ᵥ Pi.single S 1 =
      (if (j : ℕ) + 1 < n then (1 : ℂ) else (-1) ^ #S) • Pi.single (symmDiff S (bnd j)) 1 := by
  intro s
  have hc (i : Fin (q + q)) : C† (Pi.single i 1) = fermionCreation ℂ i := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  obtain ⟨m, hm⟩ : ∃ m, q + q = m + 1 := ⟨q + q - 1, by have := j.pos; omega⟩
  have hrot : finRotate _ j = if h : (j : ℕ) + 1 < n then ⟨j + 1, h⟩ else ⟨0, j.pos⟩ := by
    ext
    have : NeZero (q + q) := ⟨by have := j.pos; omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show (j : ℕ) + 1 = q + q by have := j.isLt; omega, Nat.mod_self]
  by_cases h : (j : ℕ) + 1 < n
  · have hs : C† s = fermionCreation ℂ ⟨j + 1, h⟩ := by simp only [s, h, ↓reduceDIte, hc]
    have hcov : j ⋖ (⟨j + 1, h⟩ : Fin (q + q)) :=
      ⟨Fin.lt_def.2 (Nat.lt_succ_self _), fun c h1 h2 ↦ by
        rw [Fin.lt_def] at h1 h2
        change (c : ℕ) < j + 1 at h2
        omega⟩
    rw [hc, hs, fermionCreation_sub_mul_add_mulVec_single hcov, ite_eq_left h, one_smul, hrot,
      dite_eq_left h]
  · have hs : C† s = -fermionCreation ℂ ⟨0, j.pos⟩ := by
      simp only [s, h, ↓reduceDIte, map_neg, hc]
    have hbot : IsBot (⟨0, j.pos⟩ : Fin (q + q)) := fun i ↦ Fin.le_def.2 (Nat.zero_le _)
    have htop : IsTop j := fun i ↦ Fin.le_def.2 (by have := i.isLt; omega)
    have hne : (⟨0, j.pos⟩ : Fin (q + q)) ≠ j := fun e ↦ by
      have : (j : ℕ) = 0 := (congrArg Fin.val e).symm
      have := j.isLt
      omega
    rw [hc, hs, transpose_neg, ← neg_add, mul_neg, neg_mulVec,
      fermionCreation_sub_mul_add_mulVec_single_of_isBot_of_isTop hbot htop hne, ite_eq_right h,
      neg_smul, neg_neg, hrot, dite_eq_right h, pair_comm]

private lemma ne_finRotate (j : Fin (q + q)) : j ≠ finRotate _ j := fun h ↦ by
  have : NeZero (q + q) := ⟨by have := j.pos; omega⟩
  have h' := congrArg Fin.val h
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod] at h'
  rcases lt_or_ge ((j : ℕ) + 1) (q + q) with hj | hj
  · rw [Nat.mod_eq_of_lt hj] at h'
    omega
  · rw [show (j : ℕ) + 1 = q + q by have := j.isLt; omega, Nat.mod_self] at h'
    omega

private lemma even_card_symmDiff_bond (j : Fin (q + q))
    (S : Finset (Fin (q + q))) : Even #(symmDiff S (bnd j)) ↔ Even #S := by
  have h := congrArg (fun f : (Fin (q + q) → ℤˣ) → ℝ ↦ f fun _ ↦ -1)
    (show (fun σ ↦ ProbabilityTheory.walsh S σ * ProbabilityTheory.walsh (bnd j) σ) =
        ProbabilityTheory.walsh (symmDiff S (bnd j)) from
      funext fun σ ↦ ProbabilityTheory.walsh_mul_walsh _ _ σ)
  simp only [ProbabilityTheory.walsh, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    prod_const, card_pair (ne_finRotate j), neg_one_sq, mul_one] at h
  rw [← neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num),
    ← neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num), h]

/-- Creation and annihilation operators of orthogonal modes anticommute. -/
private lemma anticommute_of_dotProduct_eq_zero {x y : Fin (q + q) → ℂ} (h : x ⬝ᵥ y = 0)
    (h' : y ⬝ᵥ x = 0) (M N : Mat) (hM : M = C† x ∨ M = (C† x)ᵀ) (hN : N = C† y ∨ N = (C† y)ᵀ) :
    M * N = -(N * M) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rcases hM with rfl | rfl <;> rcases hN with rfl | rfl
  · exact linearCombination_fermionCreation_mul_add_mul_swap x y
  · exact (add_comm _ _).trans
      ((linearCombination_fermionCreation_transpose_mul_add_mul_swap y x).trans (by simp [h']))
  · exact (linearCombination_fermionCreation_transpose_mul_add_mul_swap x y).trans (by simp [h])
  · rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm (C† y * C† x),
      linearCombination_fermionCreation_mul_add_mul_swap, transpose_zero]

/-- The plane waves of two different pairs of momenta are orthogonal. -/
private lemma dotProduct_planeWave_eq_zero {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q)))
    {p r : Fin q} (hpr : p ≠ r) {k l : Fin (q + q)} (hk : k = p.castAdd q ∨ k = (p.castAdd q).rev)
    (hl : l = r.castAdd q ∨ l = (r.castAdd q).rev) :
    (fun j : Fin (q + q) ↦ z ^ ((2 * (k : ℕ) + 1) * j)) ⬝ᵥ
      (fun j : Fin (q + q) ↦ z ^ ((2 * (l : ℕ) + 1) * j)) = 0 := by
  refine (hz.sum_pow_odd_mul_pow_odd k l).trans (ite_eq_right fun h ↦ hpr ?_)
  have hp := p.isLt
  have hr := r.isLt
  have hv := congrArg Fin.val h
  rw [Fin.val_rev] at hv
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp only [Fin.val_rev, Fin.val_castAdd] at hv <;> exact Fin.ext (by omega)

/-- The exponential of a pairing Hamiltonian acts on the span of the vacuum and the paired state by
the exponential of its `2 × 2` matrix. -/
private lemma exp_pair_mulVec_vacuum {a a' b b' : Mat}
    (ha : a' * a + a * a' = 1) (hb : b' * b + b * b' = 1) (hab' : a' * b + b * a' = 0)
    (hba' : b' * a + a * b' = 0) (hab : a * b + b * a = 0) (haa : a * a = 0)
    (ha' : a' *ᵥ Pi.single ∅ 1 = 0) (hb' : b' *ᵥ Pi.single ∅ 1 = 0) (x y k : ℂ)
    (c : Fin 2 → ℂ) :
    exp (k • (x • (a * a' + b * b' - 1) + y • (a * b + b' * a'))) *ᵥ
        ((c 0 • 1 + c 1 • (a * b)) *ᵥ Pi.single ∅ 1) =
      (((exp (k • !![-x, y; y, x])) *ᵥ c) 0 • 1 + ((exp (k • !![-x, y; y, x])) *ᵥ c) 1 • (a * b)) *ᵥ
        Pi.single ∅ 1 := by
  set h := x • (a * a' + b * b' - 1) + y • (a * b + b' * a')
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![-x, y; y, x]
  let Φ : Matrix (Finset (Fin (q + q))) (Fin 2) ℂ :=
    of fun S i ↦ ((![1, a * b] i : Mat) *ᵥ Pi.single ∅ 1) S
  have hΦ (d : Fin 2 → ℂ) : Φ *ᵥ d = (d 0 • 1 + d 1 • (a * b)) *ᵥ Pi.single ∅ 1 := by
    rw [add_mulVec, smul_mulVec, smul_mulVec]
    ext S
    change ∑ i, Φ S i * d i = _
    simp only [Fin.sum_univ_two, Φ, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hvac (N : Mat) (hN : N *ᵥ Pi.single ∅ 1 = 0) : N * single ∅ ∅ 1 = 0 := by
    ext S T
    by_cases hT : T = ∅
    · subst hT
      have := congrFun hN S
      simpa [mul_single_apply_same] using this
    · rw [mul_single_apply_of_ne (hbj := hT), Matrix.zero_apply]
  have hstate (N : Mat) : (N * single ∅ ∅ 1) *ᵥ Pi.single ∅ 1 = N *ᵥ Pi.single ∅ 1 := by
    rw [← mulVec_mulVec]
    congr 1
    ext S
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, eq_comm]
  have hint : h * Φ = Φ * M := by
    refine ext_of_mulVec_single fun i ↦ ?_
    have he (d₀ d₁ : ℂ) : (d₀ • 1 + d₁ • (a * b)) * single ∅ ∅ 1 =
        d₀ • single ∅ ∅ (1 : ℂ) + d₁ • ((a * b) * single ∅ ∅ 1) := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hΦ, hΦ, mulVec_mulVec, ← hstate, Matrix.mul_assoc, he]
    have := FermionPair.hamiltonian_smul (R := ℂ) (A := Mat) (M := Mat) (w := single ∅ ∅ 1)
      ha hb hab' hba' hab haa (hvac a' ha') (hvac b' hb') x y ((Pi.single i 1 : Fin 2 → ℂ) 0)
      ((Pi.single i 1 : Fin 2 → ℂ) 1)
    simp only [smul_eq_mul] at this
    rw [this, add_mulVec, smul_mulVec, smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec]
    have hM0 : (M *ᵥ Pi.single i 1) 0 =
        -x * (Pi.single i 1 : Fin 2 → ℂ) 0 + y * (Pi.single i 1 : Fin 2 → ℂ) 1 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hM1 : (M *ᵥ Pi.single i 1) 1 =
        y * (Pi.single i 1 : Fin 2 → ℂ) 0 + x * (Pi.single i 1 : Fin 2 → ℂ) 1 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw : (single ∅ ∅ 1 : Mat) *ᵥ Pi.single ∅ 1 = (Pi.single ∅ 1 : Finset (Fin n) → ℂ) := by
      simpa only [Matrix.one_mul, one_mulVec] using hstate 1
    rw [hM0, hM1, hw, hstate]
  have hexp : exp (k • h) * Φ = Φ * exp (k • M) :=
    exp_mul_eq_mul_exp_of_mul_eq_mul (by rw [Matrix.smul_mul, hint, Matrix.mul_smul])
  rw [← hΦ, ← hΦ, mulVec_mulVec, hexp, mulVec_mulVec]

local notation:max "W " z:max k:max =>
  (fun j : Fin (q + q) ↦ z ^ ((2 * (Fin.val k) + 1) * Fin.val j))
local notation:max "𝐮 " z:max => (fun p : Fin q ↦ (z ^ q / (q + q : ℕ) : ℂ) • W z (Fin.castAdd q p))
local notation:max "𝐯 " z:max => (fun p : Fin q ↦ W z (Fin.rev (Fin.castAdd q p)))
local notation:max "𝐚 " z:max p:max => ((z ^ q / (q + q : ℕ) : ℂ) • C† (W z (Fin.castAdd q p)))
local notation:max "𝐚' " z:max p:max => (-(z ^ q) • (C† (W z (Fin.rev (Fin.castAdd q p))))ᵀ)
local notation:max "𝐛 " z:max p:max => (C† (W z (Fin.rev (Fin.castAdd q p))))
local notation:max "𝐛' " z:max p:max => (((q + q : ℕ) : ℂ)⁻¹ • (C† (W z (Fin.castAdd q p)))ᵀ)
/-- The pairing Hamiltonian of the pair of momenta `p`. -/
local notation:max "𝐇 " z:max x:max y:max p:max =>
  (x • (𝐚 z p * 𝐚' z p + 𝐛 z p * 𝐛' z p - 1) + y • (𝐚 z p * 𝐛 z p + 𝐛' z p * 𝐚' z p))
local notation "Ψ[" z "] " c:max => (Finset.noncommProd Finset.univ
  (fun p : Fin q ↦ c p 0 • (1 : Mat) + c p 1 • (C† (𝐮 z p) * C† (𝐯 z p)))
  (pairwise_commute_fermionPairFactor (𝐮 z) (𝐯 z) c Finset.univ) *ᵥ
    (Pi.single ∅ 1 : Finset (Fin (q + q)) → ℂ))

private lemma state_congr (z : ℂ) {c c' : Fin q → Fin 2 → ℂ} (h : ∀ p, c p = c' p) :
    Ψ[z] c = Ψ[z] c' := by
  obtain rfl : c = c' := funext h
  rfl

private lemma state_eq_vacuum (z : ℂ) (c : Fin q → Fin 2 → ℂ) (h₀ : ∀ p, c p 0 = 1)
    (h₁ : ∀ p, c p 1 = 0) : Ψ[z] c = Pi.single ∅ 1 := by
  refine (congrArg (· *ᵥ (Pi.single ∅ 1 : Finset (Fin (q + q)) → ℂ))
    ((noncommProd_eq_pow_card _ _ _ 1 fun p _ ↦ ?_).trans (one_pow _))).trans (one_mulVec _)
  rw [h₀, h₁, one_smul, zero_smul, add_zero]

/-- A matrix that acts on every pair state factor by factor does so for all its powers. -/
private lemma pow_mulVec_state (z : ℂ) (M : Mat) (A : Fin q → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ c, M *ᵥ Ψ[z] c = Ψ[z] (fun p : Fin q ↦ A p *ᵥ c p)) (k : ℕ) (c : Fin q → Fin 2 → ℂ) :
    M ^ k *ᵥ Ψ[z] c = Ψ[z] (fun p : Fin q ↦ A p ^ k *ᵥ c p) := by
  induction k generalizing c with
  | zero => exact (one_mulVec _).trans (state_congr z fun p ↦ by rw [pow_zero, one_mulVec])
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, ih]
    exact state_congr z fun p ↦ by rw [pow_succ, mulVec_mulVec]

/-- The pairing Hamiltonian of one pair of momenta commutes with the bilinears of another. -/
private lemma commute_pair_mul {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q))) {p r : Fin q}
    (hpr : p ≠ r) (x y : ℂ) {M N : Mat} (hM : M ∈ [𝐚 z r, 𝐚' z r, 𝐛 z r, 𝐛' z r])
    (hN : N ∈ [𝐚 z r, 𝐚' z r, 𝐛 z r, 𝐛' z r]) : Commute (𝐇 z x y p) (M * N) := by
  let mode (p : Fin q) (M : Mat) : Prop := ∃ l : Fin (q + q),
    (l = p.castAdd q ∨ l = (p.castAdd q).rev) ∧ ∃ t : ℂ, M = C† (t • W z l) ∨ M = (C† (t • W z l))ᵀ
  have hanti {p r : Fin q} (hpr : p ≠ r) {M N : Mat} (hM : mode p M) (hN : mode r N) :
      M * N = -(N * M) := by
    obtain ⟨l, hl, t, hM⟩ := hM
    obtain ⟨l', hl', t', hN⟩ := hN
    refine anticommute_of_dotProduct_eq_zero ?_ ?_ M N hM hN <;>
      rw [smul_dotProduct, dotProduct_smul]
    · rw [dotProduct_planeWave_eq_zero hz hpr hl hl', smul_zero, smul_zero]
    · rw [dotProduct_planeWave_eq_zero hz hpr.symm hl' hl, smul_zero, smul_zero]
  have hmode (p : Fin q) : ∀ M ∈ [𝐚 z p, 𝐚' z p, 𝐛 z p, 𝐛' z p], mode p M := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨_, Or.inl rfl, (z ^ q / (q + q : ℕ) : ℂ), Or.inl ?_⟩,
      ⟨_, Or.inr rfl, -(z ^ q), Or.inr ?_⟩,
      ⟨_, Or.inr rfl, 1, Or.inl ?_⟩, ⟨_, Or.inl rfl, ((q + q : ℕ) : ℂ)⁻¹, Or.inr ?_⟩⟩
    · simp only [map_smul]
    · simp only [map_smul, transpose_smul]
    · rw [one_smul]
    · simp only [map_smul, transpose_smul]
  have key {X Y : Mat} (hX : X ∈ [𝐚 z p, 𝐚' z p, 𝐛 z p, 𝐛' z p])
      (hY : Y ∈ [𝐚 z p, 𝐚' z p, 𝐛 z p, 𝐛' z p]) : Commute (X * Y) (M * N) :=
    commute_mul_mul_of_anticommute (hanti hpr (hmode p X hX) (hmode r M hM))
      (hanti hpr (hmode p X hX) (hmode r N hN)) (hanti hpr (hmode p Y hY) (hmode r M hM))
      (hanti hpr (hmode p Y hY) (hmode r N hN))
  exact ((((key (by simp) (by simp)).add_left (key (by simp) (by simp))).sub_left
    (Commute.one_left _)).smul_left _).add_left
      (((key (by simp) (by simp)).add_left (key (by simp) (by simp))).smul_left _)

/-- Pairing Hamiltonians of different pairs of momenta commute. -/
private lemma commute_pair_pair {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q))) {p r : Fin q}
    (hpr : p ≠ r) (x y x' y' : ℂ) : Commute (𝐇 z x y p) (𝐇 z x' y' r) := by
  have key {M N : Mat} (hM : M ∈ [𝐚 z r, 𝐚' z r, 𝐛 z r, 𝐛' z r])
      (hN : N ∈ [𝐚 z r, 𝐚' z r, 𝐛 z r, 𝐛' z r]) : Commute (𝐇 z x y p) (M * N) :=
    commute_pair_mul hz hpr x y hM hN
  exact ((((key (by simp) (by simp)).add_right (key (by simp) (by simp))).sub_right
    (Commute.one_right _)).smul_right _).add_right
      (((key (by simp) (by simp)).add_right (key (by simp) (by simp))).smul_right _)

/-- The exponential of the pairing Hamiltonian of a pair of momenta on its own pair factor. -/
private lemma exp_momentum_pair_mulVec {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q))) (p : Fin q)
    (k x y : ℂ) (c : Fin 2 → ℂ) :
    exp (k • 𝐇 z x y p) *ᵥ ((c 0 • 1 + c 1 • (𝐚 z p * 𝐛 z p)) *ᵥ Pi.single ∅ 1) =
      (((exp (k • !![-x, y; y, x])) *ᵥ c) 0 • 1 +
        ((exp (k • !![-x, y; y, x])) *ᵥ c) 1 • (𝐚 z p * 𝐛 z p)) *ᵥ Pi.single ∅ 1 := by
  obtain ⟨ha, hb, hab', hba', hab, -, haa⟩ :
      𝐚' z p * 𝐚 z p + 𝐚 z p * 𝐚' z p = 1 ∧ 𝐛' z p * 𝐛 z p + 𝐛 z p * 𝐛' z p = 1 ∧
        𝐚' z p * 𝐛 z p + 𝐛 z p * 𝐚' z p = 0 ∧ 𝐛' z p * 𝐚 z p + 𝐚 z p * 𝐛' z p = 0 ∧
        𝐚 z p * 𝐛 z p + 𝐛 z p * 𝐚 z p = 0 ∧ 𝐚' z p * 𝐛' z p + 𝐛' z p * 𝐚' z p = 0 ∧
        𝐚 z p * 𝐚 z p = 0 :=
    hz.fermion_momentum_relations p
  have hvac (w : Fin (q + q) → ℂ) : (C† w)ᵀ *ᵥ Pi.single ∅ 1 = 0 := by
    simp only [Fintype.linearCombination_apply, transpose_sum, transpose_smul, sum_mulVec,
      smul_mulVec, fermionCreation_transpose_mulVec_single, notMem_empty, ↓reduceIte,
      smul_zero, sum_const_zero]
  refine exp_pair_mulVec_vacuum ha hb hab' hba' hab haa ?_ ?_ x y k c <;>
    simp only [smul_mulVec, hvac, smul_zero]

/-- The exponential of the chain Hamiltonian of the pairs of momenta acts on each pair factor by the
exponential of its `2 × 2` matrix. -/
private lemma exp_sum_pair_mulVec_state {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q))) (k : ℂ)
    (x y : Fin q → ℂ) (c : Fin q → Fin 2 → ℂ) :
    exp (k • ∑ p, 𝐇 z (x p) (y p) p) *ᵥ Ψ[z] c =
      Ψ[z] (fun p ↦ exp (k • !![-x p, y p; y p, x p]) *ᵥ c p) := by
  set h : Fin q → Mat := fun p ↦ 𝐇 z (x p) (y p) p with hh
  have hfac (r : Fin q) : C† (𝐮 z r) * C† (𝐯 z r) = 𝐚 z r * 𝐛 z r := by simp only [map_smul]
  have hcomm {p r : Fin q} (hpr : p ≠ r) : Commute (h p) (C† (𝐮 z r) * C† (𝐯 z r)) := by
    rw [hfac]
    exact commute_pair_mul hz hpr _ _ (by simp) (by simp)
  have hpair : ((univ : Finset (Fin q)) : Set (Fin q)).Pairwise
      (Function.onFun Commute fun p ↦ k • h p) :=
    fun p _ r _ hpr ↦ ((commute_pair_pair hz hpr _ _ _ _).smul_left k).smul_right k
  set d : Fin q → Fin 2 → ℂ := fun p ↦ exp (k • !![-x p, y p; y p, x p]) *ᵥ c p with hd
  have hind (s : Finset (Fin q)) :
      s.noncommProd (fun p ↦ exp (k • h p)) (fun p _ r _ hpr ↦
        (hpair (mem_univ p) (mem_univ r) hpr).exp) *ᵥ Ψ[z] c = Ψ[z] (s.piecewise d c) := by
    induction s using Finset.induction_on with
    | empty =>
      refine (one_mulVec _).trans ?_
      rw [piecewise_empty]
    | insert p s hp ih =>
      refine (congrArg (· *ᵥ Ψ[z] c)
        (noncommProd_insert_of_notMem s p (fun p ↦ exp (k • h p)) _ hp)).trans ?_
      rw [← mulVec_mulVec, ih]
      have hupd : Function.update (s.piecewise d c) p (d p) = (insert p s).piecewise d c :=
        (piecewise_insert _ _ _ _).symm
      rw [← hupd]
      refine mulVec_fermionPairState_of_commute (𝐮 z) (𝐯 z) univ (s.piecewise d c) (mem_univ p)
        (d p) _ (fun r _ hrp ↦ ?_) ?_
      · exact ((Commute.one_right _).smul_right _).add_right
          ((show Commute (exp (k • h p)) _ from exp_mul_eq_mul_exp_of_mul_eq_mul
            ((hcomm hrp.symm).smul_left k).eq).smul_right _)
      · rw [piecewise_eq_of_notMem _ _ _ hp, hfac]
        exact exp_momentum_pair_mulVec hz p k (x p) (y p) (c p)
  have hsum : exp (k • ∑ p, h p) = univ.noncommProd (fun p ↦ exp (k • h p))
      (fun p _ r _ hpr ↦ (hpair (mem_univ p) (mem_univ r) hpr).exp) := by
    rw [smul_sum]
    exact Matrix.exp_sum_of_commute univ _ hpair
  rw [hsum, hind, piecewise_univ]

private lemma diagonal_pow_mulVec_state (z t : ℂ) (c c' : Fin q → Fin 2 → ℂ)
    (h : ∀ p, c' p = ![c p 0, t ^ 2 * c p 1]) :
    diagonal (fun S : Finset (Fin (q + q)) ↦ t ^ #S) *ᵥ Ψ[z] c = Ψ[z] c' := by
  obtain rfl : c' = fun p ↦ ![c p 0, t ^ 2 * c p 1] := funext h
  exact diagonal_pow_card_mulVec_fermionPairState (𝐮 z) (𝐯 z) t univ c

/-- A pair state is supported on the subsets of even cardinality. -/
private lemma diagonal_even_mulVec_state (z : ℂ) (c : Fin q → Fin 2 → ℂ) :
    diagonal (fun S : Finset (Fin (q + q)) ↦ if Even #S then (1 : ℂ) else 0) *ᵥ Ψ[z] c =
      Ψ[z] c := by
  have h' : diagonal (fun S : Finset (Fin (q + q)) ↦ (-1 : ℂ) ^ #S) *ᵥ Ψ[z] c = Ψ[z] c := by
    refine diagonal_pow_mulVec_state z (-1) c c fun p ↦ ?_
    ext i
    fin_cases i <;> simp
  funext S
  rw [mulVec_diagonal]
  split_ifs with hS
  · rw [one_mul]
  · have := congrFun h' S
    rw [mulVec_diagonal, (Nat.not_even_iff_odd.1 hS).neg_one_pow, neg_one_mul,
      neg_eq_self] at this
    rw [this, mul_zero]

/-- The bond flip as a permutation of the spin subsets. -/
local notation:max "σ_[" j "]" =>
  Function.Involutive.toPerm _ (symmDiff_left_involutive (bnd j))

/-- On states of even parity, the exponential of the sum of the bond flips is that of the
antiperiodic fermion chain. -/
private lemma exp_sum_permMatrix_mulVec_state (z k : ℂ) (c : Fin q → Fin 2 → ℂ) :
    exp (k • ∑ j, (σ_[j]).permMatrix ℂ) *ᵥ Ψ[z] c =
      exp (k • ∑ j : Fin (q + q), (C† (Pi.single j 1) - (C† (Pi.single j 1))ᵀ) *
        (C† (if h : (j : ℕ) + 1 < n then Pi.single ⟨j + 1, h⟩ 1 else -Pi.single ⟨0, j.pos⟩ 1) +
          (C† (if h : (j : ℕ) + 1 < n then Pi.single ⟨j + 1, h⟩ 1
            else -Pi.single ⟨0, j.pos⟩ 1))ᵀ)) *ᵥ Ψ[z] c := by
  set P : Mat := ∑ j, (σ_[j]).permMatrix ℂ with hP
  set F : Mat := ∑ j : Fin (q + q), (C† (Pi.single j 1) - (C† (Pi.single j 1))ᵀ) *
    (C† (if h : (j : ℕ) + 1 < n then Pi.single ⟨j + 1, h⟩ 1 else -Pi.single ⟨0, j.pos⟩ 1) +
      (C† (if h : (j : ℕ) + 1 < n then Pi.single ⟨j + 1, h⟩ 1
        else -Pi.single ⟨0, j.pos⟩ 1))ᵀ) with hF
  set E : Mat := diagonal fun S ↦ if Even #S then 1 else 0 with hE
  have hEv (S : Finset (Fin (q + q))) :
      E *ᵥ Pi.single S 1 = if Even #S then Pi.single S 1 else 0 := by
    rw [hE, diagonal_mulVec_single, mul_one]
    split_ifs
    exacts [rfl, Pi.single_zero S]
  have hflip (j : Fin (q + q)) (S : Finset (Fin (q + q))) :
      (σ_[j]).permMatrix ℂ *ᵥ Pi.single S 1 = Pi.single (symmDiff S (bnd j)) 1 := by
    rw [permMatrix_mulVec]
    ext T
    simp only [Function.comp_apply, Function.Involutive.coe_toPerm, Pi.single_apply,
      (symmDiff_left_involutive (bnd j)).eq_iff]
  have hFE : F * E = P * E := by
    refine ext_of_mulVec_single fun S ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hEv]
    split_ifs with hS
    · rw [hF, hP, sum_mulVec, sum_mulVec]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [bilinear_mulVec_single, hflip, hS.neg_one_pow, ite_self, one_smul]
    · rw [mulVec_zero, mulVec_zero]
  have hPE : P * E = E * P := by
    refine ext_of_mulVec_single fun S ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hEv, hP, sum_mulVec]
    split_ifs with hS
    · rw [sum_mulVec, mulVec_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hflip, hEv, ite_eq_left ((even_card_symmDiff_bond j S).2 hS)]
    · rw [sum_mulVec, mulVec_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_zero, hflip, hEv, ite_eq_right (mt (even_card_symmDiff_bond j S).1 hS)]
  have hEΨ : E *ᵥ Ψ[z] c = Ψ[z] c := diagonal_even_mulVec_state z c
  have h1 : exp (k • F) * E = E * exp (k • P) :=
    exp_mul_eq_mul_exp_of_mul_eq_mul (by rw [Matrix.smul_mul, Matrix.mul_smul, hFE, hPE])
  have h2 : exp (k • P) * E = E * exp (k • P) :=
    exp_mul_eq_mul_exp_of_mul_eq_mul (by rw [Matrix.smul_mul, Matrix.mul_smul, hPE])
  have h3 (N : Mat) : N *ᵥ Ψ[z] c = (N * E) *ᵥ Ψ[z] c := by rw [← mulVec_mulVec, hEΨ]
  rw [h3 (exp (k • P)), h3 (exp (k • F)), h2, h1]

/-- The row weight in the Walsh basis, as an exponential of the bond flips. -/
private lemma map_row_prod_eq_exp (K : ℝ) :
    (((List.finRange (q + q)).map fun j ↦ Real.cosh K • (1 : Matrix _ _ ℝ) +
        Real.sinh K • (σ_[j]).permMatrix ℝ).prod.map Complex.ofReal) =
      exp ((K : ℂ) • ∑ j, (σ_[j]).permMatrix ℂ) := by
  have hinv (j : Fin (q + q)) : σ_[j] * σ_[j] = 1 :=
    Equiv.ext fun S ↦ symmDiff_left_involutive (bnd j) S
  have hcomm (i j : Fin (q + q)) : σ_[i] * σ_[j] = σ_[j] * σ_[i] :=
    Equiv.ext fun S ↦ symmDiff_right_comm S (bnd j) (bnd i)
  rw [Matrix.prod_cosh_add_sinh_eq_exp_sum (fun _ ↦ K) (fun j ↦ (σ_[j]).permMatrix ℝ)
    (fun j ↦ by rw [← permMatrix_mul, hinv, permMatrix_one])
    (fun i j ↦ by
      change _ * _ = _ * _
      rw [← permMatrix_mul, ← permMatrix_mul, hcomm]), map_ofReal_exp, ← Fin.sum_univ_def,
    smul_sum]
  congr 1
  ext S T
  simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.ofReal_sum, smul_eq_mul,
    Complex.ofReal_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite Complex.ofReal]

/-- The `2 × 2` matrix of the row weight at momentum angle `θ`. -/
local notation:max "δ[" K ", " θ "]" =>
  !![Real.cosh (2 * K) - Real.sinh (2 * K) * Real.cos θ, Real.sinh (2 * K) * Real.sin θ;
    Real.sinh (2 * K) * Real.sin θ, Real.cosh (2 * K) + Real.sinh (2 * K) * Real.cos θ]

private lemma exp_smul_momentum_matrix (K θ : ℝ) :
    exp ((K : ℂ) • !![-(2 * Complex.cos θ), 2 * Complex.sin θ;
      2 * Complex.sin θ, 2 * Complex.cos θ]) = (δ[K, θ]).map Complex.ofReal := by
  have hN : !![-Real.cos θ, Real.sin θ; Real.sin θ, Real.cos θ] *
      !![-Real.cos θ, Real.sin θ; Real.sin θ, Real.cos θ] = 1 := by
    have := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hM : (K : ℂ) • !![-(2 * Complex.cos θ), 2 * Complex.sin θ;
      2 * Complex.sin θ, 2 * Complex.cos θ] =
      ((2 * K) • !![-Real.cos θ, Real.sin θ; Real.sin θ, Real.cos θ]).map Complex.ofReal := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hM, ← map_ofReal_exp, Matrix.exp_smul_of_mul_self_eq_one hN]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- The momentum coefficients of the chain at the standard root of unity are `2 cos θ` and
`2 sin θ`. -/
private lemma momentum_coefficients (hq : q ≠ 0) (p : Fin q) {z : ℂ}
    (hzdef : z = Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))) :
    let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
    z ^ (2 * (p : ℕ) + 1) + (z ^ (2 * (p : ℕ) + 1))⁻¹ = 2 * Complex.cos θ ∧
      -(z ^ q) * (z ^ (2 * (p : ℕ) + 1) - (z ^ (2 * (p : ℕ) + 1))⁻¹) = 2 * Complex.sin θ := by
  intro θ
  have hn : ((q + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hμ : z ^ (2 * (p : ℕ) + 1) = Complex.exp (θ * Complex.I) := by
    rw [hzdef, ← Complex.exp_natCast_mul]
    congr 1
    simp only [θ]
    push_cast at hn ⊢
    field_simp
  have hI : z ^ q = Complex.I := by
    rw [hzdef, ← Complex.exp_natCast_mul]
    refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
    push_cast
    field_simp
    ring
  constructor
  · rw [hμ, ← Complex.exp_neg, Complex.two_cos, neg_mul]
  · rw [hI, hμ, ← Complex.exp_neg, Complex.two_sin, neg_mul]
    ring_nf

/-- The row transfer operator of the cylinder acts on each pair factor by a `2 × 2` matrix. -/
private lemma row_mulVec_state (hq : q ≠ 0) (K : ℝ) (c : Fin q → Fin 2 → ℂ) :
    (((List.finRange (q + q)).map fun j ↦ Real.cosh K • (1 : Matrix _ _ ℝ) +
        Real.sinh K • (σ_[j]).permMatrix ℝ).prod.map Complex.ofReal) *ᵥ
        Ψ[Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))] c =
      Ψ[Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))] (fun p : Fin q ↦
        (δ[K, ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))]).map Complex.ofReal *ᵥ c p) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ)) with hzdef
  have hz : IsPrimitiveRoot z (2 * (q + q)) := Complex.isPrimitiveRoot_exp _ (by omega)
  rw [map_row_prod_eq_exp, exp_sum_permMatrix_mulVec_state z, hz.sum_fermion_antiperiodic_bond]
  refine (exp_sum_pair_mulVec_state hz (K : ℂ)
    (fun p ↦ z ^ (2 * (p : ℕ) + 1) + (z ^ (2 * (p : ℕ) + 1))⁻¹)
    (fun p ↦ -(z ^ q) * (z ^ (2 * (p : ℕ) + 1) - (z ^ (2 * (p : ℕ) + 1))⁻¹)) c).trans ?_
  refine state_congr z fun p ↦ ?_
  obtain ⟨hx, hy⟩ := momentum_coefficients hq p hzdef
  rw [hx, hy, exp_smul_momentum_matrix]

/-- The weight of the couplings between rows acts on each pair factor by `diag(1, tanh² K)`. -/
private lemma tanh_mulVec_state (z : ℂ) (K : ℝ) (c : Fin q → Fin 2 → ℂ) :
    (diagonal fun S : Finset (Fin (q + q)) ↦ Real.tanh K ^ #S).map Complex.ofReal *ᵥ Ψ[z] c =
      Ψ[z] (fun p ↦ (!![1, 0; 0, Real.tanh K ^ 2]).map Complex.ofReal *ᵥ c p) := by
  have h1 : (diagonal fun S : Finset (Fin (q + q)) ↦ Real.tanh K ^ #S).map Complex.ofReal =
      diagonal fun S : Finset (Fin (q + q)) ↦ (Real.tanh K : ℂ) ^ #S := by
    rw [diagonal_map Complex.ofReal_zero]
    simp only [Complex.ofReal_pow]
  rw [h1]
  refine diagonal_pow_mulVec_state z _ c _ fun p ↦ ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The vacuum entry of the transfer product is the product over momenta. -/
private lemma transfer_apply_empty (hq : q ≠ 0) (K₁ K₂ : ℝ) (m : ℕ) :
    let D := ((List.finRange (q + q)).map fun j ↦ Real.cosh K₁ • (1 : Matrix _ _ ℝ) +
      Real.sinh K₁ • (σ_[j]).permMatrix ℝ).prod
    let T : Matrix (Finset (Fin (q + q))) (Finset (Fin (q + q))) ℝ :=
      diagonal fun S ↦ Real.tanh K₂ ^ #S
    (D * (T * D) ^ m) ∅ ∅ = ∏ p : Fin q,
      (δ[K₁, ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))] *
        (!![1, 0; 0, Real.tanh K₂ ^ 2] *
          δ[K₁, ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))]) ^ m) 0 0 := by
  intro D T
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
  set d : Fin q → Matrix (Fin 2) (Fin 2) ℝ :=
    fun p ↦ δ[K₁, ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))] with hd
  set τ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, Real.tanh K₂ ^ 2] with hτ
  have hrow (c : Fin q → Fin 2 → ℂ) :
      D.map Complex.ofReal *ᵥ Ψ[z] c = Ψ[z] (fun p ↦ (d p).map Complex.ofReal *ᵥ c p) :=
    row_mulVec_state hq K₁ c
  have hstep (c : Fin q → Fin 2 → ℂ) :
      (T.map Complex.ofReal * D.map Complex.ofReal) *ᵥ Ψ[z] c =
        Ψ[z] (fun p : Fin q ↦ (τ.map Complex.ofReal * (d p).map Complex.ofReal) *ᵥ c p) := by
    rw [← mulVec_mulVec, hrow, tanh_mulVec_state]
    exact state_congr z fun p ↦ mulVec_mulVec _ _ _
  obtain ⟨e, he⟩ : ∃ e : Fin q → Fin 2 → ℂ, ∀ p, e p = Pi.single 0 1 := ⟨_, fun _ ↦ rfl⟩
  have hpow := pow_mulVec_state z _ _ hstep m e
  have hvac : Ψ[z] e = Pi.single ∅ 1 :=
    state_eq_vacuum z e (fun p ↦ by rw [he, Pi.single_eq_same])
      (fun p ↦ by rw [he, Pi.single_eq_of_ne one_ne_zero])
  have h := congrFun (congrArg (D.map Complex.ofReal *ᵥ ·) hpow) ∅
  rw [hrow, fermionPairState_apply_empty, hvac, mulVec_mulVec, mulVec_single_one, col_apply] at h
  have hmap {l : Type} [Fintype l] [DecidableEq l] (A B : Matrix l l ℝ) :
      (A * (B * A) ^ m).map Complex.ofReal =
        A.map Complex.ofReal * (B.map Complex.ofReal * A.map Complex.ofReal) ^ m := by
    change Complex.ofRealHom.mapMatrix (A * (B * A) ^ m) = _
    rw [map_mul, map_pow, map_mul]
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  refine (congrFun (congrFun (hmap D T) ∅) ∅).trans (h.trans (prod_congr rfl fun p _ ↦ ?_))
  rw [he, mulVec_mulVec, mulVec_single_one, col_apply, ← hmap]
  rfl

/-- Scaling the coefficients of every pair factor scales the pair state by the product. -/
private lemma state_smul (z : ℂ) (μ : Fin q → ℂ) (c : Fin q → Fin 2 → ℂ) :
    Ψ[z] (fun p ↦ μ p • c p) = (∏ p, μ p) • Ψ[z] c := by
  have h (p : Fin q) : (μ p • c p) 0 • (1 : Mat) + (μ p • c p) 1 • (C† (𝐮 z p) * C† (𝐯 z p)) =
      μ p • (c p 0 • (1 : Mat) + c p 1 • (C† (𝐮 z p) * C† (𝐯 z p))) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_add]
  have hp := pairwise_commute_fermionPairFactor (𝐮 z) (𝐯 z) c Finset.univ
  have hp' : (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)).Pairwise (Function.onFun Commute
      fun p ↦ μ p • (c p 0 • (1 : Mat) + c p 1 • (C† (𝐮 z p) * C† (𝐯 z p)))) :=
    fun a ha b hb hab ↦ ((hp ha hb hab).smul_left (μ a)).smul_right (μ b)
  rw [Finset.noncommProd_congr rfl (fun p _ ↦ h p), Finset.noncommProd_smul _ μ _ hp hp',
    smul_mulVec]

/-- The antiperiodic momenta of the first half lie in `(0, π)`. -/
private lemma momentum_angle_mem (p : Fin q) :
    (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) ∈ Set.Ioo 0 Real.pi := by
  have hpq : (2 * (p : ℕ) + 1 : ℝ) < (q + q : ℕ) := by
    have := p.isLt
    exact_mod_cast (by omega : 2 * (p : ℕ) + 1 < q + q)
  have hn : (0 : ℝ) < (q + q : ℕ) := (by positivity : (0 : ℝ) < 2 * (p : ℕ) + 1).trans hpq
  refine ⟨div_pos (mul_pos (by positivity) Real.pi_pos) hn, ?_⟩
  rw [div_lt_iff₀ hn, mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right hpq Real.pi_pos

/-- The eigenvector of a symmetric `2 × 2` matrix conjugated by `diag (1, t)`. -/
private lemma eigenvector_two_by_two (x y z t ev : ℝ)
    (h : (ev - x) * (ev - t ^ 2 * z) = (t * y) ^ 2) :
    let w : Fin 2 → ℂ := ![((t * y : ℝ) : ℂ), ((ev - x : ℝ) : ℂ)]
    let u := (!![x, y; y, z]).map Complex.ofReal *ᵥ ![w 0, (t : ℂ) * w 1]
    ![u 0, (t : ℂ) * u 1] = (ev : ℂ) • w := by
  have hC := congrArg Complex.ofReal h
  push_cast at hC
  intro w u
  ext i
  fin_cases i <;> simp [u, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ring
  · linear_combination -hC

/-- The plane waves of the momenta are dual to each other up to reflection. -/
private lemma dotProduct_planeWave {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q)))
    (k l : Fin (q + q)) : W z k ⬝ᵥ W z l = if k = l.rev then ((q + q : ℕ) : ℂ) else 0 :=
  (hz.sum_pow_odd_mul_pow_odd k l).trans
    (if_congr ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩ rfl rfl)

/-- The plane waves of the momenta are linearly independent. -/
private lemma linearIndependent_planeWave {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q))) :
    LinearIndependent ℂ fun k : Fin (q + q) ↦ W z k := by
  refine Fintype.linearIndependent_iff.2 fun g hg k ↦ ?_
  have h : (∑ i, g i • W z i) ⬝ᵥ W z k.rev = 0 := by rw [hg, zero_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, dotProduct_planeWave hz, Fin.rev_rev, smul_eq_mul,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  have := k.pos
  exact (mul_eq_zero.1 h).resolve_right (Nat.cast_ne_zero.2 (by omega))

/-- The annihilator of the pair state at the reflected momentum of a pair. -/
private lemma annihilator_reflected_momentum {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q)))
    (c : Fin q → Fin 2 → ℂ) (p : Fin q) :
    ((-c p 1) • C† (W z (p.castAdd q).rev) +
      c p 0 • -(z ^ q) • (C† (W z (p.castAdd q).rev))ᵀ) *ᵥ Ψ[z] c = 0 := by
  have := p.pos
  have hn : ((q + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hzq : (z ^ q) ^ 2 = -1 := by
    have h2 : IsPrimitiveRoot (z ^ (q + q)) 2 := hz.pow (by omega) (by ring)
    rw [← pow_mul, mul_two]
    exact h2.eq_neg_one_of_two_right
  have hne (r : Fin q) : (p.castAdd q).rev ≠ r.castAdd q := fun h ↦ by
    have := congrArg Fin.val h
    simp only [Fin.val_rev, Fin.val_castAdd] at this
    omega
  have h := fermionPairState_annihilator (𝐮 z) (𝐯 z) Finset.univ c (Finset.mem_univ p)
    (-(z ^ q) • W z (p.castAdd q).rev) (fun r _ ↦ ?_) fun r _ ↦ ?_
  · simp only [map_smul, transpose_smul, sub_eq_neg_add, ← neg_smul] at h ⊢
    exact h
  · rw [smul_dotProduct, dotProduct_smul, dotProduct_planeWave hz]
    simp only [Fin.rev_inj, Fin.castAdd_inj, eq_comm (a := p), smul_eq_mul, mul_ite, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    field_simp
    linear_combination -hzq
  · rw [smul_dotProduct, dotProduct_planeWave hz, Fin.rev_rev, ite_eq_right (hne r), smul_zero]

/-- The annihilator of the pair state at the momentum of a pair. -/
private lemma annihilator_momentum {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q)))
    (c : Fin q → Fin 2 → ℂ) (p : Fin q) :
    ((c p 1 * (z ^ q / (q + q : ℕ))) • C† (W z (p.castAdd q)) +
      c p 0 • ((q + q : ℕ) : ℂ)⁻¹ • (C† (W z (p.castAdd q)))ᵀ) *ᵥ Ψ[z] c = 0 := by
  have := p.pos
  have hn : ((q + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne (r : Fin q) : p.castAdd q ≠ (r.castAdd q).rev := fun h ↦ by
    have := congrArg Fin.val h
    simp only [Fin.val_rev, Fin.val_castAdd] at this
    omega
  have h := fermionPairState_annihilator_right (𝐮 z) (𝐯 z) Finset.univ c (Finset.mem_univ p)
    (((q + q : ℕ) : ℂ)⁻¹ • W z (p.castAdd q)) (fun r _ ↦ ?_) fun r _ ↦ ?_
  · simp only [map_smul, transpose_smul] at h
    simp only [mul_smul, map_smul]
    rw [add_comm (c p 1 • _)]
    exact h
  · rw [smul_dotProduct, dotProduct_smul, dotProduct_planeWave hz, ite_eq_right (hne r),
      smul_zero, smul_zero]
  · rw [smul_dotProduct, dotProduct_planeWave hz, Fin.rev_rev]
    simp only [Fin.castAdd_inj, eq_comm (a := p), smul_eq_mul, mul_ite, mul_zero,
      inv_mul_cancel₀ hn]

/-- **A fermion pair state of the antiperiodic momenta is quasi-free**: there is one annihilator for
each site, and together with their swaps the annihilators are linearly independent. This holds for
all coefficients with `c p 0 ² + c p 1 ² ≠ 0`. -/
theorem exists_annihilators_pairState {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q)))
    (c : Fin q → Fin 2 → ℂ) (hc : ∀ p, c p 0 ^ 2 + c p 1 ^ 2 ≠ 0) :
    ∃ l : Fin (q + q) → (Fin (q + q) → ℂ) × (Fin (q + q) → ℂ),
      LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)) ∧
        ∀ i, (C† (l i).1 + (C† (l i).2)ᵀ) *ᵥ Ψ[z] c = 0 := by
  -- the two momenta of each pair, the coefficients of the annihilator and of its partner
  set e : Fin q ⊕ Fin q ≃ Fin (q + q) := finSumFinEquiv.trans
    (Equiv.refl _) with he
  set k : Fin q ⊕ Fin q → Fin (q + q) :=
    Sum.elim (fun p ↦ (p.castAdd q).rev) (fun p ↦ p.castAdd q) with hk
  set α : Fin q ⊕ Fin q → ℂ :=
    Sum.elim (fun p ↦ -c p 1) (fun p ↦ c p 1 * (z ^ q / (q + q : ℕ))) with hα
  set β : Fin q ⊕ Fin q → ℂ :=
    Sum.elim (fun p ↦ c p 0 * -(z ^ q)) (fun p ↦ c p 0 * ((q + q : ℕ) : ℂ)⁻¹) with hβ
  set l : Fin q ⊕ Fin q → (Fin (q + q) → ℂ) × (Fin (q + q) → ℂ) :=
    fun i ↦ (α i • W z (k i), β i • W z (k i)) with hl
  have hzq (p : Fin q) : (z ^ q) ^ 2 = -1 := by
    have := p.pos
    have h2 : IsPrimitiveRoot (z ^ (q + q)) 2 := hz.pow (by omega) (by ring)
    rw [← pow_mul, mul_two]
    exact h2.eq_neg_one_of_two_right
  have hkinj : Function.Injective k := by
    rintro (p | p) (r | r) h <;> have := congrArg Fin.val h <;>
      simp only [hk, Sum.elim_inl, Sum.elim_inr, Fin.val_rev, Fin.val_castAdd] at this <;>
      have := p.isLt <;> have := r.isLt
    all_goals first | (exact congrArg _ (Fin.ext (by omega))) | (exfalso; omega)
  have hdet (i) : α i ^ 2 ≠ β i ^ 2 := by
    rcases i with p | p <;> simp only [hα, hβ, Sum.elim_inl, Sum.elim_inr] <;> intro h
    · exact hc p (by linear_combination h + c p 0 ^ 2 * hzq p)
    have := p.pos
    have hn : ((q + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [mul_pow, mul_pow, div_pow, inv_pow, hzq p] at h
    field_simp at h
    exact hc p (by linear_combination -h)
  have hwave := (linearIndependent_planeWave hz).comp k hkinj
  have hind := (linearIndependent_inl_union_inr' hwave hwave).sum_elim_smul_add_smul
    (a := α) (b := β) (c := β) (d := α) fun i ↦ by simpa only [sq] using hdet i
  refine ⟨l ∘ e.symm, ?_, fun i ↦ ?_⟩
  · convert hind.comp (Sum.map e.symm e.symm) (e.symm.injective.sumMap e.symm.injective) using 1
    exact funext fun i ↦ by rcases i with i | i <;> simp [hl]
  change (C† (l (e.symm i)).1 + (C† (l (e.symm i)).2)ᵀ) *ᵥ Ψ[z] c = 0
  rcases e.symm i with p | p
  · have h := annihilator_reflected_momentum hz c p
    simp only [hl, hk, hα, hβ, Sum.elim_inl, mul_smul, map_smul,
      transpose_smul] at h ⊢
    exact h
  · have h := annihilator_momentum hz c p
    simp only [hl, hk, hα, hβ, Sum.elim_inr, mul_smul, map_smul,
      transpose_smul] at h ⊢
    exact h

/-- **The momentum relations of a pair state**: at a momentum of a pair the annihilation of the
plane wave is a multiple of its creation, and the multiple changes sign at the reflected
momentum. -/
theorem fermionPairState_planeWave_relations {z : ℂ} (hz : IsPrimitiveRoot z (2 * (q + q)))
    (c : Fin q → Fin 2 → ℂ) (p : Fin q) (hc : c p 0 ≠ 0) :
    (C† (W z (p.castAdd q)))ᵀ *ᵥ Ψ[z] c =
        (-(c p 1 / c p 0 * z ^ q)) • (C† (W z (p.castAdd q)) *ᵥ Ψ[z] c) ∧
      (C† (W z (p.castAdd q).rev))ᵀ *ᵥ Ψ[z] c =
        (c p 1 / c p 0 * z ^ q) • (C† (W z (p.castAdd q).rev) *ᵥ Ψ[z] c) := by
  have := p.pos
  have hn : (q : ℂ) + q ≠ 0 := by exact_mod_cast (by omega : q + q ≠ 0)
  have hzq : (z ^ q) ^ 2 = -1 := by
    have h2 : IsPrimitiveRoot (z ^ (q + q)) 2 := hz.pow (by omega) (by ring)
    rw [← pow_mul, mul_two]
    exact h2.eq_neg_one_of_two_right
  have key (A B : ℂ) (h : c p 1 * (z ^ q / ((q + q : ℕ) : ℂ)) * B +
      c p 0 * (((q + q : ℕ) : ℂ)⁻¹ * A) = 0) : A = -(c p 1 / c p 0 * z ^ q) * B := by
    push_cast at h
    have h' : c p 0 * A + c p 1 * z ^ q * B = 0 := by
      linear_combination (norm := (field_simp; ring)) ((q : ℂ) + q) * h
    rw [neg_mul, eq_neg_iff_add_eq_zero]
    linear_combination (norm := (field_simp; ring)) (c p 0)⁻¹ * h'
  have key' (A B : ℂ) (h : -c p 1 * B + c p 0 * (-(z ^ q) * A) = 0) :
      A = c p 1 / c p 0 * z ^ q * B := by
    have h' : c p 0 * A - c p 1 * z ^ q * B = 0 := by
      linear_combination z ^ q * h + c p 0 * A * hzq
    rw [← sub_eq_zero]
    linear_combination (norm := (field_simp; ring)) (c p 0)⁻¹ * h'
  refine ⟨funext fun S ↦ ?_, funext fun S ↦ ?_⟩
  · have h := congrFun (annihilator_momentum hz c p) S
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    exact key _ _ h
  · have h := congrFun (annihilator_reflected_momentum hz c p) S
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    exact key' _ _ h

/-- The momentum matrix, of determinant one, keeps the two squares of a real vector with a nonzero
entry from summing to zero. -/
private lemma momentum_vector_sq_add_sq_ne_zero (K θ : ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ((δ[K, θ]).map Complex.ofReal *ᵥ ![(x : ℂ), (y : ℂ)]) 0 ^ 2 +
      ((δ[K, θ]).map Complex.ofReal *ᵥ ![(x : ℂ), (y : ℂ)]) 1 ^ 2 ≠ 0 := by
  set r := δ[K, θ] *ᵥ ![x, y] with hr
  have hmap : (δ[K, θ]).map Complex.ofReal *ᵥ ![(x : ℂ), (y : ℂ)] = Complex.ofReal ∘ r := by
    have h : ![(x : ℂ), (y : ℂ)] = Complex.ofReal ∘ ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact funext fun i ↦ (Complex.ofRealHom.map_mulVec _ _ i).symm
  have hdet : (δ[K, θ]).det ≠ 0 := by
    have h : (δ[K, θ]).det = 1 := by
      rw [det_fin_two_of]
      linear_combination Real.cosh_sq_sub_sinh_sq (2 * K) -
        Real.sinh (2 * K) ^ 2 * Real.sin_sq_add_cos_sq θ
    exact h ▸ one_ne_zero
  have hr0 : r ≠ 0 := fun h ↦ hx <| by
    exact congrFun (eq_zero_of_mulVec_eq_zero hdet (hr ▸ h)) 0
  have hpos : 0 < r 0 ^ 2 + r 1 ^ 2 := by
    by_contra h
    refine hr0 (funext fun i ↦ ?_)
    have h0 : r 0 ^ 2 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    have h1 : r 1 ^ 2 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    fin_cases i
    exacts [pow_eq_zero_iff two_ne_zero |>.1 h0, pow_eq_zero_iff two_ne_zero |>.1 h1]
  rw [hmap]
  simp only [Function.comp_apply]
  exact_mod_cast hpos.ne'

/-- The half weight of the couplings between rows acts on each pair factor by `diag(1, t)`. -/
private lemma sqrt_pow_mulVec_state (z : ℂ) {t : ℝ} (ht : 0 ≤ t) (c : Fin q → Fin 2 → ℂ) :
    (diagonal fun S : Finset (Fin (q + q)) ↦ √t ^ #S).map Complex.ofReal *ᵥ Ψ[z] c =
      Ψ[z] (fun p : Fin q ↦ ![c p 0, (t : ℂ) * c p 1]) := by
  have h : (diagonal fun S : Finset (Fin (q + q)) ↦ √t ^ #S).map Complex.ofReal =
      diagonal fun S : Finset (Fin (q + q)) ↦ (√t : ℂ) ^ #S := by
    simp only [diagonal_map Complex.ofReal_zero, Complex.ofReal_pow]
  rw [h]
  refine diagonal_pow_mulVec_state z _ c _ fun p ↦ ?_
  have h2 : (√t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht
  ext i
  fin_cases i <;> simp [h2]

/-- Half a row weight applied to the square root of the column weight keeps a pair state of the
antiperiodic momenta a pair state. -/
private lemma rowState_eq_pairState (hq : q ≠ 0) (K : ℝ) {t : ℝ} (ht : 0 ≤ t) (x y : Fin q → ℝ) :
    (((List.finRange (q + q)).map fun j ↦
      Real.cosh (K / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K / 2) •
        (σ_[j]).permMatrix ℝ).prod *
      diagonal fun S : Finset (Fin (q + q)) ↦ √t ^ #S).map Complex.ofReal *ᵥ
        Ψ[Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))]
          (fun p : Fin q ↦ ![(x p : ℂ), (y p : ℂ)]) =
      Ψ[Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))] (fun p : Fin q ↦
        (δ[K / 2, ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))]).map Complex.ofReal *ᵥ
          ![(x p : ℂ), (t : ℂ) * (y p : ℂ)]) := by
  set D' := ((List.finRange (q + q)).map fun j ↦
    Real.cosh (K / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K / 2) • (σ_[j]).permMatrix ℝ).prod
  set H : Matrix (Finset (Fin (q + q))) (Finset (Fin (q + q))) ℝ := diagonal fun S ↦ √t ^ #S
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
  have h : (D' * H).map Complex.ofReal = D'.map Complex.ofReal * H.map Complex.ofReal := by
    change Complex.ofRealHom.mapMatrix (D' * H) = _
    rw [map_mul]
    rfl
  rw [h, ← mulVec_mulVec, sqrt_pow_mulVec_state z ht, row_mulVec_state hq (K / 2)]
  refine state_congr z fun p ↦ ?_
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]

/-- The symmetric form of a pair state with real coefficients and `c p 0 ≠ 0` is quasi-free. -/
private lemma exists_annihilators_rowState (hq : q ≠ 0) (K : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {x : Fin q → ℝ} (hx : ∀ p, x p ≠ 0) (y : Fin q → ℝ) :
    let D' := ((List.finRange (q + q)).map fun j ↦
      Real.cosh (K / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K / 2) •
        (Function.Involutive.toPerm _
          (symmDiff_left_involutive ({j, finRotate _ j} : Finset (Fin (q + q))))).permMatrix ℝ).prod
    let H : Matrix (Finset (Fin (q + q))) (Finset (Fin (q + q))) ℝ := diagonal fun S ↦ √t ^ #S
    ∃ l : Fin (q + q) → (Fin (q + q) → ℂ) × (Fin (q + q) → ℂ),
      LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)) ∧
        ∀ i, (C† (l i).1 + (C† (l i).2)ᵀ) *ᵥ ((D' * H).map Complex.ofReal *ᵥ
          Ψ[Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))]
            (fun p : Fin q ↦ ![(x p : ℂ), (y p : ℂ)])) = 0 := by
  intro D' H
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
  have hz : IsPrimitiveRoot z (2 * (q + q)) := Complex.isPrimitiveRoot_exp _ (by omega)
  rw [rowState_eq_pairState hq K ht]
  refine exists_annihilators_pairState hz _ fun p ↦ ?_
  simp only [← Complex.ofReal_mul]
  exact momentum_vector_sq_add_sq_ne_zero _ _ (hx p) _

/-- The momentum relations of the row state, with real ratios of the two coefficients. -/
private lemma rowState_planeWave_relations (hq : q ≠ 0) (K : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin q → ℝ) (p : Fin q) {r₀ r₁ : ℝ}
    (h₀ : r₀ = (Real.cosh K - Real.sinh K * Real.cos ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))) *
        x p + Real.sinh K * Real.sin ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)) * (t * y p))
    (h₁ : r₁ = Real.sinh K * Real.sin ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)) * x p +
        (Real.cosh K + Real.sinh K * Real.cos ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))) *
          (t * y p)) (hr : r₀ ≠ 0) :
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
    let v := (((List.finRange (q + q)).map fun j ↦
      Real.cosh (K / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K / 2) •
        (σ_[j]).permMatrix ℝ).prod *
      diagonal fun S : Finset (Fin (q + q)) ↦ √t ^ #S).map Complex.ofReal *ᵥ
        Ψ[z] (fun p : Fin q ↦ ![(x p : ℂ), (y p : ℂ)])
    (C† (W z (p.castAdd q)))ᵀ *ᵥ v =
        (-(((r₁ / r₀ : ℝ) : ℂ) * Complex.I)) • (C† (W z (p.castAdd q)) *ᵥ v) ∧
      (C† (W z (p.castAdd q).rev))ᵀ *ᵥ v =
        (((r₁ / r₀ : ℝ) : ℂ) * Complex.I) • (C† (W z (p.castAdd q).rev) *ᵥ v) := by
  intro z v
  have := p.pos
  have hz : IsPrimitiveRoot z (2 * (q + q)) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hzq : z ^ q = Complex.I := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
    rw [← Complex.exp_natCast_mul]
    refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  set c : Fin q → Fin 2 → ℂ := fun p : Fin q ↦
    (δ[K / 2, ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ))]).map Complex.ofReal *ᵥ
      ![(x p : ℂ), (t : ℂ) * (y p : ℂ)] with hc
  have hv : v = Ψ[z] c := rowState_eq_pairState hq K ht x y
  have hK : 2 * (K / 2) = K := by ring
  have e₀ : c p 0 = r₀ := by
    simp only [hc, h₀, hK, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    push_cast
    ring
  have e₁ : c p 1 = r₁ := by
    simp only [hc, h₁, hK, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    push_cast
    ring
  have h := fermionPairState_planeWave_relations hz c p (e₀ ▸ Complex.ofReal_ne_zero.2 hr)
  rw [← hv, e₀, e₁, hzq, ← Complex.ofReal_div] at h
  exact h

/-- The vacuum coefficient of a pair of the row state is positive. -/
private lemma rowState_coeff_pos {K θ b t d : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (hK : 0 < K)
    (hb : 0 < b) (ht : 0 < t) (hd : 0 ≤ d) :
    0 < (Real.cosh K - Real.sinh K * Real.cos θ) * b + Real.sinh K * Real.sin θ * (t * d) := by
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.2 hK
  have h1 : 0 < Real.cosh K - Real.sinh K * Real.cos θ := by
    have := mul_le_of_le_one_right hs.le (Real.cos_le_one θ)
    have := Real.sinh_lt_cosh K
    linarith
  exact add_pos_of_pos_of_nonneg (mul_pos h1 hb) (mul_nonneg
    (mul_nonneg hs.le (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le) (mul_nonneg ht.le hd))

/-- **A product eigenvector of the transfer operator of a periodic row.** In the Walsh basis, the
symmetrized transfer operator has an eigenvector with a nonzero vacuum component whose
eigenvalue is the product over the pairs of antiperiodic momenta of the largest eigenvalues of
the `2 × 2` matrices of the momenta. It is a state of fermion pairs. -/
theorem exists_transfer_eigenvector (hq : q ≠ 0) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    let D := ((List.finRange (q + q)).map fun j ↦ Real.cosh K₁ • (1 : Matrix _ _ ℝ) +
      Real.sinh K₁ • (Function.Involutive.toPerm _
        (symmDiff_left_involutive ({j, finRotate _ j} : Finset (Fin (q + q))))).permMatrix ℝ).prod
    let H : Matrix (Finset (Fin (q + q))) (Finset (Fin (q + q))) ℝ :=
      diagonal fun S ↦ √(Real.tanh K₂) ^ #S
    let D' := ((List.finRange (q + q)).map fun j ↦
      Real.cosh (K₁ / 2) • (1 : Matrix _ _ ℝ) + Real.sinh (K₁ / 2) •
        (Function.Involutive.toPerm _
          (symmDiff_left_involutive ({j, finRotate _ j} : Finset (Fin (q + q))))).permMatrix ℝ).prod
    ∃ v : Finset (Fin (q + q)) → ℂ, v ∅ ≠ 0 ∧ (H * D * H).map Complex.ofReal *ᵥ v =
      ((∏ p : Fin q,
        let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
        let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
        let b := Real.tanh K₂ * (Real.sinh (2 * K₁) * Real.sin θ)
        let c := Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)
        (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2 : ℝ) : ℂ) • v ∧
      (∃ l : Fin (q + q) → (Fin (q + q) → ℂ) × (Fin (q + q) → ℂ),
        LinearIndependent ℂ (Sum.elim l (Prod.swap ∘ l)) ∧
          ∀ i, (C† (l i).1 + (C† (l i).2)ᵀ) *ᵥ ((D' * H).map Complex.ofReal *ᵥ v) = 0) ∧
      ∀ p : Fin q,
        let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
        let t := Real.tanh K₂
        let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
        let b := t * (Real.sinh (2 * K₁) * Real.sin θ)
        let c := t ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)
        let d := (a + c + √((a - c) ^ 2 + 4 * b ^ 2)) / 2 - a
        let r₀ := (Real.cosh K₁ - Real.sinh K₁ * Real.cos θ) * b +
          Real.sinh K₁ * Real.sin θ * (t * d)
        let r₁ := Real.sinh K₁ * Real.sin θ * b +
          (Real.cosh K₁ + Real.sinh K₁ * Real.cos θ) * (t * d)
        let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
        let y := (D' * H).map Complex.ofReal *ᵥ v
        (C† (W z (p.castAdd q)))ᵀ *ᵥ y =
            (-(((r₁ / r₀ : ℝ) : ℂ) * Complex.I)) • (C† (W z (p.castAdd q)) *ᵥ y) ∧
          (C† (W z (p.castAdd q).rev))ᵀ *ᵥ y =
            (((r₁ / r₀ : ℝ) : ℂ) * Complex.I) • (C† (W z (p.castAdd q).rev) *ᵥ y) := by
  intro D H D'
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (q + q) : ℕ))
  set θ : Fin q → ℝ := fun p ↦ (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ) with hθ
  set t := Real.tanh K₂ with ht
  have ht0 : 0 < t := by
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK₂) (Real.cosh_pos _)
  set a : Fin q → ℝ := fun p ↦ Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos (θ p)
  set b : Fin q → ℝ := fun p ↦ t * (Real.sinh (2 * K₁) * Real.sin (θ p))
  set c : Fin q → ℝ := fun p ↦
    t ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos (θ p))
  set ev : Fin q → ℝ := fun p ↦ (a p + c p + √((a p - c p) ^ 2 + 4 * b p ^ 2)) / 2 with hev
  set w : Fin q → Fin 2 → ℂ := fun p ↦ ![(b p : ℂ), (ev p - a p : ℝ)] with hw
  have hb (p : Fin q) : 0 < b p := by
    exact mul_pos ht0 (mul_pos (Real.sinh_pos_iff.2 (by positivity))
      (Real.sin_pos_of_pos_of_lt_pi (momentum_angle_mem p).1 (momentum_angle_mem p).2))
  have hhalf (c : Fin q → Fin 2 → ℂ) : H.map Complex.ofReal *ᵥ Ψ[z] c =
      Ψ[z] (fun p : Fin q ↦ ![c p 0, (t : ℂ) * c p 1]) := sqrt_pow_mulVec_state z ht0.le c
  have hmap : (H * D * H).map Complex.ofReal =
      H.map Complex.ofReal * D.map Complex.ofReal * H.map Complex.ofReal := by
    change Complex.ofRealHom.mapMatrix (H * D * H) = _
    rw [map_mul, map_mul]
    rfl
  have hd (p : Fin q) : 0 ≤ ev p - a p := by
    have h := Real.le_sqrt_of_sq_le
      (show (a p - c p) ^ 2 ≤ (a p - c p) ^ 2 + 4 * b p ^ 2 by nlinarith [sq_nonneg (b p)])
    simp only [hev]
    linarith
  refine ⟨Ψ[z] w, ?_, ?_,
    exists_annihilators_rowState hq K₁ ht0.le (fun p ↦ (hb p).ne') _, fun p ↦
      rowState_planeWave_relations hq K₁ ht0.le b (fun p ↦ ev p - a p) p rfl rfl
        (rowState_coeff_pos (momentum_angle_mem p) hK₁ (hb p) ht0 (hd p)).ne'⟩
  · rw [fermionPairState_apply_empty]
    exact prod_ne_zero_iff.2 fun p _ ↦ by simpa [hw] using (hb p).ne'
  rw [hmap, ← mulVec_mulVec, ← mulVec_mulVec, hhalf, row_mulVec_state hq K₁, hhalf,
    Complex.ofReal_prod, ← state_smul]
  refine state_congr z fun p ↦ ?_
  have hquad : (ev p - a p) * (ev p - c p) = b p ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ (a p - c p) ^ 2 + 4 * b p ^ 2 by positivity)
    simp only [hev]
    linear_combination h / 4
  exact eigenvector_two_by_two _ _ _ _ _ hquad
/-- **The row weight in the Walsh basis** is the product of the one-bond matrices. -/
theorem rowWeight_mul_walshMatrix (_hq : q ≠ 0) (K₁ : ℝ) :
    diagonal (fun σ : Fin (q + q) → ℤˣ ↦
        Real.exp (∑ j, K₁ * (σ j : ℝ) * (σ (finRotate _ j) : ℝ))) * walshMatrix (Fin (q + q)) =
      walshMatrix (Fin (q + q)) *
        ((List.finRange (q + q)).map fun j ↦ Real.cosh K₁ • (1 : Matrix _ _ ℝ) +
          Real.sinh K₁ • (σ_[j]).permMatrix ℝ).prod := by
  have h := diagonal_exp_sum_mul_walshMatrix (ι := Fin (q + q)) (fun _ ↦ K₁) (fun j ↦ bnd j)
    (List.finRange (q + q))
  simp only [← Fin.sum_univ_def, walsh, prod_pair (ne_finRotate _), ← mul_assoc] at h
  exact h

/-- **The partition function of the Ising cylinder** with `m + 1` periodic rows of `q + q` spins:
a product over the pairs of antiperiodic momenta. It holds for every size and all real
couplings. -/
theorem sum_exp_cylinder_eq_prod (K₁ K₂ : ℝ) (m : ℕ) :
    ∑ s : Fin (m + 1) → Fin (q + q) → ℤˣ,
        (∏ y, Real.exp (∑ j, K₁ * (s y j : ℝ) * (s y (finRotate _ j) : ℝ))) *
          ∏ y : Fin m, Real.exp (∑ i, K₂ * (s y.castSucc i : ℝ) * (s y.succ i : ℝ)) =
      2 ^ (q + q) * (2 * Real.cosh K₂) ^ ((q + q) * m) *
        ∏ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let d : Matrix (Fin 2) (Fin 2) ℝ :=
            !![Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ,
              Real.sinh (2 * K₁) * Real.sin θ;
              Real.sinh (2 * K₁) * Real.sin θ,
              Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ]
          (d * (!![1, 0; 0, Real.tanh K₂ ^ 2] * d) ^ m) 0 0 := by
  rcases eq_or_ne q 0 with hq | hq
  · subst hq
    simp
  rw [sum_prod_exp_uniform_layered_eq K₂ _ _ (rowWeight_mul_walshMatrix hq K₁) m, Fintype.card_fin]
  exact congrArg _ (transfer_apply_empty hq K₁ K₂ m)

end Ising

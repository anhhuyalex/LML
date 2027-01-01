/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.TracePowFinTwo
public import LeanMachineLearning.ForMathlib.RingTheory.IdempotentPow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.LinearAlgebra.Matrix.Trace.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Ising chain by the transfer matrix

The one-dimensional Ising model on a periodic chain of `N` sites with coupling `K` and field `H`
(the inverse temperature is absorbed into both): the partition function is the trace of the `N`-th
power of a `2 × 2` matrix, and everything follows from its two eigenvalues
`λ± = e^K cosh H ± √(e^{2K} sinh² H + e^{-2K})`. Spins take values in `ℤˣ`, as for the Ising model
on a graph; the matrix is indexed by `Fin 2`, with values `![1, -1]`.

## Main results

* `Ising.sum_exp_chain`: the partition function is `λ₊ ^ N + λ₋ ^ N`.
* `Ising.tendsto_log_sum_exp_chain_div`: the free energy per site tends to `log λ₊`.
* `Ising.analyticOn_log_chainEigenvalue`: the limit is analytic in `(K, H)`: no phase transition.
* `Ising.hasDerivAt_log_chainEigenvalue`: the magnetization
  `sinh H / √(sinh² H + e^{-4K})`, which vanishes at `H = 0`.
* `Ising.sum_spin_exp_chain_div` and `Ising.sum_spin_mul_spin_exp_chain_field_div`: the one and
  two point functions in a field, from the spectral decomposition of the transfer matrix.
* `Ising.tendsto_sum_spin_mul_spin_exp_chain_field_div`: in the limit of a long chain, the
  two point function is `m ^ 2 + (1 - m ^ 2) (λ₋ / λ₊) ^ r`, with `m` the magnetization.
* `Ising.sum_spin_mul_spin_exp_chain_div`: the correlations at `H = 0`,
  `(t ^ r + t ^ (N - r)) / (1 + t ^ N)` with `t = tanh K`.
* `Ising.sum_spin_mul_spin_exp_chain_div_sub`: the same between any sites `i`, `j`,
  with `r = j - i`.

## References

* E. Ising, *Beitrag zur Theorie des Ferromagnetismus*, Z. Phys. 31 (1925), 253–258.
* H. A. Kramers, G. H. Wannier, Phys. Rev. 60 (1941), 252–262, for the transfer matrix.

The list of statements follows `ising_chain_transfer_matrix_solution` of Atlas
(github.com/facebookresearch/atlas-lean, commit `59c15124`,
`PhyslibExt/CondensedMatter/IsingChainTransferMatrix.lean`). The proofs here are independent.
-/

public section

open Finset Filter Real Topology

namespace Ising

variable {N : ℕ}

/-- The values of the two spins. -/
local notation "s" => (![1, -1] : Fin 2 → ℝ)

/-- The symmetrized transfer matrix of the chain. -/
local notation "T[" K ", " H "]" =>
  (Matrix.of fun a b : Fin 2 ↦ Real.exp (K * s a * s b + H * (s a + s b) / 2))

/-- The square root in the eigenvalues. -/
local notation "Δ[" K ", " H "]" => √(exp (2 * K) * sinh H ^ 2 + exp (-2 * K))

/-- The larger eigenvalue of the transfer matrix. -/
local notation "lp[" K ", " H "]" => (exp K * cosh H + Δ[K, H])

/-- The smaller eigenvalue of the transfer matrix. -/
local notation "lm[" K ", " H "]" => (exp K * cosh H - Δ[K, H])

/-- The magnetization of the infinite chain. -/
local notation "mg[" K ", " H "]" => (sinh H / √(sinh H ^ 2 + exp (-4 * K)))

/-- The Boltzmann weight of the periodic chain. -/
local notation "w[" K ", " H "]" σ:max =>
  (exp (∑ i, (K * ((σ i : ℤ) : ℝ) * ((σ (finRotate _ i) : ℤ) : ℝ) + H * ((σ i : ℤ) : ℝ))))

/-- A sum over `±1` configurations is a sum over the matrix indices. -/
private lemma sum_units_eq_sum_fin {N : ℕ} (f : (Fin N → ℝ) → ℝ) :
    ∑ σ : Fin N → ℤˣ, f (fun i ↦ ((σ i : ℤ) : ℝ)) = ∑ σ : Fin N → Fin 2, f (fun i ↦ s (σ i)) := by
  have h2 : Function.Bijective (![1, -1] : Fin 2 → ℤˣ) := by decide
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.ofBijective _ h2) _ _ fun σ ↦ ?_).symm
  refine congrArg f (funext fun i ↦ ?_)
  change s (σ i) = (((![1, -1] : Fin 2 → ℤˣ) (σ i) : ℤ) : ℝ)
  generalize σ i = a
  fin_cases a <;> simp

private lemma radicand_pos (K H : ℝ) : 0 < exp (2 * K) * sinh H ^ 2 + exp (-2 * K) := by
  positivity

/-- The smaller eigenvalue is smaller than the larger one in absolute value. -/
theorem abs_chainEigenvalue_lt (K H : ℝ) : |lm[K, H]| < lp[K, H] := by
  have h1 : 0 < Δ[K, H] := sqrt_pos.2 (radicand_pos K H)
  have h2 : 0 < exp K * cosh H := mul_pos (exp_pos _) (cosh_pos _)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

private lemma chainEigenvalue_pos (K H : ℝ) : 0 < lp[K, H] :=
  (abs_nonneg _).trans_lt (abs_chainEigenvalue_lt K H)

/-- The trace of the powers of the transfer matrix. -/
theorem trace_transferMatrix_chain_pow (K H : ℝ) (n : ℕ) :
    (T[K, H] ^ n).trace = lp[K, H] ^ n + lm[K, H] ^ n := by
  refine Matrix.trace_pow_fin_two_of_add_of_mul ?_ ?_ n
  · simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show K * 1 * 1 + H * (1 + 1) / 2 = K + H by ring,
      show K * -1 * -1 + H * (-1 + -1) / 2 = K + -H by ring, exp_add, exp_add, cosh_eq]
    ring
  · have hsq : Δ[K, H] ^ 2 = exp (2 * K) * sinh H ^ 2 + exp (-2 * K) :=
      sq_sqrt (radicand_pos K H).le
    have h2 : exp (2 * K) = exp K ^ 2 := by rw [← exp_natCast_mul]; norm_num
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show K * 1 * 1 + H * (1 + 1) / 2 = K + H by ring,
      show K * -1 * -1 + H * (-1 + -1) / 2 = K + -H by ring,
      show K * 1 * -1 + H * (1 + -1) / 2 = -K by ring,
      show K * -1 * 1 + H * (-1 + 1) / 2 = -K by ring,
      show (exp K * cosh H + Δ[K, H]) * (exp K * cosh H - Δ[K, H]) =
        exp K ^ 2 * cosh H ^ 2 - Δ[K, H] ^ 2 by ring, hsq, h2,
      show -2 * K = -K + -K by ring]
    simp only [exp_add]
    have h3 : exp H * exp (-H) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination exp K ^ 2 * cosh_sq_sub_sinh_sq H - exp K ^ 2 * h3

/-- The Boltzmann weight of the periodic chain is a product of entries of the transfer matrix. -/
private lemma exp_chain_eq_prod (K H : ℝ) (σ : Fin N → Fin 2) :
    exp (∑ i, (K * s (σ i) * s (σ (finRotate N i)) + H * s (σ i))) =
      ∏ i, T[K, H] (σ i) (σ (finRotate N i)) := by
  have hshift : ∑ i, s (σ (finRotate N i)) = ∑ i, s (σ i) :=
    Equiv.sum_comp (finRotate N) fun i ↦ s (σ i)
  have hsplit (a b : ℝ) : K * a * b + H * (a + b) / 2 = K * a * b + H / 2 * a + H / 2 * b := by
    ring
  simp only [Matrix.of_apply, ← exp_sum, hsplit, sum_add_distrib, ← mul_sum, hshift]
  congr 1
  ring

/-- **The partition function of the periodic Ising chain** (Kramers and Wannier). -/
theorem sum_exp_chain (K H : ℝ) [NeZero N] :
    ∑ σ : Fin N → ℤˣ, exp (∑ i, (K * ((σ i : ℤ) : ℝ) * ((σ (finRotate N i) : ℤ) : ℝ) +
        H * ((σ i : ℤ) : ℝ))) = lp[K, H] ^ N + lm[K, H] ^ N := by
  rw [sum_units_eq_sum_fin fun x ↦ exp (∑ i, (K * x i * x (finRotate N i) + H * x i))]
  simp only [exp_chain_eq_prod]
  rw [← trace_transferMatrix_chain_pow, ← List.prod_replicate, ← List.ofFn_const,
    Matrix.trace_list_ofFn_prod]

/-- **The free energy per site of the Ising chain** tends to `log λ₊`. -/
theorem tendsto_log_sum_exp_chain_div (K H : ℝ) :
    Tendsto (fun n : ℕ ↦ log (∑ σ : Fin (n + 1) → ℤˣ,
        exp (∑ i, (K * ((σ i : ℤ) : ℝ) * ((σ (finRotate _ i) : ℤ) : ℝ) +
          H * ((σ i : ℤ) : ℝ)))) / (n + 1 : ℕ))
      atTop (𝓝 (log lp[K, H])) := by
  have hpos := chainEigenvalue_pos K H
  set q := lm[K, H] / lp[K, H] with hq
  have hq1 : |q| < 1 := by
    rw [hq, abs_div, abs_of_pos hpos, div_lt_one hpos]
    exact abs_chainEigenvalue_lt K H
  have hlim : Tendsto (fun n : ℕ ↦ 1 + q ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq1).comp
      (tendsto_add_atTop_nat 1)).const_add 1
  have h0 : Tendsto (fun n : ℕ ↦ log (1 + q ^ (n + 1)) / (n + 1 : ℕ)) atTop (𝓝 0) :=
    (hlim.log one_ne_zero).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have h1 := h0.const_add (log lp[K, H])
  rw [add_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hne : 1 + q ^ (n + 1) ≠ 0 := by
    have := (abs_lt.1 ((abs_pow q (n + 1)).trans_lt
      (pow_lt_one₀ (abs_nonneg q) hq1 n.succ_ne_zero))).1
    linarith
  have hfac : lp[K, H] ^ (n + 1) + lm[K, H] ^ (n + 1) =
      lp[K, H] ^ (n + 1) * (1 + q ^ (n + 1)) := by
    rw [hq, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ hpos.ne')]
  rw [sum_exp_chain, hfac, log_mul (pow_ne_zero _ hpos.ne') hne, log_pow, add_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n.succ_ne_zero)]

/-- **The Ising chain has no phase transition**: its free energy is analytic in the coupling and
the field. -/
theorem analyticOn_log_chainEigenvalue :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ log lp[p.1, p.2]) Set.univ := fun p _ ↦ by
  have hfst : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1) p := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2) p := analyticAt_snd
  have hneg : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ -p.2) p := hsnd.neg
  have hsinh : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ sinh p.2) p := by
    simp only [sinh_eq]
    exact (hsnd.rexp'.sub hneg.rexp').div analyticAt_const two_ne_zero
  have hcosh : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ cosh p.2) p := by
    simp only [cosh_eq]
    exact (hsnd.rexp'.add hneg.rexp').div analyticAt_const two_ne_zero
  have hrad : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ exp (2 * p.1) * sinh p.2 ^ 2 + exp (-2 * p.1)) p :=
    ((analyticAt_const.mul hfst).rexp'.mul (hsinh.pow 2)).add (analyticAt_const.mul hfst).rexp'
  have hsqrt : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Δ[p.1, p.2]) p := by
    refine (((analyticAt_const (v := (1 / 2 : ℝ))).mul
      ((analyticAt_log (radicand_pos p.1 p.2)).comp_of_eq hrad rfl)).rexp').congr
      (.of_forall fun q ↦ ?_)
    change exp (1 / 2 * log _) = √_
    rw [sqrt_eq_rpow, rpow_def_of_pos (radicand_pos _ _), mul_comm]
  exact (analyticAt_log (chainEigenvalue_pos p.1 p.2)).comp_of_eq
    ((hfst.rexp'.mul hcosh).add hsqrt) rfl

private lemma sqrt_sinh_sq_add_exp (K H : ℝ) :
    √(sinh H ^ 2 + exp (-4 * K)) = Δ[K, H] / exp K := by
  rw [eq_div_iff (exp_ne_zero K), show exp K = √(exp (2 * K)) by
    rw [show 2 * K = K + K by ring, exp_add, sqrt_mul_self (exp_pos K).le],
    ← sqrt_mul (by positivity)]
  congr 1
  rw [add_mul, ← exp_add, show -4 * K + 2 * K = -2 * K by ring, mul_comm]

/-- **The magnetization of the Ising chain**: the derivative of the free energy in the field. -/
theorem hasDerivAt_log_chainEigenvalue (K H : ℝ) :
    HasDerivAt (fun H ↦ log lp[K, H]) (sinh H / √(sinh H ^ 2 + exp (-4 * K))) H := by
  have hD : 0 < Δ[K, H] := sqrt_pos.2 (radicand_pos K H)
  have hder := ((hasDerivAt_cosh H).const_mul (exp K)).add
    (((((hasDerivAt_sinh H).pow 2).const_mul (exp (2 * K))).add_const (exp (-2 * K))).sqrt
      (radicand_pos K H).ne')
  refine (hder.log (chainEigenvalue_pos K H).ne').congr_deriv ?_
  have h2 : exp (2 * K) = exp K ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have hpos := (chainEigenvalue_pos K H).ne'
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [sqrt_sinh_sq_add_exp]
  generalize Δ[K, H] = D at hD hpos ⊢
  rw [h2]
  field_simp
  ring

/-- The spectral projections of a symmetric `2 × 2` matrix with unit vector `(m, c)` are complete
orthogonal idempotents. -/
private lemma completeOrthogonalIdempotents_fin_two {m c : ℝ} (h : m ^ 2 + c ^ 2 = 1) :
    CompleteOrthogonalIdempotents
      ![!![(1 + m) / 2, c / 2; c / 2, (1 - m) / 2],
        !![(1 - m) / 2, -c / 2; -c / 2, (1 + m) / 2]] := by
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
  · unfold IsIdempotentElem
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue] <;>
      first | ring1 | linear_combination h / 4
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (ext a b; fin_cases a <;> fin_cases b <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue] <;>
          first | ring1 | linear_combination -h / 4)
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> ring

private lemma magnetization_sq_add_sq (K H : ℝ) :
    mg[K, H] ^ 2 + (exp (-K) / Δ[K, H]) ^ 2 = 1 := by
  have hD : 0 < Δ[K, H] := sqrt_pos.2 (radicand_pos K H)
  have hsq : Δ[K, H] ^ 2 = exp (2 * K) * sinh H ^ 2 + exp (-2 * K) :=
    sq_sqrt (radicand_pos K H).le
  rw [sqrt_sinh_sq_add_exp, div_div_eq_mul_div, div_pow, div_pow, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero _ hD.ne'), hsq, mul_pow, mul_comm, ← exp_natCast_mul,
    ← exp_natCast_mul]
  norm_num

/-- The powers of the transfer matrix, by its two spectral projections. -/
private lemma transferMatrix_chain_pow (K H : ℝ) (n : ℕ) :
    T[K, H] ^ n =
      lp[K, H] ^ n • !![(1 + mg[K, H]) / 2, exp (-K) / Δ[K, H] / 2;
          exp (-K) / Δ[K, H] / 2, (1 - mg[K, H]) / 2] +
        lm[K, H] ^ n • !![(1 - mg[K, H]) / 2, -(exp (-K) / Δ[K, H]) / 2;
          -(exp (-K) / Δ[K, H]) / 2, (1 + mg[K, H]) / 2] := by
  have hD : Δ[K, H] ≠ 0 := (sqrt_pos.2 (radicand_pos K H)).ne'
  have he := completeOrthogonalIdempotents_fin_two (magnetization_sq_add_sq K H)
  have hT : T[K, H] = ∑ i, (![lp[K, H], lm[K, H]] : Fin 2 → ℝ) i •
      (![!![(1 + mg[K, H]) / 2, exp (-K) / Δ[K, H] / 2;
            exp (-K) / Δ[K, H] / 2, (1 - mg[K, H]) / 2],
        !![(1 - mg[K, H]) / 2, -(exp (-K) / Δ[K, H]) / 2;
            -(exp (-K) / Δ[K, H]) / 2, (1 + mg[K, H]) / 2]] :
          Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i := by
    have hm : mg[K, H] * Δ[K, H] = exp K * sinh H := by
      rw [sqrt_sinh_sq_add_exp, div_div_eq_mul_div, div_mul_cancel₀ _ hD, mul_comm]
    have hc : exp (-K) / Δ[K, H] * Δ[K, H] = exp (-K) := div_mul_cancel₀ _ hD
    have hp : exp (K + H) = exp K * (cosh H + sinh H) := by rw [cosh_add_sinh, exp_add]
    have hn : exp (K + -H) = exp K * (cosh H - sinh H) := by rw [cosh_sub_sinh, exp_add]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [show K * 1 * 1 + H * (1 + 1) / 2 = K + H by ring, hp]
      linear_combination -hm
    · rw [show K * 1 * -1 + H * (1 + -1) / 2 = -K by ring]
      linear_combination -hc
    · rw [show K * -1 * 1 + H * (-1 + 1) / 2 = -K by ring]
      linear_combination -hc
    · rw [show K * -1 * -1 + H * (-1 + -1) / 2 = K + -H by ring, hn]
      linear_combination hm
  conv_lhs => rw [hT]
  rw [he.sum_smul_pow]
  simp [Fin.sum_univ_two]

/-- A correlation of two spins of the chain is the trace of a product of powers of the transfer
matrix with the spin inserted at the two sites. -/
private lemma sum_spin_mul_spin_exp_chain_trace (K H : ℝ) [NeZero N] (r : Fin N) :
    ∑ σ : Fin N → Fin 2,
        s (σ 0) * s (σ r) * exp (∑ i, (K * s (σ i) * s (σ (finRotate N i)) + H * s (σ i))) =
      (Matrix.diagonal s * T[K, H] ^ (r : ℕ) *
        (Matrix.diagonal s * T[K, H] ^ (N - r))).trace := by
  have htr : ∑ σ : Fin N → Fin 2,
        s (σ 0) * s (σ r) * exp (∑ i, (K * s (σ i) * s (σ (finRotate N i)) + H * s (σ i))) =
      (List.ofFn fun i : Fin N ↦ Matrix.diagonal
        (fun a ↦ (if i = 0 then s a else 1) * (if i = r then s a else 1)) *
          T[K, H]).prod.trace := by
    rw [Matrix.trace_list_ofFn_prod]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [exp_chain_eq_prod, Matrix.diagonal_mul, prod_mul_distrib, prod_ite_eq', mem_univ,
      ite_true]
  rw [htr]
  rcases eq_or_ne r 0 with rfl | hr
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    have h1 : ∀ a : Fin 2, s a * s a = 1 := fun a ↦ by fin_cases a <;> simp
    have h2 : Matrix.diagonal s * Matrix.diagonal s = 1 := by
      simp only [Matrix.diagonal_mul_diagonal, h1, Matrix.diagonal_one]
    have hlist : (List.ofFn fun i : Fin (n + 1) ↦ Matrix.diagonal
          (fun a ↦ (if i = 0 then s a else 1) * (if i = 0 then s a else 1)) * T[K, H]) =
        List.replicate (n + 1) T[K, H] := by
      rw [← List.ofFn_const]
      congr 1
      ext1 i
      split_ifs <;> simp [h1]
    rw [hlist, List.prod_replicate, Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, ← mul_assoc,
      h2, one_mul]
  obtain ⟨k, hk⟩ : ∃ k, (r : ℕ) = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_zero_iff.2 hr)
  obtain ⟨n, hn⟩ : ∃ n, N = (k + 1) + (n + 1) := ⟨N - r - 1, by omega⟩
  subst hn
  have hr' : r = Fin.natAdd (k + 1) (0 : Fin (n + 1)) := Fin.ext (by simp [hk])
  have hlist : (List.ofFn fun i : Fin ((k + 1) + (n + 1)) ↦ Matrix.diagonal
        (fun a ↦ (if i = 0 then s a else 1) * (if i = r then s a else 1)) * T[K, H]) =
      (Matrix.diagonal s * T[K, H]) :: List.replicate k T[K, H] ++
        (Matrix.diagonal s * T[K, H]) :: List.replicate n T[K, H] := by
    rw [List.ofFn_add, List.ofFn_succ, List.ofFn_succ, ← List.ofFn_const, ← List.ofFn_const]
    congr 2
    all_goals
      congr 1
      have hi : ∀ j : Fin k, (j : ℕ) ≠ k := fun j ↦ j.isLt.ne
      simp [Fin.ext_iff, hk, hi]
  rw [hlist, List.prod_append, List.prod_cons, List.prod_cons, List.prod_replicate,
    List.prod_replicate, mul_assoc (Matrix.diagonal s), ← pow_succ',
    mul_assoc (Matrix.diagonal s) (T[K, H]), ← pow_succ',
    show (k + 1 + (n + 1)) - r = n + 1 by omega, hk]

/-- One spin of the chain is the trace of a power of the transfer matrix with the spin
inserted. -/
private lemma sum_spin_exp_chain_trace (K H : ℝ) [NeZero N] :
    ∑ σ : Fin N → Fin 2,
        s (σ 0) * exp (∑ i, (K * s (σ i) * s (σ (finRotate N i)) + H * s (σ i))) =
      (Matrix.diagonal s * T[K, H] ^ N).trace := by
  have htr : ∑ σ : Fin N → Fin 2,
        s (σ 0) * exp (∑ i, (K * s (σ i) * s (σ (finRotate N i)) + H * s (σ i))) =
      (List.ofFn fun i : Fin N ↦ Matrix.diagonal (fun a ↦ if i = 0 then s a else 1) *
          T[K, H]).prod.trace := by
    rw [Matrix.trace_list_ofFn_prod]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [exp_chain_eq_prod, Matrix.diagonal_mul, prod_mul_distrib, prod_ite_eq', mem_univ,
      ite_true]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hlist : (List.ofFn fun i : Fin (n + 1) ↦ Matrix.diagonal
        (fun a ↦ if i = 0 then s a else 1) * T[K, H]) =
      (Matrix.diagonal s * T[K, H]) :: List.replicate n T[K, H] := by
    rw [List.ofFn_succ, ← List.ofFn_const]
    simp
  rw [htr, hlist, List.prod_cons, List.prod_replicate, mul_assoc, ← pow_succ']

/-- The weight of the periodic chain is invariant under translations. -/
private lemma sum_mul_exp_chain_comp_add (K H : ℝ) [NeZero N] (i : Fin N)
    (f : (Fin N → ℤˣ) → ℝ) :
    ∑ σ : Fin N → ℤˣ, f (fun k ↦ σ (k + i)) * w[K, H] σ =
      ∑ σ : Fin N → ℤˣ, f σ * w[K, H] σ := by
  refine Fintype.sum_equiv ((Equiv.addRight i).arrowCongr (.refl ℤˣ)).symm _ _ fun σ ↦ ?_
  have hE : ∑ k, (K * ((σ (k + i) : ℤ) : ℝ) * ((σ (k + 1 + i) : ℤ) : ℝ) +
        H * ((σ (k + i) : ℤ) : ℝ)) =
      ∑ k, (K * ((σ k : ℤ) : ℝ) * ((σ (k + 1) : ℤ) : ℝ) + H * ((σ k : ℤ) : ℝ)) :=
    Fintype.sum_equiv (Equiv.addRight i) _ _ fun k ↦ by simp [add_right_comm]
  simp only [finRotate_apply]
  rw [← hE]
  rfl

/-- **The magnetization of the periodic Ising chain** at every site. -/
theorem sum_spin_exp_chain_div (K H : ℝ) [NeZero N] (i : Fin N) :
    (∑ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ) * w[K, H] σ) / ∑ σ : Fin N → ℤˣ, w[K, H] σ =
      mg[K, H] * (lp[K, H] ^ N - lm[K, H] ^ N) / (lp[K, H] ^ N + lm[K, H] ^ N) := by
  have h := sum_mul_exp_chain_comp_add K H i fun σ ↦ ((σ 0 : ℤ) : ℝ)
  simp only [zero_add] at h
  rw [h, sum_exp_chain, sum_units_eq_sum_fin fun x ↦
      x 0 * exp (∑ i, (K * x i * x (finRotate N i) + H * x i)),
    sum_spin_exp_chain_trace, transferMatrix_chain_pow]
  congr 1
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.diagonal_apply]
  ring

/-- **The two point function of the periodic Ising chain in a field**. -/
theorem sum_spin_mul_spin_exp_chain_field_div (K H : ℝ) [NeZero N] (r : Fin N) :
    (∑ σ : Fin N → ℤˣ, ((σ 0 : ℤ) : ℝ) * ((σ r : ℤ) : ℝ) * w[K, H] σ) /
        ∑ σ : Fin N → ℤˣ, w[K, H] σ =
      mg[K, H] ^ 2 + (1 - mg[K, H] ^ 2) *
        (lp[K, H] ^ (r : ℕ) * lm[K, H] ^ (N - r) + lm[K, H] ^ (r : ℕ) * lp[K, H] ^ (N - r)) /
          (lp[K, H] ^ N + lm[K, H] ^ N) := by
  have hden : lp[K, H] ^ N + lm[K, H] ^ N ≠ 0 := by
    rw [← sum_exp_chain]
    exact (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty).ne'
  have hsplit (x : ℝ) : x ^ N = x ^ (r : ℕ) * x ^ (N - r) := by
    rw [← pow_add, Nat.add_sub_cancel' r.isLt.le]
  rw [sum_exp_chain, sum_units_eq_sum_fin fun x ↦
      x 0 * x r * exp (∑ i, (K * x i * x (finRotate N i) + H * x i)),
    sum_spin_mul_spin_exp_chain_trace, transferMatrix_chain_pow, transferMatrix_chain_pow]
  have hmc := magnetization_sq_add_sq K H
  generalize exp (-K) / Δ[K, H] = c at hmc ⊢
  generalize mg[K, H] = m at hmc ⊢
  generalize lp[K, H] = x at hden hsplit ⊢
  generalize lm[K, H] = y at hden hsplit ⊢
  field_simp
  rw [hsplit x, hsplit y]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, zero_mul,
    add_zero, zero_add]
  generalize x ^ (r : ℕ) = a
  generalize y ^ (r : ℕ) = b
  generalize x ^ (N - r) = a'
  generalize y ^ (N - r) = b'
  linear_combination ((a * b' + b * a' - a * a' - b * b') / 2) * hmc

/-- **The two point function of the long Ising chain**: it tends to the square of the
magnetization, and the connected part decays as `(λ₋ / λ₊) ^ r`. -/
theorem tendsto_sum_spin_mul_spin_exp_chain_field_div (K H : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
        (∑ σ : Fin (n + 1) → ℤˣ, ((σ 0 : ℤ) : ℝ) * ((σ (Fin.ofNat (n + 1) r) : ℤ) : ℝ) *
            w[K, H] σ) /
          ∑ σ : Fin (n + 1) → ℤˣ, w[K, H] σ)
      atTop (𝓝 (mg[K, H] ^ 2 + (1 - mg[K, H] ^ 2) * (lm[K, H] / lp[K, H]) ^ r)) := by
  have hpos := chainEigenvalue_pos K H
  set q := lm[K, H] / lp[K, H] with hq
  have hq1 : |q| < 1 := by
    rw [hq, abs_div, abs_of_pos hpos, div_lt_one hpos]
    exact abs_chainEigenvalue_lt K H
  have hlm : lm[K, H] = lp[K, H] * q := by rw [hq, mul_div_cancel₀ _ hpos.ne']
  have h0 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq1
  have h1 := h0.comp (tendsto_add_atTop_nat 1)
  have h2 := h0.comp ((tendsto_sub_atTop_nat r).comp (tendsto_add_atTop_nat 1))
  have hlim := (((h2.add_const (q ^ r)).div (h1.const_add 1) (by norm_num)).const_mul
    (1 - mg[K, H] ^ 2)).const_add (mg[K, H] ^ 2)
  simp only [zero_add, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hr : (Fin.ofNat (n + 1) r : ℕ) = r := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hn)
  rw [sum_spin_mul_spin_exp_chain_field_div, hr, hlm]
  have hsplit (x : ℝ) : x ^ (n + 1) = x ^ r * x ^ (n + 1 - r) := by
    rw [← pow_add, Nat.add_sub_cancel' (hn.trans n.le_succ)]
  have hne : 1 + q ^ (n + 1) ≠ 0 := by
    have := (abs_lt.1 ((abs_pow q (n + 1)).trans_lt
      (pow_lt_one₀ (abs_nonneg q) hq1 n.succ_ne_zero))).1
    linarith
  simp only [Function.comp_apply, Pi.div_apply, mul_pow]
  rw [hsplit lp[K, H], mul_div_assoc]
  congr 2
  rw [div_eq_div_iff hne]
  · ring
  · rw [show lp[K, H] ^ r * lp[K, H] ^ (n + 1 - r) + lp[K, H] ^ r * lp[K, H] ^ (n + 1 - r) *
        q ^ (n + 1) = lp[K, H] ^ r * lp[K, H] ^ (n + 1 - r) * (1 + q ^ (n + 1)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpos.ne') (pow_ne_zero _ hpos.ne')) hne

/-- **The correlations of the periodic Ising chain** at zero field. -/
theorem sum_spin_mul_spin_exp_chain_div (K : ℝ) [NeZero N] (r : Fin N) :
    (∑ σ : Fin N → ℤˣ, ((σ 0 : ℤ) : ℝ) * ((σ r : ℤ) : ℝ) *
          exp (∑ i, K * ((σ i : ℤ) : ℝ) * ((σ (finRotate N i) : ℤ) : ℝ))) /
        ∑ σ : Fin N → ℤˣ, exp (∑ i, K * ((σ i : ℤ) : ℝ) * ((σ (finRotate N i) : ℤ) : ℝ)) =
      (tanh K ^ (r : ℕ) + tanh K ^ (N - r)) / (1 + tanh K ^ N) := by
  have h := sum_spin_mul_spin_exp_chain_field_div K 0 r
  have hroot : √(exp (-2 * K)) = exp (-K) := by
    rw [show -2 * K = -K + -K by ring, exp_add, sqrt_mul_self (exp_pos _).le]
  simp only [zero_mul, add_zero, sinh_zero, cosh_zero, mul_one, zero_div, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, sub_zero, one_mul,
    hroot] at h
  have hp : exp K + exp (-K) = 2 * cosh K := by rw [cosh_eq]; ring
  have hm : exp K - exp (-K) = 2 * cosh K * tanh K := by
    rw [tanh_eq_sinh_div_cosh, mul_assoc, mul_div_cancel₀ _ (cosh_pos K).ne', sinh_eq]
    ring
  have hsplit (x : ℝ) : x ^ N = x ^ (r : ℕ) * x ^ (N - r) := by
    rw [← pow_add, Nat.add_sub_cancel' r.isLt.le]
  have hc : (2 * cosh K) ^ (r : ℕ) * (2 * cosh K) ^ (N - r) ≠ 0 := by
    rw [← hsplit]
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero (cosh_pos K).ne')
  rw [h, hp, hm, ← mul_div_mul_left (tanh K ^ (r : ℕ) + tanh K ^ (N - r)) (1 + tanh K ^ N) hc,
    hsplit (2 * cosh K * tanh K), hsplit (2 * cosh K), hsplit (tanh K)]
  simp only [mul_pow]
  ring_nf

/-- **The two-point function of the periodic Ising chain** between any two sites at zero field,
by translation invariance from `sum_spin_mul_spin_exp_chain_div`. -/
theorem sum_spin_mul_spin_exp_chain_div_sub (K : ℝ) [NeZero N] (i j : Fin N) :
    (∑ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ) *
          exp (∑ k, K * ((σ k : ℤ) : ℝ) * ((σ (finRotate N k) : ℤ) : ℝ))) /
        ∑ σ : Fin N → ℤˣ, exp (∑ k, K * ((σ k : ℤ) : ℝ) * ((σ (finRotate N k) : ℤ) : ℝ)) =
      (tanh K ^ ((j - i : Fin N) : ℕ) + tanh K ^ (N - ((j - i : Fin N) : ℕ))) /
        (1 + tanh K ^ N) := by
  rw [← sum_spin_mul_spin_exp_chain_div K (j - i)]
  congr 1
  have h := sum_mul_exp_chain_comp_add K 0 i
    fun σ ↦ ((σ 0 : ℤ) : ℝ) * ((σ (j - i) : ℤ) : ℝ)
  simpa only [zero_add, sub_add_cancel, zero_mul, add_zero] using h

end Ising

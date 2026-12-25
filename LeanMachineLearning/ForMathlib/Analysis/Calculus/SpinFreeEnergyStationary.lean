/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Stationary points of spin free energies

The mean field and TAP free energies of Ising spins with magnetizations `m ∈ (-1, 1)^ι` are both of
the form `- ∑ h (m i) - ⟨m, J m⟩ / 2 + G (∑ m i ^ 2)`, where `h` is the entropy of a spin of mean
`m`.  Their stationary points solve `m i = tanh ((J m) i - 2 G' (∑ m ^ 2) m i)`.

## Main results

* `Real.hasDerivAt_binEntropy_one_add_div_two`: the derivative of the entropy of a spin.
* `Real.hasDerivAt_sum_sub_dotProduct_mulVec_add_comp_update`: the partial derivatives for any
  single site potential.
* `Real.forall_hasDerivAt_spinFreeEnergy_iff`: the stationarity equations.

## References

* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 24 (TAP free energy).
* Z. Fan, S. Mei and A. Montanari, *TAP free energy, spin glasses, and variational inference*,
  Ann. Probab. 49 (2021).
-/

public section

open Matrix

namespace Real

/-- The entropy of a spin of mean `x` has derivative `- artanh x`. -/
theorem hasDerivAt_binEntropy_one_add_div_two {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun x => binEntropy ((1 + x) / 2)) (-artanh x) x := by
  rw [abs_lt] at hx
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h := (hasDerivAt_binEntropy (p := (1 + x) / 2) (by positivity)
    (by intro hc; linarith)).comp x (((hasDerivAt_id x).const_add 1).div_const 2)
  refine h.congr_deriv ?_
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring, artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    log_div h2.ne' two_ne_zero, log_div h1.ne' two_ne_zero, log_div h1.ne' h2.ne']
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial derivatives of `∑ φ (m i) - ⟨m, J m⟩ / 2 + G (∑ m i ^ 2)` for symmetric `J` and an
arbitrary single site potential `φ`. -/
theorem hasDerivAt_sum_sub_dotProduct_mulVec_add_comp_update {J : Matrix ι ι ℝ} (hJ : J.IsSymm)
    {G φ : ℝ → ℝ} {G' : ℝ} {φ' m : ι → ℝ} (hφ : ∀ i, HasDerivAt φ (φ' i) (m i))
    (hG : HasDerivAt G G' (∑ i, m i ^ 2)) (i : ι) :
    HasDerivAt (fun x => ∑ j, φ (Function.update m i x j) -
        Function.update m i x ⬝ᵥ J *ᵥ Function.update m i x / 2 +
          G (∑ j, Function.update m i x j ^ 2))
      (φ' i - (J *ᵥ m) i + 2 * G' * m i) (m i) := by
  have hu (j : ι) : HasDerivAt (fun x => Function.update m i x j)
      (Pi.single (M := fun _ : ι => ℝ) i 1 j) (m i) :=
    hasDerivAt_pi.1 (hasDerivAt_update m i (m i)) j
  have h0 : Function.update m i (m i) = m := Function.update_eq_self i m
  have hsite : HasDerivAt (fun x => ∑ j, φ (Function.update m i x j)) (φ' i) (m i) := by
    have h (j : ι) : HasDerivAt (fun x => φ (Function.update m i x j))
        (φ' j * Pi.single (M := fun _ : ι => ℝ) i 1 j) (m i) := by
      refine HasDerivAt.comp (h₂ := φ) (m i) ?_ (hu j)
      rw [h0]
      exact hφ j
    refine (HasDerivAt.fun_sum fun j _ => h j).congr_deriv ?_
    simp [Pi.single_apply]
  have hquad : HasDerivAt (fun x => Function.update m i x ⬝ᵥ J *ᵥ Function.update m i x)
      (2 * (J *ᵥ m) i) (m i) := by
    have hJu (j : ι) : HasDerivAt (fun x => (J *ᵥ Function.update m i x) j) (J j i) (m i) := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hu k).const_mul (J j k)
      refine h.congr_deriv ?_
      simp [Pi.single_apply]
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hu j).mul (hJu j)
    refine h.congr_deriv ?_
    have hsymm (j : ι) : J j i = J i j := hJ.apply i j
    simp only [h0, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsymm, mulVec, dotProduct]
    rw [two_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hsq : HasDerivAt (fun x => ∑ j, Function.update m i x j ^ 2) (2 * m i) (m i) := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hu j).pow 2
    refine h.congr_deriv ?_
    simp [Pi.single_apply]
  have hGc : HasDerivAt (fun x => G (∑ j, Function.update m i x j ^ 2)) (G' * (2 * m i))
      (m i) := by
    refine HasDerivAt.comp (h₂ := G) (m i) ?_ hsq
    rwa [h0]
  exact ((hsite.sub (hquad.div_const 2)).add hGc).congr_deriv (by ring)

/-- **Stationary points of a spin free energy** (the TAP equations, and the mean field equations for
`G = 0`). For symmetric `J`, every partial derivative of
`- ∑ h (m i) - ⟨m, J m⟩ / 2 + G (∑ m i ^ 2)` vanishes at `m ∈ (-1, 1)^ι` if and only if
`m i = tanh ((J m) i - 2 G' m i)`. -/
theorem forall_hasDerivAt_spinFreeEnergy_iff {J : Matrix ι ι ℝ} (hJ : J.IsSymm) {G : ℝ → ℝ}
    {G' : ℝ} {m : ι → ℝ} (hm : ∀ i, |m i| < 1) (hG : HasDerivAt G G' (∑ i, m i ^ 2)) :
    (∀ i, HasDerivAt (fun x => ∑ j, -binEntropy ((1 + Function.update m i x j) / 2) -
        Function.update m i x ⬝ᵥ J *ᵥ Function.update m i x / 2 +
          G (∑ j, Function.update m i x j ^ 2)) 0 (m i)) ↔
      ∀ i, m i = tanh ((J *ᵥ m) i - 2 * G' * m i) := by
  have key (i : ι) := hasDerivAt_sum_sub_dotProduct_mulVec_add_comp_update hJ
    (φ := fun x => -binEntropy ((1 + x) / 2)) (φ' := fun i => artanh (m i))
    (fun i => (hasDerivAt_binEntropy_one_add_div_two (hm i)).neg.congr_deriv (neg_neg _)) hG i
  refine forall_congr' fun i => ⟨fun h => ?_, fun h => (key i).congr_deriv ?_⟩
  · have h0 := (key i).unique h
    have hm' := abs_lt.1 (hm i)
    conv_lhs => rw [← tanh_artanh (show m i ∈ Set.Ioo (-1 : ℝ) 1 from hm')]
    exact congrArg tanh (by linarith)
  · have h' := congrArg artanh h
    rw [artanh_tanh] at h'
    linarith

end Real

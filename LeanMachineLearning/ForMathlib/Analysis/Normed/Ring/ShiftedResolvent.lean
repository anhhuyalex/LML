/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Expansions of a sandwiched resolvent at large and at zero shift

For `a`, `g` in a normed algebra with summable geometric series, we expand
`Γ⁻¹ g Γ⁻¹ - Γ⁻¹`, `Γ = a + t`, in the two limits of the shift. These are the high and low
temperature limits of the leading finite width correction of a Bayesian neural network:
J. Zavatone-Veth, thesis (2024), (8.6), (8.7) and (8.9), where `a` is the limiting kernel,
`g` the output Gram matrix and `t` is proportional to the temperature.

## Main results

* `NormedRing.isBigO_highTemperature`: the expansion (8.6), in the inverse temperature `b`.
* `NormedRing.isBigO_lowTemperature`: the limit (8.7) at invertible `a`.
* `NormedRing.eventually_inverse_add_smul_one`: the resolvent of an element with a kernel.
* `NormedRing.isBigO_mul_lowTemperature_mul`: the limit (8.9), for a singular `a`.
* `NormedRing.isBigO_lowTemperature_singular`: the diverging terms of (8.7) for a singular `a`.
-/

public section

open Asymptotics Filter Ring
open scoped Topology

namespace NormedRing

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]

/-- **The high temperature expansion**, Zavatone-Veth (8.6): with `Γ = a + b⁻¹` one has
`Γ⁻¹ = b (1 + b a)⁻¹`, and `Γ⁻¹ g Γ⁻¹ - Γ⁻¹ = -b + b² (g + a) + O(b³)`. -/
theorem isBigO_highTemperature (a g : 𝔸) :
    (fun b : ℝ => b ^ 2 • (inverse (1 + b • a) * g * inverse (1 + b • a))
        - b • inverse (1 + b • a) - (-(b • 1) + b ^ 2 • (g + a))) =O[𝓝 0] fun b => b ^ 3 := by
  have hsmul : (fun b : ℝ => b • a) =O[𝓝 0] fun b => b :=
    IsBigO.of_bound ‖a‖ (.of_forall fun b => by rw [norm_smul, mul_comm])
  have ht : Tendsto (fun b : ℝ => b • a) (𝓝 0) (𝓝 0) := hsmul.trans_tendsto tendsto_id
  set P := fun b : ℝ => inverse (1 + b • a) with hP
  have h1 : (fun b => P b - 1) =O[𝓝 0] fun b => b := by
    have h := (inverse_add_norm_diff_first_order (1 : 𝔸ˣ)).comp_tendsto ht
    simp only [Units.val_one, inv_one] at h
    exact h.trans hsmul.norm_left
  have h2 : (fun b => P b - 1 + b • a) =O[𝓝 0] fun b => b ^ 2 := by
    have h := (inverse_add_norm_diff_second_order (1 : 𝔸ˣ)).comp_tendsto ht
    simp only [Units.val_one, inv_one, one_mul, mul_one, Function.comp_def] at h
    refine (h.congr_left fun b => by simp [hP]).trans ?_
    exact hsmul.norm_left.pow 2
  have hb : (fun b : ℝ => b) =O[𝓝 0] fun _ => (1 : ℝ) := tendsto_id.isBigO_one ℝ
  have hPb : P =O[𝓝 0] fun _ => (1 : ℝ) := by
    refine ((h1.trans hb).add (isBigO_const_const (1 : 𝔸) one_ne_zero _)).congr_left fun b => ?_
    simp
  have h3 : (fun b => P b * g * P b - g) =O[𝓝 0] fun b => b := by
    have hl : (fun b => (P b - 1) * g * P b) =O[𝓝 0] fun b => b := by
      have h := (h1.norm_left.mul (isBigO_const_const ‖g‖ (one_ne_zero' ℝ) _)).mul hPb.norm_left
      refine (IsBigO.of_norm_le fun b => ?_).trans (h.congr_right fun b => by simp)
      exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    have hr : (fun b => g * (P b - 1)) =O[𝓝 0] fun b => b := h1.const_mul_left g
    exact (hl.add hr).congr_left fun b => by noncomm_ring
  have h4 : (fun b : ℝ => b ^ 2 • (P b * g * P b - g)) =O[𝓝 0] fun b => b ^ 3 :=
    ((isBigO_refl (fun b : ℝ => b ^ 2) (𝓝 0)).smul h3).congr_right fun b => by
      rw [smul_eq_mul]; ring
  have h5 : (fun b : ℝ => b • (P b - 1 + b • a)) =O[𝓝 0] fun b => b ^ 3 :=
    ((isBigO_refl (fun b : ℝ => b) (𝓝 0)).smul h2).congr_right fun b => by
      rw [smul_eq_mul]; ring
  refine (h4.sub h5).congr_left fun b => ?_
  simp only [hP, smul_sub, smul_add, smul_smul, ← pow_two]
  abel

/-- **The low temperature limit**, Zavatone-Veth (8.7): for invertible `a`,
`Γ⁻¹ g Γ⁻¹ - Γ⁻¹ = a⁻¹ g a⁻¹ - a⁻¹ + O(t)`, `Γ = a + t`. -/
theorem isBigO_lowTemperature (a : 𝔸ˣ) (g : 𝔸) :
    (fun t : ℝ => inverse ((a : 𝔸) + t • (1 : 𝔸)) * g * inverse ((a : 𝔸) + t • (1 : 𝔸))
      - inverse ((a : 𝔸) + t • (1 : 𝔸))
      - (((a⁻¹ : 𝔸ˣ) : 𝔸) * g * ((a⁻¹ : 𝔸ˣ) : 𝔸) - ((a⁻¹ : 𝔸ˣ) : 𝔸))) =O[𝓝 0] fun t => t := by
  have hsmul : (fun t : ℝ => t • (1 : 𝔸)) =O[𝓝 0] fun t => t :=
    IsBigO.of_bound ‖(1 : 𝔸)‖ (.of_forall fun t => by rw [norm_smul, mul_comm])
  set P := fun t : ℝ => inverse ((a : 𝔸) + t • (1 : 𝔸)) with hP
  have h1 : (fun t => P t - ((a⁻¹ : 𝔸ˣ) : 𝔸)) =O[𝓝 0] fun t => t := by
    have h := (inverse_add_norm_diff_first_order a).comp_tendsto
      (hsmul.trans_tendsto tendsto_id)
    simp only [Function.comp_def] at h
    exact h.trans hsmul.norm_left
  have hPb : P =O[𝓝 0] fun _ => (1 : ℝ) := by
    refine ((h1.trans (tendsto_id.isBigO_one ℝ)).add
      (isBigO_const_const ((a⁻¹ : 𝔸ˣ) : 𝔸) one_ne_zero _)).congr_left fun t => ?_
    simp
  have hl : (fun t => (P t - ↑a⁻¹) * g * P t) =O[𝓝 0] fun t => t := by
    have h := (h1.norm_left.mul (isBigO_const_const ‖g‖ (one_ne_zero' ℝ) _)).mul hPb.norm_left
    refine (IsBigO.of_norm_le fun t => ?_).trans (h.congr_right fun t => by simp)
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  refine ((hl.add (h1.const_mul_left (((a⁻¹ : 𝔸ˣ) : 𝔸) * g))).sub h1).congr_left fun t => ?_
  simp only [hP]
  noncomm_ring

section Singular

variable {a p : 𝔸} {b : 𝔸ˣ}

/-- The resolvent of an element with a kernel: if the idempotent `p` annihilates `a` on both
sides and `b = a + p` is invertible, then `(a + t)⁻¹ = t⁻¹ p + (b + t)⁻¹ (1 - p)` for small
`t ≠ 0`. -/
theorem eventually_inverse_add_smul_one (hp : IsIdempotentElem p) (hap : a * p = 0)
    (hpa : p * a = 0) (hb : (b : 𝔸) = a + p) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, inverse (a + t • 1) =
      t⁻¹ • p + inverse ((b : 𝔸) + t • (1 : 𝔸)) * (1 - p) := by
  have hunit : ∀ᶠ t : ℝ in 𝓝 0, IsUnit ((b : 𝔸) + t • (1 : 𝔸)) := by
    have hc : Tendsto (fun t : ℝ => (b : 𝔸) + t • (1 : 𝔸)) (𝓝 0) (𝓝 (b : 𝔸)) := by
      have h : Continuous fun t : ℝ => (b : 𝔸) + t • (1 : 𝔸) := by fun_prop
      simpa using h.tendsto 0
    exact hc.eventually (Units.isOpen.mem_nhds b.isUnit)
  filter_upwards [hunit.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  set x := (b : 𝔸) + t • (1 : 𝔸) with hx
  have hxq : (a + t • 1) * (1 - p) = x * (1 - p) := by
    have h : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
    rw [hx, hb, add_right_comm, add_mul (a + t • 1) p, h, add_zero]
  have hcomm : Commute x (1 - p) := by
    have h : Commute (a + p) p := Commute.add_left (hap.trans hpa.symm) (Commute.refl p)
    rw [hx, hb]
    exact (Commute.one_right _).sub_right
      (h.add_left ((Commute.one_left p).smul_left t))
  have hcomm' : Commute (inverse x) (1 - p) := by
    have h := hcomm
    rw [← ht.unit_spec] at h
    rw [← ht.unit_spec, inverse_unit]
    exact h.units_inv_left
  have hright : (a + t • 1) * (t⁻¹ • p + inverse x * (1 - p)) = 1 := by
    rw [mul_add, mul_smul_comm, add_mul, hap, zero_add, smul_mul_assoc, one_mul, smul_smul,
      inv_mul_cancel₀ ht0', one_smul, hcomm'.eq, ← mul_assoc, hxq, hcomm.eq, mul_assoc,
      mul_inverse_cancel x ht, mul_one, add_sub_cancel]
  have hleft : (t⁻¹ • p + inverse x * (1 - p)) * (a + t • 1) = 1 := by
    have h : Commute (t⁻¹ • p + inverse x * (1 - p)) (a + t • 1) := by
      have hpa' : Commute p (a + t • 1) :=
        (show Commute p a from hpa.trans hap.symm).add_right ((Commute.one_right p).smul_right t)
      have hxa : Commute x (a + t • 1) := by
        have : x = (a + t • 1) + p := by rw [hx, hb, add_right_comm]
        rw [this]
        exact (Commute.refl _).add_left hpa'
      have hia : Commute (inverse x) (a + t • 1) := by
        have h := hxa
        rw [← ht.unit_spec] at h
        rw [← ht.unit_spec, inverse_unit]
        exact h.units_inv_left
      exact (hpa'.smul_left _).add_left (hia.mul_left ((Commute.one_left _).sub_left hpa'))
    rw [h.eq, hright]
  rw [show a + t • (1 : 𝔸) = ((⟨_, _, hright, hleft⟩ : 𝔸ˣ) : 𝔸) from rfl, inverse_unit]
  rfl

omit [HasSummableGeomSeries 𝔸] in
/-- `(b + t)⁻¹ - b⁻¹ = O(t)` along the real line. -/
private lemma isBigO_inverse_add_smul_one [HasSummableGeomSeries 𝔸] (b : 𝔸ˣ) :
    (fun t : ℝ => inverse ((b : 𝔸) + t • (1 : 𝔸)) - ((b⁻¹ : 𝔸ˣ) : 𝔸)) =O[𝓝 0] fun t => t := by
  have hsmul : (fun t : ℝ => t • (1 : 𝔸)) =O[𝓝 0] fun t => t :=
    IsBigO.of_bound ‖(1 : 𝔸)‖ (.of_forall fun t => by rw [norm_smul, mul_comm])
  have h := (inverse_add_norm_diff_first_order b).comp_tendsto (hsmul.trans_tendsto tendsto_id)
  simp only [Function.comp_def] at h
  exact h.trans hsmul.norm_left

/-- `((b + t)⁻¹ - b⁻¹) q = O(t)` along the real line. -/
private lemma isBigO_inverse_mul_sub (b : 𝔸ˣ) (q : 𝔸) :
    (fun t : ℝ => inverse ((b : 𝔸) + t • (1 : 𝔸)) * q - ((b⁻¹ : 𝔸ˣ) : 𝔸) * q)
      =O[𝓝 0] fun t => t := by
  have h := ((isBigO_inverse_add_smul_one b).norm_left.mul
    (isBigO_const_const ‖q‖ (one_ne_zero' ℝ) _)).congr_right fun t => mul_one t
  refine (IsBigO.of_norm_le fun t => ?_).trans h
  rw [← sub_mul]
  exact norm_mul_le _ _

omit [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸] in
/-- `b⁻¹ (1 - p)` inverts `a` off its kernel. -/
private lemma mul_inverse_off_kernel (hp : IsIdempotentElem p) (hap : a * p = 0)
    (hpa : p * a = 0) (hb : (b : 𝔸) = a + p) :
    a * (((b⁻¹ : 𝔸ˣ) : 𝔸) * (1 - p)) = 1 - p ∧
      ((b⁻¹ : 𝔸ˣ) : 𝔸) * (1 - p) * a = 1 - p := by
  have hbq : (b : 𝔸) * (1 - p) = a := by
    rw [hb, add_mul, mul_sub, mul_one, hap, sub_zero, mul_sub, mul_one, hp.eq, sub_self, add_zero]
  have h : Commute (b : 𝔸) (1 - p) := by
    have h : Commute (a + p) p := Commute.add_left (hap.trans hpa.symm) (Commute.refl p)
    rw [hb]
    exact (Commute.one_right _).sub_right h
  constructor
  · rw [← hbq, h.eq, mul_assoc, ← mul_assoc (b : 𝔸), Units.mul_inv, one_mul, hp.one_sub.eq]
  · have h' : (1 - p) * a = a := by rw [sub_mul, one_mul, hpa, sub_zero]
    rw [mul_assoc, h', ← hbq, ← mul_assoc, Units.inv_mul, one_mul]

/-- **The low temperature kernel**, Zavatone-Veth (8.9), for a possibly singular limiting kernel:
`a (Γ⁻¹ g Γ⁻¹ - Γ⁻¹) a = (1 - p) g (1 - p) - a + O(t)`, `Γ = a + t`, so that the average kernel
interpolates between `a` and the part of `g` transverse to the kernel of `a`. The invertible case
is `p = 0`. -/
theorem isBigO_mul_lowTemperature_mul (g : 𝔸) (hp : IsIdempotentElem p) (hap : a * p = 0)
    (hpa : p * a = 0) (hb : (b : 𝔸) = a + p) :
    (fun t : ℝ => a * (inverse (a + t • 1) * g * inverse (a + t • 1) - inverse (a + t • 1)) * a
      - ((1 - p) * g * (1 - p) - a)) =O[𝓝[≠] 0] fun t => t := by
  set Q := fun t : ℝ => inverse ((b : 𝔸) + t • (1 : 𝔸)) * (1 - p) with hQ
  set c := ((b⁻¹ : 𝔸ˣ) : 𝔸) * (1 - p) with hc
  have h1 : (fun t => Q t - c) =O[𝓝 0] fun t => t := isBigO_inverse_mul_sub b (1 - p)
  obtain ⟨hac, hca⟩ := mul_inverse_off_kernel hp hap hpa hb
  rw [← hc] at hac hca
  have hQb : Q =O[𝓝 0] fun _ => (1 : ℝ) := by
    refine ((h1.trans (tendsto_id.isBigO_one ℝ)).add
      (isBigO_const_const c one_ne_zero _)).congr_left fun t => ?_
    simp
  have hl : (fun t => a * Q t - (1 - p)) =O[𝓝 0] fun t => t :=
    (h1.const_mul_left a).congr_left fun t => by rw [mul_sub, hac]
  have hr : (fun t => Q t * a - (1 - p)) =O[𝓝 0] fun t => t := by
    have h := (h1.norm_left.mul (isBigO_const_const ‖a‖ (one_ne_zero' ℝ) _)).congr_right
      fun t => mul_one t
    refine (IsBigO.of_norm_le fun t => ?_).trans h
    rw [← hca, ← sub_mul]
    exact norm_mul_le _ _
  have hraQ : (fun t => Q t * a) =O[𝓝 0] fun _ => (1 : ℝ) := by
    refine ((hr.trans (tendsto_id.isBigO_one ℝ)).add
      (isBigO_const_const (1 - p) one_ne_zero _)).congr_left fun t => ?_
    simp
  have hmain : (fun t => a * Q t * g * (Q t * a) - a * Q t * a - ((1 - p) * g * (1 - p) - a))
      =O[𝓝 0] fun t => t := by
    have h2 : (fun t => (a * Q t - (1 - p)) * g * (Q t * a)) =O[𝓝 0] fun t => t := by
      have h := (hl.norm_left.mul (isBigO_const_const ‖g‖ (one_ne_zero' ℝ) _)).mul hraQ.norm_left
      refine (IsBigO.of_norm_le fun t => ?_).trans (h.congr_right fun t => by simp)
      exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    have h3 := hr.const_mul_left ((1 - p) * g)
    have h4 : (fun t => (a * Q t - (1 - p)) * a) =O[𝓝 0] fun t => t := by
      have h := (hl.norm_left.mul (isBigO_const_const ‖a‖ (one_ne_zero' ℝ) _)).congr_right
        fun t => mul_one t
      exact (IsBigO.of_norm_le fun t => norm_mul_le _ _).trans h
    refine ((h2.add h3).sub h4).congr_left fun t => ?_
    have h : (1 - p) * a = a := by rw [sub_mul, one_mul, hpa, sub_zero]
    simp only [sub_mul, mul_sub, h]
    noncomm_ring
  refine (hmain.mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [eventually_inverse_add_smul_one hp hap hpa hb] with t ht
  have hz : a * (t⁻¹ • p) = 0 := by rw [mul_smul_comm, hap, smul_zero]
  have hz' : t⁻¹ • p * a = 0 := by rw [smul_mul_assoc, hpa, smul_zero]
  have key : a * (inverse (a + t • 1) * g * inverse (a + t • 1) - inverse (a + t • 1)) * a =
      a * inverse (a + t • 1) * g * (inverse (a + t • 1) * a) - a * inverse (a + t • 1) * a := by
    noncomm_ring
  have hA : a * inverse (a + t • 1) = a * Q t := by rw [ht, mul_add, hz, zero_add]
  have hB : inverse (a + t • 1) * a = Q t * a := by rw [ht, add_mul, hz', zero_add]
  rw [key, hA, hB]

/-- **The divergence at a singular limiting kernel.** The "additional contributions involving
projectors" of Zavatone-Veth (8.7): with `c = b⁻¹ (1 - p)` the inverse of `a` off its kernel,
`Γ⁻¹ g Γ⁻¹ - Γ⁻¹ = t⁻² p g p + t⁻¹ (p g c + c g p - p) + O(1)`. -/
theorem isBigO_lowTemperature_singular (g : 𝔸) (hp : IsIdempotentElem p) (hap : a * p = 0)
    (hpa : p * a = 0) (hb : (b : 𝔸) = a + p) :
    (fun t : ℝ => inverse (a + t • 1) * g * inverse (a + t • 1) - inverse (a + t • 1)
      - ((t⁻¹) ^ 2 • (p * g * p) + t⁻¹ • (p * g * (((b⁻¹ : 𝔸ˣ) : 𝔸) * (1 - p))
        + ((b⁻¹ : 𝔸ˣ) : 𝔸) * (1 - p) * g * p - p))) =O[𝓝[≠] 0] fun _ => (1 : ℝ) := by
  set Q := fun t : ℝ => inverse ((b : 𝔸) + t • (1 : 𝔸)) * (1 - p) with hQ
  set c := ((b⁻¹ : 𝔸ˣ) : 𝔸) * (1 - p) with hc
  have h1 : (fun t => Q t - c) =O[𝓝 0] fun t => t := isBigO_inverse_mul_sub b (1 - p)
  have hQc : Tendsto Q (𝓝 0) (𝓝 c) :=
    tendsto_sub_nhds_zero_iff.1 (h1.trans_tendsto tendsto_id)
  have hreg : (fun t => Q t * g * Q t - Q t) =O[𝓝[≠] 0] fun _ => (1 : ℝ) :=
    ((((hQc.mul_const g).mul hQc).sub hQc).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have hinv : (fun t : ℝ => t⁻¹ • (Q t - c)) =O[𝓝[≠] 0] fun _ => (1 : ℝ) := by
    refine ((isBigO_refl (fun t : ℝ => t⁻¹) _).smul (h1.mono nhdsWithin_le_nhds)).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [smul_eq_mul, inv_mul_cancel₀ ht0]
  have hcross : (fun t : ℝ => p * g * (t⁻¹ • (Q t - c)) + t⁻¹ • (Q t - c) * (g * p))
      =O[𝓝[≠] 0] fun _ => (1 : ℝ) := by
    refine (hinv.const_mul_left (p * g)).add ((IsBigO.of_norm_le fun t => norm_mul_le _ _).trans
      ((hinv.norm_left.mul (isBigO_const_const ‖g * p‖ (one_ne_zero' ℝ) _)).congr_right
        fun t => mul_one 1))
  refine (hreg.add hcross).congr' ?_ .rfl
  filter_upwards [eventually_inverse_add_smul_one hp hap hpa hb] with t ht
  have hX : inverse (a + t • 1) = t⁻¹ • p + Q t := ht
  rw [hX]
  clear_value Q c
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, ← pow_two, mul_assoc]
  abel

end Singular

end NormedRing

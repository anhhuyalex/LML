/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingInfrared
import LeanMachineLearning.ForMathlib.Analysis.LatticeSum

/-!
# Decay of the critical Ising two-point function in dimension at least three

The infrared bound on the torus `(ℤ / 2 n ℤ)^d`, summed over the momenta, controls the second moment
of the magnetization of a set of sites uniformly in `n`.

## Main results

* `TauCeti.integral_sq_sum_spin_torus_le`: for `d ≥ 3` and every `δ > 0`, the second moment of
  `∑_{a ∈ A} σ a` is at most `(|A| / |G|)²` times that of the total magnetization, plus
  `|A| / (4 β δ²)`, plus `d 3^(d - 1) δ^(d - 2) |A|² / (2^(d + 1) β)`.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79-95.
* M. Aizenman, H. Duminil-Copin, V. Sidoravicius, *Random currents and continuity of Ising model's
  spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719-742.
-/

public section

open MeasureTheory Real Finset SimpleGraph

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] (β : ℝ)

/-- The torus `(ℤ / 2 n ℤ)^ι`. -/
local notation "𝕋" => ι → ZMod (2 * n)

/-- The spin at `x`. -/
local notation "σ[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/-- The Ising measure on the torus. -/
local notation "μ[" β "]" =>
  (Measure.tilted (Measure.count : Measure ((ι → ZMod (2 * n)) → ℤˣ)) fun x ↦
    β * ∑ k : (ι → ZMod (2 * n)) × ι,
      σ[x, Prod.fst k] * σ[x, Prod.fst k + Pi.single (Prod.snd k) 1])

omit [Fintype ι] in
/-- A character of the torus at a unit vector is `exp (i π m / n)` with `|m| ≤ n`. -/
private lemma exists_momentum [Finite ι] (χ : AddChar 𝕋 ℂ) (i : ι) :
    ∃ m : ℤ, |m| ≤ n ∧ χ (Pi.single i 1) = Complex.exp ((π * m / n : ℝ) * Complex.I) := by
  set z := χ (Pi.single i 1) with hz
  cases nonempty_fintype ι
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hzexp : z = Complex.exp (z.arg * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, AddChar.norm_apply] at h
    simpa [← hz] using h.symm
  have hpow : z ^ (2 * n) = 1 := by
    have h0 : (2 * n) • (Pi.single i 1 : 𝕋) = 0 := by
      funext j
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hz, ← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
  rw [hzexp, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at hpow
  obtain ⟨m, hm⟩ := hpow
  have harg : z.arg = π * m / n := by
    have h := congrArg Complex.im hm
    simp at h
    rw [eq_div_iff hn.ne']
    linarith
  refine ⟨m, ?_, harg ▸ hzexp⟩
  have h := Complex.abs_arg_le_pi z
  rw [harg, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hn, div_le_iff₀ hn] at h
  exact_mod_cast le_of_mul_le_mul_left h pi_pos

omit [Fintype ι] in
/-- A character of the torus is determined by its values at the unit vectors. -/
private lemma addChar_ext_single [Finite ι] {χ ψ : AddChar 𝕋 ℂ}
    (h : ∀ i, χ (Pi.single i 1) = ψ (Pi.single i 1)) : χ = ψ := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  cases nonempty_fintype ι
  have hsum (t : Finset ι) (f : ι → 𝕋) (hf : ∀ i ∈ t, χ (f i) = ψ (f i)) :
      χ (∑ i ∈ t, f i) = ψ (∑ i ∈ t, f i) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [sum_cons, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hf a (mem_cons_self ..),
        ih fun i hi ↦ hf i (mem_cons_of_mem hi)]
  have hx : x = ∑ i, (x i).val • (Pi.single i 1 : 𝕋) := by
    conv_lhs => rw [← univ_sum_single x]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx]
  exact hsum _ _ fun i _ ↦ by rw [AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, h]

/-- The momenta of the characters of the torus: injective, in the cube of radius `n`, nonzero for
the nontrivial characters, and controlling the eigenvalue of the Laplacian from below. -/
private lemma exists_momenta :
    ∃ m : AddChar 𝕋 ℂ → ι → ℤ, Function.Injective m ∧
      (∀ χ, χ ≠ 0 → 0 < ∑ i, (m χ i : ℝ) ^ 2) ∧
      (∀ χ i, |m χ i| ≤ n) ∧
      ∀ χ, 4 * (∑ i, (m χ i : ℝ) ^ 2) / n ^ 2 ≤ ∑ i, (2 - 2 * (χ (Pi.single i 1)).re) := by
  choose m hm hχ using exists_momentum (ι := ι) (n := n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hinj : Function.Injective m := fun χ ψ h ↦
    addChar_ext_single fun i ↦ by rw [hχ χ, hχ ψ, h]
  have hcos (χ : AddChar 𝕋 ℂ) (i : ι) : (χ (Pi.single i 1)).re = cos (π * m χ i / n) := by
    rw [hχ, Complex.exp_ofReal_mul_I_re]
  have hbound (χ : AddChar 𝕋 ℂ) (i : ι) : |π * m χ i / n| ≤ π := by
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hn, div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm χ i) pi_pos.le
  have hm0 (i : ι) : m 0 i = 0 := by
    have h1 : cos (π * m 0 i / n) = 1 := by rw [← hcos, AddChar.zero_apply, Complex.one_re]
    have hb := abs_le.1 (hbound 0 i)
    have h2 := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos, hb.1])
      (by linarith [pi_pos, hb.2])).1 h1
    simpa [pi_ne_zero, hn.ne'] using h2
  refine ⟨m, hinj, fun χ hχ0 ↦ ?_, hm, fun χ ↦ ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, m χ i ≠ 0 := by
      by_contra! h
      exact hχ0 (hinj (funext fun i ↦ by rw [h, hm0]))
    have : (m χ i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hi
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ _, by positivity⟩
  · rw [mul_sum, sum_div]
    refine sum_le_sum fun i _ ↦ ?_
    have h := cos_le_one_sub_mul_cos_sq (hbound χ i)
    have h2 : 2 / π ^ 2 * (π * m χ i / n) ^ 2 = 2 * (m χ i : ℝ) ^ 2 / n ^ 2 := by
      field_simp
    rw [hcos]
    rw [h2] at h
    have h3 : 4 * (m χ i : ℝ) ^ 2 / n ^ 2 = 2 * (2 * (m χ i : ℝ) ^ 2 / n ^ 2) := by ring
    linarith

/-- **The magnetization of a set of sites on the torus** in dimension at least three: up to the
zero momentum, its second moment is at most `|A| / (4 β δ²)` plus
`d 3^(d - 1) δ^(d - 2) |A|² / (2^(d + 1) β)`, uniformly in the side of the torus. -/
theorem integral_sq_sum_spin_torus_le (hd : 3 ≤ Fintype.card ι) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ)
    (A : Finset 𝕋) :
    ∫ z, (∑ x ∈ A, σ[z, x]) ^ 2 ∂μ[β] ≤
      (#A / Fintype.card 𝕋) ^ 2 * ∫ z, (∑ x, σ[z, x]) ^ 2 ∂μ[β] + #A / (β * (4 * δ ^ 2)) +
        Fintype.card ι * 3 ^ (Fintype.card ι - 1) * δ ^ (Fintype.card ι - 2) * #A ^ 2 /
          (2 ^ (Fintype.card ι + 1) * β) := by
  classical
  obtain ⟨m, hinj, hsum, hm, hlam⟩ := exists_momenta (ι := ι) (n := n)
  set d := Fintype.card ι with hdd
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set R : ℕ := ⌊δ * n⌋₊ with hR
  set S : Finset (AddChar 𝕋 ℂ) := {χ | χ ≠ 0 ∧ ∀ i, |m χ i| ≤ R} with hS
  have hgen (χ : AddChar 𝕋 ℂ) (hχ : χ ≠ 0) : 0 < ∑ i, (2 - 2 * (χ (Pi.single i 1)).re) :=
    (div_pos (mul_pos four_pos (hsum χ hχ)) (pow_pos hn 2)).trans_le (hlam χ)
  have hlow (χ : AddChar 𝕋 ℂ) (hχ : χ ≠ 0) (hχS : χ ∉ S) :
      4 * δ ^ 2 ≤ ∑ i, (2 - 2 * (χ (Pi.single i 1)).re) := by
    obtain ⟨i, hi⟩ : ∃ i, (R : ℤ) < |m χ i| := by
      simpa [hS, hχ] using hχS
    have h1 : δ * n < |(m χ i : ℝ)| := by
      refine (Nat.lt_floor_add_one (δ * n)).trans_le ?_
      exact_mod_cast Int.add_one_le_iff.2 hi
    have h2 : (δ * n) ^ 2 ≤ ∑ j, (m χ j : ℝ) ^ 2 := by
      refine le_trans ?_ (single_le_sum (f := fun j ↦ (m χ j : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i))
      rw [← sq_abs (m χ i : ℝ)]
      exact pow_le_pow_left₀ (by positivity) h1.le 2
    refine le_trans ?_ (hlam χ)
    rw [le_div_iff₀ (pow_pos hn 2)]
    nlinarith
  obtain ⟨r, hcut⟩ := exists_bondReflection_torus (ι := ι) (n := n)
  have h := integral_sq_sum_spin_le_split (fun i : ι ↦ (Pi.single i 1 : 𝕋)) β hβ r hcut hgen A S
    (by simp [hS]) (show 0 < 4 * δ ^ 2 by positivity) hlow
  refine h.trans (add_le_add le_rfl ?_)
  have hcard : (Fintype.card 𝕋 : ℝ) = (2 * n) ^ d := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  have hinv : ∑ χ ∈ S, (∑ i, (2 - 2 * (χ (Pi.single i 1)).re))⁻¹ ≤
      (4 / (n : ℝ) ^ 2)⁻¹ * (2 * d * 3 ^ (d - 1) * R ^ (d - 2)) :=
    sum_inv_le_of_injOn_momenta hd (by positivity) S m hinj.injOn _
      (fun χ hχS ↦ (mem_filter.1 hχS).2.2) (fun χ hχS ↦ hsum χ (mem_filter.1 hχS).2.1)
      fun χ _ ↦ (div_mul_eq_mul_div ..).trans_le (hlam χ)
  rw [inv_div] at hinv
  have hRle : (R : ℝ) ^ (d - 2) ≤ (δ * n) ^ (d - 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
  refine (mul_le_mul_of_nonneg_left (hinv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hRle (by positivity)) (by positivity))) (by positivity)).trans_eq ?_
  have h2 : (n : ℝ) ^ d = n ^ (d - 2) * n ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hcard, mul_pow 2 (n : ℝ), h2, mul_pow δ]
  field_simp
  ring

end TauCeti

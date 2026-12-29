/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDropletDegree
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.DifferentialTranscendence
import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.FilteredLogDeriv

/-!
# The transverse series of the anisotropic low temperature expansion

Take the lattice `ℤ × ℤ^ι`, with one coupling `Kx` along the first direction and one coupling
`Kp` along the other `d = card ι` directions, and put `q = exp (-4 Kx)`, `u = exp (-4 Kp)`. A set
`S` of reversed spins has weight `q ^ A S * u ^ B S`, where `A S` and `B S` are half the numbers of
longitudinal and of transverse bonds which leave it. Slicing `S` along the first direction and
applying the isoperimetric inequality in each slice gives `A S ≤ |S| ≤ (B S / d) ^ (d / (d - 1))`.
Hence the free energy at zero field, as a series in `u`, has polynomial coefficients in `q`, of
degree at most `(b / d) ^ (d / (d - 1))` at `u ^ b`. Slabs of one layer with cubic cross section
attain the bound, so for `d ≥ 2` the series satisfies no algebraic differential equation in `u`,
for `u ∂/∂u` or for `∂/∂u`.

For `d = 2` the bound is `⌊b² / 4⌋`. The statement is about the formal series: the convergence of
the expansion to the free energy is not proved here.

## Main results

* `Ising.exists_differentiallyTranscendental_transverse`

## References

* J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the
  arithmetic construction*, arXiv:2612.02396 (2026), Theorem 3.1, the formal part, for `d = 2`.
  The statement is `lowT_formal_main` of
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence>, commit 3c6e9293. The proof
  here is independent, on large periodic lattices and in every dimension.
-/

public section

open Finset PowerSeries Real
open scoped Polynomial

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube `[-m, m]^(Option ι)`. -/
local notation "B " m:max => Fintype.piFinset fun _ : Option ι ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- The cut weight on the sites `ℤ^κ`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

/-- The cluster coefficient `c m` for the bond weights `a`. -/
local notation "C[" a ", " m "]" => ∑ U ∈ Finset.powerset (B (m - 1)) with 0 ∈ U,
  (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / Finset.card U

/-- The sites of the periodic lattice of side `k + 3` with a distinguished direction. -/
local notation "𝕋 " k:max => (Option ι → ZMod (k + 3))

/-- The unit vectors of the periodic lattice. -/
local notation "e[" k "]" => fun i : Option ι ↦ (Pi.single i 1 : Option ι → ZMod (k + 3))

/-- The number of sites of `S` whose neighbour in the direction `i` is outside `S`. -/
local notation "x[" k ", " i ", " S "]" =>
  Finset.card (Finset.filter (fun z ↦ z ∈ S ∧ z + e[k] i ∉ S) Finset.univ)

/-- The slice of `S` at the height `t` in the distinguished direction. -/
local notation "σ[" S ", " t "]" =>
  Finset.filter (fun v ↦ (fun o ↦ Option.elim o t v) ∈ S) Finset.univ

/-- Counting the sites of a lattice with a distinguished direction slice by slice. -/
private lemma card_filter_option {G : Type*} [Fintype G]
    (Q : (Option ι → G) → Prop) [DecidablePred Q] :
    #{z | Q z} = ∑ t : G, #{v : ι → G | Q fun o ↦ o.elim t v} := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ G)) _ _ fun z ↦ by
    have hz : (fun o ↦ o.elim (z none) fun i ↦ z (some i)) = z := funext fun o ↦ by cases o <;> rfl
    simp [Equiv.piOptionEquivProd, hz]

/-- The transverse bonds which leave `S` are those which leave its slices. -/
private lemma card_exit_some (k : ℕ) (S : Finset (𝕋 k)) (i : ι) :
    x[k, some i, S] = ∑ t : ZMod (k + 3),
      #{v | v ∈ σ[S, t] ∧ v + Pi.single i 1 ∉ σ[S, t]} := by
  rw [card_filter_option]
  refine sum_congr rfl fun t _ ↦ congrArg card (filter_congr fun v _ ↦ ?_)
  have h : (fun o : Option ι ↦ o.elim t v) + e[k] (some i) =
      fun o ↦ o.elim t (v + Pi.single i 1) := by
    funext o
    cases o with
    | none => simp
    | some j => simp [Pi.single_apply]
  simp only [h, mem_filter, mem_univ, true_and]

/-- **Isoperimetry slice by slice**: the size of a small set is controlled by its transverse
boundary alone. -/
private lemma card_mul_rpow_le_transverse (hd : 2 ≤ Fintype.card ι) {k : ℕ} {S : Finset (𝕋 k)}
    (hk : #S < k + 3) :
    (Fintype.card ι : ℝ) * (#S : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) ≤
      (∑ i : ι, x[k, some i, S] : ℕ) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set d : ℝ := (Fintype.card ι : ℝ) with hd'
  have hd2 : (2 : ℝ) ≤ d := by rw [hd']; exact_mod_cast hd
  set r := (d - 1) / d with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hsum : #S = ∑ t : ZMod (k + 3), #σ[S, t] := by
    conv_lhs => rw [← filter_univ_mem S]
    exact card_filter_option _
  have hsub : (#S : ℝ) ^ r ≤ ∑ t : ZMod (k + 3), (#σ[S, t] : ℝ) ^ r := by
    rw [hsum, Nat.cast_sum]
    exact le_sum_of_subadditive_on_pred (fun y : ℝ ↦ y ^ r) (fun y ↦ 0 ≤ y)
      (zero_rpow hr0.ne').le (fun a b ha hb ↦ rpow_add_le_add_rpow ha hb hr0.le hr1)
      (fun a b ↦ add_nonneg) (fun t ↦ (#σ[S, t] : ℝ)) (s := univ)
      fun _ _ ↦ Nat.cast_nonneg _
  have hslice (t : ZMod (k + 3)) : d * (#σ[S, t] : ℝ) ^ r ≤
      (∑ i : ι, #{v | v ∈ σ[S, t] ∧ v + Pi.single i 1 ∉ σ[S, t]} : ℕ) := by
    rcases σ[S, t].eq_empty_or_nonempty with h | h
    · rw [h, card_empty, Nat.cast_zero, zero_rpow hr0.ne', mul_zero]
      exact Nat.cast_nonneg _
    have hle : #σ[S, t] ≤ #S := hsum ▸ single_le_sum (f := fun t ↦ #σ[S, t])
      (fun _ _ ↦ Nat.zero_le _) (mem_univ t)
    exact card_mul_rpow_le_exit h (hle.trans_lt hk)
  refine (mul_le_mul_of_nonneg_left hsub (by linarith)).trans ?_
  simp only [card_exit_some]
  rw [mul_sum, sum_comm, Nat.cast_sum]
  exact sum_le_sum fun t _ ↦ hslice t

/-- A slab of one layer whose cross section is a cube of side `ℓ`. -/
private lemma exists_slab (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (hk : ℓ < k + 3) :
    ∃ S : Finset (𝕋 k), #S = ℓ ^ Fintype.card ι ∧ x[k, none, S] = ℓ ^ Fintype.card ι ∧
      ∑ i : ι, x[k, some i, S] = Fintype.card ι * ℓ ^ (Fintype.card ι - 1) := by
  obtain ⟨T, hT, hpT⟩ := exists_cube (ι := ι) k hℓ hk
  set f : (ι → ZMod (k + 3)) → 𝕋 k := fun v o ↦ o.elim 0 v with hf
  have hinj : Function.Injective f := fun v w h ↦ funext fun i ↦ congrFun h (some i)
  set S := T.map ⟨f, hinj⟩ with hS
  have hslice (t : ZMod (k + 3)) : σ[S, t] = if t = 0 then T else ∅ := by
    ext v
    have h : (fun o : Option ι ↦ o.elim t v) ∈ S ↔ t = 0 ∧ v ∈ T := by
      rw [hS, mem_map]
      refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun ⟨ht, hv⟩ ↦ ⟨v, hv, by rw [ht]; rfl⟩⟩
      have hwv : w = v := funext fun i ↦ congrFun h (some i)
      exact ⟨(congrFun h none).symm, hwv ▸ hw⟩
    rw [mem_filter, h]
    split_ifs with ht <;> simp [ht]
  have hScard : #S = ℓ ^ Fintype.card ι := by rw [card_map, hT]
  refine ⟨S, hScard, ?_, ?_⟩
  · have : Fact (1 < k + 3) := ⟨by omega⟩
    rw [← hScard]
    refine congrArg card (Finset.ext fun z ↦ ?_)
    rw [mem_filter]
    refine ⟨fun h ↦ h.2.1, fun hz ↦ ⟨mem_univ _, hz, fun h ↦ ?_⟩⟩
    obtain ⟨v, -, rfl⟩ := mem_map.1 hz
    obtain ⟨w, -, h⟩ := mem_map.1 h
    have h0 := congrFun h none
    simp [hf] at h0
  · rw [← hpT]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [card_exit_some, sum_eq_single (0 : ZMod (k + 3))]
    · rw [hslice, ite_eq_left rfl]
    · intro t _ ht
      simp [hslice, ht]
    · simp

/-- The cut weight of the anisotropic lattice on the periodic lattice is `q ^ A * u ^ B`. -/
private lemma prod_ite_eq_exp_pow_mul (k : ℕ) (Kx Kp : ℝ) (S : Finset (𝕋 k)) :
    ∏ i : Option ι, ∏ z : 𝕋 k, ite (z ∈ S ↔ z + e[k] i ∈ S) (1 : ℝ)
        (Real.exp (-2 * i.elim Kx fun _ ↦ Kp)) =
      Real.exp (-4 * Kx) ^ x[k, none, S] * Real.exp (-4 * Kp) ^ ∑ i : ι, x[k, some i, S] := by
  have h (i : Option ι) (K : ℝ) : ∏ z : 𝕋 k, ite (z ∈ S ↔ z + e[k] i ∈ S) (1 : ℝ)
      (Real.exp (-2 * K)) = Real.exp (-4 * K) ^ x[k, i, S] := by
    simpa only [Fin.prod_univ_one, Fin.sum_univ_one] using
      prod_ite_eq_exp_pow (fun _ : Fin 1 ↦ e[k] i) K S
  rw [Fintype.prod_option, ← prod_pow_eq_pow_sum]
  exact congrArg₂ (· * ·) (h none Kx) (prod_congr rfl fun i _ ↦ h (some i) Kp)

/-- The slab of side `ℓ` contributes to the term `q ^ m u ^ (d ℓ ^ (d - 1))`, `m = ℓ ^ d`. -/
private lemma coeff_sum_slab_pos [Nonempty ι] {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : m = ℓ ^ Fintype.card ι) :
    0 < (∑ S : Finset (Option ι → ZMod (2 * m + 3)) with #S = m ∧
        ∑ i : ι, x[2 * m, some i, S] = Fintype.card ι * ℓ ^ (Fintype.card ι - 1),
      (Polynomial.X : ℚ[X]) ^ x[2 * m, none, S]).coeff m := by
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_pow Fintype.card_ne_zero] at hℓ
    omega
  obtain ⟨S, hS, hAS, hpS⟩ := exists_slab (ι := ι) (2 * m) hℓ0 (by
    have := Nat.le_self_pow (Fintype.card_ne_zero (α := ι)) ℓ
    omega)
  rw [Polynomial.finsetSum_coeff]
  refine sum_pos' (fun T _ ↦ ?_) ⟨S, mem_filter.2 ⟨mem_univ _, hS.trans hℓ.symm, hpS⟩, ?_⟩
  · rw [Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  · rw [Polynomial.coeff_X_pow, ite_eq_left (hℓ.trans hAS.symm)]
    exact one_pos

/-- **The cluster coefficients of the anisotropic lattice.** The `m`-th coefficient is a polynomial
in `q` and `u`. It has no terms below `u ^ (d m ^ ((d - 1) / d))`, its degree in `q` is at most `m`,
and for `m = ℓ ^ d` its term in `u ^ (d ℓ ^ (d - 1))` has degree `m` in `q`. -/
private lemma exists_polynomial_transverse_cluster (hd : 2 ≤ Fintype.card ι) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ c : ℚ[X][X],
      (∀ Kx Kp : ℝ, C[fun i : Option ι ↦ Real.exp (-2 * i.elim Kx fun _ ↦ Kp), m] =
        c.eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℝ) (Real.exp (-4 * Kx)))
          (Real.exp (-4 * Kp))) ∧
      (∀ b : ℕ, (b : ℝ) < Fintype.card ι *
        (m : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) → c.coeff b = 0) ∧
      (∀ b, (c.coeff b).natDegree ≤ m) ∧
      ∀ ℓ, m = ℓ ^ Fintype.card ι →
        0 < (c.coeff (Fintype.card ι * ℓ ^ (Fintype.card ι - 1))).coeff m := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set k := 2 * m with hk
  set A : Finset (𝕋 k) → ℕ := fun S ↦ x[k, none, S] with hA
  set p : Finset (𝕋 k) → ℕ := fun S ↦ ∑ i : ι, x[k, some i, S] with hp
  set F : ℚ[X][X]⟦X⟧ := ∑ S : Finset (𝕋 k),
    monomial #S (Polynomial.C (Polynomial.X ^ A S) * Polynomial.X ^ p S) with hF
  have hF0 : constantCoeff F = 1 := by
    rw [hF, constantCoeff_sum_monomial_card]
    simp [hA, hp]
  obtain ⟨G, hGF⟩ := exists_mul_eq_X_mul_derivative hF0
  set V := Fintype.card (𝕋 k) with hV
  have hV0 : (0 : ℚ) < V := by exact_mod_cast Fintype.card_pos
  set c := Polynomial.C (Polynomial.C (V : ℚ)⁻¹) * coeff m G with hc
  have hcoeff (b : ℕ) : c.coeff b = Polynomial.C (V : ℚ)⁻¹ * (coeff m G).coeff b := by
    rw [hc, Polynomial.coeff_C_mul]
  obtain ⟨hlow, htop⟩ := coeff_logDeriv_isoperimetric Fintype.card_ne_zero hm
    (fun S ↦ Polynomial.X ^ A S) p
    (fun S _ hS ↦ card_mul_rpow_le_transverse hd (by omega)) hF hF0 hGF
  refine ⟨c, fun Kx Kp ↦ ?_, fun b hb ↦ by rw [hcoeff, hlow b hb, mul_zero], fun b ↦ ?_,
    fun ℓ hℓ ↦ ?_⟩
  · have h1 := map_coeff_logDeriv_periodic (k := k) hm (by omega)
      (fun i : Option ι ↦ Real.exp (-2 * i.elim Kx fun _ ↦ Kp))
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Rat.castHom ℝ) (Real.exp (-4 * Kx)))
        (Real.exp (-4 * Kp)))
      (fun S ↦ Polynomial.C (Polynomial.X ^ A S) * Polynomial.X ^ p S)
      (fun S ↦ by rw [prod_ite_eq_exp_pow_mul]; simp [hA, hp, Polynomial.eval₂_pow]) hF hF0 hGF
    rw [← hV, Polynomial.coe_eval₂RingHom] at h1
    rw [hc, Polynomial.eval₂_mul, h1,
      show Polynomial.eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℝ) (Real.exp (-4 * Kx)))
        (Real.exp (-4 * Kp)) (Polynomial.C (Polynomial.C (V : ℚ)⁻¹)) = (V : ℝ)⁻¹ by simp,
      inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_pos.ne')]
  · rw [hcoeff]
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_coeff_coeff_le_of_mul_eq_X_mul_derivative hF0 hGF id (fun _ _ ↦ le_rfl)
        (fun n b ↦ ?_) m b)
    rw [hF, map_sum, Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
    rw [coeff_monomial]
    split_ifs with h
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · rw [Polynomial.natDegree_X_pow, h]
        exact card_le_card fun z hz ↦ (mem_filter.1 hz).2.1
      · simp
    · simp
  · rw [hcoeff, htop ℓ hℓ, Polynomial.coeff_C_mul, ← map_natCast Polynomial.C,
      Polynomial.coeff_C_mul]
    exact mul_pos (inv_pos.2 hV0) (mul_pos (by exact_mod_cast (show 0 < m by omega))
      (coeff_sum_slab_pos (by omega) hℓ))

/-- The degree of the coefficients of `∑ m, c m / m` reaches `(b / d) ^ (d / (d - 1))` infinitely
often, at `b = d ℓ ^ (d - 1)`. -/
private lemma frequently_natDegree_eq_of_cluster {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℚ[X][X])
    (hdeg : ∀ m : ℕ, 1 ≤ m → ∀ b, ((c m).coeff b).natDegree ≤ m)
    (htop : ∀ m : ℕ, 1 ≤ m → ∀ ℓ : ℕ, m = ℓ ^ n → 0 < ((c m).coeff (n * ℓ ^ (n - 1))).coeff m)
    (g : ℚ[X]⟦X⟧)
    (hg : ∀ b, coeff b g = ∑ m ∈ Icc 1 ⌊((b : ℝ) / n) ^ ((n : ℝ) / (n - 1))⌋₊,
      Polynomial.C (m : ℚ)⁻¹ * (c m).coeff b)
    (hle' : ∀ b, (coeff b g).natDegree ≤ ⌊((b : ℝ) / n) ^ ((n : ℝ) / (n - 1))⌋₊) :
    ∃ᶠ b in Filter.atTop, ((coeff b g).natDegree : ℝ) = ((b : ℝ) / n) ^ ((n : ℝ) / (n - 1)) := by
  set d : ℝ := (n : ℝ) with hd'
  have hd2 : (2 : ℝ) ≤ d := by rw [hd']; exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  set p : ℝ := d / (d - 1) with hp
  set N : ℕ → ℕ := fun b ↦ ⌊((b : ℝ) / d) ^ p⌋₊ with hN
  have hterm (b m : ℕ) (hm : 1 ≤ m) :
      (Polynomial.C (m : ℚ)⁻¹ * (c m).coeff b).natDegree ≤ m :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hdeg m hm b)
  refine Filter.frequently_atTop.2 fun a ↦ ?_
  set ℓ := a + 1 with hℓ
  have hℓd : 1 ≤ ℓ ^ n := Nat.one_le_pow _ _ (by omega)
  refine ⟨n * ℓ ^ (n - 1), ?_, ?_⟩
  · have h1 := Nat.le_self_pow (show n - 1 ≠ 0 by omega) ℓ
    exact (show a ≤ ℓ ^ (n - 1) by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hφ : (((n * ℓ ^ (n - 1) : ℕ) : ℝ) / d) ^ p =
      (ℓ ^ n : ℕ) := by
    rw [Nat.cast_mul, ← hd', mul_div_cancel_left₀ _ hd0.ne', Nat.cast_pow, Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      Nat.cast_pred (show 0 < n by omega), ← hd', hp, mul_div_cancel₀ _ hd1.ne', hd',
      Real.rpow_natCast]
  have hdegb : (coeff (n * ℓ ^ (n - 1)) g).natDegree =
      ℓ ^ n := by
    refine le_antisymm ((hle' _).trans_eq ?_) (Polynomial.le_natDegree_of_ne_zero ?_)
    · simp only [hφ, Nat.floor_natCast]
    rw [hg, Polynomial.finsetSum_coeff, sum_eq_single (ℓ ^ n)]
    · rw [Polynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))
        (htop _ hℓd ℓ rfl).ne'
    · intro m hm hne
      have hm' := mem_Icc.1 hm
      simp only [hφ, Nat.floor_natCast] at hm'
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hterm _ m hm'.1).trans_lt (lt_of_le_of_ne hm'.2 hne))
    · intro h
      refine absurd (mem_Icc.2 ⟨hℓd, ?_⟩) h
      simp only [hφ, Nat.floor_natCast, le_refl]
  rw [hdegb, hφ]

/-- **The series in `u`.** Let `c m` be polynomials in `q` and `u`, of degree at most `m` in `q`,
without terms below `u ^ (d m ^ ((d - 1) / d))`, and with a term `q ^ m u ^ (d ℓ ^ (d - 1))` for
`m = ℓ ^ d`. Then `∑ m, c m / m` is a series in `u` whose coefficient of `u ^ b` is a polynomial in
`q` of degree at most `(b / d) ^ (d / (d - 1))`, with equality infinitely often. -/
private lemma exists_series_of_cluster {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℚ[X][X])
    (hlow : ∀ m : ℕ, 1 ≤ m → ∀ b : ℕ,
      (b : ℝ) < n * (m : ℝ) ^ (((n : ℝ) - 1) / n) → (c m).coeff b = 0)
    (hdeg : ∀ m : ℕ, 1 ≤ m → ∀ b, ((c m).coeff b).natDegree ≤ m)
    (htop : ∀ m : ℕ, 1 ≤ m → ∀ ℓ : ℕ, m = ℓ ^ n → 0 < ((c m).coeff (n * ℓ ^ (n - 1))).coeff m) :
    ∃ g : ℚ[X]⟦X⟧,
      (∀ b M : ℕ, ((b : ℝ) / n) ^ ((n : ℝ) / (n - 1)) ≤ M →
        coeff b g = ∑ m ∈ Icc 1 M, Polynomial.C (m : ℚ)⁻¹ * (c m).coeff b) ∧
      (∀ b, ((coeff b g).natDegree : ℝ) ≤ ((b : ℝ) / n) ^ ((n : ℝ) / (n - 1))) ∧
      ∃ᶠ b in Filter.atTop,
        ((coeff b g).natDegree : ℝ) = ((b : ℝ) / n) ^ ((n : ℝ) / (n - 1)) := by
  set d : ℝ := (n : ℝ) with hd'
  have hd2 : (2 : ℝ) ≤ d := by rw [hd']; exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  set p : ℝ := d / (d - 1) with hp
  set N : ℕ → ℕ := fun b ↦ ⌊((b : ℝ) / d) ^ p⌋₊ with hN
  have hvan (b m : ℕ) (hm : N b < m) : (c m).coeff b = 0 := by
    have hm1 : 1 ≤ m := by omega
    refine hlow m hm1 b ?_
    have h1 := (Nat.floor_lt (by positivity)).1 hm
    have h2 := Real.rpow_lt_rpow (by positivity) h1
      (show (0 : ℝ) < (d - 1) / d from div_pos hd1 hd0)
    have he : p * ((d - 1) / d) = 1 := by
      rw [hp]
      field_simp [hd1.ne', hd0.ne']
    rwa [← Real.rpow_mul (by positivity), he, Real.rpow_one, div_lt_iff₀ hd0, mul_comm] at h2
  set g : ℚ[X]⟦X⟧ := PowerSeries.mk fun b ↦
    ∑ m ∈ Icc 1 (N b), Polynomial.C (m : ℚ)⁻¹ * (c m).coeff b with hg
  have hterm (b m : ℕ) (hm : 1 ≤ m) :
      (Polynomial.C (m : ℚ)⁻¹ * (c m).coeff b).natDegree ≤ m :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hdeg m hm b)
  have hle (b : ℕ) : (coeff b g).natDegree ≤ N b := by
    rw [hg, coeff_mk]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
      (hterm b m (mem_Icc.1 hm).1).trans (mem_Icc.1 hm).2
  have heq := frequently_natDegree_eq_of_cluster hn c hdeg htop g
    (fun b ↦ by rw [hg, coeff_mk]) hle
  refine ⟨g, fun b M hbM ↦ ?_, fun b ↦ (Nat.cast_le.2 (hle b)).trans (Nat.floor_le (by positivity)),
    heq⟩
  rw [hg, coeff_mk]
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_le_of_le hbM)) fun m hm hm' ↦ ?_
  have : N b < m := by
    simp only [mem_Icc, not_and, not_le] at hm hm'
    exact hm' hm.1
  rw [hvan b m this, mul_zero]

/-- **The transverse low temperature series is differentially transcendental** (Li, Li, Qi and Sun,
Theorem 3.1, formal part, for `d = 2`). On `ℤ × ℤ^ι` with `d = card ι ≥ 2`, let `c m` be the
cluster coefficients, so that `∑ m, c m (q, u) / m` is the free energy per site at zero field, and
let `g` be the same series in `u`, whose coefficient of `u ^ b` is a polynomial in `q`. It has no
terms below `u ^ d`, and the degree in `q` is at most `(b / d) ^ (d / (d - 1))`. Over
every field of characteristic zero, no nonzero polynomial in `g, δ g, …`, with `δ = u ∂/∂u` and
coefficients of bounded degree in `q`, vanishes, and likewise for `g, ∂g/∂u, …`. -/
theorem exists_differentiallyTranscendental_transverse (hd : 2 ≤ Fintype.card ι) :
    ∃ (c : ℕ → ℚ[X][X]) (g : ℚ[X]⟦X⟧),
      (∀ m, 1 ≤ m → ∀ Kx Kp : ℝ,
        C[fun i : Option ι ↦ Real.exp (-2 * i.elim Kx fun _ ↦ Kp), m] =
          (c m).eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℝ) (Real.exp (-4 * Kx)))
            (Real.exp (-4 * Kp))) ∧
      (∀ b N : ℕ, ((b : ℝ) / Fintype.card ι) ^
          ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ≤ N →
        coeff b g = ∑ m ∈ Icc 1 N, Polynomial.C (m : ℚ)⁻¹ * (c m).coeff b) ∧
      (∀ b < Fintype.card ι, coeff b g = 0) ∧
      (∀ b, ((coeff b g).natDegree : ℝ) ≤ ((b : ℝ) / Fintype.card ι) ^
        ((Fintype.card ι : ℝ) / (Fintype.card ι - 1))) ∧
      ∀ (L : Type*) [Field L] [CharZero L] (r : ℕ) (P : MvPolynomial (Fin r) L[X]⟦X⟧), P ≠ 0 →
        (∃ D, ∀ e n, (coeff n (P.coeff e)).natDegree ≤ D) →
        MvPolynomial.aeval (fun j : Fin r ↦
          (fun f : L[X]⟦X⟧ ↦ X * derivative (R := L[X]) f)^[(j : ℕ)]
            (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)) P ≠ 0 ∧
        MvPolynomial.aeval (fun j : Fin r ↦ (derivative (R := L[X]))^[(j : ℕ)]
          (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)) P ≠ 0 := by
  choose! c hc hlow hdeg htop using fun m (hm : 1 ≤ m) ↦
    exists_polynomial_transverse_cluster (ι := ι) hd hm
  obtain ⟨g, hsum, hle, heq⟩ := exists_series_of_cluster hd c hlow hdeg htop
  set d : ℝ := (Fintype.card ι : ℝ) with hd'
  have hd2 : (2 : ℝ) ≤ d := by rw [hd']; exact_mod_cast hd
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  set p : ℝ := d / (d - 1) with hp
  have hzero (b : ℕ) (hb : b < Fintype.card ι) : coeff b g = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (((b : ℝ) / d) ^ p)
    rw [hsum b N hN]
    refine sum_eq_zero fun m hm ↦ ?_
    have hm1 := (mem_Icc.1 hm).1
    rw [hlow m hm1 b, mul_zero]
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((d - 1) / d) :=
      Real.one_le_rpow (by exact_mod_cast hm1) (div_nonneg hd1.le hd0.le)
    exact (show (b : ℝ) < d by rw [hd']; exact_mod_cast hb).trans_le
      (le_mul_of_one_le_right hd0.le h1)
  refine ⟨c, g, hc, hsum, hzero, hle, fun L _ _ r P hP hPdeg ↦ ?_⟩
  have hnd (b : ℕ) : (coeff b
      (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)).natDegree
      = (coeff b g).natDegree := by
    rw [PowerSeries.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
  obtain ⟨hmono, hinc⟩ := monotone_and_tendsto_increments_rpow (p := p) hd0
    ((one_lt_div hd1).2 (by linarith))
  set φ : ℕ → ℝ := fun b ↦ ((b : ℝ) / d) ^ p with hφ
  have hφ0 : φ 0 = 0 := by
    simp only [hφ, Nat.cast_zero, zero_div]
    exact Real.zero_rpow (div_pos hd0 hd1).ne'
  have hle' (b : ℕ) : ((coeff b
      (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)).natDegree : ℝ) ≤ φ b := by
    rw [hnd]
    exact hle b
  have heq' : ∃ᶠ b in Filter.atTop, ((coeff b
      (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)).natDegree : ℝ) = φ b := by
    simpa only [hnd] using heq
  exact ⟨PowerSeries.aeval_iterate_X_mul_derivative_ne_zero_of_natDegree_growth hφ0 hmono hinc
    hle' heq' P hP hPdeg, PowerSeries.aeval_iterate_derivative_self_ne_zero_of_natDegree_growth hφ0
    hmono hinc hle' heq' P hP hPdeg⟩

end Ising

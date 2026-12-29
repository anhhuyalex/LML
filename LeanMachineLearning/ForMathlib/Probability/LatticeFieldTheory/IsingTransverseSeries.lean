/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingExplicitSeries
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDropletDegree
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.DifferentialTranscendence
import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.FilteredLogDeriv
import LeanMachineLearning.ForMathlib.Data.ZMod.Perimeter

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
for `u ∂/∂u` or for `∂/∂u`. For `d = 2` the only sets which contribute to `q ^ ⌊b² / 4⌋ u ^ b` are
rectangles in one layer with sides `⌊b / 2⌋` and `⌈b / 2⌉`, so this coefficient is `1` for even `b`
and `2` for odd `b`.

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

/-- The set `T` of the transverse lattice placed at the height `t`. -/
local notation "ly[" t ", " T "]" => Finset.image (fun v o ↦ Option.elim o t v) T

/-- The number of bonds of the transverse lattice which leave `T` in the positive directions. -/
local notation "q[" k ", " T "]" => ∑ i : ι,
  Finset.card (Finset.filter (fun v ↦ v + (Pi.single i 1 : ι → ZMod (k + 3)) ∉ T) T)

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
lemma card_mul_rpow_le_transverse (hd : 2 ≤ Fintype.card ι) {k : ℕ} {S : Finset (𝕋 k)}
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

private lemma card_filter_mem_and {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α)
    (p : α → Prop) [DecidablePred p] : #{v | v ∈ T ∧ p v} = #(T.filter p) :=
  congrArg card (by ext v; simp)

/-- One layer has the size and the transverse bonds of its cross section, and every site of it has
a longitudinal bond which leaves it. -/
private lemma card_layer (k : ℕ) (t : ZMod (k + 3)) (T : Finset (ι → ZMod (k + 3))) :
    #(ly[t, T] : Finset (𝕋 k)) = #T ∧ x[k, none, (ly[t, T] : Finset (𝕋 k))] = #T ∧
      ∑ i : ι, x[k, some i, (ly[t, T] : Finset (𝕋 k))] = q[k, T] := by
  have : Fact (1 < k + 3) := ⟨by omega⟩
  set S : Finset (𝕋 k) := ly[t, T] with hS
  have hmem (u : ZMod (k + 3)) (v : ι → ZMod (k + 3)) :
      (fun o : Option ι ↦ o.elim u v) ∈ S ↔ u = t ∧ v ∈ T := by
    rw [hS, mem_image]
    refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ⟨v, hv, by rw [hu]⟩⟩
    have hwv : w = v := funext fun i ↦ congrFun h (some i)
    exact ⟨(congrFun h none).symm, hwv ▸ hw⟩
  have hslice (u : ZMod (k + 3)) : σ[S, u] = if u = t then T else ∅ := by
    ext v
    rw [mem_filter, hmem]
    split_ifs with hu <;> simp [hu]
  have hScard : #S = #T := card_image_of_injective _ fun v w h ↦
    funext fun i ↦ congrFun h (some i)
  refine ⟨hScard, ?_, sum_congr rfl fun i _ ↦ ?_⟩
  · rw [← hScard]
    refine congrArg card (Finset.ext fun z ↦ ?_)
    rw [mem_filter]
    refine ⟨fun h ↦ h.2.1, fun hz ↦ ⟨mem_univ _, hz, fun h ↦ ?_⟩⟩
    obtain ⟨v, -, rfl⟩ := mem_image.1 hz
    obtain ⟨w, -, hw⟩ := mem_image.1 h
    have h0 := congrFun hw none
    simp at h0
  · rw [card_exit_some, sum_eq_single t]
    · rw [hslice, ite_eq_left rfl, card_filter_mem_and]
    · intro u _ hu
      simp [hslice, hu]
    · simp

/-- A slab of one layer whose cross section is a cube of side `ℓ`. -/
private lemma exists_slab (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (hk : ℓ < k + 3) :
    ∃ S : Finset (𝕋 k), #S = ℓ ^ Fintype.card ι ∧ x[k, none, S] = ℓ ^ Fintype.card ι ∧
      ∑ i : ι, x[k, some i, S] = Fintype.card ι * ℓ ^ (Fintype.card ι - 1) := by
  obtain ⟨T, hT, hpT⟩ := exists_cube (ι := ι) k hℓ hk
  obtain ⟨h1, h2, h3⟩ := card_layer k 0 T
  exact ⟨_, h1.trans hT, h2.trans hT,
    h3.trans ((sum_congr rfl fun i _ ↦ (card_filter_mem_and _ _).symm).trans hpT)⟩

/-- **Minimal droplets lie in one layer.** For two transverse directions, a set of `⌊b² / 4⌋` sites
with `2 b` transverse boundary bonds is a set of one layer. -/
private lemma exists_eq_layer (hι : Fintype.card ι = 2) {k b : ℕ} (hb : 2 ≤ b)
    (hk : b ^ 2 / 4 < k + 3) {S : Finset (𝕋 k)} (hS : #S = b ^ 2 / 4)
    (hp : ∑ i : ι, x[k, some i, S] = b) : ∃ t : ZMod (k + 3), S = ly[t, σ[S, t]] := by
  set P : ZMod (k + 3) → ℕ := fun t ↦ q[k, σ[S, t]] with hP
  have hsum : #S = ∑ t : ZMod (k + 3), #σ[S, t] := by
    conv_lhs => rw [← filter_univ_mem S]
    exact card_filter_option _
  have hPsum : ∑ t, P t = b := by
    rw [← hp, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [card_exit_some]
    exact sum_congr rfl fun t _ ↦ (card_filter_mem_and _ _).symm
  have hiso (t : ZMod (k + 3)) : 4 * #σ[S, t] ≤ P t ^ 2 :=
    ZMod.four_mul_card_le_sq hι <| lt_of_le_of_lt
      (hsum ▸ single_le_sum (f := fun t ↦ #σ[S, t]) (fun _ _ ↦ Nat.zero_le _) (mem_univ t))
      (hS ▸ hk)
  have h4 : b ^ 2 ≤ 4 * (b ^ 2 / 4) + 1 := by
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' b
    · rw [show (2 * r) ^ 2 = 4 * (r * r) by ring, Nat.mul_div_cancel_left _ four_pos]
      omega
    · rw [show (2 * r + 1) ^ 2 = 1 + 4 * (r * (r + 1)) by ring, Nat.add_mul_div_left _ _ four_pos]
      omega
  have hm : 1 ≤ b ^ 2 / 4 :=
    (Nat.le_div_iff_mul_le four_pos).2 (by simpa using Nat.pow_le_pow_left hb 2)
  have htwo (t u : ZMod (k + 3)) (ht : (σ[S, t]).Nonempty) (hu : (σ[S, u]).Nonempty) :
      t = u := by
    by_contra htu
    have h2 (v : ZMod (k + 3)) (hv : (σ[S, v]).Nonempty) : 2 ≤ P v :=
      (Nat.pow_le_pow_iff_left two_ne_zero).1
        (le_trans (by have := card_pos.2 hv; omega) (hiso v))
    set Q := ∑ v ∈ univ.erase t, P v with hQ
    have hQ2 : 2 ≤ Q := (h2 u hu).trans
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_erase.2 ⟨Ne.symm htu, mem_univ _⟩))
    have hPQ : P t + Q = b := by rw [hQ, add_sum_erase _ _ (mem_univ t), hPsum]
    have hsq : 4 * (b ^ 2 / 4) ≤ P t ^ 2 + Q ^ 2 := by
      rw [← hS, hsum, mul_sum, ← add_sum_erase _ _ (mem_univ t)]
      exact add_le_add (hiso t) ((sum_le_sum fun v _ ↦ hiso v).trans
        (sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _))
    have h8 := Nat.mul_le_mul (h2 t ht) hQ2
    have he : b ^ 2 = P t ^ 2 + Q ^ 2 + 2 * (P t * Q) := by rw [← hPQ]; ring
    omega
  obtain ⟨z, hz⟩ := card_pos.1 (hS ▸ hm : 0 < #S)
  have hz' (w : 𝕋 k) : (fun o : Option ι ↦ o.elim (w none) fun i ↦ w (some i)) = w :=
    funext fun o ↦ by cases o <;> rfl
  have hmemσ (w : 𝕋 k) (hw : w ∈ S) : (fun i ↦ w (some i)) ∈ σ[S, w none] :=
    mem_filter.2 ⟨mem_univ _, by rwa [hz']⟩
  refine ⟨z none, Finset.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · have h := htwo (w none) (z none) ⟨_, hmemσ w hw⟩ ⟨_, hmemσ z hz⟩
    exact mem_image.2 ⟨_, h ▸ hmemσ w hw, by rw [← h, hz']⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    exact (mem_filter.1 hv).2

/-- The number of minimal droplets of the periodic lattice is once or twice its volume. -/
private lemma card_filter_droplet (hι : Fintype.card ι = 2) {k b : ℕ} (hb : 2 ≤ b)
    (hk : b ^ 2 / 4 < k + 3) :
    #{S : Finset (𝕋 k) | (#S = b ^ 2 / 4 ∧ ∑ i : ι, x[k, some i, S] = b) ∧
        x[k, none, S] = b ^ 2 / 4} = (if Even b then 1 else 2) * Fintype.card (𝕋 k) := by
  set W : Finset (Finset (ι → ZMod (k + 3))) := {T | #T = b ^ 2 / 4 ∧ q[k, T] = b} with hW
  have hm : 1 ≤ b ^ 2 / 4 :=
    (Nat.le_div_iff_mul_le four_pos).2 (by simpa using Nat.pow_le_pow_left hb 2)
  have himage : ({S : Finset (𝕋 k) | (#S = b ^ 2 / 4 ∧ ∑ i : ι, x[k, some i, S] = b) ∧
      x[k, none, S] = b ^ 2 / 4} : Finset _) =
      (univ ×ˢ W).image fun q : ZMod (k + 3) × Finset (ι → ZMod (k + 3)) ↦ ly[q.1, q.2] := by
    ext S
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, ⟨hS, hp⟩, -⟩
      obtain ⟨t, ht⟩ := exists_eq_layer hι hb hk hS hp
      obtain ⟨h1, -, h3⟩ := card_layer k t σ[S, t]
      rw [← ht] at h1 h3
      exact ⟨(t, σ[S, t]), mem_product.2 ⟨mem_univ _, mem_filter.2
        ⟨mem_univ _, h1.symm.trans hS, h3.symm.trans hp⟩⟩, ht.symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨-, hT, hpT⟩ := mem_filter.1 (mem_product.1 hq).2
      obtain ⟨h1, h2, h3⟩ := card_layer k q.1 q.2
      exact ⟨mem_univ _, ⟨h1.trans hT, h3.trans hpT⟩, h2.trans hT⟩
  have hinj : Set.InjOn (fun q : ZMod (k + 3) × Finset (ι → ZMod (k + 3)) ↦
      (ly[q.1, q.2] : Finset (𝕋 k)))
      ↑(univ ×ˢ W : Finset (ZMod (k + 3) × Finset (ι → ZMod (k + 3)))) := fun q hq r _ h ↦ by
    have hsub (q r : ZMod (k + 3) × Finset (ι → ZMod (k + 3)))
        (h : (ly[q.1, q.2] : Finset (𝕋 k)) = ly[r.1, r.2]) (v) (hv : v ∈ q.2) :
        q.1 = r.1 ∧ v ∈ r.2 := by
      obtain ⟨w, hw, hwv⟩ := mem_image.1 (h ▸ mem_image_of_mem _ hv :
        (fun o : Option ι ↦ o.elim q.1 v) ∈ (ly[r.1, r.2] : Finset (𝕋 k)))
      have hwv' : w = v := funext fun i ↦ congrFun hwv (some i)
      exact ⟨(congrFun hwv none).symm, hwv' ▸ hw⟩
    have hq' := (mem_filter.1 (mem_product.1 (mem_coe.1 hq)).2).2.1
    obtain ⟨v, hv⟩ := card_pos.1 (hq' ▸ hm : 0 < #q.2)
    exact Prod.ext (hsub q r h v hv).1
      (Finset.Subset.antisymm (fun v hv ↦ (hsub q r h v hv).2)
        fun v hv ↦ (hsub r q h.symm v hv).2)
  rw [himage, card_image_of_injOn hinj, card_product, card_univ, ZMod.card, hW,
    ZMod.card_filter_card_eq_sq_div_four hι hb hk, Fintype.card_fun, Fintype.card_option,
    ZMod.card, hι]
  ring

/-- The cut weight of the anisotropic lattice on the periodic lattice is `q ^ A * u ^ B`. -/
lemma prod_ite_eq_exp_pow_mul (k : ℕ) (Kx Kp : ℝ) (S : Finset (𝕋 k)) :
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

/-- `b` is smaller than the sum of the isoperimetric bounds of any two parts of `⌊b² / 4⌋`. -/
private lemma lt_add_rpow_half {b x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = b ^ 2 / 4) :
    (b : ℝ) < (2 : ℕ) * (x : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / (2 : ℕ)) +
      (2 : ℕ) * (y : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / (2 : ℕ)) := by
  rw [show (((2 : ℕ) : ℝ) - 1) / (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Nat.cast_ofNat]
  have h4 : b ^ 2 ≤ 4 * (b ^ 2 / 4) + 1 := by
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' b
    · rw [show (2 * r) ^ 2 = 4 * (r * r) by ring, Nat.mul_div_cancel_left _ four_pos]
      omega
    · rw [show (2 * r + 1) ^ 2 = 1 + 4 * (r * (r + 1)) by ring, Nat.add_mul_div_left _ _ four_pos]
      omega
  rw [← hxy] at h4
  have h4' : (b : ℝ) ^ 2 ≤ 4 * ((x : ℝ) + y) + 1 := by exact_mod_cast h4
  have h1 (z : ℕ) (hz : 0 < z) : (1 : ℝ) ≤ √z := Real.one_le_sqrt.2 (by exact_mod_cast hz)
  have h2 := mul_le_mul (h1 x hx) (h1 y hy) zero_le_one (Real.sqrt_nonneg _)
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) x), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) y)]

/-- The top coefficient of the generating polynomial of the minimal droplets. -/
private lemma coeff_sum_droplet (hι : Fintype.card ι = 2) {k b : ℕ} (hb : 2 ≤ b)
    (hk : b ^ 2 / 4 < k + 3) :
    (∑ S : Finset (𝕋 k) with #S = b ^ 2 / 4 ∧ ∑ i : ι, x[k, some i, S] = b,
      (Polynomial.X : ℚ[X]) ^ x[k, none, S]).coeff (b ^ 2 / 4) =
      (if Even b then 1 else 2) * (Fintype.card (𝕋 k) : ℚ) := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm (a := b ^ 2 / 4)]
  rw [sum_boole, filter_filter, card_filter_droplet hι hb hk]
  push_cast
  rfl

/-- The logarithmic derivative of the partition series has degree at most `m` in `q` at `t ^ m`. -/
private lemma natDegree_coeff_logDeriv_transverse {k : ℕ} {F G : ℚ[X][X]⟦X⟧}
    (hF : F = ∑ S : Finset (𝕋 k), monomial #S (Polynomial.C (Polynomial.X ^ x[k, none, S]) *
      Polynomial.X ^ ∑ i : ι, x[k, some i, S]))
    (hF0 : constantCoeff F = 1) (hGF : G * F = X * d⁄dX F) (m b : ℕ) :
    ((coeff m G).coeff b).natDegree ≤ m := by
  refine natDegree_coeff_coeff_le_of_mul_eq_X_mul_derivative hF0 hGF id (fun _ _ ↦ le_rfl)
    (fun n b ↦ ?_) m b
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

/-- **The cluster coefficients of the anisotropic lattice.** The `m`-th coefficient is a polynomial
in `q` and `u`. It has no terms below `u ^ (d m ^ ((d - 1) / d))`, its degree in `q` is at most `m`,
and for `m = ℓ ^ d` its term in `u ^ (d ℓ ^ (d - 1))` has degree `m` in `q`. For `d = 2` and
`m = ⌊b² / 4⌋` the coefficient of `q ^ m u ^ b` is `m` or `2 m`. -/
private lemma exists_polynomial_transverse_cluster (hd : 2 ≤ Fintype.card ι) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ c : ℚ[X][X],
      (∀ Kx Kp : ℝ, C[fun i : Option ι ↦ Real.exp (-2 * i.elim Kx fun _ ↦ Kp), m] =
        c.eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℝ) (Real.exp (-4 * Kx)))
          (Real.exp (-4 * Kp))) ∧
      (∀ b : ℕ, (b : ℝ) < Fintype.card ι *
        (m : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) → c.coeff b = 0) ∧
      (∀ b, (c.coeff b).natDegree ≤ m) ∧
      (∀ ℓ, m = ℓ ^ Fintype.card ι →
        0 < (c.coeff (Fintype.card ι * ℓ ^ (Fintype.card ι - 1))).coeff m) ∧
      (Fintype.card ι = 2 → ∀ b, 2 ≤ b → m = b ^ 2 / 4 →
        (c.coeff b).coeff m = m * if Even b then 1 else 2) := by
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
    fun ℓ hℓ ↦ ?_, fun hι b hb hmb ↦ ?_⟩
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
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_coeff_logDeriv_transverse hF hF0 hGF m b)
  · rw [hcoeff, htop _ fun a b ha hb hab ↦ cube_lt_add_rpow Fintype.card_ne_zero hℓ ha hb hab,
      Polynomial.coeff_C_mul, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul]
    exact mul_pos (inv_pos.2 hV0) (mul_pos (by exact_mod_cast (show 0 < m by omega))
      (coeff_sum_slab_pos (by omega) hℓ))
  · have h := htop b fun x y hx hy hxy ↦ by
      rw [hι]
      exact lt_add_rpow_half hx hy (hxy.trans hmb)
    rw [hcoeff, h, Polynomial.coeff_C_mul, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul,
      hmb, coeff_sum_droplet hι hb (by omega), ← hV, ← hmb]
    field_simp [hV0.ne']

omit [DecidableEq ι] in
/-- The extremal coefficient of `∑ m, c m / m` at `u ^ b`, for two transverse directions. -/
private lemma coeff_series_eq_extremal (hι : Fintype.card ι = 2) {b : ℕ} (hb : 2 ≤ b)
    (c : ℕ → ℚ[X][X])
    (hlow : ∀ m : ℕ, 1 ≤ m → ∀ b : ℕ, (b : ℝ) < Fintype.card ι *
      (m : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) → (c m).coeff b = 0)
    (hdeg : ∀ m : ℕ, 1 ≤ m → ∀ b, ((c m).coeff b).natDegree ≤ m)
    (hext : ∀ m : ℕ, 1 ≤ m → Fintype.card ι = 2 → ∀ b, 2 ≤ b → m = b ^ 2 / 4 →
      ((c m).coeff b).coeff m = m * if Even b then 1 else 2)
    (g : ℚ[X]⟦X⟧)
    (hsum : ∀ b N : ℕ, ((b : ℝ) / Fintype.card ι) ^
        ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ≤ N →
      coeff b g = ∑ m ∈ Icc 1 N, Polynomial.C (m : ℚ)⁻¹ * (c m).coeff b) :
    (coeff b g).coeff (b ^ 2 / 4) = if Even b then 1 else 2 := by
  set m := b ^ 2 / 4 with hm
  have hm1 : 1 ≤ m :=
    (Nat.le_div_iff_mul_le four_pos).2 (by simpa using Nat.pow_le_pow_left hb 2)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (((b : ℝ) / Fintype.card ι) ^
    ((Fintype.card ι : ℝ) / (Fintype.card ι - 1))) m)
  have hmN : m ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  rw [hsum b N ((le_max_left _ _).trans hN), Polynomial.finsetSum_coeff, sum_eq_single m]
  · rw [Polynomial.coeff_C_mul, hext m hm1 hι b hb hm,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by omega))]
  · intro n hn hne
    have hn1 := (mem_Icc.1 hn).1
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hdeg n hn1 b).trans_lt h), mul_zero]
    · rw [hlow n hn1 b, mul_zero, Polynomial.coeff_zero]
      have h4 : b ^ 2 < 4 * n := by
        have := (Nat.div_lt_iff_lt_mul four_pos).1 (hm ▸ h)
        omega
      have h4' : (b : ℝ) ^ 2 < 4 * n := by exact_mod_cast h4
      rw [hι, show (((2 : ℕ) : ℝ) - 1) / (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num
      linarith
  · exact fun h ↦ (h (mem_Icc.2 ⟨hm1, hmN⟩)).elim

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
terms below `u ^ d`, the degree in `q` is at most `(b / d) ^ (d / (d - 1))`, and for `d = 2` the
coefficient of `q ^ ⌊b² / 4⌋ u ^ b` is `1` for even `b ≥ 2` and `2` for odd `b`. Over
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
      (Fintype.card ι = 2 → ∀ b, 2 ≤ b →
        (coeff b g).coeff (b ^ 2 / 4) = if Even b then 1 else 2) ∧
      ∀ (L : Type*) [Field L] [CharZero L] (r : ℕ) (P : MvPolynomial (Fin r) L[X]⟦X⟧), P ≠ 0 →
        (∃ D, ∀ e n, (coeff n (P.coeff e)).natDegree ≤ D) →
        MvPolynomial.aeval (fun j : Fin r ↦
          (fun f : L[X]⟦X⟧ ↦ X * derivative (R := L[X]) f)^[(j : ℕ)]
            (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)) P ≠ 0 ∧
        MvPolynomial.aeval (fun j : Fin r ↦ (derivative (R := L[X]))^[(j : ℕ)]
          (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)) P ≠ 0 := by
  choose! c hc hlow hdeg htop hext using fun m (hm : 1 ≤ m) ↦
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
  refine ⟨c, g, hc, hsum, hzero, hle,
    fun hι b hb ↦ coeff_series_eq_extremal hι hb c hlow hdeg hext g hsum,
    fun L _ _ r P hP hPdeg ↦ ?_⟩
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

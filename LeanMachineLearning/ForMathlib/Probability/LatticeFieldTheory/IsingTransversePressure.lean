/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.FilteredLogDeriv
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.BoxPressure
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingBoxCoefficients
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingTransverseSeries
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.LogEvalOne
public import LeanMachineLearning.ForMathlib.Topology.Algebra.Polynomial.ConvergenceOn
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.InversionTranscendence
public import LeanMachineLearning.ForMathlib.RingTheory.AlgebraicIndependent.ChangeOfConstants
public import LeanMachineLearning.ForMathlib.RingTheory.AlgebraicIndependent.Triangular

/-!
# The formal free energy of the anisotropic Ising model is differentially transcendental

On the lattice `ℤ^(r+1)`, with one coupling along the first direction and another along the other
`r` directions, the formal logarithm per site of the plus boundary partition polynomial of a large
box converges coefficientwise to the transverse series of the periodic lattices. The series of the
box is therefore the series which satisfies no algebraic differential equation.

## Main results

* `Ising.exists_tendsto_coeff_log_box_transverse`
* `Ising.exists_differentiallyTranscendental_log_box_transverse`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Theorem 3.1, Corollaries 3.2 and 3.3. The proof
  here is independent and covers every dimension `r + 1 ≥ 3`.
-/

public section

open Finset PowerSeries Filter SimpleGraph TauCeti
open scoped Polynomial Topology

namespace Ising

variable {r : ℕ}

/-- The cube `[-m, m]^κ`. -/
local notation "B " m:max => Fintype.piFinset fun _ : Fin (r + 1) ↦ Icc (-((m : ℕ) : ℤ)) ((m :
  ℕ) : ℤ)

/-- The sites of the cube of side `n`. -/
local notation "Λ " n:max => Fintype.piFinset fun _ : Fin (r + 1) ↦ Ico (0 : ℤ) ((n : ℕ) : ℤ)

/-- The nearest-neighbour graph of the cube of side `n`. -/
local notation "𝔾 " n:max =>
  (SimpleGraph.comap (Subtype.val : ((Λ n : Finset (Fin (r + 1) → ℤ))) → Fin (r + 1) → ℤ)
    (latticeGraph (r + 1)))

/-- The sites on the boundary of the cube of side `n`. -/
local notation "𝔅 " n:max => (Finset.filter
  (fun x : ((Λ n : Finset (Fin (r + 1) → ℤ))) ↦
    ∃ i, (x : Fin (r + 1) → ℤ) i = 0 ∨ (x : Fin (r + 1) → ℤ) i = ((n : ℕ) : ℤ) - 1)
  Finset.univ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The cut weight on the sites `ℤ^κ`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

/-- The sites of the periodic lattice of side `k + 3` with a distinguished direction. -/
local notation "𝕋 " k:max => (Option (Fin r) → ZMod (k + 3))

/-- The unit vectors of the periodic lattice. -/
local notation "e[" k "]" =>
  fun i : Option (Fin r) ↦ (Pi.single i 1 : Option (Fin r) → ZMod (k + 3))

/-- The number of bonds in the direction `i` which leave `S`. -/
local notation "x[" k ", " i ", " S "]" =>
  Finset.card (Finset.filter (fun z ↦ z ∈ S ∧ z + (e[k]) i ∉ S) Finset.univ)

/-- The weight `q ^ A * u ^ B` of a set of the periodic lattice. -/
local notation "𝔴[" k ", " S "]" =>
  (Polynomial.C (Polynomial.X ^ x[k, none, S]) *
    Polynomial.X ^ ∑ i : Fin r, x[k, some i, S] : ℚ[X][X])

/-- The disagreement weight of the bonds of a box with plus boundary is the cut weight, on
  `ℤ^(r+1)`,
of the set of reversed spins shifted into the interior. -/
private lemma prod_edgeFinset_box {n : ℕ} {S : Finset (Fin (r + 1) → ℤ)} (hS : S ⊆ Λ n)
    (A : Sym2 (Fin (r + 1) → ℤ) → ℝ) (a : Fin (r + 1) → ℝ)
    (hA : ∀ x i, A s(x, x + Pi.single i 1) = a i) :
    ∏ e ∈ (𝔾 (n + 2)).edgeFinset with
        ¬(e.map fun v ↦ decide (v.val - 1 ∈ S)).IsDiag, A (e.map Subtype.val) =
      w∞[a, n + 1, S] := by
  set F : (Fin (r + 1) → ℤ) → Bool := fun y ↦ decide (y - 1 ∈ S) with hF
  have h := sum_edgeFinset_cube_eq_sum_bonds (d := r + 1) (M := Additive ℝ) (n + 2) fun e ↦
    Additive.ofMul (if (e.map F).IsDiag then 1 else A e)
  have hmap (e : Sym2 ((Λ (n + 2) : Finset (Fin (r + 1) → ℤ)))) :
      e.map (fun v ↦ decide (v.val - 1 ∈ S)) = (e.map Subtype.val).map F := by
    rw [Sym2.map_map]
    rfl
  simp only [prod_filter, hmap, ite_not]
  have h' := congrArg Additive.toMul h
  simp only [toMul_sum, toMul_ofMul] at h'
  refine h'.trans (prod_congr rfl fun i _ ↦ ?_)
  change (∏ y ∈ Λ (n + 2) with y i + 1 < ((n + 2 : ℕ) : ℤ),
    if (s(y, y + Pi.single i 1).map F).IsDiag then 1 else A s(y, y + Pi.single i 1)) = _
  set c : (Fin (r + 1) → ℤ) → ℝ := fun x ↦ ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) 1 (a i) with hc
  have hstep (y : Fin (r + 1) → ℤ) :
      (if (s(y, y + Pi.single i 1).map F).IsDiag then 1 else A s(y, y + Pi.single i 1)) =
        c (y - 1) := by
    rw [hA, hc]
    refine if_congr ?_ rfl rfl
    simp [hF, add_sub_right_comm]
  simp only [hstep]
  set T := S ∪ S.image fun x ↦ x - Pi.single i 1 with hT
  have hout (x) (hx : x ∉ T) : c x = 1 := by
    rw [hT, mem_union, not_or, mem_image] at hx
    exact ite_eq_left (iff_of_false hx.1 fun h ↦ hx.2 ⟨_, h, add_sub_cancel_right _ _⟩)
  have hbound (x) (hx : x ∈ T) (j) : (0 ≤ x j ∨ j = i ∧ -1 ≤ x j) ∧ x j < n := by
    rcases mem_union.1 hx with hx | hx
    · have := mem_Ico.1 (Fintype.mem_piFinset.1 (hS hx) j)
      lia
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
      have := mem_Ico.1 (Fintype.mem_piFinset.1 (hS hz) j)
      rcases eq_or_ne j i with rfl | hj
      · simp only [Pi.sub_apply, Pi.single_eq_same]
        lia
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
        lia
  have hB : T ⊆ B (n + 1) := fun x hx ↦ Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 (by
    have := hbound x hx j
    lia)
  have hY : T ⊆ {y ∈ Λ (n + 2) | y i + 1 < ((n + 2 : ℕ) : ℤ)}.image (· - 1) := fun x hx ↦ by
    refine mem_image.2 ⟨x + 1, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j ↦ mem_Ico.2 ?_, ?_⟩,
      add_sub_cancel_right _ _⟩
    · have := hbound x hx j
      simp only [Pi.add_apply, Pi.one_apply]
      lia
    · have := hbound x hx i
      simp only [Pi.add_apply, Pi.one_apply]
      lia
  rw [← prod_image (f := c) (g := (· - 1)) (sub_left_injective.injOn),
    ← prod_subset hY fun x _ h ↦ hout x h, ← prod_subset hB fun x _ h ↦ hout x h]

/-- The configurations of a box with plus boundary are the subsets of its interior. -/
private lemma sum_boundary_config {M : Type*} [AddCommMonoid M] (n : ℕ)
    (G : (((Λ (n + 2) : Finset (Fin (r + 1) → ℤ))) → Bool) → M) :
    ∑ f : ((Λ (n + 2) : Finset (Fin (r + 1) → ℤ))) → Bool with ∀ b ∈ 𝔅 (n + 2), f b = false, G f =
      ∑ S ∈ (Λ n : Finset (Fin (r + 1) → ℤ)).powerset, G fun v ↦ decide (v.val - 1 ∈ S) := by
  have hshift {x : Fin (r + 1) → ℤ} (hx : x ∈ Λ n) : x + 1 ∈ Λ (n + 2) := by
    refine Fintype.mem_piFinset.2 fun j ↦ mem_Ico.2 ?_
    have := mem_Ico.1 (Fintype.mem_piFinset.1 hx j)
    simp only [Pi.add_apply, Pi.one_apply]
    lia
  have hint (f : ((Λ (n + 2) : Finset (Fin (r + 1) → ℤ))) → Bool)
      (hf : ∀ b ∈ 𝔅 (n + 2), f b = false) (v) (hv : f v = true) : v.val - 1 ∈ Λ n := by
    refine Fintype.mem_piFinset.2 fun j ↦ mem_Ico.2 ?_
    have h1 := mem_Ico.1 (Fintype.mem_piFinset.1 v.property j)
    have h2 : ¬(v.val j = 0 ∨ v.val j = ((n + 2 : ℕ) : ℤ) - 1) := fun h ↦ by
      rw [hf v (mem_filter.2 ⟨mem_univ _, j, h⟩)] at hv
      exact Bool.false_ne_true hv
    simp only [Pi.sub_apply, Pi.one_apply]
    lia
  have hinv (f : ((Λ (n + 2) : Finset (Fin (r + 1) → ℤ))) → Bool)
      (hf : ∀ b ∈ 𝔅 (n + 2), f b = false) : (fun v ↦ decide (v.val - 1 ∈
        {x ∈ Λ n | ∃ h : x + 1 ∈ Λ (n + 2), f ⟨x + 1, h⟩ = true})) = f := by
    refine funext fun v ↦ Bool.eq_iff_iff.2 ?_
    simp only [decide_eq_true_eq, mem_filter, sub_add_cancel]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hint f hf v h, v.property, h⟩⟩
  refine sum_bij' (fun f _ ↦ {x ∈ Λ n | ∃ h : x + 1 ∈ Λ (n + 2), f ⟨x + 1, h⟩ = true})
    (fun S _ v ↦ decide (v.val - 1 ∈ S)) (fun f _ ↦ mem_powerset.2 (filter_subset _ _))
    (fun S hS ↦ mem_filter.2 ⟨mem_univ _, fun b hb ↦ decide_eq_false fun h ↦ ?_⟩)
    (fun f hf ↦ ?_) (fun S hS ↦ ?_) (fun f hf ↦ congrArg G ?_)
  · obtain ⟨j, hj⟩ := (mem_filter.1 hb).2
    have := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_powerset.1 hS h) j)
    simp only [Pi.sub_apply, Pi.one_apply] at this
    lia
  · exact hinv f (mem_filter.1 hf).2
  · ext x
    simp only [mem_filter, decide_eq_true_eq, add_sub_cancel_right]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦
      ⟨mem_powerset.1 hS h, hshift (mem_powerset.1 hS h), h⟩⟩
  · exact (hinv f (mem_filter.1 hf).2).symm

/-- The generators of the periodic lattice, indexed by the directions of `ℤ^(r+1)`, have no short
relation. -/
private lemma relation_periodic_fin {k m : ℕ} (hk : 2 * m < k + 3) (v : Fin (r + 1) → ℤ)
    (hv : ∀ i, |v i| ≤ 2 * m) (h : ∑ i, v i • (e[k]) (finSuccEquiv r i) = 0) : v = 0 := by
  have h' := relation_periodic (k := k) (n := m) hk (fun o ↦ v ((finSuccEquiv r).symm o))
    (fun _ ↦ hv _) (by
      rw [← h]
      exact (Fintype.sum_equiv (finSuccEquiv r) _ _ fun i ↦ by
        rw [Equiv.symm_apply_apply]).symm)
  funext i
  simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using congrFun h' (finSuccEquiv r i)

/-- The bonds of a box which leave the set of reversed spins, class by class: there are twice
  as many
as the bonds of the periodic lattice which leave it positively. -/
private lemma card_bonds_box {n k : ℕ} (hk : 2 * (n + 1) < k + 3)
    {C : Sym2 (Fin (r + 1) → ℤ) → Fin 2}
    (hC : ∀ x i, C s(x, x + Pi.single i 1) = if i = 0 then 0 else 1)
    {S : Finset (Fin (r + 1) → ℤ)} (hS : S ⊆ Λ n) {S' : Finset (𝕋 k)}
    (hS' : S' = S.image fun v ↦ ∑ i, v i • (e[k]) (finSuccEquiv r i)) (j : Fin 2) :
    #{e ∈ (𝔾 (n + 2)).edgeFinset |
        ¬(e.map fun v ↦ decide (v.val - 1 ∈ S)).IsDiag ∧ C (e.map Subtype.val) = j} =
      2 * (if j = 0 then x[k, none, S'] else (∑ i : Fin r, x[k, some i, S'])) := by
  set t : ℝ := Real.exp (-2) with ht
  set Kx : ℝ := if j = 0 then 1 else 0 with hKx
  set Kp : ℝ := if j = 0 then 0 else 1 with hKp
  set a : Fin (r + 1) → ℝ := fun i ↦
    Real.exp (-2 * (finSuccEquiv r i).elim Kx fun _ ↦ Kp) with ha
  have hA (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
      (fun e ↦ if C e = j then t else 1) s(x, x + Pi.single i 1) = a i := by
    simp only [hC, ha, hKx, hKp, ht]
    cases i using Fin.cases with
    | zero => fin_cases j <;> simp
    | succ i => fin_cases j <;> simp [Fin.succ_ne_zero]
  have h1 := prod_edgeFinset_box hS (fun e ↦ if C e = j then t else 1) a hA
  have h2 := cut_image (fun i ↦ (e[k]) (finSuccEquiv r i)) a n.succ_pos
    (relation_periodic_fin hk) (S := S) (hS.trans fun x hx ↦ Fintype.mem_piFinset.2 fun i ↦
      mem_Icc.2 (by have := mem_Ico.1 (Fintype.mem_piFinset.1 hx i); lia))
  have h3 := prod_ite_eq_exp_pow_mul (ι := Fin r) k Kx Kp S'
  have h4 : ∏ i : Fin (r + 1), ∏ z : 𝕋 k, ite (z ∈ S' ↔ z + (e[k]) (finSuccEquiv r i) ∈ S')
      (1 : ℝ) (a i) = ∏ o : Option (Fin r), ∏ z : 𝕋 k,
        ite (z ∈ S' ↔ z + (e[k]) o ∈ S') (1 : ℝ) (Real.exp (-2 * o.elim Kx fun _ ↦ Kp)) :=
    Fintype.prod_equiv (finSuccEquiv r) _ _ fun _ ↦ rfl
  rw [prod_ite, prod_const_one, mul_one, prod_const, filter_filter, ← h2, ← hS', h4, h3] at h1
  have key {M N : ℕ} (h : t ^ N = Real.exp (-4) ^ M) : N = 2 * M := by
    have h4 : Real.exp (-4) = t ^ 2 := by rw [ht, ← Real.exp_natCast_mul]; norm_num
    rw [h4, ← pow_mul] at h
    exact pow_right_injective₀ (Real.exp_pos _) (ne_of_lt (Real.exp_lt_one_iff.2 (by norm_num))) h
  fin_cases j
  · exact key (by simpa [hKx, hKp] using h1)
  · exact key (by simpa [hKx, hKp] using h1)

/-- The ring map which reads the inner variable of a polynomial as `q = X 0` and the outer one as
`u = X 1` reads coefficients as expected. -/
private lemma coeff_eval₂_X (h : ℚ[X][X]) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
      (MvPolynomial.C.comp (Rat.castHom ℂ)) (MvPolynomial.X 0)) (MvPolynomial.X 1) h :
        MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) =
      (((h.coeff (e 1)).coeff (e 0) : ℚ) : ℂ) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coe_add, map_add, hp, hq]; simp
  | monomial b c =>
    induction c using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, MvPolynomial.coe_add, map_add, hp, hq]
      rcases eq_or_ne b (e 1) with h | h
      · simp [h]
      · simp [h]
    | monomial i c =>
      have he : e = Finsupp.single 0 i + Finsupp.single 1 b ↔ b = e 1 ∧ i = e 0 := by
        constructor
        · rintro rfl
          simp
        · rintro ⟨rfl, rfl⟩
          ext j
          fin_cases j <;> simp
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
        MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_C, MvPolynomial.coe_X,
        MvPowerSeries.X_pow_eq, mul_assoc, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.coeff_C_mul, mul_one, MvPowerSeries.coeff_monomial, he]
      rcases eq_or_ne b (e 1) with h | h
      · rcases eq_or_ne i (e 0) with h' | h'
        · simp [h, h']
        · simp [h, h']
      · simp [h]

/-- The plus boundary partition polynomial of a box, by class of bonds, is the sum of the weights
`q ^ A * u ^ B` of the subsets of its interior. -/
private lemma sum_config_eq {n k : ℕ} (hk : 2 * (n + 1) < k + 3)
    {C : Sym2 (Fin (r + 1) → ℤ) → Fin 2}
    (hC : ∀ x i, C s(x, x + Pi.single i 1) = if i = 0 then 0 else 1) :
    (∑ f : ((Λ (n + 2) : Finset (Fin (r + 1) → ℤ))) → Bool with ∀ b ∈ 𝔅 (n + 2), f b = false,
      ∏ j, MvPolynomial.X j ^ (#{e ∈ (𝔾 (n + 2)).edgeFinset |
        ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = j} / 2) : MvPolynomial (Fin 2) ℂ) =
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (MvPolynomial.C.comp (Rat.castHom ℂ))
        (MvPolynomial.X 0)) (MvPolynomial.X 1)
        (∑ T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ))),
          𝔴[k, T.image fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i)]) := by
  have hpow : (Λ n : Finset (Fin (r + 1) → ℤ)).powerset =
      (univ : Finset (Finset ((Λ n : Finset (Fin (r + 1) → ℤ))))).image
        (image Subtype.val) := by
    ext S
    simp only [mem_powerset, mem_image, mem_univ, true_and]
    refine ⟨fun h ↦ ⟨S.subtype (· ∈ Λ n), ?_⟩, ?_⟩
    · ext x
      simp only [mem_image, mem_subtype]
      exact ⟨fun ⟨_, hy, e⟩ ↦ e ▸ hy, fun hx ↦ ⟨⟨x, h hx⟩, hx, rfl⟩⟩
    · rintro ⟨T, rfl⟩ x hx
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact y.property
  rw [sum_boundary_config, hpow, sum_image (image_injective Subtype.val_injective).injOn, map_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  have hS : T.image Subtype.val ⊆ (Λ n : Finset (Fin (r + 1) → ℤ)) := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    exact y.property
  have h := card_bonds_box hk hC hS (k := k)
    (S' := T.image fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i)) (by rw [image_image]; rfl)
  rw [Fin.prod_univ_two, h 0, h 1, ite_eq_left rfl, ite_eq_right one_ne_zero,
    Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X]

/-- The image of the box in the periodic lattice, with directions indexed by `Fin (r + 1)`, is its
image with directions indexed by `Option (Fin r)`. -/
private lemma image_box_finSucc (n k : ℕ) :
    (univ : Finset ((Λ n : Finset (Fin (r + 1) → ℤ)))).image
        (fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i)) =
      (Fintype.piFinset fun _ : Option (Fin r) ↦ Ico (0 : ℤ) n).image
        fun x ↦ ∑ o, x o • (e[k]) o := by
  have hsum (x : Option (Fin r) → ℤ) : ∑ i, x (finSuccEquiv r i) • (e[k]) (finSuccEquiv r i) =
      ∑ o, x o • (e[k]) o :=
    Fintype.sum_equiv (finSuccEquiv r) _ _ fun _ ↦ rfl
  ext z
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun o ↦ v.val ((finSuccEquiv r).symm o), Fintype.mem_piFinset.2 fun o ↦
      Fintype.mem_piFinset.1 v.property _, ?_⟩
    rw [← hsum]
    simp only [Equiv.symm_apply_apply]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨fun i ↦ x (finSuccEquiv r i), Fintype.mem_piFinset.2 fun i ↦
      Fintype.mem_piFinset.1 hx _⟩, hsum x⟩

/-- The facts about the logarithmic derivative `G` of the box series: orders and degrees. -/
private lemma box_logDeriv (hr : 2 ≤ r) {n k : ℕ}
    (hcard : #(Λ n : Finset (Fin (r + 1) → ℤ)) < k + 3) {F G : (ℚ[X][X])⟦X⟧}
    (hF : F = ∑ T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ))), monomial #T
      (𝔴[k, T.image fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i)]))
    (hF0 : constantCoeff F = 1) (hGF : G * F = X * d⁄dX F) (m : ℕ) :
    (1 ≤ m → ∀ b : ℕ, (b : ℝ) < r * (m : ℝ) ^ (((r : ℝ) - 1) / r) → (coeff m G).coeff b = 0) ∧
      (coeff m G).natDegree ≤ r * m ∧ (∀ b, ((coeff m G).coeff b).natDegree ≤ m) := by
  set π : ((Λ n : Finset (Fin (r + 1) → ℤ))) → 𝕋 k :=
    fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i) with hπ
  have hinj : Function.Injective π := fun v w h ↦ Subtype.ext <|
    injOn_box_periodic (finSuccEquiv r) (k := k)
      (show n ≤ k + 3 from (by
        refine (Nat.le_self_pow r.succ_ne_zero n).trans (le_trans ?_ hcard.le)
        simp)) v.property w.property h
  have hcardT (T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ)))) : #(T.image π) = #T :=
    card_image_of_injective _ hinj
  have hp (T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ)))) :
      ∑ i : Fin r, x[k, some i, T.image π] ≤ r * #T := by
    refine (sum_le_card_nsmul univ _ #T fun i _ ↦ ?_).trans_eq (by simp)
    exact (card_le_card fun z hz ↦ (mem_filter.1 hz).2.1).trans (hcardT T).le
  have hcoeff (n' : ℕ) : coeff n' F = ∑ T : Finset _ with #T = n', 𝔴[k, T.image π] := by
    rw [hF, map_sum, sum_filter]
    exact sum_congr rfl fun T _ ↦ by simp only [coeff_monomial, eq_comm, hπ]
  refine ⟨fun hm b hb ↦ ?_, ?_, ?_⟩
  · refine (coeff_logDeriv_isoperimetric (d := r) (by lia) hm
      (fun T ↦ Polynomial.X ^ x[k, none, T.image π]) (fun T ↦ ∑ i : Fin r, x[k, some i, T.image π])
      (fun T hT _ ↦ ?_) hF hF0 hGF).1 b hb
    have h := card_mul_rpow_le_transverse (ι := Fin r) (by simpa using hr) (k := k)
      (S := T.image π) (by
        rw [hcardT]
        exact (card_le_univ T).trans_lt (by rwa [Fintype.card_coe]))
    simpa only [Fintype.card_fin, hcardT] using h
  · let I (j : ℕ) : AddSubgroup (ℚ[X][X]) :=
      { carrier := {f | f.natDegree ≤ r * j}
        zero_mem' := by simp
        add_mem' := fun hf hg ↦ (Polynomial.natDegree_add_le _ _).trans (max_le hf hg)
        neg_mem' := fun hf ↦ by simpa using hf }
    refine PowerSeries.coeff_mem_of_mul_eq_X_mul_derivative hF0 hGF I (fun a b f hf g hg ↦ ?_)
      (fun j ↦ ?_) m
    · exact Polynomial.natDegree_mul_le.trans ((add_le_add hf hg).trans_eq (mul_add _ _ _).symm)
    · change (coeff j F).natDegree ≤ r * j
      rw [hcoeff]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T hT ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ((mem_filter.1 hT).2 ▸ hp T)
  · refine natDegree_coeff_coeff_le_of_mul_eq_X_mul_derivative hF0 hGF id (fun _ _ ↦ le_rfl)
      (fun j b ↦ ?_) m
    rw [hcoeff, Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T hT ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [Polynomial.natDegree_X_pow, id, ← (mem_filter.1 hT).2, ← hcardT]
      exact card_le_card fun z hz ↦ (mem_filter.1 hz).2.1
    · simp

/-- The logarithmic derivative `G` of the box series takes the values of the plus boundary box. -/
private lemma box_logDeriv_eval {n k : ℕ} (hk : 2 * (n + 1) < k + 3) {F G : (ℚ[X][X])⟦X⟧}
    (hF : F = ∑ T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ))), monomial #T
      (𝔴[k, T.image fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i)]))
    (hF0 : constantCoeff F = 1) (hGF : G * F = X * d⁄dX F) (m : ℕ)
    (a : Option (Fin r) → ℝ) (φ : ℚ[X][X] →+* ℝ)
    (hφ : ∀ S : Finset (𝕋 k), φ 𝔴[k, S] = ∏ o, ∏ z : 𝕋 k,
      ite (z ∈ S ↔ z + (e[k]) o ∈ S) (1 : ℝ) (a o)) :
        φ (coeff m G) = H[(fun S ↦ ∏ o, ∏ x ∈ Fintype.piFinset fun _ : Option (Fin r) ↦
            Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            ite (x ∈ S ↔ x + Pi.single o 1 ∈ S) (1 : ℝ) (a o)), m,
          Fintype.piFinset fun _ : Option (Fin r) ↦ Ico (0 : ℤ) n] := by
  have hinj : Function.Injective (fun v : ((Λ n : Finset (Fin (r + 1) → ℤ))) ↦
      ∑ i, v.val i • (e[k]) (finSuccEquiv r i)) := by
    intro v w h
    have hn : n ≤ k + 3 := by lia
    exact Subtype.ext (injOn_box_periodic (finSuccEquiv r) hn v.property w.property h)
  have hFφ : PowerSeries.map φ F = E[(fun S : Finset (𝕋 k) ↦ ∏ o, ∏ z : 𝕋 k,
      ite (z ∈ S ↔ z + (e[k]) o ∈ S) (1 : ℝ) (a o)), univ.image
      fun v : ((Λ n : Finset (Fin (r + 1) → ℤ))) ↦
        ∑ i, v.val i • (e[k]) (finSuccEquiv r i)] := by
    rw [partition_image (φ := fun v : ((Λ n : Finset (Fin (r + 1) → ℤ))) ↦
      ∑ i, v.val i • (e[k]) (finSuccEquiv r i)) hinj.injOn
      fun T _ ↦ (hφ _).symm, hF, powerset_univ, map_sum]
    refine sum_congr rfl fun T _ ↦ PowerSeries.ext fun j ↦ ?_
    rw [PowerSeries.coeff_map, coeff_monomial, coeff_monomial]
    split_ifs
    · rfl
    · exact map_zero φ
  have h := congrArg (coeff m)
    (PowerSeries.map_eq_logDeriv_of_mul_eq_X_mul_derivative φ hF0 hGF)
  rw [PowerSeries.coeff_map, hFφ, image_box_finSucc,
    partition_image_box_periodic a hk] at h
  exact h

/-- A nonempty set of the box has a bond which leaves it across the first direction. -/
private lemma card_exit_box_pos (hr : 2 ≤ r) {n k : ℕ}
    (hcard : #(Λ n : Finset (Fin (r + 1) → ℤ)) < k + 3)
    {T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ)))} (hT : T.Nonempty) :
    0 < ∑ i : Fin r, x[k, some i, T.image fun v ↦
      ∑ i, v.val i • (e[k]) (finSuccEquiv r i)] := by
  have h := card_mul_rpow_le_transverse (ι := Fin r) (by simpa using hr) (k := k)
    (S := T.image fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i))
    (card_image_le.trans_lt ((card_le_univ T).trans_lt (by rwa [Fintype.card_coe])))
  refine Nat.cast_pos.1 (lt_of_lt_of_le (mul_pos ?_ (Real.rpow_pos_of_pos ?_ _)) h)
  · simpa using (show 0 < r by lia)
  · exact_mod_cast (hT.image _).card_pos

/-- The coefficient of `x ^ e` in the formal logarithm of the box partition polynomial is a finite
sum of coefficients of the logarithmic derivative. -/
private lemma coeff_log_box (hr : 2 ≤ r) {n k N : ℕ} (hk : 2 * (n + 1) < k + 3)
    (hcard : #(Λ n : Finset (Fin (r + 1) → ℤ)) < k + 3)
    {C : Sym2 (Fin (r + 1) → ℤ) → Fin 2}
    (hC : ∀ x i, C s(x, x + Pi.single i 1) = if i = 0 then 0 else 1) (e : Fin 2 →₀ ℕ)
    (hN : ((e 1 : ℝ) / r) ^ ((r : ℝ) / (r - 1)) ≤ N) {F G : (ℚ[X][X])⟦X⟧}
    (hF : F = ∑ T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ))), monomial #T
      (𝔴[k, T.image fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i)]))
    (hF0 : constantCoeff F = 1) (hGF : G * F = X * d⁄dX F) :
    MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst
      (((∑ f : ((Λ (n + 2) : Finset (Fin (r + 1) → ℤ))) → Bool with ∀ b ∈ 𝔅 (n + 2), f b = false,
        ∏ j, MvPolynomial.X j ^ (#{e ∈ (𝔾 (n + 2)).edgeFinset |
          ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = j} / 2) : MvPolynomial (Fin 2) ℂ) :
            MvPowerSeries (Fin 2) ℂ) - 1)) =
      ∑ m ∈ Icc 1 N, (m : ℂ)⁻¹ * ((((coeff m G).coeff (e 1)).coeff (e 0) : ℚ) : ℂ) := by
  set φ : ℚ[X][X] →+* MvPolynomial (Fin 2) ℂ := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (Rat.castHom ℂ)) (MvPolynomial.X 0)) (MvPolynomial.X 1) with hφ
  set ψ : ℚ[X][X] →+* MvPowerSeries (Fin 2) ℂ :=
    (MvPolynomial.coeToMvPowerSeries.ringHom).comp φ with hψ
  have hψc (h : ℚ[X][X]) (e : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff e (ψ h) = (((h.coeff (e 1)).coeff (e 0) : ℚ) : ℂ) := coeff_eval₂_X h e
  set w : Finset ((Λ n : Finset (Fin (r + 1) → ℤ))) → ℚ[X][X] := fun T ↦
    𝔴[k, T.image fun v ↦ ∑ i, v.val i • (e[k]) (finSuccEquiv r i)] with hw
  have hG (m : ℕ) := (box_logDeriv hr hcard hF hF0 hGF m)
  have hw0 : w ∅ = 1 := by
    simp only [hw, image_empty, notMem_empty, false_and, filter_false, card_empty, pow_zero,
      sum_const_zero, map_one, mul_one]
  have hψ0 (T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ)))) (hT : T.Nonempty) :
      MvPowerSeries.constantCoeff (ψ (w T)) = 0 := by
    have hpos := card_exit_box_pos (k := k) hr hcard hT
    have hcoeff : ((w T).coeff 0).coeff 0 = 0 := by
      rw [hw, Polynomial.coeff_C_mul_X_pow, ite_eq_right hpos.ne, Polynomial.coeff_zero]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hψc]
    simp [hcoeff]
  set M := max N (e.degree * Fintype.card ((Λ n : Finset (Fin (r + 1) → ℤ)))) with hM
  have h := MvPowerSeries.coeff_log_subst_sum_sub_one w hw0 ψ hψ0 e (M := M) (le_max_right _ _)
  rw [sum_config_eq hk hC]
  refine h.trans ?_
  have hlog (m : ℕ) : MvPowerSeries.coeff e (ψ (coeff m (logOf F))) =
      (m : ℂ)⁻¹ * ((((coeff m G).coeff (e 1)).coeff (e 0) : ℚ) : ℂ) := by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf hF0]
      simp
    have h := natCast_mul_coeff_logOf_of_mul_eq_X_mul_derivative hF0 hGF m
    rw [hψc, ← h, Polynomial.coeff_natCast_mul, Polynomial.coeff_natCast_mul, Rat.cast_mul,
      Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm)]
  rw [← hF, sum_congr rfl fun m _ ↦ hlog m]
  refine (sum_subset (fun m hm ↦ mem_range.2 ?_) fun m _ hm ↦ ?_).symm
  · exact Nat.lt_succ_of_le ((mem_Icc.1 hm).2.trans (le_max_left _ _))
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hNm : (N : ℝ) < m := Nat.cast_lt.2 (not_le.1 fun h ↦
    hm (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, h⟩))
  have hb : ((e 1 : ℕ) : ℝ) < r * (m : ℝ) ^ (((r : ℝ) - 1) / r) := by
    have h2 := Real.rpow_lt_rpow (by positivity) (hN.trans_lt hNm)
      (show (0 : ℝ) < ((r : ℝ) - 1) / r from div_pos (by linarith) (by linarith))
    have he : (r : ℝ) / (r - 1) * (((r : ℝ) - 1) / r) = 1 := by
      have h1 : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rwa [← Real.rpow_mul (by positivity), he, Real.rpow_one, div_lt_iff₀ (by linarith),
      mul_comm] at h2
  rw [(hG m).1 (Nat.one_le_iff_ne_zero.2 hm0) _ hb]
  simp

/-- The coefficients of the logarithmic derivative of the box series, per site, converge to those of
the cluster coefficients. -/
private lemma tendsto_coeff_box_logDeriv (hr : 2 ≤ r) {m : ℕ} (hm : 0 < m) {c : ℚ[X][X]}
    (hc : ∀ Kx Kp : ℝ,
      (∑ U ∈ (Fintype.piFinset fun _ : Option (Fin r) ↦
          Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ)).powerset with 0 ∈ U,
        ((∑ T ∈ U.powerset, ((-1 : ℤ) ^ #(U \ T)) • H[(fun S ↦
          ∏ o, ∏ x ∈ Fintype.piFinset fun _ : Option (Fin r) ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ),
            ite (x ∈ S ↔ x + Pi.single o 1 ∈ S) (1 : ℝ)
              (Real.exp (-2 * o.elim Kx fun _ ↦ Kp))), m, T] : ℝ) / #U)) =
        c.eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℝ) (Real.exp (-4 * Kx)))
          (Real.exp (-4 * Kp)))
    {k : ℕ → ℕ} (hk : ∀ n, 2 * (n + 1) < k n + 3)
    (hcard : ∀ n, #(Λ n : Finset (Fin (r + 1) → ℤ)) < k n + 3) {F G : ℕ → (ℚ[X][X])⟦X⟧}
    (hF : ∀ n, F n = ∑ T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ))), monomial #T
      (𝔴[k n, T.image fun v ↦ ∑ i, v.val i • (e[k n]) (finSuccEquiv r i)]))
    (hF0 : ∀ n, constantCoeff (F n) = 1) (hGF : ∀ n, G n * F n = X * d⁄dX (F n)) (i b : ℕ) :
    Tendsto (fun n : ℕ ↦ ((((coeff m (G n)).coeff b).coeff i : ℚ) : ℝ) / (n : ℝ) ^ (r + 1)) atTop
      (𝓝 (((c.coeff b).coeff i : ℚ) : ℝ)) := by
  set θ : ℚ[X] →+* ℝ[X] := Polynomial.mapRingHom (Rat.castHom ℝ) with hθ
  set p : ℕ → ℝ[X][X] := fun n ↦
    Polynomial.C (Polynomial.C ((n : ℝ) ^ (r + 1))⁻¹) * (coeff m (G n)).map θ with hp
  have hG (n : ℕ) := box_logDeriv hr (hcard n) (hF n) (hF0 n) (hGF n) m
  have h := Polynomial.tendsto_coeff_coeff_of_tendsto_eval_of_infinite (l := atTop) (p := p)
    (q := c.map θ) (d := m) (D := r * m) (Set.Ioi_infinite (0 : ℝ)) (Set.Ioi_infinite (0 : ℝ))
    (.of_forall fun n ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_map_le.trans (hG n).2.1))
    (.of_forall fun n j ↦ by
      rw [hp, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_map_le.trans ((hG n).2.2 j)))
    (fun x hx y hy ↦ ?_) b i
  · refine h.congr' (.of_forall fun n ↦ ?_) |>.trans_eq ?_
    · simp [hp, hθ, Polynomial.coeff_C_mul, Polynomial.coeff_map, div_eq_inv_mul]
    · simp [hθ, Polynomial.coeff_map]
  set Kx : ℝ := -Real.log x / 4 with hKx
  set Kp : ℝ := -Real.log y / 4 with hKp
  have hx' : Real.exp (-4 * Kx) = x := by
    rw [hKx, show -4 * (-Real.log x / 4) = Real.log x by ring, Real.exp_log hx]
  have hy' : Real.exp (-4 * Kp) = y := by
    rw [hKp, show -4 * (-Real.log y / 4) = Real.log y by ring, Real.exp_log hy]
  set ψ : ℚ[X][X] →+* ℝ := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Rat.castHom ℝ) x) y with hψ
  have heval (f : ℚ[X][X]) : (f.map θ).eval₂ (Polynomial.evalRingHom x) y = ψ f := by
    rw [Polynomial.eval₂_map, hψ, Polynomial.coe_eval₂RingHom]
    congr 1
    exact Polynomial.ringHom_ext (fun q ↦ by simp [hθ]) (by simp [hθ])
  have hlim := tendsto_coeff_logDeriv_box_div (ι := Option (Fin r))
    (fun o ↦ Real.exp (-2 * o.elim Kx fun _ ↦ Kp)) hm
  rw [hc Kx Kp, hx', hy', Fintype.card_option, Fintype.card_fin] at hlim
  rw [heval]
  refine hlim.congr fun n ↦ ?_
  have h4 := box_logDeriv_eval (hk n) (hF n) (hF0 n) (hGF n) m (fun o ↦ Real.exp (-2 * o.elim
    Kx fun _ ↦ Kp)) ψ fun S ↦ by
    rw [prod_ite_eq_exp_pow_mul (ι := Fin r) (k n) Kx Kp S, hx', hy', hψ]
    simp [Polynomial.eval₂_pow]
  rw [hp]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, heval, h4, div_eq_inv_mul]

/-- **The formal free energy of the boxes is differentially transcendental** (Li, Li, Qi and Sun,
Theorem 3.1). On `ℤ^(r+1)` with `r ≥ 2`, let the bonds along the first direction have class `0` and
the others class `1`. The coefficients per site of the formal logarithm of the plus boundary
partition polynomial of the cube of side `n + 1`, in `q = X 0` and `u = X 1`, converge to those of
a series `g` which satisfies no algebraic differential equation in `u`. -/
theorem exists_tendsto_coeff_log_box_transverse (hr : 2 ≤ r)
    {C : Sym2 (Fin (r + 1) → ℤ) → Fin 2}
    (hC : ∀ x i, C s(x, x + Pi.single i 1) = if i = 0 then 0 else 1) :
    ∃ g : ℚ[X]⟦X⟧,
      (∀ (L : Type*) [Field L] [CharZero L] (s : ℕ) (P : MvPolynomial (Fin s) L[X]⟦X⟧), P ≠ 0 →
        (∃ D, ∀ e n, (coeff n (P.coeff e)).natDegree ≤ D) →
        MvPolynomial.aeval (fun j : Fin s ↦
          (fun f : L[X]⟦X⟧ ↦ X * derivative (R := L[X]) f)^[(j : ℕ)]
            (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)) P ≠ 0 ∧
        MvPolynomial.aeval (fun j : Fin s ↦ (derivative (R := L[X]))^[(j : ℕ)]
          (PowerSeries.map (Polynomial.mapRingHom (algebraMap ℚ L)) g)) P ≠ 0) ∧
      ∀ e : Fin 2 →₀ ℕ, Tendsto (fun n : ℕ ↦ MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst
        (((∑ f : ((Λ (n + 1) : Finset (Fin (r + 1) → ℤ))) → Bool with
            ∀ b ∈ 𝔅 (n + 1), f b = false,
          ∏ j, MvPolynomial.X j ^ (#{e ∈ (𝔾 (n + 1)).edgeFinset |
            ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = j} / 2) : MvPolynomial (Fin 2) ℂ) :
              MvPowerSeries (Fin 2) ℂ) - 1)) / ((n + 1 : ℕ) : ℂ) ^ (r + 1)) atTop
        (𝓝 (((coeff (e 1) g).coeff (e 0) : ℚ) : ℂ)) := by
  obtain ⟨c, g, hc, hg, -, -, -, hext⟩ := exists_differentiallyTranscendental_transverse
    (ι := Fin r) (by simpa using hr)
  refine ⟨g, hext, fun e ↦ (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  set N := ⌈((e 1 : ℝ) / r) ^ ((r : ℝ) / (r - 1))⌉₊ with hNdef
  have hN : ((e 1 : ℝ) / r) ^ ((r : ℝ) / (r - 1)) ≤ N := Nat.le_ceil _
  have hgN := hg (e 1) N (by simpa only [Fintype.card_fin] using hN)
  set k : ℕ → ℕ := fun n ↦ 2 * n + 2 * N + n ^ (r + 1) with hk
  have hk1 (n : ℕ) : 2 * (n + 1) < k n + 3 := by simp only [hk]; lia
  have hcard (n : ℕ) : #(Λ n : Finset (Fin (r + 1) → ℤ)) < k n + 3 := by
    simp only [Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast, prod_const,
      card_univ, Fintype.card_fin, hk]
    lia
  set F : ℕ → (ℚ[X][X])⟦X⟧ := fun n ↦ ∑ T : Finset ((Λ n : Finset (Fin (r + 1) → ℤ))), monomial #T
    (𝔴[k n, T.image fun v ↦ ∑ i, v.val i • (e[k n]) (finSuccEquiv r i)]) with hF
  have hF0 (n : ℕ) : constantCoeff (F n) = 1 := by
    rw [hF, constantCoeff_sum_monomial_card]
    simp
  choose G hGF using fun n ↦ exists_mul_eq_X_mul_derivative (hF0 n)
  set t : ℕ → ℕ → ℚ := fun m n ↦ ((coeff m (G n)).coeff (e 1)).coeff (e 0) with ht
  have hlim : Tendsto (fun n : ℕ ↦ ∑ m ∈ Icc 1 N, (m : ℂ)⁻¹ *
      (((t m n : ℝ) / (n : ℝ) ^ (r + 1) : ℝ) : ℂ) *
        ((((n : ℝ) / (n + 2)) ^ (r + 1) : ℝ) : ℂ)) atTop
      (𝓝 (∑ m ∈ Icc 1 N, (m : ℂ)⁻¹ *
        (((((c m).coeff (e 1)).coeff (e 0) : ℚ) : ℝ) : ℂ) * ((1 ^ (r + 1) : ℝ) : ℂ))) := by
    refine tendsto_finsetSum _ fun m hm ↦ ?_
    have hm1 := (mem_Icc.1 hm).1
    refine (((Complex.continuous_ofReal.tendsto _).comp (tendsto_coeff_box_logDeriv hr hm1
      (hc m hm1) hk1 hcard (fun _ ↦ rfl) hF0 hGF (e 0) (e 1))).const_mul _).mul
        ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_natCast_div_add_atTop 2).pow _))
  have hval : (((coeff (e 1) g).coeff (e 0) : ℚ) : ℂ) = ∑ m ∈ Icc 1 N, (m : ℂ)⁻¹ *
      (((((c m).coeff (e 1)).coeff (e 0) : ℚ) : ℝ) : ℂ) * ((1 ^ (r + 1) : ℝ) : ℂ) := by
    rw [hgN, Polynomial.finsetSum_coeff, Rat.cast_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    simp [Polynomial.coeff_C_mul]
  rw [hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := coeff_log_box hr (hk1 n) (hcard n) hC e hN (F := F n) rfl (hF0 n) (hGF n)
  rw [show n + 1 + 1 = n + 2 from rfl, h, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  push_cast at hn2 ⊢
  simp only [ht, div_pow]
  field_simp

/-- **Corollaries 3.2 and 3.3 of Li, Li, Qi and Sun.** Let `g ∈ ℚ[Q]⟦V⟧` be the formal free energy
per site of the boxes, and `F ∈ L⟦V⟧` its value at a transcendental `Q = y` in a field `L`. Then
`F` and all its iterates under `V d/dV` (the reduced pressure and the transverse response), and
every nonzero `G` with `G' = G F'` (the partition function per site `exp F`), are differentially
transcendental over `L[V]`. Taking `L = ℂ(Q)` and `y = Q` gives Corollary 3.2; numbers
`y` give Corollary 3.3. -/
theorem exists_differentiallyTranscendental_log_box_transverse (hr : 2 ≤ r)
    {C : Sym2 (Fin (r + 1) → ℤ) → Fin 2}
    (hC : ∀ x i, C s(x, x + Pi.single i 1) = if i = 0 then 0 else 1) :
    ∃ g : ℚ[X]⟦X⟧,
      (∀ (L : Type*) [Field L] [CharZero L] (y : L), Transcendental ℚ y →
        ∀ F : L⟦X⟧, F = PowerSeries.map (Polynomial.aeval (R := ℚ) y).toRingHom g →
          (∀ k r, AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(derivative (R := L)))^[j]
            ((fun f : L⟦X⟧ ↦ X * derivative (R := L) f)^[k] F)) ∧
          ∀ G : L⟦X⟧, G ≠ 0 → derivative (R := L) G = G * derivative (R := L) F →
            ∀ r, AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(derivative (R := L)))^[j] G) ∧
      ∀ e : Fin 2 →₀ ℕ, Tendsto (fun n : ℕ ↦ MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst
        (((∑ f : ((Λ (n + 1) : Finset (Fin (r + 1) → ℤ))) → Bool with
            ∀ b ∈ 𝔅 (n + 1), f b = false,
          ∏ j, MvPolynomial.X j ^ (#{e ∈ (𝔾 (n + 1)).edgeFinset |
            ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = j} / 2) : MvPolynomial (Fin 2) ℂ) :
              MvPowerSeries (Fin 2) ℂ) - 1)) / ((n + 1 : ℕ) : ℂ) ^ (r + 1)) atTop
        (𝓝 (((coeff (e 1) g).coeff (e 0) : ℚ) : ℂ)) := by
  obtain ⟨g, hrel, hlim⟩ := exists_tendsto_coeff_log_box_transverse hr hC
  refine ⟨g, fun L _ _ y hy F hF ↦ ?_, hlim⟩
  have hg (r : ℕ) : AlgebraicIndependent ℚ[X][X] fun j : Fin r ↦
      (⇑(derivative (R := ℚ[X])))^[j] g :=
    PowerSeries.algebraicIndependent_iterate_derivative_of_forall_aeval_ne_zero fun P hP hb ↦ by
      simpa only [Algebra.algebraMap_self, Polynomial.mapRingHom_id, PowerSeries.map_id,
        id_eq] using (hrel ℚ r P hP hb).2
  have hF0 (r : ℕ) : AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(derivative (R := L)))^[j] F :=
    hF ▸ PowerSeries.algebraicIndependent_iterate_derivative_map (hg r)
      (transcendental_iff_injective.1 hy)
  refine ⟨fun k ↦ ?_, fun G hG0 hG r ↦ ?_⟩
  · induction k with
    | zero => exact hF0
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply']
      refine PowerSeries.algebraicIndependent_iterate_derivative_X_mul_derivative ?_
      have := (ih (r + 1)).comp (Fin.succ (n := r)) (Fin.succ_injective r)
      simpa only [Function.comp_def, Fin.val_succ] using this
  · refine PowerSeries.algebraicIndependent_iterate_derivative_of_isAlgebraic_derivative (m := 2)
      ?_ hF0 r
    set C := Algebra.adjoin L[X] (Set.range fun j : Fin 2 ↦ (⇑(derivative (R := L)))^[j] G)
    have h0 : G ∈ C := Algebra.subset_adjoin ⟨0, rfl⟩
    have h1 : derivative (R := L) G ∈ C := Algebra.subset_adjoin ⟨1, rfl⟩
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero hG0) (isAlgebraic_algebraMap (⟨G, h0⟩ : C))
      (hG ▸ isAlgebraic_algebraMap (⟨_, h1⟩ : C))

end Ising

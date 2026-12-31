/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity
import LeanMachineLearning.ForMathlib.Probability.Kernel.DensityRepresentation
import LeanMachineLearning.ForMathlib.Probability.ReplicaSeries
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.BolthausenSznitman
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PathLabel
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafPermutation

/-!
# A change of density on the leaves of a Ruelle cascade with marks

The vertices of a Ruelle cascade carry marks in a space `X`, which are generated from the root: the
mark of a child is `F p x t`, where `x` is the family of the marks on the path to its parent and `t`
is an independent label of law `τ p`. So the transition function from the marks on a path to the
mark of a child is `x ↦ (τ p).map (F p x)`. Every transition function to a standard Borel space has
this form.

Multiply the weight of every leaf by a function `Y r` of the marks on the path to the leaf, and
normalize. Let the functions `Y p` satisfy the Parisi recursion
`Y p x ^ ζ p = ∫ Y (p + 1) (x, F p x t) ^ ζ p dτ p(t)`. Then, up to a random permutation of the
leaves that preserves the tree, the weights keep their law, they are independent of the marks, and
the marks are generated with the new transition functions, which have the density
`(Y (p + 1) (x, ·) / Y p x) ^ ζ p`.

The new transition functions are given as images of laws `τ' p` under functions `F' p x`, and this
relation between `Y`, `F` and `F'` is the hypothesis `hτ`. It contains the recursion, because the
new transition functions have total mass one. `SpinGlasses.exists_measurable_transition_density`
gives such functions `F'` in a standard Borel space, for the uniform law on `[0, 1]`.

## Main results

* `SpinGlasses.exists_perm_identDistrib_cascade_densityWeight`: the joint law of the weights and the
  marks (Theorem 4.4).
* `SpinGlasses.integral_cascade_densityWeight`: the averages over finitely many replicas of
  functions of the overlaps and of the marks.
* `SpinGlasses.tsum_prod_cascadeWeight_mul_div_pow_eq`: these averages as a quotient of averages for
  the weights of the cascade.
* `SpinGlasses.integral_cascade_densityWeight_pi`: the averages for finitely many independent
  families of marks, with a product of functions of the single families as density. The new families
  of marks are again independent, and each of them has its own new transition functions.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.4,
  Eqs. (4.38)–(4.55).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Fin Function
open scoped ENNReal

namespace SpinGlasses
variable {Ω T S X : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  [MeasurableSpace X] {P : Measure Ω} (r : ℕ) {ζ : ℕ → ℝ} {τ : ℕ → Measure T}
  [∀ p, IsProbabilityMeasure (τ p)] {τ' : ℕ → Measure S} [∀ p, IsProbabilityMeasure (τ' p)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

/-- The weight of the leaf `α`, multiplied by the function `Y` of the marks on the path to `α`,
divided by the sum of these products over all leaves. -/
scoped notation "densityWeight(" r ", " Y ", " u ", " z "; " α ")" => ENNReal.toReal
  ((∏ i : Fin r, leafLabel u α i) * Y (z α) / ∑' β : Fin r → ℕ, (∏ i, leafLabel u β i) * Y (z β))

omit [MeasurableSpace X] in
/-- **A telescoping product along a path.** The product of the ratios of the values of `Y` at the
initial segments of length `i + 1` and `i` is the ratio of the values at `x` and at the empty
family. -/
theorem prod_div_take_eq {Y : (p : ℕ) → (Fin p → X) → ℝ≥0∞} (hY0 : ∀ p ≤ r, ∀ x, Y p x ≠ 0)
    (hYt : ∀ p ≤ r, ∀ x, Y p x ≠ ∞) (x : Fin r → X) :
    ∏ i : Fin r, Y (i + 1) (Fin.snoc (Fin.take i i.isLt.le x) (x i)) /
        Y i (Fin.take i i.isLt.le x) =
      Y r x / Y 0 Fin.elim0 := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero, Subsingleton.elim x Fin.elim0,
      ENNReal.div_self (hY0 0 le_rfl _) (hYt 0 le_rfl _)]
  | succ r ih =>
    obtain ⟨y, m, rfl⟩ : ∃ y m, x = Fin.snoc y m := ⟨_, _, (Fin.snoc_init_self x).symm⟩
    have h (k : ℕ) (hk : k ≤ r) : Fin.take k (hk.trans r.le_succ)
        (Fin.snoc y m : Fin (r + 1) → X) = Fin.take k hk y := by
      rw [← Fin.take_init k hk, Fin.init_snoc]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
    rw [h r le_rfl, Finset.prod_congr rfl fun i _ => by rw [h i i.isLt.le],
      ih (fun p hp => hY0 p (by omega)) fun p hp => hYt p (by omega), Fin.take_eq_self]
    exact (mul_comm _ _).trans
      (ENNReal.div_mul_div_cancel (hY0 r (by omega) _) (hYt r (by omega) _))

section WeightQuotient

/-- The weights with a density, in terms of the normalized weights of the cascade. -/
theorem densityWeight_eq_div {X : Type*} {r : ℕ} {v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (h0 : ∑' α : Fin r → ℕ, ∏ i, leafLabel v α i ≠ 0)
    (ht : ∑' α : Fin r → ℕ, ∏ i, leafLabel v α i ≠ ∞) {Y : X → ℝ≥0∞} (hY : ∀ x, Y x ≠ ∞)
    (z : (Fin r → ℕ) → X) (α : Fin r → ℕ) :
    densityWeight(r, Y, v, z; α) = cascadeWeight(r, v; α) * (Y (z α)).toReal /
      ∑' β, cascadeWeight(r, v; β) * (Y (z β)).toReal := by
  have hne (β : Fin r → ℕ) : (∏ i, leafLabel v β i) / (∑' β : Fin r → ℕ, ∏ i, leafLabel v β i) *
      Y (z β) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.div_ne_top
        (ne_top_of_le_ne_top ht (le_tsum (fun β : Fin r → ℕ => ∏ i, leafLabel v β i) β)) h0) (hY _)
  simp only [← ENNReal.toReal_mul]
  rw [← ENNReal.tsum_toReal_eq hne, ← ENNReal.toReal_div]
  simp only [div_eq_mul_inv (∏ i, leafLabel v _ i), mul_right_comm _ _ (Y _)]
  rw [ENNReal.tsum_mul_right, ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 ht)
    (ENNReal.inv_ne_top.2 h0)]

/-- **Averages over replicas with a density, as a quotient.** -/
theorem tsum_prod_cascadeWeight_mul_div_pow_eq {K : Type*} [Fintype K] {r : ℕ}
    {v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (h0 : ∑' α : Fin r → ℕ, ∏ i, leafLabel v α i ≠ 0)
    (ht : ∑' α : Fin r → ℕ, ∏ i, leafLabel v α i ≠ ∞) {E : (Fin r → ℕ) → ℝ} (hE : ∀ α, 0 ≤ E α)
    (Φ : (K → Fin r → ℕ) → ℝ) :
    (∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, v; σ k) * E (σ k)) * Φ σ) /
        (∑' α, cascadeWeight(r, v; α) * E α) ^ Fintype.card K =
      ∑' σ : K → Fin r → ℕ, (∏ k, densityWeight(r, ENNReal.ofReal, v, E; σ k)) * Φ σ := by
  have h (α : Fin r → ℕ) := densityWeight_eq_div h0 ht (Y := ENNReal.ofReal)
    (fun _ => ENNReal.ofReal_ne_top) E α
  simp only [ENNReal.toReal_ofReal (hE _)] at h
  simp only [h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_mul_eq_mul_div,
    tsum_div_const]

end WeightQuotient

section Density

variable (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  {F : (p : ℕ) → (Fin p → X) → T → X} (hF : ∀ p, Measurable (uncurry (F p)))
  {F' : (p : ℕ) → (Fin p → X) → S → X} (hF' : ∀ p, Measurable (uncurry (F' p)))
  {Y : (p : ℕ) → (Fin p → X) → ℝ≥0∞} (hY : ∀ p, Measurable (Y p))
  (hY0 : ∀ p ≤ r, ∀ x, Y p x ≠ 0) (hYt : ∀ p ≤ r, ∀ x, Y p x ≠ ∞)
  (hτ : ∀ p < r, ∀ x, ((τ p).withDensity fun t =>
    (Y (p + 1) (Fin.snoc x (F p x t)) / Y p x) ^ ζ p).map (F p x) = (τ' p).map (F' p x))
  (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P)

include hζ0 hζ1 hF hF' hY hY0 hYt hτ h

/-- **A change of density on the leaves changes only the law of the marks** (Panchenko,
Theorem 4.4). Multiply the weights of the leaves by `Y r` of the marks on the path, and normalize.
There is a random permutation `π` of the leaves that preserves the number of common vertices of two
leaves, such that the new weights and the marks on the paths to the leaves `π α` have, jointly for
all the leaves `α`, the law of the normalized weights of the cascade and of independent marks that
are generated with the new transition functions. -/
theorem exists_perm_identDistrib_cascade_densityWeight :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), AEMeasurable (fun ω α => π ω α) P ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α => (densityWeight(r, Y r, u ω, pathMark(F, η ω); π ω α),
          pathMark(F, η ω) (π ω α)))
        (fun z α => (cascadeWeight(r, z.1; α), pathMark(F', z.2) α)) P
        (cascadeLaw(ζ).prod labelLaw(τ')) := by
  have hsnoc : ∀ p, Measurable fun q : (Fin p → X) × T => (Fin.snoc q.1 (F p q.1 q.2) :
      Fin (p + 1) → X) := fun p => measurable_fin_snoc_pair.comp (measurable_fst.prodMk (hF p))
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_cascade_pathMark r hζ0 hζ1
    (W := fun p x t => Y (p + 1) (Fin.snoc x (F p x t)) / Y p x)
    (fun p => ((hY (p + 1)).comp (hsnoc p)).div ((hY p).comp measurable_fst))
    (fun p hp x => .of_forall fun t => ENNReal.div_pos (hY0 (p + 1) hp _) (hYt p hp.le x))
    hF hF' hτ h
  have hN : Measurable fun (x : (Fin r → ℕ) → Fin r → ℝ≥0∞ × X) α =>
      (((∏ i, (x α i).1) / ∑' β, ∏ i, (x β i).1).toReal, fun i => (x α i).2) := by fun_prop
  refine ⟨π, hπm, hπo, ?_⟩
  convert hπ.comp hN using 1
  swap
  · rfl
  funext ω α
  have hp : ∀ α, ∏ i : Fin r, leafLabel (u ω) α i *
      (Y (i + 1) (Fin.snoc (fun j => pathMark(F, η ω) α (Fin.castLE i.isLt.le j))
        (F i (fun j => pathMark(F, η ω) α (Fin.castLE i.isLt.le j)) (leafLabel (η ω) α i))) /
          Y i fun j => pathMark(F, η ω) α (Fin.castLE i.isLt.le j)) =
      (∏ i, leafLabel (u ω) α i) * Y r (pathMark(F, η ω) α) * (Y 0 Fin.elim0)⁻¹ := fun α => by
    rw [Finset.prod_mul_distrib, mul_assoc, ← div_eq_mul_inv, ← prod_div_take_eq r hY0 hYt]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [pathLabel_apply _ _ α i]
    rfl
  simp only [Function.comp_apply, Prod.mk.injEq, and_true, hp]
  rw [(π ω).tsum_eq fun α => (∏ i, leafLabel (u ω) α i) * Y r (pathMark(F, η ω) α) *
    (Y 0 Fin.elim0)⁻¹, ENNReal.tsum_mul_right, ENNReal.mul_div_mul_right _ _
      (ENNReal.inv_ne_zero.2 (hYt 0 r.zero_le _)) (ENNReal.inv_ne_top.2 (hY0 0 r.zero_le _))]

/-- **Averages over replicas after a change of density.** Let `H` be a function of the numbers of
common vertices of finitely many replicas and of the marks on the paths to the replicas. Suppose
that the first moments of `H` for the marks with the new transition functions are bounded, uniformly
in the choice of the leaves. Then the average of `H` for the weights with the density `Y r` has the
same expectation as the average for the weights of the cascade and independent marks with the new
transition functions. -/
theorem integral_cascade_densityWeight {K : Type*} [Fintype K]
    {H : (K → K → Fin (r + 1)) → (K → Fin r → X) → ℝ} (hH : ∀ Q, Measurable (H Q)) {C : ℝ≥0∞}
    (hCt : C ≠ ∞) (hC : ∀ α : K → Fin r → ℕ, ∫⁻ s, ‖H (fun k l => prefixOverlap (α k) (α l))
      fun k => pathMark(F', s) (α k)‖ₑ ∂labelLaw(τ') ≤ C) :
    (∀ᵐ ω ∂P, Summable fun σ : K → Fin r → ℕ =>
      (∏ k, densityWeight(r, Y r, u ω, pathMark(F, η ω); σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l)) fun k => pathMark(F, η ω) (σ k)) ∧
    Integrable (fun ω => ∑' σ : K → Fin r → ℕ,
      (∏ k, densityWeight(r, Y r, u ω, pathMark(F, η ω); σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l)) fun k => pathMark(F, η ω) (σ k)) P ∧
    ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, densityWeight(r, Y r, u ω, pathMark(F, η ω); σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l)) (fun k => pathMark(F, η ω) (σ k)) ∂P =
      ∫ z, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, z.1; σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l)) (fun k => pathMark(F', z.2) (σ k))
          ∂cascadeLaw(ζ).prod labelLaw(τ') := by
  obtain ⟨π, -, hπo, hπ⟩ := exists_perm_identDistrib_cascade_densityWeight r hζ0 hζ1 hF hF' hY hY0
    hYt hτ h
  have hw : Measurable fun (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) (α : Fin r → ℕ) =>
      cascadeWeight(r, v; α) := by fun_prop
  have hl : Measurable fun (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → S) (α : Fin r → ℕ) =>
      pathMark(F', v) α := measurable_pi_iff.2 fun α => measurable_pathMark hF' α
  have hid : HasLaw (fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → S) =>
      (z.1, z.2)) (cascadeLaw(ζ).prod labelLaw(τ')) (cascadeLaw(ζ).prod labelLaw(τ')) := HasLaw.id
  have hind := hid.fst_snd_indepFun_of_prod.2.2.comp hw hl
  have key := integral_tsum_prod_mul_of_perm (κ := fun α β : Fin r → ℕ => prefixOverlap α β)
    (V := fun ω α => densityWeight(r, Y r, u ω, pathMark(F, η ω); α))
    (y := fun ω α => pathMark(F, η ω) α) hπo hπ hH hind
    (.of_forall fun z => tsum_enorm_toReal_div_tsum_le_one _) hCt fun α => ?_
  · exact ⟨key.1, key.2.1, key.2.2.1⟩
  · exact (measurePreserving_snd.lintegral_comp (f := fun s => ‖H (fun k l =>
      prefixOverlap (α k) (α l)) fun k => pathMark(F', s) (α k)‖ₑ) ((hH _).comp
        (measurable_pi_iff.2 fun k => measurable_pathMark hF' (α k))).eNorm).trans_le (hC α)

end Density

/-- **The new transition functions exist.** Let `X` be a standard Borel space, and let the functions
`Y p` satisfy the recursion `Y p x ^ ζ p = ∫ Y (p + 1) (x, F p x t) ^ ζ p dτ p(t)`. The transition
functions with the density `(Y (p + 1) (x, ·) / Y p x) ^ ζ p` are the images of the uniform law on
`[0, 1]` under measurable functions `F' p`. If `F` and `Y` depend on a parameter `a` in a measurable
way, so does `F'`. -/
theorem exists_measurable_transition_density {A : Type*} [MeasurableSpace A] [StandardBorelSpace X]
    [Nonempty X] (hζ0 : ∀ p < r, 0 < ζ p) {F : (p : ℕ) → A → (Fin p → X) → T → X}
    (hF : ∀ p, Measurable fun q : A × (Fin p → X) × T => F p q.1 q.2.1 q.2.2)
    {Y : (p : ℕ) → A → (Fin p → X) → ℝ≥0∞} (hY : ∀ p, Measurable (uncurry (Y p)))
    (hY0 : ∀ p ≤ r, ∀ a x, Y p a x ≠ 0) (hYt : ∀ p ≤ r, ∀ a x, Y p a x ≠ ∞)
    (hrec : ∀ p < r, ∀ a x,
      ∫⁻ t, Y (p + 1) a (Fin.snoc x (F p a x t)) ^ ζ p ∂τ p = Y p a x ^ ζ p) :
    ∃ F' : (p : ℕ) → A → (Fin p → X) → unitInterval → X,
      (∀ p, Measurable fun q : A × (Fin p → X) × unitInterval => F' p q.1 q.2.1 q.2.2) ∧
      ∀ p < r, ∀ a x, ((τ p).withDensity fun t =>
        (Y (p + 1) a (Fin.snoc x (F p a x t)) / Y p a x) ^ ζ p).map (F p a x) =
          (volume : Measure unitInterval).map (F' p a x) := by
  have key : ∀ p, ∃ F' : A → (Fin p → X) → unitInterval → X,
      (Measurable fun q : A × (Fin p → X) × unitInterval => F' q.1 q.2.1 q.2.2) ∧
      (p < r → ∀ a x, ((τ p).withDensity fun t =>
        (Y (p + 1) a (Fin.snoc x (F p a x t)) / Y p a x) ^ ζ p).map (F p a x) =
          (volume : Measure unitInterval).map (F' a x)) := by
    intro p
    by_cases hp : p < r
    · have hF1 : Measurable fun q : (A × (Fin p → X)) × T => F p q.1.1 q.1.2 q.2 :=
        (hF p).comp MeasurableEquiv.prodAssoc.measurable
      have hs : Measurable fun q : (A × (Fin p → X)) × T =>
          Y (p + 1) q.1.1 (Fin.snoc q.1.2 (F p q.1.1 q.1.2 q.2)) :=
        (hY (p + 1)).comp (measurable_fst.fst.prodMk
          ((measurable_fin_snoc_pair (α := fun _ => X)).comp (measurable_fst.snd.prodMk hF1)))
      have h1 : ∀ b : A × (Fin p → X), ∫⁻ t, (Y (p + 1) b.1 (Fin.snoc b.2 (F p b.1 b.2 t)) /
          Y p b.1 b.2) ^ ζ p ∂τ p = 1 := fun b => by
        have h0 := hY0 p hp.le b.1 b.2
        have ht := hYt p hp.le b.1 b.2
        have hs' : Measurable fun t => Y (p + 1) b.1 (Fin.snoc b.2 (F p b.1 b.2 t)) ^ ζ p :=
          (hs.comp (measurable_prodMk_left (x := b))).pow_const _
        simp only [ENNReal.div_rpow_of_nonneg _ _ (hζ0 p hp).le]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ hs', hrec p hp b.1 b.2, ENNReal.mul_inv_cancel]
        · simp [ENNReal.rpow_eq_zero_iff, h0, ht]
        · simp [ENNReal.rpow_eq_top_iff, h0, ht]
      obtain ⟨F', hF', h⟩ := exists_measurable_map_withDensity_eq (τ := τ p)
        (W := fun (b : A × (Fin p → X)) t =>
          (Y (p + 1) b.1 (Fin.snoc b.2 (F p b.1 b.2 t)) / Y p b.1 b.2) ^ ζ p)
        (F := fun b t => F p b.1 b.2 t) ((hs.div ((hY p).comp measurable_fst)).pow_const _) h1 hF1
      exact ⟨fun a x => F' (a, x), hF'.comp MeasurableEquiv.prodAssoc.symm.measurable,
        fun _ a x => h (a, x)⟩
    · exact ⟨fun _ _ _ => Classical.arbitrary X, measurable_const, fun h => absurd h hp⟩
  choose F' hF' h using key
  exact ⟨F', hF', h⟩

section Copies

variable {ι : Type*} [Fintype ι] (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  {F : ι → (p : ℕ) → (Fin p → X) → T → X} (hF : ∀ i p, Measurable (uncurry (F i p)))
  {F' : ι → (p : ℕ) → (Fin p → X) → S → X} (hF' : ∀ i p, Measurable (uncurry (F' i p)))
  {Y : ι → (p : ℕ) → (Fin p → X) → ℝ≥0∞} (hY : ∀ i p, Measurable (Y i p))
  (hY0 : ∀ i, ∀ p ≤ r, ∀ x, Y i p x ≠ 0) (hYt : ∀ i, ∀ p ≤ r, ∀ x, Y i p x ≠ ∞)
  (hτ : ∀ i, ∀ p < r, ∀ x, ((τ p).withDensity fun t =>
    (Y i (p + 1) (Fin.snoc x (F i p x t)) / Y i p x) ^ ζ p).map (F i p x) = (τ' p).map (F' i p x))
  {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → T}
  (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod
    labelLaw(fun p => Measure.pi fun _ : ι => τ p)) P)

include hζ0 hζ1 hF hF' hY hY0 hYt hτ h

/-- **Averages over replicas for independent families of marks.** Let `ι` be a finite set, let the
labels be families indexed by `ι` of independent elements, and let the mark `i` of a vertex be
generated with the functions `F i p` from the marks `i` above it and from the label `i`. Multiply
the weights by the product over `i` of the functions `Y i r`. Then each family of marks gets its own
new transition functions, which do not depend on the other families. -/
theorem integral_cascade_densityWeight_pi {K : Type*} [Fintype K]
    {H : (K → K → Fin (r + 1)) → (K → ι → Fin r → X) → ℝ} (hH : ∀ Q, Measurable (H Q)) {C : ℝ≥0∞}
    (hCt : C ≠ ∞) (hC : ∀ α : K → Fin r → ℕ, ∫⁻ s, ‖H (fun k l => prefixOverlap (α k) (α l))
      fun k i => pathMark((F' i), fun v n => s v n i) (α k)‖ₑ
        ∂labelLaw(fun p => Measure.pi fun _ : ι => τ' p) ≤ C) :
    (∀ᵐ ω ∂P, Summable fun σ : K → Fin r → ℕ =>
      (∏ k, densityWeight(r, fun x => ∏ i, Y i r (x i), u ω,
        fun α i => pathMark((F i), fun v n => η ω v n i) α; σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l))
          fun k i => pathMark((F i), fun v n => η ω v n i) (σ k)) ∧
    Integrable (fun ω => ∑' σ : K → Fin r → ℕ,
      (∏ k, densityWeight(r, fun x => ∏ i, Y i r (x i), u ω,
        fun α i => pathMark((F i), fun v n => η ω v n i) α; σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l))
          fun k i => pathMark((F i), fun v n => η ω v n i) (σ k)) P ∧
    ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, densityWeight(r, fun x => ∏ i, Y i r (x i), u ω,
        fun α i => pathMark((F i), fun v n => η ω v n i) α; σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l))
          (fun k i => pathMark((F i), fun v n => η ω v n i) (σ k)) ∂P =
      ∫ z, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, z.1; σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l))
          (fun k i => pathMark((F' i), fun v n => z.2 v n i) (σ k))
            ∂cascadeLaw(ζ).prod labelLaw(fun p => Measure.pi fun _ : ι => τ' p) := by
  -- the families of the marks as marks with values in `ι → X`
  let G : (p : ℕ) → (Fin p → ι → X) → (ι → T) → ι → X := fun p x t i => F i p (fun j => x j i) (t i)
  let G' : (p : ℕ) → (Fin p → ι → X) → (ι → S) → ι → X := fun p x t i =>
    F' i p (fun j => x j i) (t i)
  have hG : ∀ p, Measurable (uncurry (G p)) := fun p => measurable_pi_iff.2 fun i =>
    (hF i p).comp (f := fun q : (Fin p → ι → X) × (ι → T) => (fun j => q.1 j i, q.2 i))
      (by fun_prop)
  have hG' : ∀ p, Measurable (uncurry (G' p)) := fun p => measurable_pi_iff.2 fun i =>
    (hF' i p).comp (f := fun q : (Fin p → ι → X) × (ι → S) => (fun j => q.1 j i, q.2 i))
      (by fun_prop)
  have e (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → T) (α : Fin r → ℕ) (i : ι) :
      pathMark((F i), fun v' n => v v' n i) α = fun j => pathMark(G, v) α j i :=
    (pathLabel_comp (fun y : ι → X => y i) (fun (d : ℕ → ι → T) n => d n i)
      (fun _ _ _ _ => rfl) v r α).symm
  have e' (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → S) (α : Fin r → ℕ) (i : ι) :
      pathMark((F' i), fun v' n => v v' n i) α = fun j => pathMark(G', v) α j i :=
    (pathLabel_comp (fun y : ι → X => y i) (fun (d : ℕ → ι → S) n => d n i)
      (fun _ _ _ _ => rfl) v r α).symm
  have hdiv : ∀ p < r, ∀ (x : Fin p → ι → X) (t : ι → T),
      (∏ i, Y i (p + 1) fun j => (Fin.snoc x (G p x t) : Fin (p + 1) → ι → X) j i) /
        ∏ i, Y i p (fun j => x j i) = ∏ i, Y i (p + 1) (Fin.snoc (fun j => x j i)
          (F i p (fun j => x j i) (t i))) / Y i p fun j => x j i := fun p hp x t => by
    have hs : ∀ i, (fun j => (Fin.snoc x (G p x t) : Fin (p + 1) → ι → X) j i) =
        Fin.snoc (fun j => x j i) (F i p (fun j => x j i) (t i)) := fun i =>
      Fin.comp_snoc (fun y : ι → X => y i) x (G p x t)
    simp only [hs]
    exact (ENNReal.prod_div_distrib_of_ne_zero fun i _ => hY0 i p hp.le _).symm
  have hsnoc : ∀ i p (x : Fin p → X), Measurable fun t => (Fin.snoc x (F i p x t) :
      Fin (p + 1) → X) := fun i p x => (measurable_fin_snoc_pair (α := fun _ => X)).comp
        (measurable_const.prodMk (hF i p).of_uncurry_left)
  simp only [e, e'] at hC ⊢
  exact integral_cascade_densityWeight r hζ0 hζ1 hG hG'
    (Y := fun p x => ∏ i, Y i p fun j => x j i)
    (fun p => Finset.measurable_prod _ fun i _ => (hY i p).comp (by fun_prop))
    (fun p hp x => Finset.prod_ne_zero_iff.2 fun i _ => hY0 i p hp _)
    (fun p hp x => ENNReal.prod_ne_top fun i _ => hYt i p hp _)
    (fun p hp x => by
      simp only [hdiv p hp]
      exact Measure.map_pi_withDensity_prod_rpow (hζ0 p hp).le
        (a := fun i t => Y i (p + 1) (Fin.snoc (fun j => x j i) (F i p (fun j => x j i) t)) /
          Y i p fun j => x j i) (fun i => ((hY i (p + 1)).comp (hsnoc i p _)).div_const _)
        (fun i => (hF i p).of_uncurry_left) (fun i => (hF' i p).of_uncurry_left)
        fun i => hτ i p hp _) h
    (H := fun Q y => H Q fun k i j => y k j i) (fun Q => (hH Q).comp (by fun_prop)) hCt hC

end Copies

end SpinGlasses

/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.FiberSquares
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.ParisiRecursion
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass

/-!
# The overlap of two leaves of a tilted Ruelle cascade

Multiply the weights `w α` of a Ruelle cascade by a function `Y r` of the labels on the path to the
leaf `α`. For the functions `Y l` of the Parisi recursion, the pair of the total mass and of the sum
of the squared masses of the subtrees of level `k` has the law of the same pair for the weights
`w α`, multiplied by `Y 0` and `(Y 0) ^ 2`. So the probability that two independent leaves have at
least `k` common ancestors is the same for the tilted weights and for `w α`.

## Main results

* `SpinGlasses.tsum_cascade_block_sq_succ`: the squared masses, split over the children of the root.
* `SpinGlasses.identDistrib_tsum_cascade_mul_pair_prod`: the equality in law of the pairs.
* `SpinGlasses.integral_tilted_cascade_overlap_ge`: the probability of a common ancestor.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpinGlasses

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {r : ℕ} {ζ : ℕ → ℝ}
  {τ : ℕ → Measure T} [∀ p, IsProbabilityMeasure (τ p)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

/-- `cascadeSample[T]`: weights and labels (with values in `T`) at the vertices of the tree. -/
local notation "cascadeSample[" T "]" =>
  ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)

omit [MeasurableSpace T] in
/-- The sum of squared level-`k` block weights of a cascade splits over the children of the root
as `∑' n, u_0(n)^2 * (block sum in subtree n)` when `k ≥ 1`. -/
theorem tsum_cascade_block_sq_succ {r k : ℕ} (hk : k ≤ r)
    (u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞)
    (η : (Σ p : ℕ, Fin p → ℕ) → ℕ → T)
    (F : (Fin (r + 1) → T) → ℝ≥0∞) :
    ∑' x : Fin (k + 1) → ℕ,
        (∑' α : Fin (r + 1) → ℕ, if Fin.take (k + 1) (Nat.succ_le_succ hk) α = x then
          (∏ i : Fin (r + 1), leafLabel u α i) * F (leafLabel η α) else 0) ^ 2 =
      ∑' n : ℕ, u ⟨0, Fin.elim0⟩ n ^ 2 *
        ∑' y : Fin k → ℕ,
          (∑' β : Fin r → ℕ, if Fin.take k hk β = y then
            (∏ i : Fin r, leafLabel (fun v => u ⟨v.1 + 1, Fin.cons n v.2⟩) β i) *
              F (Fin.cons (η ⟨0, Fin.elim0⟩ n)
                (leafLabel (fun v => η ⟨v.1 + 1, Fin.cons n v.2⟩) β)) else 0) ^ 2 := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).tsum_eq, tsum_prod']
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [← mul_pow]
  congr 1
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => ℕ).tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
  have hcons_eq : ∀ (m : ℕ) (β : Fin r → ℕ),
      (Fin.take (k + 1) (Nat.succ_le_succ hk) (Fin.cons (α := fun _ => ℕ) m β) =
        Fin.cons (α := fun _ => ℕ) n y) ↔
        (m = n ∧ Fin.take k hk β = y) := fun m β => by
    constructor
    · intro h
      refine ⟨by simpa [Fin.take, Fin.castLE_zero] using congrFun h 0, ?_⟩
      funext i
      simpa [Fin.take, Fin.castLE_succ] using congrFun h i.succ
    · rintro ⟨rfl, rfl⟩
      funext i
      cases i using Fin.cases with
      | zero => simp [Fin.take, Fin.castLE_zero]
      | succ i => simp [Fin.take, Fin.castLE_succ]
  rw [tsum_eq_single n]
  · refine tsum_congr fun β => ?_
    simp only [Fin.consEquiv_apply, hcons_eq n β, true_and, mul_ite, mul_zero]
    by_cases hy : Fin.take k hk β = y
    · simp only [hy, ↓reduceIte, leafLabel_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        mul_assoc]
    · simp [hy]
  · intro m hm
    refine tsum_eq_zero_iff.2 fun β => ?_
    simp only [Fin.consEquiv_apply, hcons_eq m β, hm, false_and, ↓reduceIte]

/-- The case `k = 0` of `identDistrib_tsum_cascade_mul_pair_prod`: there is only one block, so the
second component is the square of the first. -/
private theorem identDistrib_tsum_cascade_mul_pair_zero (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹) (hk : 0 ≤ r) :
    IdentDistrib
      (fun z : cascadeSample[T] =>
        (∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α),
         ∑' x : Fin 0 → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take 0 hk α = x then
             (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α) else 0) ^ 2))
      (fun z =>
        (Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i,
         Y 0 Fin.elim0 ^ 2 * ∑' x : Fin 0 → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take 0 hk α = x then
             ∏ i, leafLabel z.1 α i else 0) ^ 2))
      (cascadeLaw(ζ).prod labelLaw(τ)) (cascadeLaw(ζ).prod labelLaw(τ)) := by
  have hblock (f : (Fin r → ℕ) → ℝ≥0∞) : ∑' x : Fin 0 → ℕ,
      (∑' α : Fin r → ℕ, if Fin.take 0 hk α = x then f α else 0) ^ 2 = (∑' α, f α) ^ 2 := by
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    congr! 3 with α
  simp only [hblock, ← mul_pow]
  exact (identDistrib_tsum_cascade_mul hζ0 hζ1 hYr hY HasLaw.id).comp
    (u := fun x : ℝ≥0∞ => (x, x ^ 2)) (by fun_prop)

/-- **Joint equality in law of the total mass and the level-`k` overlap numerator of a tilted
Ruelle cascade** (OpenAI, Eq. (5.5)): for any measurable `Y r : (Fin r → T) → ℝ≥0∞` satisfying the
Parisi recursion `Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹`, the pair
`(∑' α, w α * Y r (η α), ∑' x : Fin k → ℕ, (∑'_{α|_k = x} w α * Y r (η α))²)` has the same law as
`(Y 0 * ∑' α, w α, (Y 0)² * ∑' x : Fin k → ℕ, (∑'_{α|_k = x} w α)²)`. -/
theorem identDistrib_tsum_cascade_mul_pair_prod (r : ℕ) (ζ : ℕ → ℝ)
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (τ : ℕ → Measure T) [∀ p, IsProbabilityMeasure (τ p)]
    (Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞) (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (k : ℕ) (hk : k ≤ r) :
    IdentDistrib
      (fun z : cascadeSample[T] =>
        (∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α),
         ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α) else 0) ^ 2))
      (fun z =>
        (Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i,
         Y 0 Fin.elim0 ^ 2 * ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             ∏ i, leafLabel z.1 α i else 0) ^ 2))
      (cascadeLaw(ζ).prod labelLaw(τ)) (cascadeLaw(ζ).prod labelLaw(τ)) := by
  induction r generalizing ζ τ Y k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    refine .of_ae_eq (by fun_prop) (.of_forall fun z => ?_)
    have h0 : ∀ α : Fin 0 → ℕ, leafLabel z.2 α = Fin.elim0 := fun α => Subsingleton.elim _ _
    simp [tsum_fintype, h0]
  | succ r ih =>
    cases k with
    | zero => exact identDistrib_tsum_cascade_mul_pair_zero hζ0 hζ1 hYr hY hk
    | succ k =>
      have hk' : k ≤ r := Nat.le_of_succ_le_succ hk
      have hroot := hasLaw_cascade_root_subtrees (ζ := ζ) (τ := τ) HasLaw.id
      have hcons := Measure.measurePreserving_finCons_succ fun i : Fin (r + 1) => τ i
      -- the two sums over the leaves below a child of the root, with and without the function `Y`
      let X : T × cascadeSample[T] → ℝ≥0∞ × ℝ≥0∞ := fun p =>
        (∑' β : Fin r → ℕ, (∏ i, leafLabel p.2.1 β i) *
          Y (r + 1) (Fin.cons p.1 (leafLabel p.2.2 β)),
         ∑' y : Fin k → ℕ, (∑' β : Fin r → ℕ, if Fin.take k hk' β = y then
          (∏ i, leafLabel p.2.1 β i) * Y (r + 1) (Fin.cons p.1 (leafLabel p.2.2 β)) else 0) ^ 2)
      let V : cascadeSample[T] → ℝ≥0∞ × ℝ≥0∞ := fun s =>
        (∑' β : Fin r → ℕ, ∏ i, leafLabel s.1 β i,
         ∑' y : Fin k → ℕ, (∑' β : Fin r → ℕ, if Fin.take k hk' β = y then
          ∏ i, leafLabel s.1 β i else 0) ^ 2)
      have hYc : Measurable fun p : T × (Fin r → T) => Y (r + 1) (Fin.cons p.1 p.2) :=
        hYr.comp hcons.measurable
      have hYβ (β : Fin r → ℕ) : Measurable fun p : T × cascadeSample[T] =>
          (∏ i, leafLabel p.2.1 β i) * Y (r + 1) (Fin.cons p.1 (leafLabel p.2.2 β)) :=
        .mul (by fun_prop) (hYc.comp (measurable_fst.prodMk (by fun_prop)))
      have hX : Measurable X := .prodMk (.tsum hYβ) (.tsum_sq_tsum_ite_fiber hYβ _)
      have hV : Measurable V := .prodMk (by fun_prop)
        (.tsum_sq_tsum_ite_fiber (fun β => by fun_prop) _)
      have h2 (z : cascadeSample[T]) :=
        tsum_prod_leafLabel_mul_cons z.1 z.2 fun _ : Fin (r + 1) → T => 1
      have h3 (z : cascadeSample[T]) :=
        tsum_cascade_block_sq_succ hk' z.1 z.2 fun _ : Fin (r + 1) → T => 1
      simp only [mul_one] at h2 h3
      simp only [fun z : cascadeSample[T] => tsum_prod_leafLabel_mul_cons z.1 z.2 (Y (r + 1)),
        fun z : cascadeSample[T] => tsum_cascade_block_sq_succ hk' z.1 z.2 (Y (r + 1)), h2, h3]
      refine identDistrib_tsum_ranked_pair_of_rescaled (hζ0 0 r.succ_pos) (hζ1 0 r.succ_pos) hroot
        hX hV (aemeasurable_parisi_recursion_one hYr hY)
        (parisi_recursion_zero_rpow (hζ0 0 r.succ_pos) (hY 0 r.succ_pos)) ?_
      filter_upwards [ae_parisi_recursion_cons hY] with ξ hξ
      exact ih (fun p => ζ (p + 1)) (fun p hp => hζ0 _ (by omega))
        (fun p hp => hζ1 _ (by omega)) (fun p => τ (p + 1))
        (fun l θ => Y (l + 1) (Fin.cons ξ θ)) (hYc.comp measurable_prodMk_left) hξ k hk'

/-- **Equality of the overlap tail probability under a tilted Ruelle cascade** (OpenAI, Eq. (5.5)):
under the hypotheses of `identDistrib_tsum_cascade_mul_pair_prod` with `0 < Y 0 Fin.elim0 < ∞`
and strictly increasing `0 < ζ 0 < … < ζ (r - 1) < 1`, the expected probability that two
independent leaves sampled from the tilted cascade weights `v α ∝ (∏ i, u_i(α)) * Y r (η α)`
agree on their first `k` coordinates equals the untilted cascade probability. -/
theorem integral_tilted_cascade_overlap_ge (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h0 : Y 0 Fin.elim0 ≠ 0) (htop : Y 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P)
    (k : ℕ) (hk : k ≤ r) :
    ∫ ω,
        ((∑' x : Fin k → ℕ,
            (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
              (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α) else 0) ^ 2) /
          (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α)) ^ 2).toReal ∂P =
      ∫ ω,
        ((∑' x : Fin k → ℕ,
            (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
              ∏ i, leafLabel (u ω) α i else 0) ^ 2) /
          (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i) ^ 2).toReal ∂P := by
  have hlaw := h.identDistrib HasLaw.id
  have hprod := identDistrib_tsum_cascade_mul_pair_prod r ζ hζ0 hζ1 τ Y hYr hY k hk
  have hm1 : Measurable fun z : cascadeSample[T] =>
      (∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α),
       ∑' x : Fin k → ℕ,
         (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
           (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α) else 0) ^ 2) := by
    exact .prodMk (by fun_prop) (.tsum_sq_tsum_ite_fiber (fun α => by fun_prop) _)
  have hm2 : Measurable fun z : cascadeSample[T] =>
      (Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i,
       Y 0 Fin.elim0 ^ 2 * ∑' x : Fin k → ℕ,
         (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
           ∏ i, leafLabel z.1 α i else 0) ^ 2) := by
    exact .prodMk (by fun_prop) (.const_mul (.tsum_sq_tsum_ite_fiber (fun α => by fun_prop) _) _)
  have hid : IdentDistrib
      (fun ω =>
        (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α),
         ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α) else 0) ^ 2))
      (fun ω =>
        (Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i,
         Y 0 Fin.elim0 ^ 2 * ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             ∏ i, leafLabel (u ω) α i else 0) ^ 2)) P P :=
    (hlaw.comp hm1).trans (hprod.trans (hlaw.comp hm2).symm)
  have hrat := (hid.comp (u := fun p : ℝ≥0∞ × ℝ≥0∞ => (p.2 / p.1 ^ 2).toReal)
    (by fun_prop)).integral_eq
  refine hrat.trans (integral_congr_ae ?_)
  have hu := h.fst_snd_indepFun_of_prod.1
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono hu] with ω hω
  simp only [Function.comp_apply, mul_pow]
  rw [ENNReal.mul_div_mul_left _ _ (pow_ne_zero 2 h0) (ENNReal.pow_ne_top htop)]

end SpinGlasses

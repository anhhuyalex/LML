/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.BlockIndexSeries
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.GaussianMarks
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.LogSum
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.ReplicaIntegrals
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.Transform

/-!
# Gibbs averages over a Gaussian-marked Poisson process do not depend on the tilt

Let `(uₚ, gₚ)` be the points of a Poisson process with mean measure `ζ x ^ (-1 - ζ) dx ⊗ N(0, 1)`,
and sample replicas `σ₁, …, σₙ` from the points with weights proportional to `uₚ exp (t gₚ)`.
Lemma 2.3 of [Panchenko, 2013] says that the expected average of
`f(R) ∏ᵢ (g_{σᵢ} - t ζ) ^ kᵢ` does not depend on `t`, where `Rᵢⱼ = 1` if `σᵢ = σⱼ` and `0`
otherwise.

The points are named by their block indices `(n, l)`, `l < Nₙ`, and the averages are series over
tuples of indices. They have the same law, not only the same expectation.

## Main statements

* `SpinGlasses.identDistrib_gibbs_tilt`: the equality in law.
* `SpinGlasses.integral_gibbs_tilt_eq`: Lemma 2.3, Equation (2.33).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SpinGlasses

/-- **Lemma 2.3's replica average as a Gibbs series over block indices.** For a counting measure
whose active atoms `(xₚ, yₚ)` have positive masses and are pairwise distinct, the ratio of
order-free integrals
`∫ (∏ₗ xₗ) f(R) ∏ₗ yₗ^{kₗ} dM^{⊗n} / ∫ ∏ₗ xₗ dM^{⊗n}` against `M` restricted to `{x > 0}` is the
series `∑_σ (∏ₗ x_{σₗ} / ∑ₚ xₚ) f(1{σₗ = σₗ'}) ∏ₗ y_{σₗ}^{kₗ}` over replica tuples of block
indices: the overlap of two atoms is the indicator that their indices coincide. -/
theorem integral_div_pi_poissonCountingMeasure_restrict_pos_eq_tsum
    {ι : Type*} [Countable ι] [DecidableEq ι] (N : ι → ℕ) (X : ι → ℕ → ℝ × ℝ)
    [SigmaFinite ((poissonCountingMeasure N X).restrict (Set.Ioi 0 ×ˢ Set.univ))]
    (hpos : ∀ p : {p : ι × ℕ // p.2 < N p.1}, 0 < (X p.1.1 p.1.2).1)
    (hinj : Function.Injective fun p : {p : ι × ℕ // p.2 < N p.1} => X p.1.1 p.1.2)
    (n : ℕ) (k : Fin n → ℕ) (f : (Fin n → Fin n → ℝ) → ℝ) :
    (∫ q, (∏ l, (q l).1) * (f (fun l l' => if q l = q l' then 1 else 0) * ∏ l, (q l).2 ^ k l)
        ∂Measure.pi fun _ : Fin n =>
          (poissonCountingMeasure N X).restrict (Set.Ioi 0 ×ˢ Set.univ)) /
      (∫ q, ∏ l, (q l).1 ∂Measure.pi fun _ : Fin n =>
          (poissonCountingMeasure N X).restrict (Set.Ioi 0 ×ˢ Set.univ)) =
    ∑' σ : Fin n → {p : ι × ℕ // p.2 < N p.1},
      (∏ i, (X (σ i).1.1 (σ i).1.2).1 / ∑' p : {p : ι × ℕ // p.2 < N p.1},
          (X p.1.1 p.1.2).1) *
        (f (fun i j => if σ i = σ j then 1 else 0) * ∏ i, (X (σ i).1.1 (σ i).1.2).2 ^ k i) := by
  have hA : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  rw [integral_div_pi_poissonCountingMeasure_restrict_eq_tsum N X hA Prod.fst]
  have hW : ∑' p : {p : ι × ℕ // p.2 < N p.1},
      (if X p.1.1 p.1.2 ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) then (X p.1.1 p.1.2).1 else 0) =
      ∑' p : {p : ι × ℕ // p.2 < N p.1}, (X p.1.1 p.1.2).1 :=
    tsum_congr fun p => by simp [hpos p]
  rw [hW]
  refine tsum_congr fun σ => ?_
  have hg : ∀ i, X (σ i).1.1 (σ i).1.2 ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := fun i => by
    simpa using hpos (σ i)
  have hR : (fun i j => if X (σ i).1.1 (σ i).1.2 = X (σ j).1.1 (σ j).1.2 then (1 : ℝ) else 0) =
      fun i j => if σ i = σ j then 1 else 0 := by
    funext i j
    exact if_congr hinj.eq_iff rfl rfl
  simp only [hg, implies_true, ↓reduceIte, hR]

/-- **Lemma 2.3 as an equality in law.** For the Gaussian-marked
reference process with atoms `(uₚ, gₚ)`, `p = (n, l)`, `l < Nₙ`, and an overlap observable `f`,
the tilted Gibbs average (weights `uₚ exp (t gₚ)`, marks `gₚ - tζ`) has the same law as
the reference Gibbs average (weights `uₚ`, marks `gₚ`). Overlaps are index coincidences. -/
theorem identDistrib_gibbs_tilt
    {ι Ω : Type*} [Countable ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℝ} (hζ : 0 < ζ) (t : ℝ)
    (ν' : ι → Measure (ℝ × ℝ)) [∀ n, IsProbabilityMeasure (ν' n)] (r' : ι → ℝ≥0)
    {B' : ι → Ω → ℕ × (ℕ → ℝ × ℝ)} (hB' : iIndepFun B' P)
    (hlaw' : ∀ n, HasLaw (B' n) (Po(r' n).prod (Measure.infinitePi fun _ : ℕ => ν' n)) P)
    (hμ' : (zetaPoissonMeasure ζ).prod (gaussianReal 0 1) =
      Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n)
    (n : ℕ) (k : Fin n → ℕ) (f : (Fin n → Fin n → ℝ) → ℝ) :
    IdentDistrib (fun ω => ∑' σ : Fin n → {p : ι × ℕ // p.2 < (B' p.1 ω).1},
        (∏ i, ((B' (σ i).1.1 ω).2 (σ i).1.2).1 * Real.exp (t * ((B' (σ i).1.1 ω).2 (σ i).1.2).2) /
          ∑' p : {p : ι × ℕ // p.2 < (B' p.1 ω).1},
            ((B' p.1.1 ω).2 p.1.2).1 * Real.exp (t * ((B' p.1.1 ω).2 p.1.2).2)) *
          (f (fun i j => if σ i = σ j then 1 else 0) *
            ∏ i, (((B' (σ i).1.1 ω).2 (σ i).1.2).2 - t * ζ) ^ k i))
      (fun ω => ∑' σ : Fin n → {p : ι × ℕ // p.2 < (B' p.1 ω).1},
        (∏ i, ((B' (σ i).1.1 ω).2 (σ i).1.2).1 /
          ∑' p : {p : ι × ℕ // p.2 < (B' p.1 ω).1}, ((B' p.1.1 ω).2 p.1.2).1) *
          (f (fun i j => if σ i = σ j then 1 else 0) *
            ∏ i, ((B' (σ i).1.1 ω).2 (σ i).1.2).2 ^ k i)) P P := by
  -- the overlaps are `0` or `1`, so `f` can be replaced by a measurable function
  let f' : (Fin n → Fin n → ℝ) → ℝ := fun R => f fun i j => if R i j = 1 then 1 else 0
  have hf' : Measurable f' := by
    have h1 : Measurable fun (R : Fin n → Fin n → ℝ) i j => decide (R i j = 1) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_to_bool <| by
        simpa [Set.preimage] using
          measurableSet_eq_fun (f := fun R : Fin n → Fin n → ℝ => R i j) (by fun_prop)
            measurable_const
    have h2 : f' = (fun b : Fin n → Fin n → Bool => f fun i j =>
        if b i j then 1 else 0) ∘ fun R i j => decide (R i j = 1) := by
      funext R; simp [f']
    rw [h2]
    exact (measurable_of_finite _).comp h1
  have hff' : ∀ (p : Fin n → Fin n → Prop) [∀ i j, Decidable (p i j)],
      f (fun i j => if p i j then 1 else 0) = f' (fun i j => if p i j then 1 else 0) := by
    intro p _
    simp [f']
  simp only [hff']
  let X : ℝ → ℝ := fun g => Real.exp (t * (g - t * ζ / 2))
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * X p.2, p.2 - t * ζ)
  let D : Ω → Measure (ℝ × ℝ) := fun ω =>
    poissonCountingMeasure (fun j => (B' j ω).1) fun j l => (B' j ω).2 l
  have hD : ∀ ω, (D ω).map T = poissonCountingMeasure (fun j => (B' j ω).1)
      fun j l => T ((B' j ω).2 l) := fun ω => poissonCountingMeasure_map _ _ (by fun_prop)
  have hid : IdentDistrib (fun ω => (D ω).map T) D P P :=
    identDistrib_poissonDirichlet_mark_map hζ (gaussianReal 0 1) (X := X) (by fun_prop)
      (.of_forall fun _ => Real.exp_pos _) (Φ := fun g => g - t * ζ) (by fun_prop) hB' hlaw' hμ'
      hB' hlaw' (by rw [gaussianReal_withDensity_cameronMartin_map_sub, hμ'])
  -- the finiteness of the counts away from zero, for both processes
  have hY := ae_poissonCountingMeasure_Ioi_inv_succ_prod_univ_lt_top hζ (gaussianReal 0 1)
    hlaw' hμ'
  have hX := hid.symm.ae_snd (measurableSet_forall_measure_lt_top fun k : ℕ =>
    (measurableSet_Ioi (a := 1 / ((k : ℝ) + 1))).prod MeasurableSet.univ) hY
  -- the replica integrals of the numerator and of the denominator have the same joint law
  have key := (hid.integral_pi_restrict_pos hY (J := fun _ : Fin 2 => Fin n)
    (G := ![fun q => (∏ l, (q l).1) *
        (f' (fun l l' => if q l = q l' then 1 else 0) * ∏ l, (q l).2 ^ k l),
      fun q => ∏ l, (q l).1]) (Fin.forall_fin_two.2 ⟨by
        have hR : Measurable fun (q : Fin n → ℝ × ℝ) l l' => if q l = q l' then (1 : ℝ) else 0 :=
          Measurable.of_eval fun l => Measurable.of_eval fun l' => Measurable.ite
            (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const measurable_const
        exact (by fun_prop : Measurable fun q : Fin n → ℝ × ℝ => ∏ l, (q l).1).mul
          ((hf'.comp hR).mul (by fun_prop)), by
        exact (by fun_prop : Measurable fun q : Fin n → ℝ × ℝ => ∏ l, (q l).1)⟩)).comp
    (by fun_prop : Measurable fun v : Fin 2 → ℝ => v 0 / v 1)
  -- the masses are positive and pairwise distinct
  have hfst : (Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n).map Prod.fst = zetaPoissonMeasure ζ := by
    rw [← hμ', Measure.map_fst_prod, measure_univ, one_smul]
  have hpos := ae_forall_poissonBlocks hlaw'
    (ae_of_ae_map measurable_fst.aemeasurable (hfst ▸ ae_pos_zetaPoissonMeasure ζ))
  have hinj := ae_injective_poissonBlocks hB' hlaw' measurable_fst (hfst ▸ inferInstance)
  refine (IdentDistrib.of_ae_eq key.aemeasurable_fst ?_).symm.trans
    (key.trans (IdentDistrib.of_ae_eq key.aemeasurable_snd ?_))
  · filter_upwards [hpos, hinj, hX] with ω h1 h2 h3
    simp only [hD] at h3
    have := sigmaFinite_poissonCountingMeasure_restrict_pos_of_shells _ _ h3
    have hw : ∀ u g : ℝ, u * X g = Real.exp (-(t * t * ζ / 2)) * (u * Real.exp (t * g)) := by
      intro u g
      rw [show X g = Real.exp (-(t * t * ζ / 2)) * Real.exp (t * g) by
        simp only [X]; rw [← Real.exp_add]; congr 1; ring]
      ring
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hD]
    rw [integral_div_pi_poissonCountingMeasure_restrict_pos_eq_tsum _ _
      (fun p => mul_pos (h1 p) (Real.exp_pos _)) (fun a b hab => ?_) n k f']
    · simp only [T, hw, tsum_mul_left, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
      rw [sub_left_injective h₂] at h₁
      exact h2 (mul_right_cancel₀ (Real.exp_pos _).ne' h₁)
  · filter_upwards [hpos, hinj, hY] with ω h1 h2 h3
    have := sigmaFinite_poissonCountingMeasure_restrict_pos_of_shells _ _ h3
    exact integral_div_pi_poissonCountingMeasure_restrict_pos_eq_tsum _ _ h1
      (fun a b hab => h2 (congrArg Prod.fst hab)) n k f'

/-- **Lemma 2.3** ([Panchenko, 2013, (2.33)]). For the Gaussian-marked
reference process with atoms `(uₚ, gₚ)`, `p = (n, l)`, `l < Nₙ`, and an overlap observable `f`,
the expected tilted Gibbs average (weights `uₚ exp (t gₚ)`, marks `gₚ - tζ`) equals the expected
reference Gibbs average (weights `uₚ`, marks `gₚ`). Overlaps are index coincidences. -/
theorem integral_gibbs_tilt_eq
    {ι Ω : Type*} [Countable ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℝ} (hζ : 0 < ζ) (t : ℝ)
    (ν' : ι → Measure (ℝ × ℝ)) [∀ n, IsProbabilityMeasure (ν' n)] (r' : ι → ℝ≥0)
    {B' : ι → Ω → ℕ × (ℕ → ℝ × ℝ)} (hB' : iIndepFun B' P)
    (hlaw' : ∀ n, HasLaw (B' n) (Po(r' n).prod (Measure.infinitePi fun _ : ℕ => ν' n)) P)
    (hμ' : (zetaPoissonMeasure ζ).prod (gaussianReal 0 1) =
      Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n)
    (n : ℕ) (k : Fin n → ℕ) (f : (Fin n → Fin n → ℝ) → ℝ) :
    ∫ ω, ∑' σ : Fin n → {p : ι × ℕ // p.2 < (B' p.1 ω).1},
        (∏ i, ((B' (σ i).1.1 ω).2 (σ i).1.2).1 * Real.exp (t * ((B' (σ i).1.1 ω).2 (σ i).1.2).2) /
          ∑' p : {p : ι × ℕ // p.2 < (B' p.1 ω).1},
            ((B' p.1.1 ω).2 p.1.2).1 * Real.exp (t * ((B' p.1.1 ω).2 p.1.2).2)) *
          (f (fun i j => if σ i = σ j then 1 else 0) *
            ∏ i, (((B' (σ i).1.1 ω).2 (σ i).1.2).2 - t * ζ) ^ k i) ∂P =
      ∫ ω, ∑' σ : Fin n → {p : ι × ℕ // p.2 < (B' p.1 ω).1},
        (∏ i, ((B' (σ i).1.1 ω).2 (σ i).1.2).1 /
          ∑' p : {p : ι × ℕ // p.2 < (B' p.1 ω).1}, ((B' p.1.1 ω).2 p.1.2).1) *
          (f (fun i j => if σ i = σ j then 1 else 0) *
            ∏ i, ((B' (σ i).1.1 ω).2 (σ i).1.2).2 ^ k i) ∂P :=
  (identDistrib_gibbs_tilt hζ t ν' r' hB' hlaw' hμ' n k f).integral_eq

end SpinGlasses

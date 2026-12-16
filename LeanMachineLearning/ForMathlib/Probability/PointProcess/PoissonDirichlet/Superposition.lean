/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.PowerMap
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.ProcessLaw
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Transform
public import LeanMachineLearning.ForMathlib.Probability.InfinitePiZip
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RankedMark
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.NthLargestAtomRpow

/-!
# Superposition of marked Poisson processes (Theorem 2.12 of Panchenko)

Independent `ζ`-Poisson blocks `B_{γ,k}` carry the points of a Poisson process of intensity `μ_ζ`
for every `γ`. Scaling the points of the `γ`-th process by `w_γ` and marking them by `γ` and
superposing gives a marked Poisson process of intensity `∑_γ w_γ^ζ μ_ζ ⊗ δ_γ = λ μ_ζ ⊗ Λ`, with
`λ = ∑_γ w_γ^ζ` and `Λ = (w_γ^ζ / λ)_γ`: it has the law of a Poisson process of intensity
`λ μ_ζ` whose points carry independent marks of law `Λ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **The intensity of the superposition.** Scaling the `ζ`-Poisson intensity by `w_γ` and
marking by `γ`, then summing over `γ`, is the product of `λ μ_ζ` with the probability
`Λ = (w_γ^ζ / λ)_γ`. -/
theorem marked_intensity_eq [Countable Γ] {e : ℝ} (he : 0 < e)
    (nu : ℕ → Measure ℝ) (rate : ℕ → ℝ≥0)
    (hmu : zetaPoissonMeasure e = Measure.sum fun k => (rate k : ℝ≥0∞) • nu k)
    (w : Γ → ℝ) (hw : ∀ γ, 0 < w γ) {c : ℝ} (hc : 0 < c) (hce : c ^ e = ∑' γ, w γ ^ e)
    (Λ : Measure Γ) (hΛ : Λ = Measure.sum fun γ =>
      ENNReal.ofReal (w γ ^ e / ∑' γ', w γ' ^ e) • Measure.dirac γ) :
    (Measure.sum fun p : Γ × ℕ => (rate p.2 : ℝ≥0∞) •
        (nu p.2).map (fun x : ℝ => (x * w p.1, p.1))) =
      Measure.sum fun k => (rate k : ℝ≥0∞) • ((nu k).map fun x : ℝ => x * c).prod Λ := by
  have hmeasf : ∀ γ : Γ, Measurable fun x : ℝ => (x * w γ, γ) := fun γ => by fun_prop
  have hL : (Measure.sum fun p : Γ × ℕ => (rate p.2 : ℝ≥0∞) •
        (nu p.2).map (fun x : ℝ => (x * w p.1, p.1))) =
      Measure.sum fun γ => ENNReal.ofReal (w γ ^ e) •
        (zetaPoissonMeasure e).map (fun x : ℝ => (x, γ)) := by
    rw [← Measure.sum_sum (fun γ k => (rate k : ℝ≥0∞) • (nu k).map (fun x : ℝ => (x * w γ, γ)))]
    refine congrArg Measure.sum (funext fun γ => ?_)
    rw [← poissonIntensity_map nu rate (hmeasf γ), ← hmu]
    have : (fun x : ℝ => (x * w γ, γ)) = (fun x : ℝ => (x, γ)) ∘ (fun x : ℝ => x * w γ) := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), zetaPoissonMeasure_map_mul he (hw γ),
      Measure.map_smul]
    exact (by fun_prop : Measurable fun x : ℝ => (x, γ)).aemeasurable
  have hsm : ∀ (a : ℝ≥0∞) (m : Γ → Measure (ℝ × Γ)),
      a • Measure.sum m = Measure.sum fun γ => a • m γ := fun a m => by
    ext s hs
    simp [Measure.sum_apply _ hs, ENNReal.tsum_mul_left]
  have hlam : 0 < ∑' γ, w γ ^ e := hce ▸ Real.rpow_pos_of_pos hc e
  have hR : (Measure.sum fun k => (rate k : ℝ≥0∞) • ((nu k).map fun x : ℝ => x * c).prod Λ) =
      Measure.sum fun γ => ENNReal.ofReal (w γ ^ e) •
        (zetaPoissonMeasure e).map (fun x : ℝ => (x, γ)) := by
    simp only [← Measure.prod_smul_left, ← Measure.prod_sum_left]
    rw [← poissonIntensity_map nu rate (by fun_prop : Measurable fun x : ℝ => x * c), ← hmu,
      zetaPoissonMeasure_map_mul he hc, Measure.prod_smul_left, hΛ, Measure.prod_sum_right,
      hsm]
    refine congrArg Measure.sum (funext fun γ => ?_)
    rw [Measure.prod_smul_right, Measure.prod_dirac, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), hce]
    congr 2
    field_simp
  rw [hL, hR]

section Law

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Superposition of marked Poisson processes (the first half of Theorem 2.12).** Let independent
blocks `B γ k` have the law `Po(rate k) ⊗ (nu k)^{⊗ℕ}`, where `∑ₖ rate k • nu k = μ_e`. The counting
measure of the points `(w_γ x, γ)` (all sampled points `x` of the blocks of `γ`, scaled by `w_γ` and
marked by `γ`) has the law of the counting measure of independent blocks with sample laws
`(nu k).map (· * c) ⊗ Λ`, where `c ^ e = ∑ w_γ ^ e` and `Λ = (w_γ ^ e / ∑ w ^ e)_γ`: positions
`c x` with i.i.d. marks of law `Λ` independent of the positions. -/
theorem identDistrib_marked_superposition [Countable Γ]
    {P₀ : Measure Ω₀} {e : ℝ} (he : 0 < e)
    (nu : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (nu k)] (rate : ℕ → ℝ≥0)
    (hmu : zetaPoissonMeasure e = Measure.sum fun k => (rate k : ℝ≥0∞) • nu k)
    (w : Γ → ℝ) (hw : ∀ γ, 0 < w γ) {c : ℝ} (hc : 0 < c) (hce : c ^ e = ∑' γ, w γ ^ e)
    (Λ : Measure Γ) [IsProbabilityMeasure Λ] (hΛ : Λ = Measure.sum fun γ =>
      ENNReal.ofReal (w γ ^ e / ∑' γ', w γ' ^ e) • Measure.dirac γ)
    {B : Γ → ℕ → Ω₀ → ℕ × (ℕ → ℝ)}
    (hB : iIndepFun (fun p : Γ × ℕ => B p.1 p.2) P₀)
    (hlaw : ∀ γ k, HasLaw (B γ k) (Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)) P₀) :
    IdentDistrib
      (fun ω => Measure.sum fun γ => (poissonCountingMeasure (fun k => (B γ k ω).1)
        (fun k l => (B γ k ω).2 l)).map (fun x : ℝ => (x * w γ, γ)))
      (fun ω' : ℕ → (ℕ × (ℕ → ℝ)) × (ℕ → Γ) => poissonCountingMeasure (fun k => (ω' k).1.1)
        (fun k l => ((ω' k).1.2 l * c, (ω' k).2 l)))
      P₀ (Measure.infinitePi fun k => (Po(rate k).prod
        (Measure.infinitePi fun _ : ℕ => nu k)).prod (Measure.infinitePi fun _ : ℕ => Λ)) := by
  have : ∀ p : Γ × ℕ, IsProbabilityMeasure ((nu p.2).map fun x : ℝ => (x * w p.1, p.1)) :=
    fun _ => inferInstance
  -- the reference construction: positions `x * c` with independent marks of law `Λ`
  let R : ℕ → Measure ((ℕ × (ℕ → ℝ)) × (ℕ → Γ)) := fun k =>
    (Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod (Measure.infinitePi fun _ => Λ)
  have hz : Measurable fun z : (ℕ × (ℕ → ℝ)) × (ℕ → Γ) => (z.1.1, fun l => (z.1.2 l, z.2 l)) := by
    fun_prop
  have hCi : iIndepFun (fun k (ω' : ℕ → (ℕ × (ℕ → ℝ)) × (ℕ → Γ)) =>
      ((ω' k).1.1, fun l => ((ω' k).1.2 l, (ω' k).2 l))) (Measure.infinitePi R) :=
    iIndepFun_infinitePi (X := fun _ (z : (ℕ × (ℕ → ℝ)) × (ℕ → Γ)) =>
      (z.1.1, fun l => (z.1.2 l, z.2 l))) fun _ => hz
  have hClaw : ∀ k, HasLaw (fun ω' : ℕ → (ℕ × (ℕ → ℝ)) × (ℕ → Γ) =>
      ((ω' k).1.1, fun l => ((ω' k).1.2 l, (ω' k).2 l)))
      (Po(rate k).prod (Measure.infinitePi fun _ : ℕ => (nu k).prod Λ)) (Measure.infinitePi R) :=
    fun k => HasLaw.comp (Y := fun z : (ℕ × (ℕ → ℝ)) × (ℕ → Γ) =>
        (z.1.1, fun l => (z.1.2 l, z.2 l)))
      ⟨hz.aemeasurable, Measure.prod_infinitePi_map_assoc_zip _ _ _⟩ (hasLaw_eval_infinitePi R k)
  obtain ⟨hDi, hDlaw⟩ := poissonBlocks_map hCi hClaw
    (by fun_prop : Measurable fun y : ℝ × Γ => (y.1 * c, y.2))
  have hprod : ∀ k, ((nu k).prod Λ).map (fun y : ℝ × Γ => (y.1 * c, y.2)) =
      ((nu k).map fun x : ℝ => x * c).prod Λ := fun k => by
    rw [show (fun y : ℝ × Γ => (y.1 * c, y.2)) = Prod.map (fun x : ℝ => x * c) id from rfl,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  simp only [hprod] at hDlaw
  have hpair : ∀ γ : Γ, Measurable fun x : ℝ => (x * w γ, γ) := fun γ => by fun_prop
  have h := identDistrib_poissonCountingMeasure_of_intensity_eq
    (ν := fun p : Γ × ℕ => (nu p.2).map fun x : ℝ => (x * w p.1, p.1)) (r := fun p => rate p.2)
    (r' := rate)
    (hB.comp (fun p b => (b.1, fun l => (b.2 l * w p.1, p.1))) fun _ => by fun_prop)
    (fun p => hasLaw_map_prod_infinitePi (hlaw p.1 p.2) (hpair p.1)) hDi hDlaw
    (marked_intensity_eq he nu rate hmu w hw hc hce Λ hΛ)
  have hsup : ∀ ω, (Measure.sum fun γ => (poissonCountingMeasure (fun k => (B γ k ω).1)
      (fun k l => (B γ k ω).2 l)).map (fun x : ℝ => (x * w γ, γ))) =
      poissonCountingMeasure (fun p : Γ × ℕ => (B p.1 p.2 ω).1)
        (fun p l => ((B p.1 p.2 ω).2 l * w p.1, p.1)) := fun ω => by
    simp only [poissonCountingMeasure_map _ _ (hpair _) (f := fun x => (x * w _, _))]
    exact poissonCountingMeasure_superposition (fun γ k => (B γ k ω).1)
      fun γ k l => ((B γ k ω).2 l * w γ, γ)
  simp only [hsup]
  exact h

end Law

/-- The positions of the reference process: scaling does not change the normalized ranked
weights. -/
theorem poissonDirichletWeight_counting_mul {ι : Type*} (b : ι → ℕ × (ℕ → ℝ))
    [Infinite {q : ι × ℕ // q.2 < (b q.1).1}]
    (hpos : ∀ q : {q : ι × ℕ // q.2 < (b q.1).1}, 0 < (b q.1.1).2 q.1.2)
    (hinj : Function.Injective fun q : {q : ι × ℕ // q.2 < (b q.1).1} => (b q.1.1).2 q.1.2)
    (hs : Summable fun q : {q : ι × ℕ // q.2 < (b q.1).1} => (b q.1.1).2 q.1.2) {c : ℝ}
    (hc : 0 < c) (l : ℕ) :
    poissonDirichletWeight l (poissonCountingMeasure (fun k => (b k).1)
        (fun k l => (b k).2 l * c)) =
      poissonDirichletWeight l (poissonCountingMeasure (fun k => (b k).1)
        (fun k l => (b k).2 l)) := by
  have hW : ∀ m, nthLargestAtom m (poissonCountingMeasure (fun k => (b k).1)
      (fun k l => (b k).2 l * c)) = nthLargestAtom m (poissonCountingMeasure (fun k => (b k).1)
      (fun k l => (b k).2 l)) * ENNReal.ofReal c := fun m => by
    rw [poissonCountingMeasure_eq_sum_dirac, poissonCountingMeasure_eq_sum_dirac]
    exact nthLargestAtom_sum_dirac_mul (fun q : {q : ι × ℕ // q.2 < (b q.1).1} =>
      (b q.1.1).2 q.1.2) hinj hpos hs hc m
  simp only [poissonDirichletWeight_def]
  simp_rw [hW]
  rw [ENNReal.tsum_mul_right, ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.2 hc).ne'
    ENNReal.ofReal_ne_top]

end ProbabilityTheory

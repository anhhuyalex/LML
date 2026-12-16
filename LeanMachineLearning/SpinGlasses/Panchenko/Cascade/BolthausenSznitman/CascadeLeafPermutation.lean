/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedMarksPermutation
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadePermutation

/-!
# The random permutation of the leaves in the Bolthausen–Sznitman invariance of a Ruelle cascade

Let the weights of the leaves of a Ruelle cascade be tilted by `exp (t g)`, where `g` is the
Gaussian field of the cascade.  Panchenko's Theorem 2.11 says that a random permutation `π` of the
leaves, which preserves the number of common vertices of two leaves, makes the tilted cascade equal
in law to the original one.  The family of the normalized weights of the leaves `π α` after the
tilt, with the field values shifted by `t b`, has the law of the family of the original weights and
field values.

At each vertex, the permutation of the children is the one of the Poisson–Dirichlet process
(`RankedMarksPermutation.lean`).  `CascadePermutation.lean` glues these permutations.

## Main statements

* `SpinGlasses.exists_perm_identDistrib_cascade_marks_map`: labels of any law, and any change of
  the points and of the labels that preserves the law at each vertex, Eq. (2.93).
* `SpinGlasses.exists_perm_identDistrib_cascadeBranchWeight_tilt`: the weights before the
  normalization, Eq. (2.94).
* `SpinGlasses.exists_perm_identDistrib_cascadeGibbs_tilt`: Theorem 2.11, Eq. (2.84).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4, Theorem 2.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} (r : ℕ) {ζ : ℕ → ℝ}
  {nu : (p : ℕ) → ℕ → Measure ℝ} [∀ p k, IsProbabilityMeasure (nu p k)] {rate : (p : ℕ) → ℕ → ℝ≥0}

/-- **The points and the labels on the paths of a cascade** (Panchenko, Eq. (2.93)).  Let the
children of a vertex of level `p` carry the points `u` of a Poisson process with intensity
`ζ p x ^ (-1 - ζ p) dx`, in decreasing order, and i.i.d. labels of law `τ p`.  Let `X p > 0`, and
let `Φ p` map the measure with density `X p ^ ζ p` with respect to `τ p` to `τ p`.  There is a
random permutation `π` of the leaves that preserves the number of common vertices of two leaves,
such that the pairs `(u * X p (label), Φ p (label))` on the paths to the leaves `π α` have, jointly
for all the leaves `α` and all the levels, the law of the pairs `(u, label)` on the paths to the
leaves `α`. -/
theorem exists_perm_identDistrib_cascade_marks_map {τ : ℕ → Measure T}
    [∀ p, IsProbabilityMeasure (τ p)] {𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → T))}
    {D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → T)}
    {u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞} {lab : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → T}
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => τ p))
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
    (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k)
    (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    {X : ℕ → T → ℝ} (hX : ∀ p, Measurable (X p)) (hpos : ∀ p, ∀ᵐ y ∂τ p, 0 < X p y)
    {Φ : ℕ → T → T} (hΦ : ∀ p, Measurable (Φ p))
    (hτ : ∀ p, ((τ p).withDensity fun y => ENNReal.ofReal (X p y) ^ ζ p).map (Φ p) = τ p) :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), (Measurable fun ω α => π ω α) ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α (i : Fin r) =>
          (leafLabel (u ω) (π ω α) i * ENNReal.ofReal (X i (leafLabel (lab ω) (π ω α) i)),
            Φ i (leafLabel (lab ω) (π ω α) i)))
        (fun ω α (i : Fin r) => (leafLabel (u ω) α i, leafLabel (lab ω) α i)) P P := by
  have h𝔡p : ∀ p, IsProbabilityMeasure (𝔡 p) := fun p => by rw [h𝔡 p]; infer_instance
  -- the ranked points at one vertex, as functions of its data
  let U : ℕ → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → T) → ℝ≥0∞ := fun n d =>
    nthLargestAtom n (poissonCountingMeasure (fun k => (d.1 k).1) fun k l => (d.1 k).2 l)
  have hU : ∀ n, Measurable (U n) := fun n => (measurable_nthLargestAtom n).comp
    (measurable_poissonCountingMeasure.comp measurable_fst)
  have hlaw : ∀ p, HasLaw (fun d : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → T) => (fun k => d.1 k, fun n => d.2 n))
      ((Measure.infinitePi fun k => Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => τ p)) (𝔡 p) := fun p => h𝔡 p ▸ HasLaw.id
  choose σ hσm _ hσ using fun p => exists_perm_identDistrib_ranked_marks_map
    (u := fun n d => (U n d).toReal) (hζ0 p) (hζ1 p) (hmu p) (hlaw p) (fun _ _ => rfl) (hX p)
    (hpos p) (hΦ p) (hτ p)
  -- the points are finite, so the statement for real numbers gives the one in `[0, ∞]`
  have hσ' : ∀ p, IdentDistrib (fun d n => (U (σ p d n) d * ENNReal.ofReal (X p (d.2 (σ p d n))),
      Φ p (d.2 (σ p d n)))) (fun d n => (U n d, d.2 n)) (𝔡 p) (𝔡 p) := fun p => by
    obtain ⟨hB, hBlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi_prod (hlaw p)
    have hfin := ae_injective_nthLargestAtom_pos_finite (hζ0 p) (hζ1 p) hB hBlaw (hmu p)
    have h := (hσ p).comp (u := fun (x : ℕ → ℝ × T) n => (ENNReal.ofReal (x n).1, (x n).2))
      (by fun_prop)
    refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
      (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
    · filter_upwards [hfin] with d hd
      funext n
      simp only [Function.comp_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      rw [ENNReal.ofReal_toReal (hd.2 _).2]
    · filter_upwards [hfin] with d hd
      funext n
      simp only [Function.comp_apply]
      rw [ENNReal.ofReal_toReal (hd.2 _).2]
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_leafLabel_of_iIndepFun r 𝔡 hDm hD hDlaw
    (f := fun p d n => (U n d * ENNReal.ofReal (X p (d.2 n)), Φ p (d.2 n)))
    (g := fun _ d n => (U n d, d.2 n))
    (fun p => by have := hX p; have := hΦ p; fun_prop) (fun p => by fun_prop)
    (fun p => measurable_pi_iff.2 fun n => measurable_to_countable' fun m => hσm p n m) hσ'
  subst hu hlab
  exact ⟨π, hπm, hπo, hπ⟩

section Gaussian

variable {𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ))}
  {D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)}
  {u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞} {lab : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ}
  (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
    Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
  (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
    (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
  (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k)
  (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
  (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)

include h𝔡 hDm hD hDlaw hu hlab hζ0 hζ1 hmu

/-- **Bolthausen–Sznitman invariance of the weights of a cascade, before the normalization**
(Panchenko, Eq. (2.94)).  Let `w α` be the product of the points on the path to the leaf `α`, let
`η α i` be the standard Gaussian label of `α` at level `i`, and let `g α = ∑ i, δ i * η α i`.  Let
`b = ∑ i, δ i ^ 2 * ζ i`.  There is a random permutation `π` of the leaves that preserves the number
of common vertices of two leaves, such that the weights
`w (π α) * exp (t * g (π α) - t ^ 2 * b / 2)` with the shifted labels `η (π α) i - t * δ i * ζ i`
have, jointly for all the leaves `α` and all the levels `i`, the law of the weights `w α` with the
labels `η α i`.  The book states this for the field `g` in the place of the labels; the shift of the
labels shifts `g` by `t * b`. -/
theorem exists_perm_identDistrib_cascadeBranchWeight_tilt (δ : ℕ → ℝ) (t : ℝ) :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), (Measurable fun ω α => π ω α) ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α => (cascadeBranchWeight (u ω) (π ω α) * ENNReal.ofReal (Real.exp
            (t * ∑ i : Fin r, δ i * leafLabel (lab ω) (π ω α) i -
              t ^ 2 / 2 * ∑ i : Fin r, δ i ^ 2 * ζ i)),
          fun i : Fin r => leafLabel (lab ω) (π ω α) i - t * δ i * ζ i))
        (fun ω α => (cascadeBranchWeight (u ω) α, leafLabel (lab ω) α)) P P := by
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_cascade_marks_map r h𝔡 hDm hD hDlaw hu hlab
    hζ0 hζ1 hmu (X := fun p y => Real.exp (t * δ p * (y - t * δ p * ζ p / 2)))
    (fun p => by fun_prop) (fun p => .of_forall fun y => Real.exp_pos _)
    (Φ := fun p y => y - t * δ p * ζ p) (fun p => by fun_prop)
    fun p => gaussianReal_withDensity_cameronMartin_map_sub (ζ p) (t * δ p)
  have hG : Measurable fun (x : (Fin r → ℕ) → Fin r → ℝ≥0∞ × ℝ) α =>
      (∏ i, (x α i).1, fun i => (x α i).2) := by fun_prop
  refine ⟨π, hπm, hπo, ?_⟩
  convert hπ.comp hG using 1
  · funext ω α
    simp only [Function.comp_apply, Finset.prod_mul_distrib, Prod.mk.injEq, and_true]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine congrArg₂ (· * ·) rfl (congrArg (fun x => ENNReal.ofReal (Real.exp x)) ?_)
    exact Finset.sum_congr rfl fun i _ => by ring
  · rfl

/-- **The random permutation of the leaves** (Panchenko, Theorem 2.11).  Let `G α` be the weights of
a Ruelle cascade, `g α = ∑ i, δ i * η i` its Gaussian field, where `η i` is the label of `α` at
level `i`, and let `G_t α` be proportional to `G α * exp (t * g α)`.  Let `b = ∑ i, δ i ^ 2 * ζ i`.
There is a random permutation `π` of the leaves that preserves the number of common vertices,
`π α ∧ π β = α ∧ β`, such that the pairs `(G_t (π α), g (π α) - t * b)` have, jointly for all the
leaves `α`, the law of the pairs `(G α, g α)`.  In the notation of the book,
`δ i ^ 2 = q (i + 1) - q i`. -/
theorem exists_perm_identDistrib_cascadeGibbs_tilt (δ : ℕ → ℝ) (t : ℝ) :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), (Measurable fun ω α => π ω α) ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α => ((cascadeBranchWeight (u ω) (π ω α)).toReal *
              Real.exp (t * ∑ i : Fin r, δ i * leafLabel (lab ω) (π ω α) i) /
            ∑' β : Fin r → ℕ, (cascadeBranchWeight (u ω) β).toReal *
              Real.exp (t * ∑ i : Fin r, δ i * leafLabel (lab ω) β i),
          ∑ i : Fin r, δ i * leafLabel (lab ω) (π ω α) i - t * ∑ i : Fin r, δ i ^ 2 * ζ i))
        (fun ω α => ((cascadeBranchWeight (u ω) α).toReal /
            ∑' β : Fin r → ℕ, (cascadeBranchWeight (u ω) β).toReal,
          ∑ i : Fin r, δ i * leafLabel (lab ω) α i)) P P := by
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_cascadeBranchWeight_tilt r h𝔡 hDm hD hDlaw
    hu hlab hζ0 hζ1 hmu δ t
  have hN : Measurable fun (x : (Fin r → ℕ) → ℝ≥0∞ × (Fin r → ℝ)) α =>
      ((x α).1.toReal / ∑' β, (x β).1.toReal, ∑ i : Fin r, δ i * (x α).2 i) := by
    have : Measurable fun x : (Fin r → ℕ) → ℝ≥0∞ × (Fin r → ℝ) => ∑' β, (x β).1.toReal :=
      .tsum fun β => by fun_prop
    fun_prop
  refine ⟨π, hπm, hπo, ?_⟩
  convert hπ.comp hN using 1
  · funext ω α
    simp only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simp only [Real.exp_sub, ← mul_div_assoc, tsum_div_const]
    rw [div_div_div_cancel_right₀ (Real.exp_pos _).ne', (π ω).tsum_eq fun β =>
      (cascadeBranchWeight (u ω) β).toReal *
        Real.exp (t * ∑ i : Fin r, δ i * leafLabel (lab ω) β i)]
    refine congrArg _ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rfl

end Gaussian

end SpinGlasses

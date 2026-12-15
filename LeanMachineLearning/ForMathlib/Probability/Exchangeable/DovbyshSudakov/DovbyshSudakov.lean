/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.IdentDistribLimit
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.Separate
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.Curried
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakovGaussian
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakovLimit
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw

/-!
# The Dovbysh–Sudakov representation (Panchenko §1.5, Theorem 1.7)

Let `R = (R_{l, l'})` be a symmetric random array whose finite principal submatrices are almost
surely positive semidefinite and whose law is invariant under simultaneous permutations of finitely
many rows and columns.  Then, as an array indexed by `ℕ × ℕ`,
`R_{l, l'} =_d ⟨h (w, u_l, ·), h (w, u_{l'}, ·)⟩_{L²(0, 1)} + δ_{l, l'} a (w, u_l)`
for measurable `h : [0, 1]³ → ℝ` and `a : [0, 1]² → ℝ ≥ 0`, with `w` and `(u_l)` i.i.d. uniform.
Conditionally on `w` the pairs `(h (w, u_l, ·), a (w, u_l))` are i.i.d., with a law `η (w)` on
`L²(0, 1) × [0, ∞)`: the array is the Gram array of an i.i.d. sample of a random measure plus an
independent nonnegative diagonal.

## Proof (as in the book)

Given `R`, build the Gaussian array `g_{l, i}` with i.i.d. columns of covariance `R`
(`SpinGlasses.DovbyshSudakovGaussian`); it is separately exchangeable, so by Theorem 1.4
`g_{l, i} = τ (w, u_l, v_i, x_{l, i})` in law.  By the strong law of large numbers
`R_{l, l'} = lim n⁻¹ ∑_{i<n} g_{l, i} g_{l', i}`, and the same limit computed on the
Aldous–Hoover side (`SpinGlasses.DovbyshSudakovLimit`) is
`∫ h (w, u_l, v) h (w, u_{l'}, v) dv` for `l ≠ l'` and `∫∫ τ (w, u_l, v, x)² dx dv` for `l = l'`.
The difference of the latter and `∫ h (w, u_l, v)² dv` is `a (w, u_l) ≥ 0` (Jensen).

## Main declarations

* `ProbabilityTheory.exists_dovbysh_sudakov_representation`: Theorem 1.7.
* `ProbabilityTheory.exists_dovbysh_sudakov_representation_of_gram`: Theorem 1.7 for a law
  concentrated on positive semidefinite arrays with unit diagonal: then `a = 1 - ∫ h²` and every
  `h (w, u, ·)` lies in the unit ball of `L²(0, 1)`.
* `ProbabilityTheory.exists_dovbysh_sudakov_representation_of_gram_set`: the same for a law
  concentrated on the Gram set, the form of `SpinGlasses.exists_sk_asymptotic_overlap_law`.

## Implementation notes

* No integrability of `R` is assumed (as in the book).  Square-integrability of the sections
  `τ (w, a, ·, ·)` is *derived*: the empirical second moments of `g` converge, hence so do those
  of `τ`, and given `(w, u_0)` they are an i.i.d. nonnegative sequence, whose averages tend to
  `∞` if the section were not square-integrable
  (`ProbabilityTheory.ae_tendsto_atTop_mean_infinitePi_blocks`).  The function `h` is the partial
  integral of `τ`, modified on the null set where the section is not square-integrable, so that
  `h (w, a, ·) ∈ L²(0, 1)` for *every* `(w, a)`.
* `h (w, a, ·)` is stated as a measurable function with square-integrable sections rather than as
  an `Lp` element; the measurability of `(w, a) ↦ h (w, a, ·) ∈ L²(0, 1)` is not needed for the
  representation (it is needed for Lemma 1.7, the next milestone).
* The Gaussian array is built from the Cholesky factor of `R` (`Matrix.cholInf`), so every entry
  is a finite sum of i.i.d. Gaussians and no Kolmogorov extension is needed.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.5, Theorem 1.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter Set Function
open scoped unitInterval Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : Ω → ℕ → ℕ → ℝ}

/-- A measurable function of the first coordinate has the same law under `μ ⊗ ν` as under `μ`. -/
private lemma identDistrib_comp_fst {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace G] {μ : Measure α} (ν : Measure β) [IsProbabilityMeasure ν] {f : α → G}
    (hf : Measurable f) : IdentDistrib (fun z : α × β => f z.1) f (μ.prod ν) μ where
  aemeasurable_fst := (hf.comp measurable_fst).aemeasurable
  aemeasurable_snd := hf.aemeasurable
  map_eq := (Measure.map_map hf measurable_fst).symm.trans
    (congrArg (Measure.map f) (measurePreserving_fst (μ := μ) (ν := ν)).map_eq)

/-- The Aldous–Hoover array of `exists_aldousHoover_representation_separately` has the same law when
the column variables and the cell variables are taken from one i.i.d. family. -/
private lemma identDistrib_aldousHooverArray_sum {τ : I × I × I × I → ℝ} (hτ : Measurable τ) :
    IdentDistrib
      (fun (η : (I × ((ℕ → I) × (ℕ → I))) × (ℕ × ℕ → I)) (p : ℕ × ℕ) =>
        τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p))
      (fun (m : (I × (ℕ → I)) × (ℕ ⊕ ℕ × ℕ → I)) (p : ℕ × ℕ) =>
        τ (m.1.1, m.1.2 p.1, m.2 (Sum.inl p.2), m.2 (Sum.inr p)))
      (((volume : Measure I).prod ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => (volume : Measure I)))
      (((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).prod
        (Measure.infinitePi fun _ : ℕ ⊕ ℕ × ℕ => (volume : Measure I))) := by
  have hm : Measurable fun (η : (I × ((ℕ → I) × (ℕ → I))) × (ℕ × ℕ → I)) (p : ℕ × ℕ) =>
      τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p) := by fun_prop
  exact (hasLaw_map hm.aemeasurable).identDistrib
    ((hasLaw_map hm.aemeasurable).comp (measurePreserving_aldousHooverNoise volume).hasLaw)

/-- The array `(∫ h (w, u_l, v) h (w, u_{l'}, v) dv + δ_{l, l'} a (w, u_l))_{l, l'}` is a measurable
function of `w` and `(u_l)_l`. -/
private lemma measurable_sectionGramArray {h : I × I × I → ℝ} {a : I × I → ℝ} (hh : Measurable h)
    (ha : Measurable a) :
    Measurable fun (η : I × (ℕ → I)) (p : ℕ × ℕ) =>
      (∫ v, h (η.1, η.2 p.1, v) * h (η.1, η.2 p.2, v)) +
        if p.1 = p.2 then a (η.1, η.2 p.1) else 0 := by
  refine measurable_pi_iff.2 fun p => Measurable.add ?_ (by split_ifs <;> fun_prop)
  have h1 : Measurable fun x : (I × (ℕ → I)) × I =>
      h (x.1.1, x.1.2 p.1, x.2) * h (x.1.1, x.1.2 p.2, x.2) := by fun_prop
  exact h1.integral_prod_right'

/-- **Theorem 1.7 (Dovbysh–Sudakov representation), in terms of functions.**  Let `R` be a random
array whose finite principal submatrices are almost surely positive semidefinite and whose law is
invariant under simultaneous permutations of finitely many rows and columns.  Then `R` has the law
of `(∫ h (w, u_l, v) h (w, u_{l'}, v) dv + δ_{l, l'} a (w, u_l))_{l, l'}` for measurable `h` with
square-integrable sections and `a ≥ 0`, with `w` and `(u_l)` i.i.d. uniform.  The form of the book,
with a random measure on `L²(0, 1) × ℝ`, is `ProbabilityTheory.exists_dovbysh_sudakov_measure`. -/
theorem exists_dovbysh_sudakov_representation (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ (h : I × I × I → ℝ) (a : I × I → ℝ), Measurable h ∧ Measurable a ∧ (∀ q : I × I, 0 ≤ a q) ∧
      (∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) ∧
      IdentDistrib (fun ω (p : ℕ × ℕ) => R ω p.1 p.2)
        (fun (η : I × (ℕ → I)) (p : ℕ × ℕ) =>
          (∫ v, h (η.1, η.2 p.1, v) * h (η.1, η.2 p.2, v)) +
            if p.1 = p.2 then a (η.1, η.2 p.1) else 0) P
        ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) := by
  have hexch' := fun e : ℕ ≃ ℕ => identDistrib_diag_injective_of_finite_perm hR hexch e.injective
  have hRm : Measurable R := by fun_prop
  -- the Gaussian array `s` with covariance `R`, and its Aldous–Hoover representation
  set γ := Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1 with hγ
  set s : ℕ × ℕ → Ω × (ℕ → ℕ → ℝ) → ℝ := fun p z =>
    ∑ k ∈ range (p.1 + 1), cholInf (R z.1) p.1 k * z.2 p.2 k with hs
  have hsm : ∀ p, Measurable (s p) := fun p =>
    Finset.measurable_sum _ fun k _ => ((measurable_cholInf p.1 k).comp
      (hRm.comp measurable_fst)).mul (by fun_prop)
  have hexchG := identDistrib_gaussianArray_separately hR hpsd hexch' (s := s) fun _ _ => rfl
  obtain ⟨τ, hτ, hid₀⟩ := exists_aldousHoover_representation_separately (P := P.prod γ) hsm
    fun e₁ e₂ _ _ => hexchG e₁ e₂
  have hid := hid₀.trans (identDistrib_aldousHooverArray_sum hτ)
  -- the empirical covariances of `s` converge to `R`
  have hlimG : ∀ᵐ z ∂P.prod γ, ∀ p : ℕ × ℕ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, s (p.1, i) z * s (p.2, i) z) atTop (𝓝 (R z.1 p.1 p.2)) :=
    ae_all_iff.2 fun p => ae_tendsto_gaussianArray_mean hR hpsd (fun _ _ => rfl) p.1 p.2
  -- hence the sections of `τ` are square-integrable, and its empirical covariances converge
  have hfin := hid.ae_snd (p := fun y => ∃ c : ℝ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, y (0, i) * y (0, i)) atTop (𝓝 c))
    (measurableSet_exists_tendsto fun n => by fun_prop) (hlimG.mono fun z hz => ⟨_, hz (0, 0)⟩)
  obtain ⟨h, a, hhm, ham, ha0, hhint, hlimAH⟩ := exists_ae_tendsto_mean_aldousHoover
    (volume : Measure I) hτ (ae_integrable_section_of_ae_exists_tendsto volume hτ hfin)
  refine ⟨h, a, hhm, ham, ha0, hhint, ?_⟩
  -- the limits of the empirical covariances on the two sides have the same law
  have hlim := hid.of_ae_tendsto_comp (l := atTop)
    (F := fun (n : ℕ) (y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) =>
      (n : ℝ)⁻¹ * ∑ i ∈ range n, y (p.1, i) * y (p.2, i)) (fun n => by fun_prop)
    (hlimG.mono fun z hz => tendsto_pi_nhds.2 hz)
    (hlimAH.mono fun m hm => tendsto_pi_nhds.2 fun p => hm p.1 p.2)
  exact ((identDistrib_comp_fst γ (by fun_prop)).symm.trans hlim).trans
    (identDistrib_comp_fst _ (measurable_sectionGramArray hhm ham))

/-- Set a function on `[0, 1]³` to zero on the sections `h (w, u, ·)` which are not in the unit ball
of `L²(0, 1)`. -/
private lemma exists_measurable_section_le_one {h : I × I × I → ℝ} (hh : Measurable h)
    (hint : ∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) :
    ∃ h' : I × I × I → ℝ, Measurable h' ∧
      (∀ q : I × I, Integrable (fun v => h' (q.1, q.2, v) ^ 2)) ∧
      (∀ q : I × I, ∫ v, h' (q.1, q.2, v) ^ 2 ≤ 1) ∧
      ∀ q : I × I, ∫ v, h (q.1, q.2, v) ^ 2 ≤ 1 → ∀ v, h' (q.1, q.2, v) = h (q.1, q.2, v) := by
  classical
  set S : Set (I × I) := {q | ∫ v, h (q.1, q.2, v) ^ 2 ≤ 1} with hS
  have hsq : Measurable fun p : (I × I) × I => h (p.1.1, p.1.2, p.2) ^ 2 := by fun_prop
  have hSm : MeasurableSet S := measurableSet_le hsq.integral_prod_right' measurable_const
  set h' : I × I × I → ℝ := fun q => if (q.1, q.2.1) ∈ S then h q else 0 with hh'
  have heq : ∀ q ∈ S, ∀ v, h' (q.1, q.2, v) = h (q.1, q.2, v) := fun q hq v => by simp [hh', hq]
  have hzero : ∀ q ∉ S, ∀ v, h' (q.1, q.2, v) = 0 := fun q hq v => by simp [hh', hq]
  refine ⟨h', Measurable.ite (hSm.preimage (by fun_prop)) hh measurable_const, fun q => ?_,
    fun q => ?_, heq⟩
  all_goals by_cases hq : q ∈ S
  · simpa only [heq q hq] using hint q
  · simp [hzero q hq]
  · simp only [heq q hq]
    exact hq
  · simp [hzero q hq]

/-- **Dovbysh–Sudakov representation of an exchangeable Gram-type law.**  Let `Λ` be a probability
measure on arrays, concentrated on arrays with positive semidefinite finite principal submatrices
and unit diagonal, and invariant under the diagonal action of the permutations of finitely many
indices.  Then `Λ` is the law of
the off-diagonal Gram array `(∫ h (w, u_l, v) h (w, u_{l'}, v) dv)_{l ≠ l'}` (with unit diagonal)
of an i.i.d. sample `h (w, u_l, ·)` from a random probability measure `η (w)` on the unit ball of
`L²(0, 1)`: the parameter `w` is the randomness of the asymptotic Gibbs measure.  Every
`h (w, u, ·)` lies in the unit ball, `∫ h (w, u, v)² dv ≤ 1`, because the diagonal residual
`a = 1 - ∫ h²` is nonnegative. -/
theorem exists_dovbysh_sudakov_representation_of_gram {Λ : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure Λ]
    (hK : ∀ᵐ A ∂Λ, (∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef) ∧ ∀ l, A l l = 1)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      Λ.map (fun A l l' => A (e l) (e l')) = Λ) :
    ∃ h : I × I × I → ℝ, Measurable h ∧ (∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) ∧
      (∀ q : I × I, ∫ v, h (q.1, q.2, v) ^ 2 ≤ 1) ∧
      Λ = Measure.map (fun (η : I × (ℕ → I)) (l l' : ℕ) =>
          if l = l' then (1 : ℝ) else ∫ v, h (η.1, η.2 l, v) * h (η.1, η.2 l', v))
        ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) := by
  have hR : ∀ l l', Measurable fun A : ℕ → ℕ → ℝ => A l l' := fun l l' => by fun_prop
  have hm : ∀ e : ℕ ≃ ℕ, Measurable fun (A : ℕ → ℕ → ℝ) l l' => A (e l) (e l') := fun e => by
    fun_prop
  obtain ⟨h, a, hhm, ham, ha0, hhint, hid⟩ := exists_dovbysh_sudakov_representation
    (P := Λ) (R := fun A => A) hR (hK.mono fun A hA => hA.1)
    (fun e he => ⟨(hm e).aemeasurable, aemeasurable_id, (hexch e he).trans Measure.map_id.symm⟩)
  -- the diagonal is `1`, hence `h (w, u_l, ·)` is in the unit ball
  have hdiag := hid.ae_snd (p := fun x => ∀ l, x (l, l) = 1)
    (by simp only [ofPred_forall]; exact MeasurableSet.iInter fun l =>
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
    (hK.mono fun A hA l => hA.2 l)
  obtain ⟨h', hh'm, hh'int, hh'le, hh'eq⟩ := exists_measurable_section_le_one hhm hhint
  refine ⟨h', hh'm, hh'int, hh'le, ?_⟩
  have hc : Measurable fun (x : ℕ × ℕ → ℝ) (l l' : ℕ) => x (l, l') := by fun_prop
  calc Λ = (Λ.map fun A p => A p.1 p.2).map fun x l l' => x (l, l') :=
        ((MeasurableEquiv.curry ℕ ℕ ℝ).map_map_symm (ν := Λ)).symm
    _ = _ := by
        rw [hid.map_eq, AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hid.aemeasurable_snd]
        refine Measure.map_congr ?_
        filter_upwards [hdiag] with η hη
        have hball : ∀ l v, h' (η.1, η.2 l, v) = h (η.1, η.2 l, v) := fun l =>
          hh'eq (η.1, η.2 l) (by
            have h1 := hη l
            simp only [ite_true, ← sq] at h1
            linarith [ha0 (η.1, η.2 l)])
        funext l l'
        by_cases hll' : l = l'
        · subst hll'
          simpa using hη l
        · simp [hll', hball]

/-- **Dovbysh–Sudakov representation of an exchangeable law on the Gram set.** This is the form of
the limits of `SpinGlasses.exists_tendsto_exchangeable_gram_arrays` and of the asymptotic overlap
law `SpinGlasses.exists_sk_asymptotic_overlap_law`: a probability measure `μ` concentrated on the
(closed) set of Gram-type arrays and invariant under the diagonal action of the permutations of
finitely many indices is the law of the Gram array of an i.i.d. sample from a random probability
measure on the unit ball of `L²(0, 1)`. -/
theorem exists_dovbysh_sudakov_representation_of_gram_set {μ : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure μ]
    (hK : μ {A : ℕ → ℕ → ℝ | (∀ l l', A l l' = A l' l) ∧ (∀ l, A l l = 1) ∧
      (∀ l l', |A l l'| ≤ 1) ∧ ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef} = 1)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      μ.map (fun A l l' => A (e l) (e l')) = μ) :
    ∃ h : I × I × I → ℝ, Measurable h ∧ (∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) ∧
      (∀ q : I × I, ∫ v, h (q.1, q.2, v) ^ 2 ≤ 1) ∧
      μ = Measure.map (fun (η : I × (ℕ → I)) (l l' : ℕ) =>
          if l = l' then (1 : ℝ) else ∫ v, h (η.1, η.2 l, v) * h (η.1, η.2 l', v))
        ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) :=
  exists_dovbysh_sudakov_representation_of_gram
    (Filter.Eventually.mono ((mem_ae_iff_prob_eq_one
      isCompact_setOf_gram_array.isClosed.measurableSet).2 hK) fun _ h => ⟨h.2.2.2, h.2.1⟩) hexch

end ProbabilityTheory

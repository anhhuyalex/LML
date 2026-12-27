/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# Lower semicontinuity of the perceptron functional and existence of a minimizer

The variational value of the Ising perceptron is the infimum of `α V(p) + S(p)` over the monotone
paths `p : (0, 1) → [0, 1]`, where `V` is the pattern recursion, or its mean over random activation
functions, and `S` is the Ising entropy. Under convergence almost everywhere, `V` is continuous and
`S`, as a supremum of continuous functions, is lower semicontinuous. The monotone paths are compact,
so the infimum is attained.

The overlap laws with the Ghirlanda–Guerra identities form a compact set, and their quantile paths
depend continuously on the law. So the laws whose quantile path is a minimizer form a compact set.

These facts use only the continuity of `V`, so they are stated for every functional with this
property (`SpinGlasses.IsPathContinuous`).

## Main results

* `SpinGlasses.IsPathContinuous`: functionals that are continuous along monotone paths.
* `SpinGlasses.isPathContinuous_monotonePathRecursion`,
  `SpinGlasses.isPathContinuous_integral_monotonePathRecursion`: the pattern recursion, and its mean
  over random activation functions.
* `SpinGlasses.IsPathContinuous.add_isingEntropy_le_of_ae_tendsto`: the functional is lower
  semicontinuous.
* `SpinGlasses.IsPathContinuous.exists_isMonotonePath_eq`,
  `SpinGlasses.exists_isMonotonePath_eq_perceptronParisiValue`,
  `SpinGlasses.exists_isMonotonePath_eq_randomPerceptronParisiValue`: a minimizer exists.
* `SpinGlasses.IsPathContinuous.exists_isStepPath_lt_one_add_lt`: step paths with values less than
  `1` are enough for the infimum, with the conjugate of any functional in place of the entropy.
* `SpinGlasses.IsPathContinuous.add_isingEntropy_le_of_tendsto_overlapLaw`: lower semicontinuity in
  the overlap law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

namespace SpinGlasses

/-- Bounded monotone paths that converge almost everywhere converge in the mean. -/
theorem tendsto_integral_abs_sub_of_ae_tendsto {T : ℝ} {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n))
    (hp : IsMonotonePath T p)
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u))) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, |q n u - p u|) atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h : Tendsto (fun n => ∫ u in Ioo (0 : ℝ) 1, |q n u - p u|) atTop
      (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => T) (fun n =>
      ((hq n).aemeasurable.sub hp.aemeasurable).aestronglyMeasurable.norm) (integrable_const _)
      (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
      (hlim.mono fun u hu => ?_)
    · have h1 := (hq n).mem_Icc u hu
      have h2 := hp.mem_Icc u hu
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · simpa using (hu.sub_const (p u)).abs
  rwa [integral_zero] at h

/-- A functional `V` of paths `(0, 1) → [0, T]` is **continuous along monotone paths** if
`V (q n) → V p` whenever the monotone paths `q n` converge to the monotone path `p` almost
everywhere. -/
def IsPathContinuous (T : ℝ) (V : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ ⦃q : ℕ → ℝ → ℝ⦄ ⦃p : ℝ → ℝ⦄, (∀ n, IsMonotonePath T (q n)) → IsMonotonePath T p →
    (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u))) →
      Tendsto (fun n => V (q n)) atTop (𝓝 (V p))

theorem isPathContinuous_def (T : ℝ) (V : (ℝ → ℝ) → ℝ) : IsPathContinuous T V ↔
    ∀ ⦃q : ℕ → ℝ → ℝ⦄ ⦃p : ℝ → ℝ⦄, (∀ n, IsMonotonePath T (q n)) → IsMonotonePath T p →
      (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u))) →
        Tendsto (fun n => V (q n)) atTop (𝓝 (V p)) := Iff.rfl

/-- **The value of the recursion is continuous** along monotone paths, for every measurable function
of linear growth. -/
theorem isPathContinuous_monotonePathRecursion {f : ℝ → ℝ} (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (T : ℝ) :
    IsPathContinuous T fun p => monotonePathRecursion f T p := by
  refine fun q p hq hp hlim => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_abs_monotonePathRecursion_sub_lt hf hO T hε
  filter_upwards [(tendsto_integral_abs_sub_of_ae_tendsto hq hp hlim).eventually_lt_const hδ]
    with n hn
  exact h hp (hq n) hn

/-- **The mean value over random activation functions is continuous** along monotone paths, for
uniformly bounded activation functions. -/
theorem isPathContinuous_integral_monotonePathRecursion {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsFiniteMeasure ν] {f : Θ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hC : ∀ θ x, |f θ x| ≤ C) (T : ℝ) :
    IsPathContinuous T fun p => ∫ θ, monotonePathRecursion (f θ) T p ∂ν := fun _ _ hq hp hlim =>
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (integrable_monotonePathRecursion_left hf hC (hq n)).aestronglyMeasurable)
    (integrable_const C)
    (fun n => ae_of_all _ fun θ => abs_monotonePathRecursion_le hf.of_uncurry_left (hC θ) (hq n))
    (ae_of_all _ fun θ => isPathContinuous_monotonePathRecursion hf.of_uncurry_left
      (isBigO_one_add_abs_of_forall_abs_le (hC θ)) T hq hp hlim)

namespace IsPathContinuous

variable {T : ℝ} {V : (ℝ → ℝ) → ℝ}

/-- A constant multiple of a functional that is continuous along monotone paths. -/
protected theorem const_mul (hV : IsPathContinuous T V) (a : ℝ) :
    IsPathContinuous T fun p => a * V p :=
  fun _ _ hq hp hlim => (hV hq hp hlim).const_mul a

/-- The functional has the same value at monotone paths that are equal almost everywhere. -/
theorem congr_ae (hV : IsPathContinuous T V) {p p' : ℝ → ℝ} (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p') (h : p =ᵐ[volume.restrict (Ioo 0 1)] p') : V p = V p' :=
  tendsto_nhds_unique tendsto_const_nhds (hV (q := fun _ => p) (fun _ => hp) hp'
    (h.mono fun u hu => by rw [hu]; exact tendsto_const_nhds))

/-- **The functional `V(p) + S(p)` is lower semicontinuous** for the convergence almost everywhere
of monotone paths, if `V` is continuous. -/
theorem add_isingEntropy_le_of_ae_tendsto (hV : IsPathContinuous T V) {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T p)
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u)))
    {c : ℕ → ℝ} {c' : ℝ} (hc : Tendsto c atTop (𝓝 c'))
    (h : ∀ᶠ n in atTop, (V (q n) : EReal) + isingEntropy (q n) ≤ c n) :
    (V p : EReal) + isingEntropy p ≤ c' := by
  have h1 : isingEntropy p ≤ ((c' - V p : ℝ) : EReal) := stepPathConjugate_le_of_ae_tendsto
    (Ln := fun _ => isingFieldFunctional) (fun _ => tendsto_const_nhds) hq hlim
    (c := fun n => ((c n - V (q n) : ℝ) : EReal))
    ((continuous_coe_real_ereal.tendsto _).comp (hc.sub (hV hq hp hlim)))
    (h.mono fun n hn => by
      rw [EReal.coe_sub]
      exact EReal.le_sub_iff_add_le (by simp) (by simp) |>.2 (by rwa [add_comm]))
  refine (add_le_add_right h1 _).trans_eq ?_
  rw [← EReal.coe_add, add_sub_cancel]

/-- **Existence of a minimizer.** If the infimum of `V(p) + S(p)` over the monotone paths
`p : (0, 1) → [0, T]` is a real number `P`, then it is attained. -/
theorem exists_isMonotonePath_eq (hV : IsPathContinuous T V) {P : ℝ}
    (hP : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P) :
    ∃ p, IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P := by
  have hlt (n : ℕ) : ∃ q, IsMonotonePath T q ∧
      (V q : EReal) + isingEntropy q < ((P + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    have h : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) <
        ((P + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hP, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right _ Nat.one_div_pos_of_nat
    obtain ⟨q, h⟩ := iInf_lt_iff.1 h
    obtain ⟨hq, h⟩ := iInf_lt_iff.1 h
    exact ⟨q, hq, h⟩
  choose q hq hqn using hlt
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto hq
  refine ⟨p, hp, le_antisymm ?_ (hP ▸ iInf₂_le p hp)⟩
  refine hV.add_isingEntropy_le_of_ae_tendsto (fun n => hq (φ n)) hp
    ((ae_restrict_mem measurableSet_Ioo).mono hlim) (c := fun n => _) ?_
    (.of_forall fun n => (hqn (φ n)).le)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop |>.const_add
    P

/-- **Step paths with values less than `1` are enough.** Let `V` be continuous along monotone paths,
and let `S` be the conjugate of any functional. If `V(q) + S(q) < x` for a monotone path `q` with
values in `[0, 1]`, then also `V(p) + S(p) < x` for a step path `p` with values less than `1`. -/
theorem exists_isStepPath_lt_one_add_lt (hV : IsPathContinuous 1 V)
    (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) {x : ℝ}
    (h : (V q : EReal) + stepPathConjugate L q < x) :
    ∃ (k : ℕ) (ζ p : ℕ → ℝ), IsStepPath k ζ p ∧ p k < 1 ∧
      (V (stepPath k ζ p) : EReal) + stepPathConjugate L (stepPath k ζ p) < x := by
  have htop : stepPathConjugate L q ≠ ⊤ := fun ht => by
    rw [ht, EReal.coe_add_top] at h
    exact not_top_lt h
  lift stepPathConjugate L q to ℝ using ⟨htop, stepPathConjugate_ne_bot L q⟩ with s hs
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hq.exists_seq_isStepPath
  have hd (n : ℕ) : eLpNorm (stepPath (n + 1) (ξ n) (r n) - q) 1 (volume.restrict (Ioo 0 1)) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1, |stepPath (n + 1) (ξ n) (r n) u - q u|) := by
    have hi := ((hr n).1.isMonotonePath (hr n).2.1).integrableOn_Ioo.sub hq.integrableOn_Ioo
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rfl
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (g := q)
    (f := fun n => stepPath (n + 1) (ξ n) (r n)) (μ := volume.restrict (Ioo 0 1)) one_ne_zero (by
    simpa only [hd, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlr)).exists_seq_tendsto_ae
  have hc (n : ℕ) : 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])),
      sub_lt_self 1 (by positivity)⟩
  have hclim : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using ((tendsto_atTop_add_const_right _ 2
      tendsto_natCast_atTop_atTop).const_div_atTop (1 : ℝ)).const_sub 1
  have hp (n : ℕ) := (hr (φ n)).1.const_mul (hc n).1.le
  have hp1 (n : ℕ) := (mul_le_of_le_one_right (hc n).1.le (hr (φ n)).2.1).trans_lt (hc n).2
  have hVlim := hV (fun n => (hp n).isMonotonePath (hp1 n).le) hq (hlim.mono fun u hu => by
    simpa only [stepPath_const_mul, one_mul] using hclim.mul hu)
  have h' : V q + s < x := EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_add])
  obtain ⟨n, hn⟩ := ((hVlim.add_const s).eventually (gt_mem_nhds h')).exists
  refine ⟨_, _, _, hp n, hp1 n, lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 hn)⟩
  rw [EReal.coe_add, hs]
  refine add_le_add_right (stepPathConjugate_mono L (hp n).monotone_stepPath.intervalIntegrable
    hq.intervalIntegrable fun u hu => ?_) _
  rw [stepPath_const_mul]
  exact (mul_le_of_le_one_left ((hr (φ n)).1.stepPath_nonneg u) (hc n).2.le).trans
    ((hr (φ n)).2.2 u hu)

end IsPathContinuous

/-- **The variational problem of the Ising perceptron has a minimizer:** for every measurable
function of linear growth and every `α ≥ 0` there is a monotone path `p : (0, 1) → [0, 1]` with
`α V(p) + S(p) = 𝒫(α)`. -/
theorem exists_isMonotonePath_eq_perceptronParisiValue {f : ℝ → ℝ} (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {α : ℝ} (hα : 0 ≤ α) : ∃ p, IsMonotonePath 1 p ∧
      ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue f α :=
  ((isPathContinuous_monotonePathRecursion hf hO 1).const_mul α).exists_isMonotonePath_eq
    ((iInf_isMonotonePath_eq hf hO α).trans (coe_perceptronParisiValue hf hO hα).symm)

/-- **The variational problem for random activation functions has a minimizer,** if the activation
functions are uniformly bounded and `α ≥ 0`. -/
theorem exists_isMonotonePath_eq_randomPerceptronParisiValue {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hC : ∀ θ x, |f θ x| ≤ C) {α : ℝ}
    (hα : 0 ≤ α) : ∃ p, IsMonotonePath 1 p ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α :=
  ((isPathContinuous_integral_monotonePathRecursion hf hC 1).const_mul α).exists_isMonotonePath_eq
    ((iInf_isMonotonePath_eq_random hf hC α).trans
      ((IsIntegrableActivation.of_abs_le hf hC).coe_randomPerceptronParisiValue hα).symm)

/-! ### The functional at the quantile path of an overlap law -/

/-- Every monotone path `p : (0, 1) → [0, 1]` is the quantile path of an overlap law with the
Ghirlanda–Guerra identities. -/
theorem IsMonotonePath.exists_isGhirlandaGuerraOverlapLaw {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _) ∧
      IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p := by
  obtain ⟨Γ, hΓ, h⟩ := SpinGlasses.exists_isGhirlandaGuerraOverlapLaw (q := 1)
    (ζ := ⟨(volume.restrict (Ioo (0 : ℝ) 1)).map p,
      hp.isProbabilityMeasure_map⟩) hp.ae_map_mem_Icc
  refine ⟨Γ, hΓ, hp, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, h]
  rfl

namespace IsPathContinuous

variable {V : (ℝ → ℝ) → ℝ} (hV : IsPathContinuous 1 V)
include hV

/-- The functional has the same value at all quantile paths of a law. -/
theorem add_isingEntropy_eq_of_isQuantilePath {Γ : Measure (ℕ → ℕ → ℝ)} {p p' : ℝ → ℝ}
    (hp : IsQuantilePath Γ p) (hp' : IsQuantilePath Γ p') :
    (V p : EReal) + isingEntropy p = (V p' : EReal) + isingEntropy p' := by
  rw [hV.congr_ae hp.isMonotonePath hp'.isMonotonePath (hp.ae_eq hp'),
    isingEntropy_congr_ae (hp.ae_eq hp')]

/-- **Lower semicontinuity in the overlap law.** Let the Ghirlanda–Guerra overlap laws `Γ n`
converge to `Γ'`, and let the functional at the quantile path of `Γ n` be at most `c n`, with
`c n → c'`. Then the functional at the quantile path of `Γ'` is at most `c'`. -/
theorem add_isingEntropy_le_of_tendsto_overlapLaw {Γ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Γ atTop (𝓝 Γ')) {q : ℕ → ℝ → ℝ}
    {p : ℝ → ℝ} (hq : ∀ n, IsQuantilePath (Γ n : Measure (ℕ → ℕ → ℝ)) (q n))
    (hp : IsQuantilePath (Γ' : Measure (ℕ → ℕ → ℝ)) p) {c : ℕ → ℝ} {c' : ℝ}
    (hc : Tendsto c atTop (𝓝 c'))
    (h : ∀ᶠ n in atTop, (V (q n) : EReal) + isingEntropy (q n) ≤ c n) :
    (V p : EReal) + isingEntropy p ≤ c' :=
  hV.add_isingEntropy_le_of_ae_tendsto (fun n => (hq n).isMonotonePath) hp.isMonotonePath
    (IsQuantilePath.ae_tendsto hlim hq hp) hc h

/-- The Ghirlanda–Guerra overlap laws at whose quantile paths the functional is at most `P` form a
closed set. -/
theorem isClosed_setOf_overlapLaw_add_isingEntropy_le (P : ℝ) :
    IsClosed {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) |
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        (V p : EReal) + isingEntropy p ≤ P} := by
  refine IsSeqClosed.isClosed fun Γ Γ' hΓ hlim => ?_
  have hΓ' := (isCompact_setOf_isGhirlandaGuerraOverlapLaw 1).isClosed.mem_of_tendsto hlim
    (.of_forall fun n => (hΓ n).1)
  choose p hp using fun n => exists_isQuantilePath (hΓ n).1
  exact ⟨hΓ', fun p' hp' => hV.add_isingEntropy_le_of_tendsto_overlapLaw hlim hp hp'
    tendsto_const_nhds (.of_forall fun n => (hΓ n).2 _ (hp n))⟩

/-- **Closed sets without minimizers keep a distance from the infimum.** If the functional is larger
than `P` at the quantile paths of all Ghirlanda–Guerra laws in the closed set `C`, then it is larger
than `P + t` at all these paths, for some `t > 0`. -/
theorem exists_pos_forall_lt_add_isingEntropy {P : ℝ} {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))}
    (hC : IsClosed C)
    (hmin : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → ¬(V p : EReal) + isingEntropy p ≤ P) :
    ∃ t > 0, ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬(V p : EReal) + isingEntropy p ≤ ((P + t : ℝ) : EReal) := by
  by_contra! hcon
  choose Γ hΓC hΓ p hp hle using fun n : ℕ => hcon _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → ℝ))
  obtain ⟨Γ', hΓ', φ, hφ, hlim⟩ :=
    (isCompact_setOf_isGhirlandaGuerraOverlapLaw 1).tendsto_subseq hΓ
  obtain ⟨p', hp'⟩ := exists_isQuantilePath hΓ'
  refine hmin Γ' (hC.mem_of_tendsto hlim (.of_forall fun n => hΓC _)) hΓ' p' hp' ?_
  refine hV.add_isingEntropy_le_of_tendsto_overlapLaw hlim (fun n => hp (φ n)) hp'
    (c := fun n => _) ?_ (.of_forall fun n => hle (φ n))
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).const_add P

end IsPathContinuous

end SpinGlasses

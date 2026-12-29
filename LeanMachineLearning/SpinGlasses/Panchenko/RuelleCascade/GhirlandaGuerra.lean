/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinTelescope
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.Kernel.SumSmulDirac
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.BolthausenSznitman
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafField
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.ParisiRecursion
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass

/-!
# The Ghirlanda–Guerra identities for a Ruelle cascade

Let `G ω` be the probability measure on the leaves `Fin r → ℕ` that gives each leaf its normalized
cascade weight, and let `σ 0, σ 1, …` be a sample from it. Let `R l l'` be the number of common
vertices of `σ l` and `σ l'`. Theorem 2.10 of Panchenko's book states that the law of the array `R`
satisfies the Ghirlanda–Guerra identities.

The proof adds independent Gaussian labels, which give a Gaussian field `g` on the leaves. The Gibbs
average of `F g (σ k₀)`, with the weights `w α * exp (g α)`, is computed in two ways. Gaussian
integration by parts gives the covariances of the field. Lemma 2.5 gives the number
`∑ i, δ i ^ 2 * ζ i`. By Theorem 2.11 the remaining averages do not change if the factor `exp (g α)`
is removed (`SpinGlasses.integral_cascade_replica_identity`). If only the increment `j` of the field
is not zero, the covariance is the indicator of the event that two leaves have more than `j` common
vertices. The identities for these events, for all `j`, are the theorem.

## Main results

* `SpinGlasses.integral_cascade_replica_identity`: the identity for a general covariance.
* `SpinGlasses.ghirlandaGuerra_cascade`: Theorem 2.10.
* `SpinGlasses.integral_integral_cascade_pair_eq_sum`: the average of a function of the overlap of
  two replicas.
* `SpinGlasses.measureReal_cascade_lt_overlap`, `SpinGlasses.measureReal_cascade_overlap_eq`: the
  law of the overlap of two replicas, Eq. (2.82).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3, Theorem 2.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Fin
open scoped ENNReal NNReal

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (r : ℕ) {ζ : ℕ → ℝ}
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}

/-- The normalized weights of the leaves as quotients of real numbers, if the weights before the
normalization are finite. -/
theorem gibbsWeight_eq_div {v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hv : ∀ α : Fin r → ℕ, ∏ i, leafLabel v α i ≠ ∞) (δ : ℕ → ℝ) (t : ℝ)
    (ℓ : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ) (α : Fin r → ℕ) :
    gibbsWeight(r, δ, t, v, ℓ; α) =
      (∏ i, leafLabel v α i).toReal * Real.exp (t * ∑ i : Fin r, δ i * leafLabel ℓ α i) /
        ∑' β : Fin r → ℕ, (∏ i, leafLabel v β i).toReal *
          Real.exp (t * ∑ i : Fin r, δ i * leafLabel ℓ β i) := by
  rw [ENNReal.toReal_div, ENNReal.tsum_toReal_eq fun β =>
    ENNReal.mul_ne_top (hv β) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

section Identity

variable (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)

include hζ0 hζ1

/-- The averages of a function of the numbers of common vertices of the replicas are the same with
and without the factor `exp (t * g α)` in the weights. They converge absolutely almost surely and
are integrable. -/
theorem integral_cascade_gibbs_overlap (hu : HasLaw u cascadeLaw(ζ) P)
    (δ : ℕ → ℝ) (t : ℝ) {K : Type*} [Fintype K] (F : (K → K → Fin (r + 1)) → ℝ) :
    (∀ᵐ z ∂cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1),
      Summable fun σ : K → Fin r → ℕ => (∏ k, gibbsWeight(r, δ, t, z.1, z.2; σ k)) *
        F fun k l => prefixOverlap (σ k) (σ l)) ∧
    Integrable (fun z => ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, z.1, z.2; σ k)) *
      F fun k l => prefixOverlap (σ k) (σ l))
        (cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)) ∧
    ∫ z, ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, z.1, z.2; σ k)) *
      F (fun k l => prefixOverlap (σ k) (σ l))
        ∂cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1) =
    ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, u ω; σ k)) *
      F (fun k l => prefixOverlap (σ k) (σ l)) ∂P := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun Q => ‖F Q‖₊
  have h := integral_cascade_gibbs_tilt r hζ0 hζ1 (ζ := ζ)
    (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1))) δ t
    (H := fun Q (_ : K → Fin r → ℝ) => F Q) (fun Q => measurable_const) (C := M) (by simp)
    fun α => (lintegral_mono fun _ => ENNReal.coe_le_coe.2 (hM _)).trans (by simp)
  refine ⟨h.1, h.2.1, h.2.2.1.trans ?_⟩
  have hm : Measurable fun v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ => ∑' σ : K → Fin r → ℕ,
      (∏ k, cascadeWeight(r, v; σ k)) * F (fun k l => prefixOverlap (σ k) (σ l)) :=
    .tsum fun σ => by fun_prop
  exact ((hasLaw_fst_prod _ _).integral_comp hm.aestronglyMeasurable).trans
    (hu.integral_comp hm.aestronglyMeasurable).symm

variable (hmono : StrictMonoOn ζ (Set.Iio r))

include hmono

/-- **The replica identity for a general covariance.** Let `Q m = ∑ i < m, δ i ^ 2` and
`b = ∑ i, δ i ^ 2 * ζ i`. Let `F` be a function of the numbers of common vertices of the replicas
`σ k`, `k ∈ K`, let `k₀` be one of them, and let `σ'` be a new replica. Then
`E ⟨F (∑ k, Q (σ k₀ ∧ σ k) - |K| Q (σ k₀ ∧ σ'))⟩ = b E ⟨F⟩`.
The sum contains the term `k = k₀`, which is the constant `Q r`. The new replica has the index
`none`. -/
theorem integral_cascade_replica_identity (hu : HasLaw u cascadeLaw(ζ) P) (δ : ℕ → ℝ)
    {Q : Fin (r + 1) → ℝ} (hQ : ∀ m, Q m = ∑ i : Fin r, if i.val < m.val then δ i ^ 2 else 0)
    {K : Type*} [Fintype K] (F : (K → K → Fin (r + 1)) → ℝ) (k₀ : K) :
    ∫ ω, ∑' σ : Option K → Fin r → ℕ, (∏ o, cascadeWeight(r, u ω; σ o)) *
      (F (fun k l => prefixOverlap (σ (some k)) (σ (some l))) *
        (∑ k, Q (prefixOverlap (σ (some k₀)) (σ (some k))) -
          Fintype.card K * Q (prefixOverlap (σ (some k₀)) (σ none)))) ∂P =
      (∑ i : Fin r, δ i ^ 2 * ζ i) *
        ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, u ω; σ k)) *
          F (fun k l => prefixOverlap (σ k) (σ l)) ∂P := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun x => |F x|
  have hfin : ∀ᵐ v ∂cascadeLaw(ζ), ∑' α : Fin r → ℕ, ∏ i, leafLabel v α i ≠ ∞ :=
    (ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono HasLaw.id).mono fun v h => h.2.ne
  have hfin' : ∀ᵐ z ∂cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1),
      ∀ α : Fin r → ℕ, ∏ i, leafLabel z.1 α i ≠ ∞ :=
    (Measure.quasiMeasurePreserving_fst.ae hfin).mono fun z hz α =>
      ne_top_of_tsum_ne_top hz α
  -- Gaussian integration by parts
  have hibp := integral_gibbs_leafField_ibp δ (ρ := cascadeLaw(ζ)) Q hQ
    (W := fun v α => (∏ i, leafLabel v α i).toReal) (fun α => by fun_prop)
    (hfin.mono fun v hv => ⟨fun α => ENNReal.toReal_nonneg, ENNReal.summable_toReal hv⟩) k₀
    (Φ := fun σ => F fun k l => prefixOverlap (σ k) (σ l)) fun σ => hM _
  -- Lemma 2.5, and Theorem 2.11 for the functions of the numbers of common vertices
  obtain ⟨hB1, hB2, hB3⟩ := integral_cascade_gibbs_field r hζ0 hζ1 (P := cascadeLaw(ζ).prod
    labelLaw(fun _ => gaussianReal 0 1)) (u := Prod.fst) (η := Prod.snd) HasLaw.id δ 1 F k₀
  obtain ⟨hF1, hF2, hF3⟩ := integral_cascade_gibbs_overlap r hζ0 hζ1 hu δ 1 F
  rw [← (integral_cascade_gibbs_overlap r hζ0 hζ1 hu δ 1 (K := Option K) fun R =>
    F (fun k l => R (some k) (some l)) * (∑ k, Q (R (some k₀) (some k)) -
      Fintype.card K * Q (R (some k₀) none))).2.2, ← hF3]
  have hreal : ∀ᵐ z ∂cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1), ∀ α : Fin r → ℕ,
      gibbsWeight(r, δ, 1, z.1, z.2; α) = (∏ i, leafLabel z.1 α i).toReal *
        Real.exp (∑ i : Fin r, δ i * leafLabel z.2 α i) / ∑' β : Fin r → ℕ,
          (∏ i, leafLabel z.1 β i).toReal * Real.exp (∑ i : Fin r, δ i * leafLabel z.2 β i) :=
    hfin'.mono fun z hz α => by
      simpa only [one_mul] using gibbsWeight_eq_div r hz δ 1 z.2 α
  refine (integral_congr_ae (hreal.mono fun z hz => ?_)).trans (hibp.symm.trans ?_)
  · simp only [hz]
  refine (integral_congr_ae (g := fun z => (∑' σ : K → Fin r → ℕ,
    (∏ k, gibbsWeight(r, δ, 1, z.1, z.2; σ k)) * (F (fun k l => prefixOverlap (σ k) (σ l)) *
      (∑ i : Fin r, δ i * leafLabel z.2 (σ k₀) i - 1 * ∑ i : Fin r, δ i ^ 2 * ζ i))) +
    (∑ i : Fin r, δ i ^ 2 * ζ i) * ∑' σ : K → Fin r → ℕ,
      (∏ k, gibbsWeight(r, δ, 1, z.1, z.2; σ k)) * F (fun k l => prefixOverlap (σ k) (σ l)))
    ?_).trans ?_
  · filter_upwards [hreal, hB1, hF1] with z hz h1 h2
    rw [← tsum_mul_left, ← h1.tsum_add (h2.mul_left _)]
    refine tsum_congr fun σ => ?_
    simp only [hz]
    ring
  · rw [integral_add hB2 (hF2.const_mul _), hB3, zero_add, integral_const_mul]

end Identity

section Array

/-- Integrals of a function of one entry of an array with values in `Fin (r + 1)` through the events
that the entry is larger than `j`. -/
private theorem integral_mul_apply_eq {r : ℕ} {Λ : Measure (ℕ → ℕ → Fin (r + 1))}
    [IsFiniteMeasure Λ] {g : (ℕ → ℕ → Fin (r + 1)) → ℝ} (hg : Measurable g) {D : ℝ}
    (hD : ∀ R, |g R| ≤ D) (a b : ℕ) (ψ : Fin (r + 1) → ℝ) :
    ∫ R, g R * ψ (R a b) ∂Λ = ψ 0 * ∫ R, g R ∂Λ + ∑ j : Fin r,
      (ψ j.succ - ψ j.castSucc) * ∫ R, g R * (if j.val < (R a b).val then 1 else 0) ∂Λ := by
  have hdec (m : Fin (r + 1)) : ψ m = ψ 0 + ∑ j : Fin r, (ψ j.succ - ψ j.castSucc) *
      (if j.val < m.val then 1 else 0) := by
    rw [← sub_eq_iff_eq_add', ← Fin.sum_ite_lt_succ_sub_castSucc]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hint (j : Fin r) :
      Integrable (fun R => g R * (if j.val < (R a b).val then 1 else 0)) Λ := by
    have hi := measurable_of_countable fun m : Fin (r + 1) => if j.val < m.val then (1 : ℝ) else 0
    refine .of_bound (hg.mul (hi.comp (f := fun R : ℕ → ℕ → Fin (r + 1) => R a b)
      (by fun_prop))).aestronglyMeasurable D (.of_forall fun R => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hD _)
    split_ifs <;> simp
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hint j).const_mul _, ← integral_add
    ((Integrable.of_bound hg.aestronglyMeasurable D (.of_forall hD)).const_mul _)
    (integrable_finsetSum _ fun j _ => (hint j).const_mul _)]
  refine integral_congr_ae (.of_forall fun R => ?_)
  simp only [hdec (R a b), mul_add, Finset.mul_sum]
  exact congrArg₂ _ (mul_comm _ _) (Finset.sum_congr rfl fun j _ => by ring)

/-- **The random measure on the leaves.** There is a Markov kernel that gives each leaf, for almost
all families of points, its normalized weight. -/
theorem exists_kernel_cascade (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) :
    ∃ G : Kernel ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) (Fin r → ℕ), IsMarkovKernel G ∧
      ∀ᵐ v ∂cascadeLaw(ζ), ∀ α, G v {α} = (∏ i, leafLabel v α i) / ∑' β : Fin r → ℕ,
        ∏ i, leafLabel v β i :=
  exists_isMarkovKernel_apply_singleton_eq_div_tsum (fun α => by fun_prop)
    ((ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono HasLaw.id).mono fun _ h =>
      ⟨⟨fun _ => 0, h.1 _⟩, h.2⟩)

variable {G : Ω → Measure (Fin r → ℕ)} [∀ ω, IsProbabilityMeasure (G ω)] (hGm : Measurable G)
  (hG : ∀ᵐ ω ∂P, ∀ α, G ω {α} = (∏ i, leafLabel (u ω) α i) / ∑' β : Fin r → ℕ,
    ∏ i, leafLabel (u ω) β i) {Λ : Measure (ℕ → ℕ → Fin (r + 1))}
  (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
    fun σ l l' => prefixOverlap (σ l) (σ l'))

include hGm hG hΛ

/-- Averages over the array of the numbers of common vertices of a sample are series over the
leaves, with the normalized weights of the cascade. -/
theorem integral_cascade_array_eq_tsum [IsFiniteMeasure P] {m : ℕ}
    (F : (Fin m → Fin m → Fin (r + 1)) → ℝ) :
    ∫ R, F (fun l l' => R l l') ∂Λ = ∫ ω, ∑' σ : Fin m → Fin r → ℕ,
      (∏ l, cascadeWeight(r, u ω; σ l)) * F (fun l l' => prefixOverlap (σ l) (σ l')) ∂P := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x => ‖F x‖
  rw [integral_map_bind_infinitePi_eq_tsum hGm hΛ
    (measurable_of_countable F).stronglyMeasurable fun _ => hC _]
  exact integral_congr_ae (hG.mono fun ω hω => by simp only [Measure.real, hω, smul_eq_mul])

variable (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  (hmono : StrictMonoOn ζ (Set.Iio r)) (hu : HasLaw u cascadeLaw(ζ) P)

include hζ0 hζ1 hmono hu

/-- **The identity for the events `j < R l l'`.** For a function `f` of the entries `R l l'`,
`l, l' < n`, of the array of the numbers of common vertices, `k₀ < n` and a level `j < r`,
`n E[f 1{j < R k₀ n}] = (1 - ζ j) E[f] + ∑_{l ≠ k₀} E[f 1{j < R k₀ l}]`. -/
theorem integral_cascade_lt_overlap (j : Fin r) {n : ℕ} (f : (Fin n → Fin n → Fin (r + 1)) → ℝ)
    (k₀ : Fin n) :
    (n : ℝ) * ∫ R, f (fun l l' => R l l') * (if j.val < (R k₀ n).val then 1 else 0) ∂Λ =
      (1 - ζ j) * ∫ R, f (fun l l' => R l l') ∂Λ + ∑ l ∈ Finset.univ.erase k₀,
        ∫ R, f (fun l l' => R l l') * (if j.val < (R k₀ l).val then 1 else 0) ∂Λ := by
  have := hu.isProbabilityMeasure
  have := isProbabilityMeasure_of_eq_map_bind hGm hΛ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, ∀ i, δ i = if i = j.val then 1 else 0 := ⟨_, fun _ => rfl⟩
  let Q : Fin (r + 1) → ℝ := fun m => if j.val < m.val then 1 else 0
  have hQ (m : Fin (r + 1)) : Q m = ∑ i : Fin r, if i.val < m.val then δ i ^ 2 else 0 := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hδ, Fin.val_ne_of_ne hi]) (by simp)]
    simp [Q, hδ]
  have hb : ∑ i : Fin r, δ i ^ 2 * ζ i = ζ j := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hδ, Fin.val_ne_of_ne hi]) (by simp)]
    simp [hδ]
  have key {m : ℕ} := integral_cascade_array_eq_tsum r hGm hG hΛ (m := m)
  have h := integral_cascade_replica_identity r hζ0 hζ1 hmono hu δ hQ f k₀
  rw [hb, ← key f] at h
  have hopt (ω : Ω) := tsum_option_fin_replica_eq n (fun α : Fin r → ℕ => cascadeWeight(r, u ω; α))
    fun σ => f (fun k l => prefixOverlap (σ (some k)) (σ (some l))) *
      (∑ k, Q (prefixOverlap (σ (some k₀)) (σ (some k))) -
        Fintype.card (Fin n) * Q (prefixOverlap (σ (some k₀)) (σ none)))
  replace h := (integral_congr_ae (.of_forall hopt)).symm.trans h
  simp only [Function.comp_apply, finSuccEquivLast_symm_some, finSuccEquivLast_symm_none,
    Fintype.card_fin] at h
  have hk := key (m := n + 1) fun R => f (fun k l => R k.castSucc l.castSucc) *
    (∑ k : Fin n, Q (R k₀.castSucc k.castSucc) - n * Q (R k₀.castSucc (Fin.last n)))
  beta_reduce at hk
  rw [← hk] at h
  simp only [Fin.val_castSucc, Fin.val_last] at h
  -- the diagonal of the array is constant
  have hdiag : ∀ᵐ R ∂Λ, R k₀ k₀ = Fin.last r :=
    (ae_forall_apply_self_mem_of_ae_ae hGm (measurable_of_countable _) hΛ (A := {Fin.last r})
      (measurableSet_singleton _) (.of_forall fun ω => .of_forall fun α =>
        prefixOverlap_self α)).mono fun R hR => hR k₀
  obtain ⟨C, hC⟩ := Finite.exists_le fun x => |f x|
  have hfm := measurable_of_countable f
  have hQm := measurable_of_countable Q
  have hint (l : ℕ) : Integrable (fun R : ℕ → ℕ → Fin (r + 1) =>
      f (fun l l' => R l l') * Q (R k₀ l)) Λ := by
    refine .of_bound (by fun_prop : Measurable _).aestronglyMeasurable C (.of_forall fun R => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by grind)).trans (hC _)
  have hself : ∫ R, f (fun l l' => R l l') * Q (R k₀ k₀) ∂Λ = ∫ R, f (fun l l' => R l l') ∂Λ :=
    integral_congr_ae (hdiag.mono fun R hR => by simp [hR, Q])
  have hsum : ∫ R, f (fun l l' => R l l') * (∑ k : Fin n, Q (R k₀ k) - n * Q (R k₀ n)) ∂Λ =
      ∑ k : Fin n, ∫ R, f (fun l l' => R l l') * Q (R k₀ k) ∂Λ -
        n * ∫ R, f (fun l l' => R l l') * Q (R k₀ n) ∂Λ := by
    rw [← integral_finsetSum _ fun (k : Fin n) _ => hint k, ← integral_const_mul,
      ← integral_sub (integrable_finsetSum _ fun (k : Fin n) _ => hint k) ((hint n).const_mul _)]
    refine integral_congr_ae (.of_forall fun R => ?_)
    simp only [mul_sub, Finset.mul_sum]
    ring
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hself] at h
  linarith

/-- **The law of the overlap of two replicas** (Panchenko, Eq. (2.82)): two replicas have more than
`j` common vertices with probability `1 - ζ j`. -/
theorem measureReal_cascade_lt_overlap (j : Fin r) :
    Λ.real {R | j.val < (R 0 1).val} = 1 - ζ j := by
  have := hu.isProbabilityMeasure
  have := isProbabilityMeasure_of_eq_map_bind hGm hΛ
  have h := integral_cascade_lt_overlap r hGm hG hΛ hζ0 hζ1 hmono hu j
    (fun _ : Fin 1 → Fin 1 → _ => 1) 0
  simp only [Nat.cast_one, one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
    Finset.sum_empty, add_zero, integral_const, probReal_univ, one_smul, mul_one,
    Fin.val_zero] at h
  rw [← h, ← integral_indicator_one]
  · exact integral_congr_ae (.of_forall fun R => by simp [Set.indicator])
  · exact (measurable_of_countable fun m : Fin (r + 1) => m.val).comp
      (f := fun R : ℕ → ℕ → Fin (r + 1) => R 0 1) (by fun_prop) measurableSet_Ioi

/-- The law of the overlap of two replicas, through any function of the number of common vertices:
`E ψ(R 0 1) = ψ 0 + ∑ j, (ψ (j + 1) - ψ j) (1 - ζ j)`. If `ψ (j + 1) - ψ j = δ j ^ 2`, this is the
mean of the scalar product of the points of the two replicas. -/
theorem integral_cascade_overlap (ψ : Fin (r + 1) → ℝ) :
    ∫ R, ψ (R 0 1) ∂Λ = ψ 0 + ∑ j : Fin r, (ψ j.succ - ψ j.castSucc) * (1 - ζ j) := by
  have := hu.isProbabilityMeasure
  have := isProbabilityMeasure_of_eq_map_bind hGm hΛ
  have h := integral_mul_apply_eq (Λ := Λ) (g := fun _ => 1) measurable_const (D := 1) (by simp)
    0 1 ψ
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at h
  rw [h]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  rw [← measureReal_cascade_lt_overlap r hGm hG hΛ hζ0 hζ1 hmono hu j, ← integral_indicator_one]
  · exact integral_congr_ae (.of_forall fun R => by simp [Set.indicator])
  · exact (measurable_of_countable fun m : Fin (r + 1) => m.val).comp
      (f := fun R : ℕ → ℕ → Fin (r + 1) => R 0 1) (by fun_prop) measurableSet_Ioi

/-- **The law of the overlap of two replicas** (Panchenko, Eq. (2.82)): the number of common
vertices is `p` with probability `ζ p - ζ (p - 1)`, where `ζ (-1) = 0` and `ζ r = 1`. -/
theorem measureReal_cascade_overlap_eq (p : Fin (r + 1)) :
    Λ.real {R | R 0 1 = p} =
      (if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1)) := by
  have := hu.isProbabilityMeasure
  have := isProbabilityMeasure_of_eq_map_bind hGm hΛ
  have hm (m : ℕ) : MeasurableSet {R : ℕ → ℕ → Fin (r + 1) | m ≤ (R 0 1).val} :=
    (measurable_of_countable fun m : Fin (r + 1) => m.val).comp
      (f := fun R : ℕ → ℕ → Fin (r + 1) => R 0 1) (by fun_prop) measurableSet_Ici
  -- the probability of at least `m` common vertices
  have hT (m : ℕ) (hmr : m < r) : Λ.real {R | m + 1 ≤ (R 0 1).val} = 1 - ζ m :=
    measureReal_cascade_lt_overlap r hGm hG hΛ hζ0 hζ1 hmono hu ⟨m, hmr⟩
  have hset : {R : ℕ → ℕ → Fin (r + 1) | R 0 1 = p} =
      {R | p.val ≤ (R 0 1).val} \ {R | p.val + 1 ≤ (R 0 1).val} := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Fin.ext_iff]
    omega
  have h1 : Λ.real {R | p.val + 1 ≤ (R 0 1).val} = if p.val < r then 1 - ζ p.val else 0 := by
    split_ifs with h
    · exact hT _ h
    · rw [show {R : ℕ → ℕ → Fin (r + 1) | p.val + 1 ≤ (R 0 1).val} = ∅ from
        Set.eq_empty_of_forall_notMem fun R (hR : p.val + 1 ≤ (R 0 1).val) => by omega]
      exact measureReal_empty
  have h2 : Λ.real {R | p.val ≤ (R 0 1).val} =
      1 - if p.val = 0 then 0 else ζ (p.val - 1) := by
    split_ifs with h
    · simp [h]
    · have := hT (p.val - 1) (by omega)
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at this
  have hsub : {R : ℕ → ℕ → Fin (r + 1) | p.val + 1 ≤ (R 0 1).val} ⊆ {R | p.val ≤ (R 0 1).val} :=
    fun R hR => (Nat.le_succ _).trans hR
  rw [hset, measureReal_sdiff hsub (hm _), h1, h2]
  split_ifs <;> ring

/-- **The Ghirlanda–Guerra identities for a Ruelle cascade** (Panchenko, Theorem 2.10). Let `G` be
the random measure on the leaves that gives each leaf its normalized weight. The law `Λ` of the
array of the numbers of common vertices of a sample from `G` satisfies the Ghirlanda–Guerra
identities. -/
theorem ghirlandaGuerra_cascade : GhirlandaGuerra Λ := by
  have := hu.isProbabilityMeasure
  have := isProbabilityMeasure_of_eq_map_bind hGm hΛ
  rw [ghirlandaGuerra_iff_integral_mul]
  intro n k₀ f ψ hf _ hfb _
  obtain ⟨C, hC⟩ := hfb
  have hfm : Measurable fun R : ℕ → ℕ → Fin (r + 1) =>
      f fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => R p.val.1 p.val.2 := by fun_prop
  have hexp (a b : ℕ) := integral_mul_apply_eq (Λ := Λ) hfm (fun R => hC _) a b ψ
  have hcard : ((Finset.univ.erase k₀).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_pred (Fin.pos k₀)]
  have hid (j : Fin r) := integral_cascade_lt_overlap r hGm hG hΛ hζ0 hζ1 hmono hu j
    (fun R => f fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => R p.val.1 p.val.2) k₀
  rw [hexp, integral_cascade_overlap r hGm hG hΛ hζ0 hζ1 hmono hu,
    Finset.sum_congr rfl fun l _ => hexp _ _]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [Finset.sum_comm, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun j _ =>
    (mul_left_comm (n : ℝ) _ _).trans (congrArg _ (hid j))]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

end Array

/-- **The average of a function of the overlap of two replicas** of a Ruelle cascade: the number of
common vertices of two different replicas is `p` with probability `ζ p - ζ (p - 1)`, where
`ζ (-1) = 0` and `ζ r = 1`. The function has values in any real Banach space. -/
theorem integral_integral_cascade_pair_eq_sum {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hu : HasLaw u cascadeLaw(ζ) P)
    {G : Ω → Measure (Fin r → ℕ)} [∀ ω, IsProbabilityMeasure (G ω)] (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂P, ∀ α, G ω {α} = (∏ i, leafLabel (u ω) α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel (u ω) β i)
    {K E : Type*} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k l : K} (hkl : k ≠ l) (ψ : Fin (r + 1) → E) :
    ∫ ω, ∫ σ : K → Fin r → ℕ, ψ (prefixOverlap (σ k) (σ l)) ∂Measure.pi (fun _ => G ω) ∂P =
      ∑ p : Fin (r + 1), ((if p.val < r then ζ p.val else 1) -
        (if p.val = 0 then 0 else ζ (p.val - 1))) • ψ p := by
  have := hu.isProbabilityMeasure
  obtain ⟨C, hC⟩ := Finite.exists_le fun p => ‖ψ p‖
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (P.bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
    fun σ l l' => Fin.prefixOverlap (σ l) (σ l') := ⟨_, rfl⟩
  have hlaw := measureReal_cascade_overlap_eq r hGm hG hΛ hζ0 hζ1 hmono hu
  have hm : Measurable fun R : ℕ → ℕ → Fin (r + 1) => R 0 1 := by fun_prop
  have hpair (u) : ∫ σ : K → Fin r → ℕ, ψ (Fin.prefixOverlap (σ k) (σ l))
        ∂Measure.pi (fun _ => G u) =
      ∫ σ : Fin 2 → Fin r → ℕ, ψ (Fin.prefixOverlap (σ 0) (σ 1)) ∂Measure.pi (fun _ => G u) :=
    integral_pi_pair_eq_of_aestronglyMeasurable (G u) hkl (zero_ne_one' (Fin 2))
      (fun a b => ψ (Fin.prefixOverlap a b)) StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hΛp := isProbabilityMeasure_of_eq_map_bind hGm hΛ
  have h1 := Measure.integral_bind_infinitePi_comp (P := P) hGm
    (e := (Fin.val : Fin 2 → ℕ)) Fin.val_injective
    (g := fun σ => ψ (Fin.prefixOverlap (σ 0) (σ 1)))
    StronglyMeasurable.of_discrete fun _ => hC _
  have h2 : ∫ p, ψ p ∂(Λ.map fun R => R 0 1) =
      ∫ σ, ψ (Fin.prefixOverlap (σ 0) (σ 1))
        ∂(P.bind fun u => Measure.infinitePi fun _ : ℕ => G u) := by
    have hm' : Measurable fun (σ : ℕ → Fin r → ℕ) l l' => Fin.prefixOverlap (σ l) (σ l') :=
      measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' =>
        (measurable_of_countable fun p : (Fin r → ℕ) × (Fin r → ℕ) =>
          Fin.prefixOverlap p.1 p.2).comp (by fun_prop : Measurable fun σ : ℕ → Fin r → ℕ =>
            (σ l, σ l'))
    rw [integral_map hm.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable, hΛ,
      integral_map (f := fun R : ℕ → ℕ → Fin (r + 1) => ψ (R 0 1)) hm'.aemeasurable
        (StronglyMeasurable.of_discrete.comp_measurable hm).aestronglyMeasurable]
  simp only [hpair]
  refine h1.symm.trans (h2.symm.trans ?_)
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton p), ← hlaw p]
  rfl

end SpinGlasses

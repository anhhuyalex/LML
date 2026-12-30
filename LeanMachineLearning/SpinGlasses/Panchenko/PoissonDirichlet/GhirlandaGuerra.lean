/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RandomMeasureLaw
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.PartitionMoments
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.Kernel.SumSmulDirac
import LeanMachineLearning.ForMathlib.Probability.ReplicaSeries

/-!
# The Ghirlanda–Guerra identities for the Poisson–Dirichlet process

Let `G ω` be a random probability measure on `ℕ` whose masses `G ω {0}, G ω {1}, …` have the
Poisson–Dirichlet law `PD(ζ)`. Let `σ 0, σ 1, …` be a sample from `G ω`, and let the overlap
`R l l'` be `1` if `σ l = σ l'` and `0` otherwise. Theorem 2.7 of Panchenko's book states that the
law of the array `R` satisfies the Ghirlanda–Guerra identities.

The masses of the leaves of a Ruelle cascade of depth one have the law `PD(ζ)`, and the number of
common vertices of two leaves is the overlap. So Theorem 2.7 is Theorem 2.10
(`SpinGlasses.ghirlandaGuerra_cascade`) for the depth one. The book proves Theorem 2.7 first and
repeats the argument for the cascades.

## Main results

* `SpinGlasses.integral_poissonDirichlet_gibbs_prod_pow_tilt`: Lemma 2.3, for all exponents.
* `SpinGlasses.measureReal_poissonDirichlet_overlap_eq_one`,
  `SpinGlasses.integral_tsum_sq_poissonDirichletLaw`: Eq. (2.34), two replicas agree with
  probability `E ∑ n, v n ^ 2 = 1 - ζ`.
* `SpinGlasses.ghirlandaGuerra_poissonDirichlet`: Theorem 2.7.
* `SpinGlasses.hasLaw_poissonDirichletLaw_iff_ghirlandaGuerra`: Theorem 2.8, the identities and
  Eq. (2.34) characterize `PD(ζ)`, for a random measure on `ℕ` with decreasing masses.
* `SpinGlasses.hasLaw_poissonDirichletLaw_iff_ghirlandaGuerra_of_enumeration`: Theorem 2.8 for the
  decreasing enumeration of the masses of a random discrete measure on any space.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ : ℝ}

/-- **Lemma 2.3 of Panchenko, Eq. (2.33), for all exponents.** Let `u n` be the ranked points of the
Poisson process with intensity `ζ x ^ (-1 - ζ) dx`, and let `g n` be independent standard Gaussian
variables. Choose replicas `σ k`, `k ∈ K`, independently with the weights `u n * exp (t * g n)`,
divided by their sum. For every function `F` of the events that two replicas agree, the expected
average of `F * ∏ k, (g (σ k) - t * ζ) ^ e k` does not depend on `t`. The series converges
absolutely almost surely and is integrable. -/
theorem integral_poissonDirichlet_gibbs_prod_pow_tilt (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {u : Ω → ℕ → ℝ≥0∞} {g : Ω → ℕ → ℝ} (h : HasLaw (fun ω => (u ω, g ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) P)
    (t : ℝ) {K : Type*} [Fintype K] (F : (K → K → Bool) → ℝ) (e : K → ℕ) :
    (∀ᵐ ω ∂P, Summable fun σ : K → ℕ =>
      (∏ k, (u ω (σ k) * ENNReal.ofReal (Real.exp (t * g ω (σ k))) /
        ∑' m, u ω m * ENNReal.ofReal (Real.exp (t * g ω m))).toReal) *
      (F (fun k l => decide (σ k = σ l)) * ∏ k, (g ω (σ k) - t * ζ) ^ e k)) ∧
    Integrable (fun ω => ∑' σ : K → ℕ,
      (∏ k, (u ω (σ k) * ENNReal.ofReal (Real.exp (t * g ω (σ k))) /
        ∑' m, u ω m * ENNReal.ofReal (Real.exp (t * g ω m))).toReal) *
      (F (fun k l => decide (σ k = σ l)) * ∏ k, (g ω (σ k) - t * ζ) ^ e k)) P ∧
    ∫ ω, ∑' σ : K → ℕ,
      (∏ k, (u ω (σ k) * ENNReal.ofReal (Real.exp (t * g ω (σ k))) /
        ∑' m, u ω m * ENNReal.ofReal (Real.exp (t * g ω m))).toReal) *
      (F (fun k l => decide (σ k = σ l)) * ∏ k, (g ω (σ k) - t * ζ) ^ e k) ∂P =
    ∫ ω, ∑' σ : K → ℕ, (∏ k, (u ω (σ k) / ∑' m, u ω m).toReal) *
      (F (fun k l => decide (σ k = σ l)) * ∏ k, g ω (σ k) ^ e k) ∂P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_iff.2 inferInstance
  obtain ⟨π, -, -, hπ⟩ := exists_perm_hasLaw_poissonDirichlet_gaussian hζ0 hζ1 t h
  obtain ⟨hu, hg, hind⟩ := h.fst_snd_indepFun_of_prod
  have hn : Measurable fun (x : ℕ → ℝ≥0∞) n => (x n / ∑' m, x m).toReal := by fun_prop
  -- the normalized points with the marks have the same law
  have hlaw : HasLaw (fun ω => (fun n => (u ω n / ∑' m, u ω m).toReal, g ω))
      ((poissonDirichletLaw ζ).prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hu.normalize_rankedZetaPoissonLaw hg).1
      (hind.comp hn measurable_id)
  have hz : Measurable fun (z : (ℕ → ℝ) × (ℕ → ℝ)) n => (z.1 n, z.2 n) := by fun_prop
  -- the moments of the marks
  obtain ⟨M, hM⟩ := Finite.exists_le fun Q => ‖F Q‖₊
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (∑ k, e k) ∂gaussianReal 0 1 ≠ ∞ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1)
      (((∑ k, e k : ℕ) : NNReal))).integrable_norm_pow'
    simpa [eNorm_pow] using h.2.ne
  obtain ⟨C, hC, hCe⟩ := exists_lintegral_prod_pow_enorm_le (X := fun n ω => g ω n)
    (fun n => (hasLaw_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n).comp hg) e hmom
  have key := integral_tsum_prod_mul_of_perm (K := K) (κ := fun a b : ℕ => decide (a = b))
    (V := fun ω n => (u ω n * ENNReal.ofReal (Real.exp (t * g ω n)) /
      ∑' m, u ω m * ENNReal.ofReal (Real.exp (t * g ω m))).toReal)
    (y := fun ω n => g ω n - t * ζ) (H := fun Q y => F Q * ∏ k, y k ^ e k)
    (fun ω a b => by simp) ((hπ.identDistrib hlaw).comp hz) (fun Q => by fun_prop)
    (hind.comp hn measurable_id) (.of_forall fun ω => tsum_enorm_toReal_div_tsum_le_one _)
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := M)) hC) fun τ => by
      refine le_trans ?_ (mul_le_mul_right (hCe τ) _)
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun ω => ?_
      have hF := ENNReal.coe_le_coe.2 (hM fun k l => decide (τ k = τ l))
      simpa only [eNorm_eq_nnNorm, nnNorm_mul, nnNorm_prod, nnNorm_pow, ENNReal.coe_mul,
        ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow] using mul_le_mul_left hF _
  exact ⟨key.1, key.2.1, key.2.2.1⟩

/-- In a tree of depth one the number of common vertices of two leaves is `1` if they are equal and
`0` otherwise. -/
theorem prefixOverlap_const (a b : ℕ) :
    (Fin.prefixOverlap (fun _ : Fin 1 => a) fun _ => b).val = if a = b then 1 else 0 := by
  have h (n : ℕ) : (fun _ : Fin 1 => n) = Fin.cons n Fin.elim0 := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  rw [h, h, Fin.prefixOverlap_cons]
  simp [Fin.prefixOverlap_self]

/-- `prefixOverlap_const` for leaves that are not written as constant functions. -/
theorem val_prefixOverlap_fin_one (α β : Fin 1 → ℕ) :
    (Fin.prefixOverlap α β).val = if α = β then 1 else 0 := by
  have hx : α = fun _ => α 0 := funext fun i => congrArg _ (Subsingleton.elim i 0)
  have hy : β = fun _ => β 0 := funext fun i => congrArg _ (Subsingleton.elim i 0)
  rw [hx, hy, prefixOverlap_const]
  simp [funext_iff]

section RandomMeasure

variable {G : Ω → Measure ℕ} [∀ ω, IsProbabilityMeasure (G ω)] (hGm : Measurable G)
  (hG : HasLaw (fun ω n => (G ω).real {n}) (poissonDirichletLaw ζ) P) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
  {Λ : Measure (ℕ → ℕ → ℝ)}
  (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
    fun σ l l' => if σ l = σ l' then 1 else 0)

include hGm hG hζ0 hζ1 hΛ

/-- The array of the overlaps is the array of the numbers of common vertices of a sample of leaves
of a cascade of depth one. -/
private theorem exists_cascade_array_eq :
    ∃ Λ' : Measure (ℕ → ℕ → Fin (1 + 1)), IsProbabilityMeasure Λ' ∧ GhirlandaGuerra Λ' ∧
      Λ'.real {R | 0 < (R 0 1).val} = 1 - ζ ∧ Λ = Λ'.map fun R l l' => ((R l l').val : ℝ) := by
  have h0 : ∀ p < 1, 0 < (fun _ : ℕ => ζ) p := fun _ _ => hζ0
  have h1 : ∀ p < 1, (fun _ : ℕ => ζ) p < 1 := fun _ _ => hζ1
  have hm : StrictMonoOn (fun _ : ℕ => ζ) (Set.Iio 1) := fun a ha b hb hab =>
    absurd (Set.mem_Iio.1 hb) (by omega)
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure_iff.2 inferInstance
  obtain ⟨Gc, hGcp, hGc⟩ := exists_kernel_cascade 1 h0 h1 hm
  -- the random measure on the leaves has the law of the image of `G`
  have hleaf : Measurable fun (n : ℕ) (_ : Fin 1) => n := measurable_of_countable _
  have hid : IdentDistrib (fun ω => (G ω).map fun (n : ℕ) (_ : Fin 1) => n) Gc P
      (Measure.infinitePi fun v : Σ p : ℕ, Fin p → ℕ =>
        rankedZetaPoissonLaw ((fun _ => ζ) v.1)) := by
    refine identDistrib_of_apply_singleton ?_
    have hroot := HasLaw.normalize_rankedZetaPoissonLaw (hasLaw_eval_infinitePi
      (fun v : Σ p : ℕ, Fin p → ℕ => rankedZetaPoissonLaw ((fun _ => ζ) v.1)) ⟨0, Fin.elim0⟩)
    have h := (hG.identDistrib hroot).comp
      (u := fun v (α : Fin 1 → ℕ) => ENNReal.ofReal (v (α 0))) (by fun_prop)
    refine (IdentDistrib.of_ae_eq h.aemeasurable_fst (.of_forall fun ω => ?_)).symm.trans
      (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd (hGc.mono fun v hv => ?_)))
    · funext α
      have hα : (fun (n : ℕ) (_ : Fin 1) => n) ⁻¹' {α} = {α 0} := Set.ext fun n =>
        ⟨fun hn => congrFun hn 0, fun hn => funext fun i => by rw [Subsingleton.elim i 0]; exact hn⟩
      rw [Measure.map_apply hleaf (measurableSet_singleton α), hα]
      exact ofReal_measureReal
    · funext α
      have hl (β : Fin 1 → ℕ) : ∏ i, leafLabel v β i = v ⟨0, Fin.elim0⟩ (β 0) := by
        rw [Fin.prod_univ_one, leafLabel_def]
        exact congrArg (fun γ : Fin 0 → ℕ => v ⟨0, γ⟩ (β 0)) (Subsingleton.elim _ _)
      have hv := hv α
      simp only [hl] at hv
      rw [show ∑' β : Fin 1 → ℕ, v ⟨0, Fin.elim0⟩ (β 0) = ∑' n, v ⟨0, Fin.elim0⟩ n from
        (Equiv.funUnique (Fin 1) ℕ).tsum_eq fun n => v ⟨0, Fin.elim0⟩ n] at hv
      exact (ENNReal.ofReal_toReal (hv ▸ measure_ne_top _ _)).trans hv.symm
  refine ⟨_, isProbabilityMeasure_of_eq_map_bind Gc.measurable rfl,
    ghirlandaGuerra_cascade 1 Gc.measurable hGc rfl h0 h1 hm HasLaw.id,
    measureReal_cascade_lt_overlap 1 Gc.measurable hGc rfl h0 h1 hm HasLaw.id 0, ?_⟩
  rw [← Measure.bind_infinitePi_eq_of_identDistrib hid, Measure.bind_infinitePi_map hGm hleaf]
  rw [Measure.map_map (measurable_array_of_uncurry (measurable_of_countable _)) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), hΛ]
  refine congrArg (Measure.map · _) (funext fun σ => funext fun l => funext fun l' => ?_)
  simp only [Function.comp_apply, prefixOverlap_const]
  split_ifs <;> simp

/-- **Two replicas of `PD(ζ)` agree with probability `1 - ζ`** (Panchenko, Eq. (2.34)). -/
theorem measureReal_poissonDirichlet_overlap_eq_one : Λ.real {R | R 0 1 = 1} = 1 - ζ := by
  obtain ⟨Λ', -, -, h, rfl⟩ := exists_cascade_array_eq hGm hG hζ0 hζ1 hΛ
  rw [← h]
  have hm : MeasurableSet {R : ℕ → ℕ → ℝ | R 0 1 = 1} :=
    (show Measurable fun R : ℕ → ℕ → ℝ => R 0 1 by fun_prop) (measurableSet_singleton 1)
  refine (map_measureReal_apply (by fun_prop) hm).trans (congrArg _ (Set.ext fun R => ?_))
  have := (R 0 1).isLt
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Nat.cast_eq_one]
  omega

/-- **The Ghirlanda–Guerra identities for `PD(ζ)`** (Panchenko, Theorem 2.7). Let the masses of the
random measure `G` on `ℕ` have the law `PD(ζ)`. The law `Λ` of the array of the overlaps
`1_{σ l = σ l'}` of a sample from `G` satisfies the Ghirlanda–Guerra identities. -/
theorem ghirlandaGuerra_poissonDirichlet : GhirlandaGuerra Λ := by
  obtain ⟨Λ', hp, hGG, -, rfl⟩ := exists_cascade_array_eq hGm hG hζ0 hζ1 hΛ
  exact hGG.map (measurable_of_countable fun m : Fin (1 + 1) => (m.val : ℝ))

omit hGm hG hΛ in
/-- **The random measure with the masses `PD(ζ)`.** There is a Markov kernel that gives the point
`n` the mass `v n`, for almost all sequences `v` under `PD(ζ)`. -/
theorem exists_kernel_poissonDirichlet : ∃ G : Kernel (ℕ → ℝ) ℕ, IsMarkovKernel G ∧
    (fun v n => (G v).real {n}) =ᵐ[poissonDirichletLaw ζ] id := by
  have hae := HasLaw.id.ae_poissonDirichletLaw hζ0 hζ1
  obtain ⟨G, hGp, hG⟩ := exists_isMarkovKernel_apply_singleton_eq (P := poissonDirichletLaw ζ)
    (w := fun n v => ENNReal.ofReal (v n)) (fun n => by fun_prop) (hae.mono fun v hv => hv.2.2)
  refine ⟨G, hGp, ?_⟩
  filter_upwards [hG, hae] with v h1 h2
  funext n
  rw [Measure.real, h1]
  exact ENNReal.toReal_ofReal (h2.2.1 n).le

omit hGm hG hΛ in
/-- **Eq. (2.34) of Panchenko:** if `v` has the law `PD(ζ)`, then `E ∑ n, v n ^ 2 = 1 - ζ`. -/
theorem integral_tsum_sq_poissonDirichletLaw {v : Ω → ℕ → ℝ}
    (hv : HasLaw v (poissonDirichletLaw ζ) P) : ∫ ω, ∑' n, v ω n ^ 2 ∂P = 1 - ζ := by
  obtain ⟨G, hGp, hG⟩ := exists_kernel_poissonDirichlet hζ0 hζ1
  rw [← measureReal_poissonDirichlet_overlap_eq_one G.measurable (HasLaw.id.congr hG) hζ0 hζ1 rfl,
    measureReal_overlap_eq_integral_tsum_sq G.measurable rfl]
  refine (hv.integral_comp (f := fun x : ℕ → ℝ => ∑' n, x n ^ 2)
    (Measurable.tsum fun n => by fun_prop).aestronglyMeasurable).trans
      (integral_congr_ae (hG.mono fun v hv => ?_))
  exact tsum_congr fun n => congrArg (· ^ 2) (congrFun hv n).symm

omit hG in
/-- **Theorem 2.8 of Panchenko, with Theorem 2.7 as the converse.** Let the masses
`G{0} ≥ G{1} ≥ …` of a random probability measure on `ℕ` be decreasing, and let `Λ` be the law of
the array of the overlaps `1_{σ l = σ l'}` of a sample from `G`. The sequence of the masses has the
law `PD(ζ)` if and only if `Λ` satisfies the Ghirlanda–Guerra identities and two replicas agree with
probability `1 - ζ`. -/
theorem hasLaw_poissonDirichletLaw_iff_ghirlandaGuerra [IsProbabilityMeasure P]
    (hanti : ∀ᵐ ω ∂P, Antitone fun n => (G ω).real {n}) :
    HasLaw (fun ω n => (G ω).real {n}) (poissonDirichletLaw ζ) P ↔
      GhirlandaGuerra Λ ∧ Λ.real {R | R 0 1 = 1} = 1 - ζ := by
  refine ⟨fun hG => ⟨ghirlandaGuerra_poissonDirichlet hGm hG hζ0 hζ1 hΛ,
    measureReal_poissonDirichlet_overlap_eq_one hGm hG hζ0 hζ1 hΛ⟩, fun ⟨h, h01⟩ => ?_⟩
  obtain ⟨G', hGp, hG'⟩ := exists_kernel_poissonDirichlet hζ0 hζ1
  have hlaw : HasLaw (fun v n => (G' v).real {n}) (poissonDirichletLaw ζ) (poissonDirichletLaw ζ) :=
    HasLaw.id.congr hG'
  have hanti' : ∀ᵐ v ∂poissonDirichletLaw ζ, Antitone fun n => (G' v).real {n} :=
    (hlaw.ae_poissonDirichletLaw hζ0 hζ1).mono fun v hv => hv.1.antitone
  have hid := h.identDistrib_real_singleton hGm G'.measurable hΛ rfl
    (ghirlandaGuerra_poissonDirichlet G'.measurable hlaw hζ0 hζ1 rfl)
    (h01.trans (measureReal_poissonDirichlet_overlap_eq_one G'.measurable hlaw hζ0 hζ1 rfl).symm)
    hanti hanti'
  exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hlaw.map_eq⟩

end RandomMeasure

/-- **Theorem 2.8 of Panchenko, with Theorem 2.7 as the converse, for any numbering of the atoms.**
Let `w ω 0 ≥ w ω 1 ≥ …` be the decreasing enumeration of the masses of the atoms `e 0, e 1, …` of a
random probability measure `G ω` on any space `X`, and let these masses have the sum one. Let `Λ` be
the law of the array of the overlaps `1_{σ l = σ l'}` of a sample from `G`. The sequence `w` has the
law `PD(ζ)` if and only if `Λ` satisfies the Ghirlanda–Guerra identities and two replicas agree with
probability `1 - ζ`. -/
theorem hasLaw_poissonDirichletLaw_iff_ghirlandaGuerra_of_enumeration [IsProbabilityMeasure P]
    {X : Type*} [MeasurableSpace X] [MeasurableEq X] [MeasurableSingletonClass X] [DecidableEq X]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] (hGm : Measurable G) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => if σ l = σ l' then 1 else 0)
    {w : Ω → ℕ → ℝ} (hw : Measurable w) (hanti : ∀ᵐ ω ∂P, Antitone (w ω))
    (he : ∀ᵐ ω ∂P, ∃ e : ℕ → X, Function.Injective e ∧ (∀ n, (G ω).real {e n} = w ω n) ∧
      ∑' n, w ω n = 1) :
    HasLaw w (poissonDirichletLaw ζ) P ↔ GhirlandaGuerra Λ ∧ Λ.real {R | R 0 1 = 1} = 1 - ζ := by
  -- the random measure on `ℕ` with the masses `w`
  have hsum : ∀ᵐ ω ∂P, (∀ n, 0 ≤ w ω n) ∧ ∑' n, ENNReal.ofReal (w ω n) = 1 := he.mono fun ω hω => by
    obtain ⟨e, -, hew, h1⟩ := hω
    have h0 (n : ℕ) : 0 ≤ w ω n := hew n ▸ measureReal_nonneg
    refine ⟨h0, ?_⟩
    have hs : Summable (w ω) := by
      by_contra hs
      exact one_ne_zero (h1.symm.trans (tsum_eq_zero_of_not_summable hs))
    rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs, h1,
      ENNReal.ofReal_one]
  obtain ⟨G', hG'p, hG'⟩ := exists_isMarkovKernel_apply_singleton_eq (P := P)
    (w := fun n ω => ENNReal.ofReal (w ω n)) (fun n => by fun_prop) (hsum.mono fun ω h => h.2)
  have hG'w : (fun ω n => (G' ω).real {n}) =ᵐ[P] w := by
    filter_upwards [hG', hsum] with ω h1 h2
    funext n
    rw [Measure.real, h1]
    exact ENNReal.toReal_ofReal (h2.1 n)
  have hK : Measurable (Function.uncurry fun x y : X => if x = y then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_diagonal measurable_const measurable_const
  have hΛ' := hΛ.trans (Measure.map_array_bind_infinitePi_eq_of_map (G' := G') hGm G'.measurable hK
    (K' := fun a b : ℕ => if a = b then (1 : ℝ) else 0) (measurable_of_countable _) (by
      filter_upwards [hG', hsum, he] with ω h1 h2 ⟨e, hinj, hew, _⟩
      refine ⟨e, measurable_of_countable e, ?_, fun a b => by simp [hinj.eq_iff]⟩
      have hemb : MeasurableEmbedding e :=
        ⟨hinj, measurable_of_countable e, fun {s} _ => (s.to_countable.image e).measurableSet⟩
      have hc : G' ω = (G ω).comap e := Measure.ext_of_singleton fun n => by
        rw [hemb.comap_apply, Set.image_singleton]
        exact (h1 n).trans (by rw [← hew, ofReal_measureReal])
      have hr : G ω (Set.range e) = 1 := by
        rw [← Set.image_univ, ← hemb.comap_apply, ← hc, measure_univ]
      rw [hc, hemb.map_comap, Measure.restrict_eq_self_of_ae_mem]
      exact (mem_ae_iff_prob_eq_one hemb.measurableSet_range).2 hr))
  rw [← hasLaw_poissonDirichletLaw_iff_ghirlandaGuerra G'.measurable hζ0 hζ1 hΛ'
    (by filter_upwards [hG'w, hanti] with ω h h' using h ▸ h')]
  exact ⟨fun h => h.congr hG'w, fun h => h.congr hG'w.symm⟩

end SpinGlasses

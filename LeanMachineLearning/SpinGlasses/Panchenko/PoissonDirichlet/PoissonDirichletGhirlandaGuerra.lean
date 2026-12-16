/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.GhirlandaGuerra.CascadeGhirlandaGuerra
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd

/-!
# The Ghirlanda-Guerra identities for the Poisson-Dirichlet process

Let `v₀ ≥ v₁ ≥ …` be the weights of `PD(ζ)`. Sample ranks independently from these weights and let
the overlap of two replicas be `1` if their ranks agree and `0` otherwise. Theorem 2.7 of
[Panchenko, 2013] states the Ghirlanda-Guerra identities for these overlaps.

A Ruelle cascade of depth one has exactly these weights and overlaps, so the identities are the case
of depth one of Theorem 2.10 (`SpinGlasses.ghirlandaGuerra`). The book proves Theorem 2.7 first and
then repeats the argument for the cascades. Here it is proved only once.

## Main statements

* `SpinGlasses.ghirlanda_guerra_poissonDirichlet_of_blocks_parameter`: the identities with the
  number `1 - ζ`.
* `SpinGlasses.poissonDirichlet_expected_weight_sq_eq_one_sub_zeta_of_blocks`: `𝔼 ∑ₖ vₖ² = 1 - ζ`,
  Equation (2.34).
* `SpinGlasses.ghirlanda_guerra_poissonDirichlet_of_blocks`: Theorem 2.7, Equation (2.35).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

/-- In a tree of depth one the overlap of two leaves is `1` if they are equal and `0` otherwise. -/
theorem prefixOverlap_one (a b : Fin 1 → ℕ) :
    prefixOverlap a b = if a 0 = b 0 then 1 else 0 := by
  have ha : a = Fin.cons (a 0) (fun i : Fin 0 => i.elim0) := by
    funext i; fin_cases i; rfl
  have hb : b = Fin.cons (b 0) (fun i : Fin 0 => i.elim0) := by
    funext i; fin_cases i; rfl
  apply Fin.ext
  rw [ha, hb, prefixOverlap_cons]
  simp only [Fin.cons_zero, prefixOverlap_self]
  split_ifs <;> simp

/-- In a tree of depth one the normalized cascade weights are the Poisson-Dirichlet weights of the
process at the root, so the Gibbs averages of the cascade are series over ranks. -/
theorem tsum_gibbs_depth_one_eq_poissonDirichlet
    (u : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (M : Measure ℝ)
    (hu : u 0 (fun i => i.elim0) = fun m => nthLargestAtom m M)
    (hfin : ∀ m, nthLargestAtom m M ≠ ∞) (m : ℕ) (Ξ : (Fin m → Fin m → Fin (1 + 1)) → ℝ) :
    (∑' τ : Fin m → Fin 1 → ℕ, (∏ l, (cascadeBranchWeight u (τ l)).toReal /
      ∑' b : Fin 1 → ℕ, (cascadeBranchWeight u b).toReal) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))) =
    ∑' σ : Fin m → ℕ, (∏ l, poissonDirichletWeight (σ l) M) *
      Ξ (fun l l' => if σ l = σ l' then 1 else 0) := by
  have hw : ∀ a : Fin 1 → ℕ, cascadeBranchWeight u a = nthLargestAtom (a 0) M := fun a => by
    rw [cascadeBranchWeight_def, Fin.prod_univ_one]
    have := congrFun hu (a 0)
    rw [← this]
    congr 1
    funext i; exact i.elim0
  have hZ : ∑' b : Fin 1 → ℕ, (cascadeBranchWeight u b).toReal =
      (∑' n, nthLargestAtom n M).toReal := by
    rw [ENNReal.tsum_toReal_eq hfin]
    simp only [hw]
    exact (Equiv.funUnique (Fin 1) ℕ).tsum_eq fun n => (nthLargestAtom n M).toReal
  rw [hZ]
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.funUnique (Fin 1) ℕ).symm).tsum_eq]
  refine tsum_congr fun σ => ?_
  congr 1
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [hw, poissonDirichletWeight_def, ENNReal.toReal_div]
    rfl
  · congr 1
    funext l l'
    rw [prefixOverlap_one]
    rfl

/-- The parameter form of Theorem 2.7, with `1 - ζ` in place of `𝔼⟨R₁₂⟩`, for every construction of
the `ζ`-Poisson process from independent blocks. It is Theorem 2.10 (`ghirlandaGuerra`) for a tree
of depth one. The book proves it directly, before it constructs the cascades. -/
theorem ghirlanda_guerra_poissonDirichlet_of_blocks_parameter
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (r : ℕ → ℝ≥0)
    {B : ℕ → Ω → ℕ × (ℕ → ℝ)}
    (hBm : ∀ n, Measurable (B n)) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (n : ℕ) (r₀ : Fin n) (f : (Fin n → Fin n → ℝ) → ℝ) :
    (n : ℝ) * (∫ ω,
      ∑' τ : Option (Fin n) → ℕ,
        (∏ j, poissonDirichletWeight (τ j)
          (poissonCountingMeasure (fun k => (B k ω).1)
            (fun k l => (B k ω).2 l))) *
          (f (fun i j => if τ (some i) = τ (some j) then 1 else 0) *
            if τ (some r₀) = τ none then 1 else 0) ∂P) =
      (1 - ζ) * (∫ ω,
        ∑' σ : Fin n → ℕ,
          (∏ k, poissonDirichletWeight (σ k)
            (poissonCountingMeasure (fun m => (B m ω).1)
              (fun m l => (B m ω).2 l))) *
            f (fun i j => if σ i = σ j then 1 else 0) ∂P) +
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase r₀,
        ∫ ω, ∑' σ : Fin n → ℕ,
          (∏ k, poissonDirichletWeight (σ k)
            (poissonCountingMeasure (fun m => (B m ω).1)
              (fun m l => (B m ω).2 l))) *
            (f (fun i l => if σ i = σ l then 1 else 0) *
              if σ r₀ = σ j then 1 else 0) ∂P := by
  -- strictly increasing parameters starting at `ζ`
  let z : ℕ → ℝ := fun p => 1 - (1 - ζ) / (p + 1)
  have hz : ∀ p : ℕ, 0 < (1 - ζ) / ((p : ℝ) + 1) ∧ (1 - ζ) / ((p : ℝ) + 1) ≤ 1 - ζ := fun p =>
    ⟨div_pos (by linarith) (by positivity), div_le_self (by linarith) (by simp)⟩
  have hz0 : ∀ p, 0 < z p := fun p => by have := hz p; simp only [z]; linarith
  have hz1 : ∀ p, z p < 1 := fun p => by have := hz p; simp only [z]; linarith
  have hzm : StrictMono z := strictMono_nat_of_lt_succ fun p => by
    simp only [z]
    have : (1 - ζ) / (((p + 1 : ℕ) : ℝ) + 1) < (1 - ζ) / ((p : ℝ) + 1) :=
      div_lt_div_of_pos_left (by linarith) (by positivity) (by push_cast; linarith)
    linarith
  have hz00 : z 0 = ζ := by simp [z]
  choose nu rate hnu hmu using fun p =>
    exists_probabilityMeasure_sum_smul_eq_of_sigmaFinite (zetaPoissonMeasure (z p))
  let 𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)) := fun p => (Measure.infinitePi fun k =>
    Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
  have h𝔡 : ∀ p, IsProbabilityMeasure (𝔡 p) := fun p => by simp only [𝔡]; infer_instance
  let Q := Measure.infinitePi fun v : (Σ p : ℕ, Fin p → ℕ) => 𝔡 v.1
  let D : (Σ p : ℕ, Fin p → ℕ) → ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)) →
    (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ) := fun v ω => ω v
  have hDm : ∀ v, Measurable (D v) := fun v => measurable_pi_apply v
  have hD : iIndepFun D Q := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) Q := fun v =>
    hasLaw_eval_infinitePi (fun v : (Σ p : ℕ, Fin p → ℕ) => 𝔡 v.1) v
  let root : Σ p : ℕ, Fin p → ℕ := ⟨0, fun i => i.elim0⟩
  let B' : ℕ → ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)) → ℕ × (ℕ → ℝ) :=
    fun k ω => (D root ω).1 k
  have hBlaw : HasLaw (fun ω => (D root ω).1) (Measure.infinitePi fun k =>
      Po(rate 0 k).prod (Measure.infinitePi fun _ : ℕ => nu 0 k)) Q :=
    measurePreserving_fst.hasLaw.comp (hDlaw root)
  have hBm' : ∀ k, Measurable (B' k) := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp (hDm root))
  have hBlaw' : ∀ k, HasLaw (B' k)
      (Po(rate 0 k).prod (Measure.infinitePi fun _ : ℕ => nu 0 k)) Q := fun k =>
    (hasLaw_eval_infinitePi (fun k =>
      Po(rate 0 k).prod (Measure.infinitePi fun _ : ℕ => nu 0 k)) k).comp hBlaw
  have hBi : iIndepFun B' Q :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hBlaw' hBlaw.aemeasurable).2 hBlaw
  have hid := identDistrib_poissonDirichlet_weights_of_intensity_eq ν r (nu 0) (rate 0)
    hBm hB hlaw hBm' hBi hBlaw' (by rw [← hμ, ← hmu 0, hz00])
  -- the cascade of depth one
  let u := fun (ω : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)) (p : ℕ)
    (γ : Fin p → ℕ) (m : ℕ) => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l))
  let gibbs0 := fun (m : ℕ) (Ξ : (Fin m → Fin m → Fin (1 + 1)) → ℝ)
    (ω : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)) =>
    ∑' τ : Fin m → Fin 1 → ℕ, (∏ l, (cascadeBranchWeight (u ω) (τ l)).toReal /
      ∑' b : Fin 1 → ℕ, (cascadeBranchWeight (u ω) b).toReal) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
  have hfin := ae_cascadeData_atoms_pos_finite z hz0 hz1 nu rate hmu (gaussianReal 0 1) D hDm hDlaw
  -- transfer of every depth-one Gibbs average
  have key : ∀ (m : ℕ) (Ξ : (Fin m → Fin m → Fin (1 + 1)) → ℝ),
      ∫ ω, gibbs0 m Ξ ω ∂Q = ∫ ω, ∑' σ : Fin m → ℕ, (∏ l, poissonDirichletWeight (σ l)
        (poissonCountingMeasure (fun k => (B k ω).1) (fun k l => (B k ω).2 l))) *
          Ξ (fun l l' => if σ l = σ l' then 1 else 0) ∂P := fun m Ξ => by
    have hS : Measurable fun w : ℕ → ℝ => ∑' σ : Fin m → ℕ, (∏ l, w (σ l)) *
        Ξ (fun l l' => if σ l = σ l' then 1 else 0) :=
      Measurable.tsum fun σ => by fun_prop
    refine Eq.trans (integral_congr_ae ?_) (hid.comp hS).integral_eq.symm
    filter_upwards [hfin] with ω hω
    exact tsum_gibbs_depth_one_eq_poissonDirichlet (u ω) _ rfl (fun k => (hω root k).2) m Ξ
  have hG := ghirlandaGuerra 1 z nu rate 𝔡 D u (fun ω p γ k => (D ⟨p, γ⟩ ω).2 k) gibbs0
    hz0 hz1 hzm hmu (fun _ => rfl) hDm hD hDlaw rfl rfl (fun _ _ _ => rfl)
    (fun v => if v = 1 then 1 else 0) n
    (fun R => f fun i j => if R i j = 1 then 1 else 0) r₀
  have hψ : ∫ ω, gibbs0 2 (fun R => if R 0 1 = 1 then 1 else 0) ω ∂Q = 1 - ζ := by
    have h := integral_gibbs0_overlap_gt 1 z nu rate 𝔡 D u (fun ω p γ k => (D ⟨p, γ⟩ ω).2 k) gibbs0
      hz0 hz1 hzm hmu (fun _ => rfl) hDm hD hDlaw rfl rfl (fun _ _ _ => rfl) 0
    simp only [Fin.val_zero, hz00] at h
    rw [← h]
    have hR : (fun R : Fin 2 → Fin 2 → Fin (1 + 1) => if R 0 1 = 1 then (1 : ℝ) else 0) =
        fun R => if 0 < (R 0 1).val then 1 else 0 := by
      funext R
      have h2 : R 0 1 = 1 ↔ 0 < (R 0 1).val := by
        generalize R 0 1 = v
        fin_cases v <;> simp
      simp only [h2]
    rw [hR]
  rw [hψ] at hG
  simp only [key] at hG
  have hif : ∀ (p : Prop) [Decidable p], ((if p then (1 : Fin (1 + 1)) else 0) = 1) ↔ p :=
    fun p _ => by by_cases h : p <;> simp [h]
  simp only [hif] at hG
  have hopt := fun ω => tsum_option_fin_replica_eq n (fun a => poissonDirichletWeight a
    (poissonCountingMeasure (fun k => (B k ω).1) (fun k l => (B k ω).2 l)))
    (fun τ => f (fun i j => if τ (some i) = τ (some j) then 1 else 0) *
      if τ (some r₀) = τ none then 1 else 0)
  simp only [hopt]
  convert hG using 1
  · simp [finSuccEquivLast_symm_some, finSuccEquivLast_symm_none]
  · ring

/-- The expected probability that two replicas agree is `𝔼 ∑ₖ vₖ² = 1 - ζ`
([Panchenko, 2013, (2.34)]). This is the case of one replica and `f = 1` of the identities. -/
theorem poissonDirichlet_expected_weight_sq_eq_one_sub_zeta_of_blocks
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (r : ℕ → ℝ≥0)
    {B : ℕ → Ω → ℕ × (ℕ → ℝ)}
    (hBm : ∀ n, Measurable (B n)) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n) :
    (∫ ω, ∑' k : ℕ, poissonDirichletWeight k
      (poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l)) ^ 2 ∂P) = 1 - ζ := by
  have h := ghirlanda_guerra_poissonDirichlet_of_blocks_parameter hζ hζ1 ν r hBm hB hlaw hμ 1 0
    (fun _ => 1)
  have hone : ∫ ω, ∑' σ : Fin 1 → ℕ, (∏ k, poissonDirichletWeight (σ k)
      (poissonCountingMeasure (fun m => (B m ω).1) (fun m l => (B m ω).2 l))) * 1 ∂P = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)), integral_const, probReal_univ, one_smul]
    filter_upwards [ae_poissonDirichletWeight ν r hζ hζ1 hBm hB hlaw hμ fun _ => rfl] with ω hω
    simp only [Fin.prod_univ_one, mul_one]
    rw [← hω.2.2.1.tsum_eq]
    exact (Equiv.funUnique (Fin 1) ℕ).tsum_eq fun k => poissonDirichletWeight k _
  rw [hone] at h
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := rfl
  simp only [herase, Finset.sum_empty, add_zero, mul_one, Nat.cast_one, one_mul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  -- only the constant pairs of ranks contribute
  have hinj : Function.Injective fun (k : ℕ) (_ : Option (Fin 1)) => k :=
    fun a b hab => congrFun hab none
  refine Eq.trans ?_ (hinj.tsum_eq fun τ hτ => ⟨τ none, funext fun o => ?_⟩)
  · exact tsum_congr fun k => by simp [Fintype.prod_option, sq]
  · rcases o with _ | i
    · rfl
    · by_contra hne
      refine hτ ?_
      rw [Subsingleton.elim i 0] at hne
      simp [Ne.symm hne]

/-- **Ghirlanda-Guerra identities for `PD(ζ)`** ([Panchenko, 2013, Theorem 2.7, (2.35)]), for
every construction of the `ζ`-Poisson process from independent blocks. The distinguished replica
`r₀` is arbitrary (the book takes the first one). -/
theorem ghirlanda_guerra_poissonDirichlet_of_blocks
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (r : ℕ → ℝ≥0)
    {B : ℕ → Ω → ℕ × (ℕ → ℝ)}
    (hBm : ∀ n, Measurable (B n)) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (n : ℕ) (r₀ : Fin n) (f : (Fin n → Fin n → ℝ) → ℝ) :
    (∫ ω, ∑' τ : Option (Fin n) → ℕ,
      (∏ j, poissonDirichletWeight (τ j)
        (poissonCountingMeasure (fun k => (B k ω).1)
          (fun k l => (B k ω).2 l))) *
        (f (fun i j => if τ (some i) = τ (some j) then 1 else 0) *
          if τ (some r₀) = τ none then 1 else 0) ∂P) =
      (1 / (n : ℝ)) *
        (∫ ω, ∑' σ : Fin n → ℕ,
          (∏ k, poissonDirichletWeight (σ k)
            (poissonCountingMeasure (fun m => (B m ω).1)
              (fun m l => (B m ω).2 l))) *
            f (fun i j => if σ i = σ j then 1 else 0) ∂P) *
        (∫ ω, ∑' k : ℕ, poissonDirichletWeight k
          (poissonCountingMeasure (fun m => (B m ω).1)
            (fun m l => (B m ω).2 l)) ^ 2 ∂P) +
      (1 / (n : ℝ)) *
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase r₀,
          ∫ ω, ∑' σ : Fin n → ℕ,
            (∏ k, poissonDirichletWeight (σ k)
              (poissonCountingMeasure (fun m => (B m ω).1)
                (fun m l => (B m ω).2 l))) *
              (f (fun i l => if σ i = σ l then 1 else 0) *
                if σ r₀ = σ j then 1 else 0) ∂P := by
  have h := ghirlanda_guerra_poissonDirichlet_of_blocks_parameter
    hζ hζ1 ν r hBm hB hlaw hμ n r₀ f
  have hsq := poissonDirichlet_expected_weight_sq_eq_one_sub_zeta_of_blocks
    hζ hζ1 ν r hBm hB hlaw hμ
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_le r₀.val |>.trans_lt r₀.isLt))
  rw [hsq]
  calc
    _ = ((1 - ζ) * (∫ ω, ∑' σ : Fin n → ℕ,
          (∏ k, poissonDirichletWeight (σ k)
            (poissonCountingMeasure (fun m => (B m ω).1)
              (fun m l => (B m ω).2 l))) *
            f (fun i j => if σ i = σ j then 1 else 0) ∂P) +
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase r₀,
          ∫ ω, ∑' σ : Fin n → ℕ,
            (∏ k, poissonDirichletWeight (σ k)
              (poissonCountingMeasure (fun m => (B m ω).1)
                (fun m l => (B m ω).2 l))) *
              (f (fun i l => if σ i = σ l then 1 else 0) *
                if σ r₀ = σ j then 1 else 0) ∂P) / n :=
          (eq_div_iff hn).2 (by simpa only [mul_comm] using h)
    _ = _ := by ring

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.FiniteSupportApproximation
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadePoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Every law on `[0, q]` is the law of an overlap with the Ghirlanda–Guerra identities

The Ruelle probability cascades realize all laws with finite support. These laws are dense, and by
`ProbabilityTheory.exists_tendsto_of_tendsto_map_apply_zero_one` the laws of the arrays converge if
the laws of one overlap converge. This gives Theorem 2.17 of the book.

## Main statements

* `SpinGlasses.exists_isGhirlandaGuerraOverlapLaw_of_strictMono`: the laws with finite support.
* `SpinGlasses.exists_isGhirlandaGuerraOverlapLaw`: all laws on `[0, q]`.
* `SpinGlasses.exists_homeomorph_isGhirlandaGuerraOverlapLaw`: the laws on `[0, q]` are homeomorphic
  to the laws of the arrays with diagonal `q`. This contains existence, uniqueness (Theorem 2.13)
  and continuity.
* `SpinGlasses.exists_kernel_ghirlandaGuerra_inner`: existence of the random measure.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4, Theorem 2.17.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function Filter Topology TopologicalSpace Fin
open scoped ENNReal NNReal RealInnerProductSpace

namespace SpinGlasses

/-- Positive masses `m 0, …, m r` with sum one are the increments of a sequence of parameters that
is strictly increasing with values in `(0, 1)` for the levels below `r`. The parameter `ζ p` is the
sum of the masses `m 0, …, m p`. -/
private theorem exists_cascade_parameters {r : ℕ} {m : Fin (r + 1) → ℝ} (hm : ∀ p, 0 < m p)
    (hm1 : ∑ p, m p = 1) : ∃ ζ : ℕ → ℝ, (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
      StrictMonoOn ζ (Iio r) ∧ ∀ p : Fin (r + 1), (if p.val < r then ζ p.val else 1) -
        (if p.val = 0 then 0 else ζ (p.val - 1)) = m p := by
  let ζ : ℕ → ℝ := fun p => ∑ i with i.val ≤ p, m i
  have hlt {a b : ℕ} (hab : a < b) (hb : b ≤ r) : ζ a < ζ b := Finset.sum_lt_sum_of_subset
    (fun i hi => by simp only [Finset.mem_filter_univ] at hi ⊢; omega)
    (i := ⟨b, Nat.lt_succ_of_le hb⟩) (by simp) (by simpa using hab) (hm _) fun i _ _ => (hm i).le
  have hr : ζ r = 1 := by
    rw [← hm1]
    exact Finset.sum_congr (Finset.filter_true_of_mem fun i _ => Nat.le_of_lt_succ i.isLt)
      fun _ _ => rfl
  have hstep (p : Fin (r + 1)) : ζ p - (if p.val = 0 then 0 else ζ (p.val - 1)) = m p := by
    have hset : Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ p.val) =
        insert p (Finset.univ.filter fun i => i.val < p.val) := by
      ext i; simp only [Finset.mem_filter_univ, Finset.mem_insert, Fin.ext_iff]; omega
    simp only [ζ, hset]
    rw [Finset.sum_insert (by simp), sub_eq_iff_eq_add]
    refine congrArg _ ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter_univ _ |>.1 hi) (by omega)
    · refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
      omega
  refine ⟨ζ, fun p hp => ?_, fun p hp => hr ▸ hlt hp le_rfl, fun a _ b hb hab => hlt hab hb.le,
    fun p => ?_⟩
  · exact Finset.sum_pos (fun i _ => hm i) ⟨0, by simp⟩
  · rw [← hstep p]
    split_ifs with h
    · rfl
    · rfl
    all_goals rw [show p.val = r by have := p.isLt; omega, hr]

/-- **Laws with finite support are laws of cascade overlaps.**  Let `ν` be a law on the line that
gives a positive mass to each of the points `0 = q 0 < … < q r`, and no mass to other points. Then
`ν` is the law of `R 0 1` for the array of scalar products of a sample from a Ruelle probability
cascade with `r` levels. -/
theorem exists_isGhirlandaGuerraOverlapLaw_of_strictMono {r : ℕ} {q : Fin (r + 1) → ℝ}
    (hq : StrictMono q) (hq0 : q 0 = 0) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ range q) (hpos : ∀ p, ν {q p} ≠ 0) :
    ∃ Γ : Measure (ℕ → ℕ → ℝ), IsProbabilityMeasure Γ ∧
      IsGhirlandaGuerraOverlapLaw (q (Fin.last r)) Γ ∧ Γ.map (fun R => R 0 1) = ν := by
  have hsum := Measure.eq_sum_smul_dirac_of_ae_mem_range hq.injective hν
  obtain ⟨m, hmν⟩ : ∃ m : Fin (r + 1) → ℝ, ∀ p, m p = ν.real {q p} := ⟨_, fun _ => rfl⟩
  have hm : ∀ p, 0 < m p := fun p => hmν p ▸ ENNReal.toReal_pos (hpos p) (measure_ne_top _ _)
  have hm1 : ∑ p, m p = 1 := by
    have h : ν univ = ∑ p, ν {q p} := by
      conv_lhs => rw [hsum]
      simp
    simp only [hmν, Measure.real]
    rw [← ENNReal.toReal_sum fun p _ => measure_ne_top _ _, ← h, measure_univ, ENNReal.toReal_one]
  -- the parameters
  obtain ⟨ζ, hζ0, hζ1, hmono, hζ⟩ := exists_cascade_parameters hm hm1
  obtain ⟨G, hGp, hG⟩ := exists_kernel_cascade r hζ0 hζ1 hmono
  obtain ⟨P, hP⟩ : ∃ P, P = Measure.infinitePi fun v : Σ p : ℕ, Fin p → ℕ =>
      rankedZetaPoissonLaw (ζ v.1) := ⟨_, rfl⟩
  have hPp : IsProbabilityMeasure P := hP ▸ inferInstance
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => prefixOverlap (σ l) (σ l') := ⟨_, rfl⟩
  have hu : HasLaw id cascadeLaw(ζ) P := hP ▸ HasLaw.id
  have hGG := ghirlandaGuerra_cascade r G.measurable (hP ▸ hG) hΛ hζ0 hζ1 hmono hu
  have hlaw := measureReal_cascade_overlap_eq r G.measurable (hP ▸ hG) hΛ hζ0 hζ1 hmono hu
  simp only [hζ] at hlaw
  have hΛp : IsProbabilityMeasure Λ := isProbabilityMeasure_of_eq_map_bind G.measurable hΛ
  have hqm : Measurable fun (R : ℕ → ℕ → Fin (r + 1)) l l' => q (R l l') := by fun_prop
  -- the overlaps are the scalar products of points of a Hilbert space
  let b : HilbertBasis (Σ p : Fin r, Fin (p.val + 1) → ℕ) ℝ
    (lp (fun _ : (Σ p : Fin r, Fin (p.val + 1) → ℕ) => ℝ) 2) := .ofRepr (.refl ℝ _)
  have hgram : ∀ σ : ℕ → Fin r → ℕ, (Matrix.of fun l l' =>
      q (prefixOverlap (σ l) (σ l'))).PosSemidef := fun σ => by
    refine Matrix.posSemidef_iff_forall_finset.2 fun s => ?_
    have h := Matrix.posSemidef_gram ℝ fun l : s => cascadePoint b q (σ l)
    convert h using 1
    ext l l'
    exact ((inner_cascadePoint b.orthonormal hq.monotone _ _).trans
      (by rw [hq0, sub_zero]; rfl)).symm
  have hKm : Measurable fun (σ : ℕ → Fin r → ℕ) l l' => prefixOverlap (σ l) (σ l') :=
    measurable_array_of_uncurry (measurable_of_countable _)
  have hΓ : Λ.map (fun R l l' => q (R l l')) = (P.bind fun ω => Measure.infinitePi fun _ : ℕ =>
      G ω).map fun σ l l' => q (prefixOverlap (σ l) (σ l')) := by
    rw [hΛ, Measure.map_map hqm hKm]; rfl
  have hae : ∀ {p : (ℕ → ℕ → ℝ) → Prop}, MeasurableSet {R | p R} → (∀ σ : ℕ → Fin r → ℕ,
      p fun l l' => q (prefixOverlap (σ l) (σ l'))) → ∀ᵐ R ∂Λ.map (fun R l l' => q (R l l')), p R :=
    fun hs hp => by
      rw [hΓ]
      exact (ae_map_iff (hqm.comp hKm).aemeasurable hs).2 (.of_forall hp)
  have hdiag : MeasurableSet {R : ℕ → ℕ → ℝ | ∀ l, R l l = q (Fin.last r)} := by
    rw [Set.ofPred_forall]
    exact .iInter fun l => measurableSet_eq_fun (by fun_prop) measurable_const
  refine ⟨Λ.map fun R l l' => q (R l l'), inferInstance, ⟨hGG.map (measurable_of_countable q),
    fun e _ => ?_, hae (p := fun R => (Matrix.of R).PosSemidef)
      (isClosed_setOfPred_posSemidef (n := ℕ) (R := ℝ)).measurableSet hgram,
    hae (p := fun R => ∀ l, R l l = q (Fin.last r)) hdiag
      fun σ l => congrArg q (prefixOverlap_self _)⟩, ?_⟩
  · exact map_comp_injective_of_eq_map_bind G.measurable (K := fun a b => q (prefixOverlap a b))
      (measurable_of_countable _) hΓ e.injective
  · have h01 : Measurable fun R : ℕ → ℕ → Fin (r + 1) => R 0 1 := by fun_prop
    have h : Λ.map (fun R => R 0 1) = Measure.sum fun p => ν {q p} • Measure.dirac p := by
      rw [← Measure.sum_smul_dirac (Λ.map fun R => R 0 1)]
      congr 1
      funext p
      refine congrArg (· • _) ((Measure.map_apply h01 (measurableSet_singleton p)).trans ?_)
      refine (measureReal_eq_measureReal_iff).1 ?_
      rw [← hmν, ← hlaw p]
      rfl
    have hq' := measurable_of_countable q
    refine Eq.trans ?_ hsum.symm
    rw [Measure.map_map (g := fun R : ℕ → ℕ → ℝ => R 0 1) (by fun_prop) hqm,
      show (fun R : ℕ → ℕ → ℝ => R 0 1) ∘ (fun (R : ℕ → ℕ → Fin (r + 1)) l l' => q (R l l')) =
        q ∘ fun R => R 0 1 from rfl, ← Measure.map_map hq' h01, h, Measure.map_sum hq'.aemeasurable]
    refine congrArg _ (funext fun p => ?_)
    rw [Measure.map_smul, Measure.map_dirac' hq']
    exact hq'.aemeasurable

/-- The version of `exists_isGhirlandaGuerraOverlapLaw_of_strictMono` for a finite set of points,
with least element `0` and largest element `q`. -/
theorem exists_isGhirlandaGuerraOverlapLaw_of_finset {S : Finset ℝ} {q : ℝ} (h0 : 0 ∈ S)
    (hq : q ∈ S) (hS : ∀ x ∈ S, x ∈ Icc 0 q) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ S) (hpos : ∀ x ∈ S, ν {x} ≠ 0) :
    ∃ Γ : Measure (ℕ → ℕ → ℝ), IsProbabilityMeasure Γ ∧ IsGhirlandaGuerraOverlapLaw q Γ ∧
      Γ.map (fun R => R 0 1) = ν := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨0, h0⟩).ne'
  have hrange := S.range_orderEmbOfFin hr
  have hmem : ∀ p, S.orderEmbOfFin hr p ∈ S := S.orderEmbOfFin_mem hr
  have hfirst : S.orderEmbOfFin hr 0 = 0 := by
    obtain ⟨p, hp⟩ : 0 ∈ range (S.orderEmbOfFin hr) := hrange ▸ h0
    exact le_antisymm (hp ▸ (S.orderEmbOfFin hr).monotone (Fin.zero_le p)) (hS _ (hmem 0)).1
  have hlast : S.orderEmbOfFin hr (Fin.last r) = q := by
    obtain ⟨p, hp⟩ : q ∈ range (S.orderEmbOfFin hr) := hrange ▸ hq
    exact le_antisymm (hS _ (hmem _)).2 (hp ▸ (S.orderEmbOfFin hr).monotone (Fin.le_last p))
  rw [← hlast]
  exact exists_isGhirlandaGuerraOverlapLaw_of_strictMono (S.orderEmbOfFin hr).strictMono hfirst
    (hν.mono fun x hx => hrange ▸ hx) fun p => hpos _ (hmem p)

/-- **Theorem 2.17 (Panchenko), existence.**  Every law `ζ` on `[0, q]` is the law of one overlap of
an array that satisfies the Ghirlanda–Guerra identities and has diagonal `q`. The book has
`q = 1`. -/
theorem exists_isGhirlandaGuerraOverlapLaw {q : ℝ} {ζ : ProbabilityMeasure ℝ}
    (hζ : ∀ᵐ x ∂(ζ : Measure ℝ), x ∈ Icc 0 q) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw q Γ ∧
      Γ.map (fun R => R 0 1) = ζ := by
  have hq : 0 ≤ q := by
    obtain ⟨x, hx⟩ := hζ.exists
    exact hx.1.trans hx.2
  have : Nonempty (Icc 0 q) := ⟨⟨0, left_mem_Icc.2 hq⟩⟩
  -- a dense sequence of points of `[0, q]` that starts with `0` and `q`
  let e : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then q else denseSeq (Icc 0 q) (n - 2)
  have he : ∀ n, e n ∈ Icc 0 q := fun n => by
    simp only [e]
    split_ifs
    exacts [left_mem_Icc.2 hq, right_mem_Icc.2 hq, Subtype.prop _]
  have hdense : Icc 0 q ⊆ closure (range e) := fun x hx => by
    have h := map_mem_closure continuous_subtype_val (denseRange_denseSeq (Icc 0 q) ⟨x, hx⟩)
      (t := range e) (by rintro _ ⟨n, rfl⟩; exact ⟨n + 2, by simp [e]⟩)
    exact h
  obtain ⟨ρ, hρ, h⟩ := ζ.exists_tendsto_finite_support (hζ.mono hdense)
  have key : ∀ n, ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw q Γ ∧
      Γ.map (fun R => R 0 1) = ρ (n + 1) := fun n => by
    obtain ⟨Γ, hΓ, h1, h2⟩ := exists_isGhirlandaGuerraOverlapLaw_of_finset (q := q)
      (S := (Finset.Iic (n + 1)).image e) (ν := ρ (n + 1))
      (Finset.mem_image.2 ⟨0, by simp, by simp [e]⟩) (Finset.mem_image.2 ⟨1, by simp, by simp [e]⟩)
      (by simp only [Finset.forall_mem_image]; exact fun _ _ => he _)
      ((h (n + 1)).1.mono fun x hx => by simpa using hx)
      (by simp only [Finset.forall_mem_image]
          exact fun k hk => (h (n + 1)).2 k (by simpa using hk))
    exact ⟨⟨Γ, hΓ⟩, h1, ProbabilityMeasure.toMeasure_injective h2⟩
  choose Γ hΓ hΓρ using key
  obtain ⟨Γ', h1, -, h2⟩ := exists_tendsto_of_tendsto_map_apply_zero_one hΓ (l := atTop) (ζ := ζ)
    (by simpa only [hΓρ, comp_def] using hρ.comp (tendsto_add_atTop_nat 1))
  exact ⟨Γ', h1, h2⟩

/-- **Theorems 2.13 and 2.17 (Panchenko) as a homeomorphism.**  Every law on `[0, q]` is the law of
one overlap for exactly one law of an overlap array with the Ghirlanda–Guerra identities and
diagonal `q`, and the law of the array depends continuously on the law of the overlap. -/
theorem exists_homeomorph_isGhirlandaGuerraOverlapLaw (q : ℝ) :
    ∃ Ψ : ProbabilityMeasure (Icc 0 q) ≃ₜ
      {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) // IsGhirlandaGuerraOverlapLaw q Γ},
      ∀ ζ, (Ψ ζ : ProbabilityMeasure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) = ζ.map (↑) := by
  have hcoe := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := q))
  have hex : ∀ ζ : ProbabilityMeasure (Icc 0 q), ∃ Γ : {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) //
      IsGhirlandaGuerraOverlapLaw q Γ}, Γ.1.map (fun R => R 0 1) = ζ.map (↑) := fun ζ => by
    obtain ⟨Γ, h1, h2⟩ := exists_isGhirlandaGuerraOverlapLaw (q := q) (ζ := ζ.map (↑))
      ((ae_map_iff hcoe.measurable.aemeasurable measurableSet_Icc).2 (.of_forall Subtype.prop))
    exact ⟨⟨Γ, h1⟩, h2⟩
  choose Ψ hΨ using hex
  have hemb := isClosedEmbedding_map_apply_zero_one q
  have hcont : Continuous Ψ := hemb.isInducing.continuous_iff.2 (by
    simpa only [comp_def, hΨ] using ProbabilityMeasure.continuous_map continuous_subtype_val)
  have hinj : Injective Ψ := fun ζ ζ' h => by
    have h1 : ζ.map ((↑) : Icc 0 q → ℝ) = ζ'.map (↑) := by rw [← hΨ, h, hΨ]
    have h2 := congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ).comap
      ((↑) : Icc 0 q → ℝ)) h1
    exact ProbabilityMeasure.toMeasure_injective
      ((hcoe.comap_map _).symm.trans (h2.trans (hcoe.comap_map _)))
  have hsurj : Surjective Ψ := fun Γ => by
    have hΓ := Γ.2.ae_apply_zero_one_mem_Icc
    have hm : ((Γ.1 : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) (Icc 0 q)ᶜ = 0 := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
      exact hΓ
    have h1 : (((Γ.1 : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1).comap
        ((↑) : Icc 0 q → ℝ)).map (↑) = (Γ.1 : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1 := by
      rw [hcoe.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem]
      exact hm
    have h2 : IsProbabilityMeasure (((Γ.1 : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1).comap
        ((↑) : Icc 0 q → ℝ)) := by
      refine ⟨(Measure.map_apply hcoe.measurable .univ).symm.trans ?_⟩
      rw [h1]
      exact measure_univ
    exact ⟨⟨_, h2⟩, hemb.injective ((hΨ _).trans (ProbabilityMeasure.toMeasure_injective h1))⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩), hΨ⟩

/-- **Theorem 2.17 (Panchenko) for random measures.**  For every law `ζ` on `[0, q]` and every
separable Hilbert space `H` of infinite dimension there is a random measure on the ball of radius
`√q` of `H` whose overlaps satisfy the Ghirlanda–Guerra identities and have the law `ζ`. -/
theorem exists_kernel_ghirlandaGuerra_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [CompleteSpace H] {ε : ℕ → H} (hε : Orthonormal ℝ ε) {q : ℝ} {ζ : ProbabilityMeasure ℝ}
    (hζ : ∀ᵐ x ∂(ζ : Measure ℝ), x ∈ Icc 0 q) :
    ∃ G : Kernel unitInterval H, IsMarkovKernel G ∧ (∀ᵐ w, ∀ᵐ x ∂G w, ‖x‖ ^ 2 ≤ q) ∧
      ∃ Λ : Measure (ℕ → ℕ → ℝ), Λ = ((volume : Measure unitInterval).bind fun w =>
        Measure.infinitePi fun _ : ℕ => G w).map (fun x l l' => ⟪x l, x l'⟫) ∧
        GhirlandaGuerra Λ ∧ Λ.map (fun R => R 0 1) = ζ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨Γ, hΓ, h01⟩ := exists_isGhirlandaGuerraOverlapLaw hζ
  obtain ⟨L⟩ := hε.exists_linearIsometry_of_separableSpace
    (E := Lp ℝ 2 (volume : Measure unitInterval))
  obtain ⟨G, hG, hGq, hoff⟩ := exists_kernel_map_inner_offDiag_eq L hΓ.map_perm hΓ.ae_posSemidef
    (hΓ.ae_diag_eq.mono fun _ hR => (hR 0).le)
  refine ⟨G, hG, hGq, _, rfl, hΓ.ghirlandaGuerra.congr_offDiag hoff.symm, ?_⟩
  have hm : Measurable fun x : {p : ℕ × ℕ // p.1 ≠ p.2} → ℝ => x ⟨(0, 1), zero_ne_one⟩ := by
    fun_prop
  have hoffm : Measurable fun (R : ℕ → ℕ → ℝ) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2 := by
    fun_prop
  have h := congrArg (Measure.map fun x => x ⟨(0, 1), zero_ne_one⟩) hoff
  rw [Measure.map_map hm hoffm, Measure.map_map hm hoffm] at h
  exact h.trans (congrArg ProbabilityMeasure.toMeasure h01)

end SpinGlasses

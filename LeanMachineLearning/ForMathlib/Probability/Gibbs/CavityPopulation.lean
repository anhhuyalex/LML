/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RecursiveDistributionalEquation
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint

/-!
# The cavity recursion on laws for Ising models on random trees

On a random graph the cavity method turns the recursion for the messages into an equation for
their law (Krzakala–Zdeborová, Section 4.3.2, "population dynamics"). A node `ω` has a field
`h ω`, `d ω` further neighbours and a coupling `J ω` to its parent; with cavity biases
`u i ∼ μ` i.i.d. from its children it sends the bias
`artanh (tanh (J ω) * tanh (h ω + ∑ i ∈ range (d ω), u i))`.

## Main results

* `MeasureTheory.existsUnique_isFixedPt_cavityBias`: if `E[d |tanh J|] < 1` (the high temperature
  or low connectivity regime) there is exactly one law of the bias which reproduces itself;
* `MeasureTheory.existsUnique_isFixedPt_cavityMagnetization`: for a fixed coupling, the same for
  the law of the cavity magnetizations.
* `MeasureTheory.forall_isFixedPt_cavityMagnetization_eq_dirac_iff`: at zero field on a regular
  graph, the paramagnet is the only invariant law exactly when `d tanh J ≤ 1`.

Geometric convergence of the iteration is
`MeasureTheory.transportCost_iterate_map_prod_infinitePi_le`.
-/

@[expose] public section

open Real Set Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {h : Ω → ℝ} {d : Ω → ℕ}

/-- The sum of the first `d ω` terms of a random sequence is measurable. -/
theorem measurable_sum_range_comp (hd : Measurable d) :
    Measurable fun p : Ω × (ℕ → ℝ) => ∑ i ∈ range (d p.1), p.2 i := by
  have h : Measurable fun q : ℕ × (ℕ → ℝ) => ∑ i ∈ range q.1, q.2 i :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_sum (range n) fun i _ => measurable_pi_apply i
  exact h.comp ((hd.comp measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure ρ] in
/-- **The cavity recursion is Lipschitz on average**, with the constant `ℙ (i < d) · |tanh J|` in
its `i`-th input, and the constants add up to `𝔼 [d |tanh J|]`. -/
theorem exists_lintegral_edist_cavityBias_le {J : Ω → ℝ} (hJ : Measurable J)
    (hd : Measurable d) :
    ∃ q : ℕ → ℝ≥0∞, ∑' i, q i = ∫⁻ ω, d ω * ENNReal.ofReal |tanh (J ω)| ∂ρ ∧
      ∀ u v : ℕ → ℝ,
        ∫⁻ ω, edist (artanh (tanh (J ω) * tanh (h ω + ∑ i ∈ range (d ω), u i)))
          (artanh (tanh (J ω) * tanh (h ω + ∑ i ∈ range (d ω), v i))) ∂ρ ≤
        ∑' i, q i * edist (u i) (v i) := by
  set L : Ω → ℕ → ℝ≥0∞ := fun ω i => if i < d ω then ENNReal.ofReal |tanh (J ω)| else 0 with hL
  have hsum : ∀ ω, ∑' i, L ω i = d ω * ENNReal.ofReal |tanh (J ω)| := fun ω => by
    rw [tsum_eq_sum (s := range (d ω)) fun i hi => ite_eq_right (by simpa using hi),
      sum_congr rfl (g := fun _ => ENNReal.ofReal |tanh (J ω)|)
        fun i hi => ite_eq_left (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul]
  have hLm : ∀ i, Measurable fun ω => L ω i := fun i =>
    Measurable.ite (measurableSet_lt measurable_const hd)
      (continuous_tanh.measurable.comp hJ).norm.ennreal_ofReal measurable_const
  refine ⟨fun i => ∫⁻ ω, L ω i ∂ρ, by
    rw [← lintegral_tsum fun i => (hLm i).aemeasurable, lintegral_congr hsum], fun u v => ?_⟩
  have hpt : ∀ ω, edist (artanh (tanh (J ω) * tanh (h ω + ∑ i ∈ range (d ω), u i)))
      (artanh (tanh (J ω) * tanh (h ω + ∑ i ∈ range (d ω), v i))) ≤
      ∑' i, L ω i * edist (u i) (v i) := fun ω => by
    refine (lipschitzWith_artanh_mul_tanh (abs_tanh_lt_one (J ω)).le _ _).trans ?_
    rw [edist_add_left, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs,
      tsum_eq_sum (s := range (d ω)) fun i hi => by rw [hL]; simp_all,
      sum_congr rfl (g := fun i => ENNReal.ofReal |tanh (J ω)| * edist (u i) (v i))
        fun i hi => by rw [hL]; simp [mem_range.1 hi], ← mul_sum]
    gcongr
    simp only [eDist_eq_eNorm_sub, ← sum_sub_distrib]
    exact eNorm_sum_le _ _
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_tsum fun i => ((hLm i).mul_const _).aemeasurable]
  exact tsum_congr fun i => lintegral_mul_const _ (hLm i)

/-- **The law of the cavity bias is unique** on a random tree with `E[d |tanh J|] < 1`, and it
exists: the recursive distributional equation has exactly one solution among the laws on
`[-J₀, J₀]`, where `J₀` bounds the couplings. -/
theorem existsUnique_isFixedPt_cavityBias {J : Ω → ℝ} (hJ : Measurable J) (hh : Measurable h)
    (hd : Measurable d) {J₀ : ℝ} (hJ₀ : ∀ ω, |J ω| ≤ J₀)
    (hq : ∫⁻ ω, d ω * ENNReal.ofReal |tanh (J ω)| ∂ρ < 1) :
    ∃! μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Icc (-J₀) J₀) = 1) ∧
      (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map
        (fun p => artanh (tanh (J p.1) * tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i))) = μ := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure ρ
  have hJ₀0 : 0 ≤ J₀ := (abs_nonneg _).trans (hJ₀ (Classical.arbitrary Ω))
  obtain ⟨q, hqsum, hqle⟩ := exists_lintegral_edist_cavityBias_le (ρ := ρ) (h := h) hJ hd
  refine existsUnique_isFixedPt_map_prod_infinitePi (q := q)
    (F := fun ω u => artanh (tanh (J ω) * tanh (h ω + ∑ i ∈ range (d ω), u i))) ?_
    isCompact_Icc measurableSet_Icc ⟨0, by simpa using hJ₀0⟩ (fun ω u _ => ?_)
    (fun u v _ _ => hqle u v) (hqsum ▸ hq)
  · have := measurable_sum_range_comp hd
    fun_prop
  · exact abs_le.1 ((abs_artanh_tanh_mul_tanh_le _ _).trans (hJ₀ ω))

/-- **The law of the cavity magnetizations is unique** (Krzakala–Zdeborová, Section 4.3.2) for a
coupling `J` with `E[d] |tanh J| < 1`, and it exists. -/
theorem existsUnique_isFixedPt_cavityMagnetization (J : ℝ) (hh : Measurable h) (hd : Measurable d)
    (hq : ∫⁻ ω, d ω * ENNReal.ofReal |tanh J| ∂ρ < 1) :
    ∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧
      (ρ.prod (Measure.infinitePi fun _ : ℕ => Q)).map
        (fun p => tanh (h p.1 + ∑ i ∈ range (d p.1), artanh (tanh J * p.2 i))) = Q := by
  set g : ℝ → ℝ := fun m => artanh (tanh J * m) with hg
  set M : Ω × (ℕ → ℝ) → ℝ := fun p => tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i) with hM
  have hgm : Measurable g := by fun_prop
  have hMm : Measurable M := by
    have := measurable_sum_range_comp hd
    fun_prop
  set S : Measure ℝ → Measure ℝ := fun μ =>
    (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map M with hS
  have hmag : ∀ Q : Measure ℝ, IsProbabilityMeasure Q →
      (ρ.prod (Measure.infinitePi fun _ : ℕ => Q)).map
        (fun p => tanh (h p.1 + ∑ i ∈ range (d p.1), artanh (tanh J * p.2 i))) = S (Q.map g) := by
    intro Q _
    have hgs : Measurable fun w : ℕ → ℝ => fun i => g (w i) := by fun_prop
    have : ρ.prod (Measure.infinitePi fun _ : ℕ => Q.map g) =
        (ρ.prod (Measure.infinitePi fun _ : ℕ => Q)).map (Prod.map id fun w i => g (w i)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hgs, Measure.map_id,
        Measure.infinitePi_map_pi _ (f := fun _ => g) fun _ => hgm]
    simp only [hS, this, Measure.map_map hMm (measurable_id.prodMap hgs)]
    rfl
  have hbias : ∀ μ : Measure ℝ, (S μ).map g =
      (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map
        (fun p => artanh (tanh J * tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i))) := fun μ =>
    Measure.map_map hgm hMm
  obtain ⟨μ, ⟨⟨hμ, -⟩, hfix⟩, huniq⟩ := existsUnique_isFixedPt_cavityBias (ρ := ρ)
    (J := fun _ => J) measurable_const hh hd (J₀ := |J|) (fun _ => le_rfl) hq
  rw [← hbias] at hfix
  have hSμ : IsProbabilityMeasure (S μ) := by
    rw [hS]
    infer_instance
  refine ⟨S μ, ⟨hSμ, by rw [hmag _ hSμ, hfix]⟩, fun Q ⟨hQ, hQfix⟩ => ?_⟩
  rw [hmag Q hQ] at hQfix
  have hgQ : IsProbabilityMeasure (Q.map g) := inferInstance
  have hfix' : (S (Q.map g)).map g = Q.map g := by rw [hQfix]
  have : Q.map g = μ := by
    refine huniq _ ⟨⟨hgQ, ?_⟩, by rw [← hbias, hfix']⟩
    have hae : ∀ᵐ x ∂Q.map g, x ∈ Icc (-|J|) |J| := by
      rw [← hfix', hbias]
      exact (ae_map_iff (hgm.comp hMm).aemeasurable measurableSet_Icc).2 <|
        ae_of_all _ fun _ => abs_le.1 (abs_artanh_tanh_mul_tanh_le _ _)
    exact (mem_ae_iff_prob_eq_one measurableSet_Icc).1 hae
  rw [← this, hQfix]

/-- **The critical temperature of population dynamics at zero field** (Krzakala--Zdeborová,
Exercise 4.2): on a regular graph where every node has `d` further neighbours, the paramagnet
`δ₀` is the only law of cavity magnetizations which reproduces itself exactly when
`d tanh J ≤ 1`. The temperature `Real.one_lt_mul_tanh_iff` of this threshold is
`J_c = ½ log ((d + 1) / (d - 1))`. -/
theorem forall_isFixedPt_cavityMagnetization_eq_dirac_iff (d : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    (∀ Q : Measure ℝ, IsProbabilityMeasure Q →
      (Measure.infinitePi fun _ : ℕ => Q).map
        (fun w => tanh (∑ i ∈ range d, artanh (tanh J * w i))) = Q → Q = Measure.dirac 0) ↔
      d * tanh J ≤ 1 := by
  set a := tanh J with ha
  have ha0 : 0 ≤ a := by simpa [ha] using tanh_strictMono.monotone hJ
  have ha1 : |a| < 1 := abs_tanh_lt_one J
  have hF : Measurable fun w : ℕ → ℝ => tanh (∑ i ∈ range d, artanh (a * w i)) := by fun_prop
  have hroot := exists_ne_zero_tanh_mul_artanh_iff (Nat.cast_nonneg d) ha1
  constructor
  · intro h
    by_contra hd
    obtain ⟨m, hm0, hm⟩ := hroot.2 (not_le.1 hd)
    have hfix := h (Measure.dirac m) inferInstance (by
      rw [Measure.infinitePi_dirac, Measure.map_dirac' hF, sum_const, card_range,
        nsmul_eq_mul, mul_comm a, hm])
    have := congrArg (fun μ : Measure ℝ => μ {0}) hfix
    simp [hm0] at this
  intro hd Q hQ hfix
  set g : ℝ → ℝ := fun M => tanh (d * artanh (a * M)) with hg
  have hmem : ∀ M ∈ Icc (0 : ℝ) 1, a * M ∈ Ioo (-1 : ℝ) 1 := fun M hM => by
    refine ⟨by linarith [mul_nonneg ha0 hM.1], ?_⟩
    exact (mul_le_of_le_one_right ha0 hM.2).trans_lt (abs_lt.1 ha1).2
  have hgmaps : MapsTo g (Icc 0 1) (Icc 0 1) := fun M hM => by
    have hart : 0 ≤ artanh (a * M) := by
      have := artanh_le_artanh (by norm_num) (hmem M hM).2 (mul_nonneg ha0 hM.1)
      rwa [artanh_zero] at this
    refine ⟨?_, (tanh_lt_one _).le⟩
    simpa [hg] using tanh_strictMono.monotone (mul_nonneg (Nat.cast_nonneg d) hart)
  have hgmono : MonotoneOn g (Icc 0 1) := fun x hx y hy hxy => tanh_strictMono.monotone <|
    mul_le_mul_of_nonneg_left (artanh_le_artanh (hmem x hx).1 (hmem y hy).2
      (mul_le_mul_of_nonneg_left hxy ha0)) (Nat.cast_nonneg d)
  -- the bounds `u n = g^[n] 1` on the support decrease to the only fixed point `0`
  set u : ℕ → ℝ := fun n => g^[n] 1 with hu
  have humem : ∀ n, u n ∈ Icc (0 : ℝ) 1 := fun n => hgmaps.iterate n (by simp)
  have husucc : ∀ n, u (n + 1) = g (u n) := fun n => Function.iterate_succ_apply' g n 1
  have huanti : Antitone u := by
    refine antitone_nat_of_succ_le fun n => ?_
    induction n with
    | zero => exact (humem 1).2
    | succ n ih =>
      rw [husucc (n + 1), husucc n]
      exact hgmono (husucc n ▸ humem (n + 1)) (humem n) (husucc n ▸ ih)
  have hbdd : BddBelow (range u) := ⟨0, forall_mem_range.2 fun n => (humem n).1⟩
  have hlim := tendsto_atTop_ciInf huanti hbdd
  set l := ⨅ n, u n with hl
  have hlmem : l ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim (.of_forall humem)
  have hgl : g l = l := by
    have hcont : ContinuousAt g l :=
      continuous_tanh.continuousAt.comp <| continuousAt_const.mul <|
        (continuousOn_artanh.continuousAt (isOpen_Ioo.mem_nhds (hmem l hlmem))).comp
          (continuousAt_const.mul continuousAt_id)
    refine tendsto_nhds_unique ((hcont.tendsto.comp hlim).congr fun n => (husucc n).symm) ?_
    exact hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hl0 : l = 0 := by
    by_contra h
    refine (not_lt.2 hd) (hroot.1 ⟨l, h, ?_⟩)
    rw [mul_comm l]
    exact hgl
  -- an invariant law is supported on `[-u n, u n]`
  have hsupp : ∀ n, ∀ᵐ x ∂Q, |x| ≤ u n := by
    intro n
    induction n with
    | zero =>
      rw [← hfix]
      exact (ae_map_iff hF.aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).2
        (ae_of_all _ fun _ => (abs_tanh_lt_one _).le)
    | succ n ih =>
      have hae : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => Q, ∀ i, |w i| ≤ u n :=
        ae_all_iff.2 fun i =>
          (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i).quasiMeasurePreserving.ae ih
      rw [← hfix]
      refine (ae_map_iff hF.aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).2 ?_
      filter_upwards [hae] with w hw
      have hmsg : ∀ i, |artanh (a * w i)| ≤ artanh (a * u n) := fun i => by
        have hau := hmem _ (humem n)
        have hbound : |a * w i| ≤ a * u n := by
          rw [abs_mul, abs_of_nonneg ha0]
          exact mul_le_mul_of_nonneg_left (hw i) ha0
        obtain ⟨h1, h2⟩ := abs_le.1 hbound
        refine abs_le.2 ⟨?_, artanh_le_artanh (by linarith [hau.2]) hau.2 h2⟩
        rw [neg_le, ← artanh_neg_eq_neg_artanh]
        exact artanh_le_artanh (by linarith [hau.2]) hau.2 (by linarith)
      have hsum : |∑ i ∈ range d, artanh (a * w i)| ≤ d * artanh (a * u n) :=
        (abs_sum_le_sum_abs _ _).trans <|
          (sum_le_card_nsmul _ _ _ fun i _ => hmsg i).trans_eq (by simp)
      obtain ⟨h1, h2⟩ := abs_le.1 hsum
      rw [husucc]
      exact abs_le.2 ⟨by simpa [hg] using tanh_strictMono.monotone h1, tanh_strictMono.monotone h2⟩
  have hzero : id =ᵐ[Q] fun _ => (0 : ℝ) := by
    filter_upwards [ae_all_iff.2 hsupp] with x hx
    exact abs_nonpos_iff.1 (ge_of_tendsto' (hl0 ▸ hlim) hx)
  rw [← Measure.map_id (μ := Q), Measure.map_congr hzero, Measure.map_const, measure_univ,
    one_smul]

end MeasureTheory

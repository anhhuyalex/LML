/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.Lemmas
public import LeanMachineLearning.ForMathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Completeness of the transport cost and the Banach fixed-point theorem

The transport cost of the distance (the Wasserstein-1 distance) is complete on the probability
measures concentrated on a closed complete set `C` of a standard Borel pseudo-metric space: a
sequence of measures whose successive transport costs are summable has a limit measure
concentrated on `C`, and the limit is within the tail sum from the `n`-th term. The proof glues
near-optimal couplings of consecutive terms into one process (a measure on `ℕ → Y`, by Mathlib's
`Kernel.trajMeasure`), shows that almost every path is Cauchy, and takes the law of its limit.

This gives a Banach fixed-point theorem for maps of measures that contract the transport cost, on
a closed complete set `C` of finite diameter. It covers the complete space of finite diameter (the
space of densities in `L¹(η)` of Talagrand's Section 6.6, which is complete but not compact) and,
through `MeasureTheory.existsUnique_isFixedPt_of_transportCost_contraction`, a compact set.

## Main declarations

* `MeasureTheory.Measure.exists_map_adjacent_eq_of_snd_eq_fst`: probability measures `π n` on
  `Y × Y` whose adjacent marginals match are the successive pair laws of one process.
* `MeasureTheory.transportCost_edist_le_ediam`: two probability measures concentrated on a
  measurable set are at transport cost at most its diameter.
* `MeasureTheory.exists_isProbabilityMeasure_transportCost_edist_le_tsum`: completeness.
* `MeasureTheory.existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete` and
  `MeasureTheory.existsUnique_isFixedPt_of_transportCost_contraction_of_ediam_ne_top`: the Banach
  fixed-point theorem for a closed complete set of finite diameter and for a complete space of
  finite diameter.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.6 (the proof of
  Theorem 6.6.1 uses that the set of probability measures on a complete metric space is complete
  for the transport cost).
* [C. Villani, *Optimal Transport, Old and New*, 2009], Theorem 6.18.
* TauCeti (`https://github.com/TauCetiProject/TauCeti`, commit 9fa0f138), `Chain.lean` and
  `Wasserstein/Complete.lean` under `TauCeti/MeasureTheory/OptimalTransport/`.
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory Filter Finset Preorder
open scoped ENNReal NNReal Topology

namespace MeasureTheory

namespace Measure

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- **Gluing a chain of couplings.** Probability measures `π n` on `Y × Y` with matching adjacent
marginals are the successive pair laws of one process `(x n)` on `ℕ → Y`. Adapted from TauCeti
(`TauCeti/MeasureTheory/OptimalTransport/Chain.lean`, `chainMeasure`, `map_adjacent_chainMeasure`,
commit 9fa0f138), specialised to probability measures on one standard Borel space, where Mathlib's
`Kernel.trajMeasure` suffices, and stated as an existence result so that no definition is needed.
The path law is `trajMeasure` started at the first marginal of `π 0`, with the transition kernel
at time `n` given by the conditional kernel of `π n`. -/
theorem exists_map_adjacent_eq_of_snd_eq_fst (π : ℕ → Measure (Y × Y))
    [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (π n).snd = (π (n + 1)).fst) :
    ∃ P : Measure (ℕ → Y), IsProbabilityMeasure P ∧
      ∀ n, P.map (fun x => (x n, x (n + 1))) = π n := by
  have : Nonempty Y := Measure.nonempty_of_neZero (π 0).fst
  obtain ⟨κ, hκdef⟩ : ∃ κ : (n : ℕ) → Kernel ((i : Iic n) → Y) Y, ∀ n, κ n =
      (π n).condKernel.comap (fun x : (i : Iic n) → Y => x ⟨n, mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply (X := fun _ : Iic n => Y) ⟨n, mem_Iic.mpr le_rfl⟩) :=
    ⟨fun n => (π n).condKernel.comap (fun x : (i : Iic n) → Y => x ⟨n, mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply (X := fun _ : Iic n => Y) ⟨n, mem_Iic.mpr le_rfl⟩), fun _ => rfl⟩
  have hκ : ∀ n, IsMarkovKernel (κ n) := fun n => by rw [hκdef]; infer_instance
  obtain ⟨P, hP⟩ : ∃ P : Measure (ℕ → Y), P = Kernel.trajMeasure (X := fun _ => Y) (π 0).fst κ :=
    ⟨_, rfl⟩
  have hPprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have hev : ∀ n, Measurable fun x : ℕ → Y => x n := fun n => measurable_pi_apply n
  -- the marginal and the pair law, by induction on the time
  have key : ∀ n, P.map (fun x => x n) = (π n).fst ∧
      P.map (fun x => (x n, x (n + 1))) = π n := by
    have step : ∀ n, P.map (fun x => x n) = (π n).fst →
        P.map (fun x => (x n, x (n + 1))) = π n := fun n hn => by
      let last : ((i : Iic n) → Y) → Y := fun x => x ⟨n, mem_Iic.mpr le_rfl⟩
      have hlast : Measurable last := measurable_pi_apply _
      have hpair : (fun x : ℕ → Y => (x n, x (n + 1))) =
          Prod.map last id ∘ (fun x => (frestrictLe n x, x (n + 1))) := rfl
      have heval : last ∘ frestrictLe n = fun x : ℕ → Y => x n := rfl
      have htraj : P.map (fun x => (frestrictLe n x, x (n + 1))) =
          P.map (frestrictLe n) ⊗ₘ κ n := by
        rw [hP]
        exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := fun _ => Y) (μ₀ := (π 0).fst) (κ := κ) (a := n)).symm
      have hmarginal : (P.map (frestrictLe n)).map last = (π n).fst := by
        rw [Measure.map_map hlast (measurable_frestrictLe n), heval]; exact hn
      calc P.map (fun x => (x n, x (n + 1)))
          = (P.map (fun x => (frestrictLe n x, x (n + 1)))).map (Prod.map last id) := by
            rw [hpair]; exact (Measure.map_map (hlast.prodMap measurable_id) (by fun_prop)).symm
        _ = (P.map (frestrictLe n) ⊗ₘ κ n).map (Prod.map last id) := by rw [htraj]
        _ = (P.map (frestrictLe n)).map last ⊗ₘ (π n).condKernel := by
            rw [hκdef]; exact Measure.map_compProd_comap _ _ hlast
        _ = (π n).fst ⊗ₘ (π n).condKernel := by rw [hmarginal]
        _ = π n := Measure.disintegrate _ _
    intro n
    induction n with
    | zero =>
      have h0 : P.map (fun x => x 0) = (π 0).fst := by
        have hprefix : P.map (frestrictLe 0) =
            (π 0).fst.map (MeasurableEquiv.piUnique (fun i : Iic 0 => Y)).symm := by
          rw [hP, Kernel.trajMeasure_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
        have hz : (MeasurableEquiv.piUnique (fun i : Iic 0 => Y)) ∘ frestrictLe 0 =
            fun x : ℕ → Y => x 0 := rfl
        rw [← hz, ← Measure.map_map (MeasurableEquiv.piUnique (fun i : Iic 0 => Y)).measurable
          (measurable_frestrictLe 0)]
        rw [hprefix, MeasurableEquiv.map_map_symm]
      exact ⟨h0, step 0 h0⟩
    | succ n ih =>
      have hn1 : P.map (fun x => x (n + 1)) = (π (n + 1)).fst := by
        rw [← Measure.snd_map_prodMk (hev n) (hev (n + 1)), ih.2, hπ n]
      exact ⟨hn1, step (n + 1) hn1⟩
  exact ⟨P, hPprob, fun n => (key n).2⟩

end Measure

section Distance

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- Two probability measures concentrated on a measurable set `K` are at transport cost at most
the diameter of `K`: the product measure is a coupling. -/
theorem transportCost_edist_le_ediam {K : Set Y} (hKm : MeasurableSet K)
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ K = 1)
    (hν : ν K = 1) :
    transportCost (fun z => edist z.1 z.2) μ ν ≤ Metric.ediam K := by
  refine (transportCost_le_lintegral (π := μ.prod ν) ⟨Measure.fst_prod,
      Measure.snd_prod⟩ _).trans ?_
  have hae : ∀ᵐ p ∂(μ.prod ν), p ∈ K ×ˢ K := by
    refine (prob_compl_eq_zero_iff (hKm.prod hKm)).2 ?_
    rw [Measure.prod_prod, hμ, hν, one_mul]
  calc ∫⁻ p, edist p.1 p.2 ∂(μ.prod ν) ≤ ∫⁻ _, Metric.ediam K ∂(μ.prod ν) :=
        lintegral_mono_ae (hae.mono fun p hp => Metric.edist_le_ediam_of_mem hp.1 hp.2)
    _ = Metric.ediam K := by simp

variable [BorelSpace Y] [SecondCountableTopology Y] [StandardBorelSpace Y]

/-- **Completeness of the transport cost.** Let `C` be a closed complete set of a standard Borel
pseudo-metric space, and let `μ n` be probability measures concentrated on `C` whose consecutive
transport costs (for the distance) are below a summable sequence `b n`. Then the sequence has a
limit `ν`, again a probability measure concentrated on `C`, at transport cost at most the tail sum
`∑' k, b (n + k)` from `μ n`. For `C = univ` this is the completeness of the transport cost on the
probability measures of a complete space (`completeSpace_iff_isComplete_univ`). Adapted from
TauCeti (`TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Complete.lean`,
`exists_isProbabilityMeasure_wassersteinEDist_le_tsum`, commit 9fa0f138) at exponent `1`, where
`wassersteinEDist 1 = transportCost edist` (`wassersteinEDist_one_eq_transportCost`); the `Lᵖ`
limit lemma `exists_eLpNorm_edist_le_tsum` is replaced by `lintegral_tsum` and
`edist_le_tsum_of_edist_le_of_tendsto`, and the concentration on `C` of the limit comes from the
closedness of `C`. -/
theorem exists_isProbabilityMeasure_transportCost_edist_le_tsum {C : Set Y} (hCc : IsClosed C)
    (hC : IsComplete C) {μ : ℕ → Measure Y} [∀ n, IsProbabilityMeasure (μ n)]
    (hμC : ∀ n, μ n C = 1) {b : ℕ → ℝ≥0∞} (hb : ∑' n, b n ≠ ∞)
    (hμ : ∀ n, transportCost (fun z => edist z.1 z.2) (μ n) (μ (n + 1)) < b n) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ν C = 1 ∧
      ∀ n, transportCost (fun z => edist z.1 z.2) (μ n) ν ≤ ∑' k, b (n + k) := by
  have : Nonempty Y := Measure.nonempty_of_neZero (μ 0)
  -- near-optimal couplings of consecutive measures
  have hex : ∀ n, ∃ π : Measure (Y × Y), (π.fst = μ n ∧ π.snd = μ (n + 1)) ∧
      ∫⁻ p, edist p.1 p.2 ∂π < b n := fun n => by
    obtain ⟨π, ⟨h₁, h₂⟩, h₃⟩ := transportCost_lt_iff.1 (hμ n)
    exact ⟨π, ⟨h₁, h₂⟩, h₃⟩
  choose π hπ hπb using hex
  have hπp : ∀ n, IsProbabilityMeasure (π n) := fun n =>
    ⟨by rw [← Measure.fst_univ, (hπ n).1]; exact measure_univ⟩
  obtain ⟨P, hPp, hPπ⟩ := Measure.exists_map_adjacent_eq_of_snd_eq_fst π
    (fun n => by rw [(hπ n).2, (hπ (n + 1)).1])
  have hev : ∀ n, Measurable fun x : ℕ → Y => x n := fun n => measurable_pi_apply n
  have hmarg : ∀ n, P.map (fun x => x n) = μ n := fun n => by
    rw [← (hπ n).1, ← Measure.fst_map_prodMk (hev n) (hev (n + 1)), hPπ n]
  -- almost every path stays in `C`
  have hmemC : ∀ᵐ x ∂P, ∀ n, x n ∈ C := by
    rw [ae_all_iff]
    intro n
    have h := hμC n
    rw [← hmarg n, Measure.map_apply (hev n) hCc.measurableSet] at h
    exact ae_iff.2 ((prob_compl_eq_zero_iff (hev n hCc.measurableSet)).2 h)
  -- the jumps of the coordinate process
  have hjump : ∀ n, ∫⁻ x, edist (x n) (x (n + 1)) ∂P < b n := fun n => by
    rw [← lintegral_map (f := fun p : Y × Y => edist p.1 p.2) measurable_edist
      ((hev n).prodMk (hev (n + 1))), hPπ n]
    exact hπb n
  have hjm : ∀ n, Measurable fun x : ℕ → Y => edist (x n) (x (n + 1)) := fun n =>
    measurable_edist.comp ((hev n).prodMk (hev (n + 1)))
  -- almost every path has summable jumps, hence is Cauchy
  have hsum : ∀ n, ∫⁻ x, ∑' k, edist (x (n + k)) (x (n + k + 1)) ∂P ≤ ∑' k, b (n + k) :=
    fun n => by
    rw [lintegral_tsum fun k => (hjm (n + k)).aemeasurable]
    exact tsum_le_tsum fun k => (hjump (n + k)).le
  have hfin : ∀ᵐ x ∂P, ∑' k, edist (x k) (x (k + 1)) ≠ ∞ := by
    have h0 := hsum 0
    simp only [zero_add] at h0
    exact (ae_lt_top' (Measurable.tsum hjm).aemeasurable
      ((h0.trans_lt hb.lt_top).ne)).mono fun x hx => hx.ne
  have hcauchy : ∀ᵐ x ∂P, CauchySeq fun n => x n := hfin.mono fun x hx =>
    cauchySeq_of_edist_le_of_tsum_ne_top _ (fun n => le_rfl) hx
  obtain ⟨Z, hZ, hZlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hev n).aemeasurable) ((hcauchy.and hmemC).mono fun x hx =>
      (cauchySeq_tendsto_of_isComplete hC hx.2 hx.1).imp fun _ h => h.2)
  refine ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 hPp, ?_, fun n => ?_⟩
  · rw [Measure.map_apply hZ hCc.measurableSet]
    refine (prob_compl_eq_zero_iff (hZ hCc.measurableSet)).1 (ae_iff.1 ?_)
    filter_upwards [hZlim, hmemC] with x hx hxC
    exact hCc.mem_of_tendsto hx (Eventually.of_forall hxC)
  calc transportCost (fun z => edist z.1 z.2) (μ n) (P.map Z)
      ≤ ∫⁻ p, edist p.1 p.2 ∂(P.map fun x => (x n, Z x)) :=
        transportCost_le_lintegral ⟨by rw [Measure.fst_map_prodMk (hev n) hZ, hmarg],
          Measure.snd_map_prodMk (hev n) hZ⟩ _
    _ = ∫⁻ x, edist (x n) (Z x) ∂P :=
        lintegral_map (f := fun p : Y × Y => edist p.1 p.2) measurable_edist
          ((hev n).prodMk hZ)
    _ ≤ ∫⁻ x, ∑' k, edist (x (n + k)) (x (n + k + 1)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hZlim] with x hx
        exact edist_le_tsum_of_edist_le_of_tendsto _ (fun m => le_rfl) hx n
    _ ≤ ∑' k, b (n + k) := hsum n

/-- **Banach fixed-point theorem for the transport distance.** Let `C` be a nonempty closed
complete set of finite diameter in a standard Borel pseudo-metric space. A map `T` of measures
that sends the probability measures concentrated on `C` to such measures, and contracts the
transport cost of the distance on them by a ratio `q < 1`, has exactly one fixed point among the
probability measures concentrated on `C`. The Picard iterates of a Dirac mass at a point of `C`
have summable transport costs (the distance between two measures concentrated on `C` is at most
the diameter of `C`), so they converge by
`exists_isProbabilityMeasure_transportCost_edist_le_tsum`; the limit is a fixed point by the
triangle inequality, and uniqueness follows from `eq_of_transportCost_edist_eq_zero`. For a
compact `C` this is `existsUnique_isFixedPt_of_transportCost_contraction`. -/
theorem existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete {C : Set Y}
    (hCc : IsClosed C) (hC : IsComplete C) (hCne : C.Nonempty) (hdiam : Metric.ediam C ≠ ∞)
    {T : Measure Y → Measure Y} {q : ℝ≥0} (hq : q < 1)
    (hT : ∀ μ, IsProbabilityMeasure μ → μ C = 1 → IsProbabilityMeasure (T μ) ∧ T μ C = 1)
    (hcontr : ∀ μ ν, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ C = 1 → ν C = 1 →
      transportCost (fun z => edist z.1 z.2) (T μ) (T ν) ≤
        q * transportCost (fun z => edist z.1 z.2) μ ν) :
    ∃! μ : Measure Y, (IsProbabilityMeasure μ ∧ μ C = 1) ∧ T μ = μ := by
  set d : Measure Y → Measure Y → ℝ≥0∞ := transportCost (fun z => edist z.1 z.2) with hd
  set E := Metric.ediam C with hE
  have hdcomm : ∀ μ ν : Measure Y, d μ ν = d ν μ := fun μ ν => by
    simp only [hd]
    exact transportCost_comm (fun x y => edist_comm x y) μ ν
  -- a contraction ratio `q < 1` cannot hold with a positive finite distance
  have hlt : ∀ a : ℝ≥0∞, a ≠ ∞ → a ≤ q * a → a = 0 := fun a ha h => by
    lift a to ℝ≥0 using ha
    have h' : a ≤ q * a := by exact_mod_cast h
    by_contra hne
    have hpos : 0 < a := pos_iff_ne_zero.2 fun h0 => hne (by simp [h0])
    exact absurd h' (not_le.2 (mul_lt_of_lt_one_left hpos hq))
  have hq' : (q : ℝ≥0∞) < 1 := by exact_mod_cast hq
  have huniq : ∀ μ ν : Measure Y, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ C = 1 →
      ν C = 1 → T μ = μ → T ν = ν → μ = ν := by
    intro μ ν hμ hν h1 h2 hfμ hfν
    have h := hcontr μ ν hμ hν h1 h2
    rw [hfμ, hfν] at h
    exact eq_of_transportCost_edist_eq_zero (hlt _
      ((transportCost_edist_le_ediam hCc.measurableSet μ ν h1 h2).trans_lt hdiam.lt_top).ne h)
  -- the Picard iterates of a Dirac mass
  obtain ⟨y₀, hy₀⟩ := hCne
  have : Nonempty Y := ⟨y₀⟩
  let m : ℕ → Measure Y := fun n => T^[n] (Measure.dirac y₀)
  have hmT : ∀ n, m (n + 1) = T (m n) := fun n => Function.iterate_succ_apply' T n _
  have hm : ∀ n, IsProbabilityMeasure (m n) ∧ m n C = 1 := fun n => by
    induction n with
    | zero => exact ⟨(inferInstance : IsProbabilityMeasure (Measure.dirac y₀)),
        Measure.dirac_apply_of_mem hy₀⟩
    | succ n ih => rw [hmT]; exact hT _ ih.1 ih.2
  have : ∀ n, IsProbabilityMeasure (m n) := fun n => (hm n).1
  have hstep : ∀ n, d (m n) (m (n + 1)) ≤ (q : ℝ≥0∞) ^ n * E := fun n => by
    induction n with
    | zero =>
      simpa using transportCost_edist_le_ediam hCc.measurableSet (m 0) (m 1) (hm 0).2 (hm 1).2
    | succ n ih =>
      have h := hcontr _ _ (hm n).1 (hm (n + 1)).1 (hm n).2 (hm (n + 1)).2
      rw [← hmT n, ← hmT (n + 1)] at h
      refine h.trans ?_
      rw [pow_succ, mul_comm ((q : ℝ≥0∞) ^ n) q, mul_assoc]
      exact mul_le_mul' le_rfl ih
  set b : ℕ → ℝ≥0∞ := fun n => (q : ℝ≥0∞) ^ n * E + 2⁻¹ ^ n with hb
  have hbsum : ∑' n, b n ≠ ∞ := by
    simp only [hb]
    rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_ hdiam, ?_⟩
    · exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq').ne'
    · simp [ENNReal.one_sub_inv_two]
  obtain ⟨ν, hν, hνC, hνb⟩ := exists_isProbabilityMeasure_transportCost_edist_le_tsum hCc hC
    (μ := m) (fun n => (hm n).2) hbsum fun n => (hstep n).trans_lt (ENNReal.lt_add_right
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hq'.ne_top) hdiam) (by simp))
  have htail : Tendsto (fun n => ∑' k, b (n + k)) atTop (𝓝 0) := by
    simpa only [add_comm] using ENNReal.tendsto_sum_nat_add b hbsum
  have hfix : T ν = ν := by
    have hle : ∀ n, d (T ν) ν ≤ q * ∑' k, b (n + k) + ∑' k, b (n + 1 + k) := fun n => by
      refine (transportCost_edist_triangle (T ν) (m (n + 1)) ν).trans ?_
      refine add_le_add ?_ (hνb (n + 1))
      rw [hmT]
      refine (hcontr ν (m n) hν (hm n).1 hνC (hm n).2).trans ?_
      rw [hdcomm ν (m n)]
      exact mul_le_mul' le_rfl (hνb n)
    have ht : Tendsto (fun n => q * ∑' k, b (n + k) + ∑' k, b (n + 1 + k)) atTop
        (𝓝 (q * 0 + 0)) :=
      (ENNReal.Tendsto.const_mul htail (Or.inr ENNReal.coe_ne_top)).add
        (htail.comp (tendsto_add_atTop_nat 1))
    have h0 : d (T ν) ν = 0 := le_antisymm (by simpa using ge_of_tendsto' ht hle) zero_le
    have := (hT ν hν hνC).1
    exact eq_of_transportCost_edist_eq_zero h0
  exact ⟨ν, ⟨⟨hν, hνC⟩, hfix⟩, fun μ' ⟨⟨hμ', hC'⟩, hf⟩ => huniq μ' ν hμ' hν hC' hνC hf hfix⟩

/-- **Banach fixed-point theorem for the transport distance on a complete space.** On a nonempty
complete separable metric space of finite diameter, a map `T` of the probability measures that
contracts the transport cost of the distance by a ratio `q < 1` has exactly one fixed point. This
is the case `C = univ` of `existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete`,
the version needed for the space of densities in `L¹` of Talagrand's Section 6.6, which is
complete but not compact. -/
theorem existsUnique_isFixedPt_of_transportCost_contraction_of_ediam_ne_top [CompleteSpace Y]
    [Nonempty Y] (hdiam : Metric.ediam (Set.univ : Set Y) ≠ ∞) {T : Measure Y → Measure Y}
    {q : ℝ≥0} (hq : q < 1) (hT : ∀ μ, IsProbabilityMeasure μ → IsProbabilityMeasure (T μ))
    (hcontr : ∀ μ ν, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      transportCost (fun z => edist z.1 z.2) (T μ) (T ν) ≤
        q * transportCost (fun z => edist z.1 z.2) μ ν) :
    ∃! μ : Measure Y, IsProbabilityMeasure μ ∧ T μ = μ := by
  obtain ⟨μ, ⟨⟨hμ, -⟩, hfix⟩, huniq⟩ :=
    existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete isClosed_univ
      (completeSpace_iff_isComplete_univ.1 ‹_›) Set.univ_nonempty hdiam hq
      (fun μ hμ _ => ⟨hT μ hμ, (hT μ hμ).measure_univ⟩) fun μ ν hμ hν _ _ => hcontr μ ν hμ hν
  exact ⟨μ, ⟨hμ, hfix⟩, fun ν ⟨hν, hf⟩ => huniq ν ⟨⟨hν, hν.measure_univ⟩, hf⟩⟩

end Distance

end MeasureTheory

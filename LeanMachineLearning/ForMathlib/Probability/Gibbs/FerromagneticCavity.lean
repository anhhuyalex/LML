/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MonotoneRecursiveDistributionalEquation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPopulation
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneConcave
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh

/-!
# Correlation decay for the cavity recursion

A message `i` collects a field `h i` and the messages of its children `c i`, and sends
`artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k))`. Here `ι` is any set of messages; on a graph
they are the directed edges `(i, j)`, with children `(k, i)` for the neighbours `k ≠ j` of `i`.
No tree structure is assumed: the statements concern `n` iterations from two initial conditions.

* At high temperature the two iterations differ by at most `c ^ n` times the number of walks of
  length `n`, where `|tanh (J i)| ≤ c`.
* For ferromagnets in positive fields, the iterations from the free boundary `0` and from the plus
  boundary `J` differ by at most `(1 - r) ^ n * J i`, where `r * J i` bounds the message of the
  field alone from below. This holds whatever the degrees are, and uses only that the recursion is
  monotone and concave (Krzakala–Zdeborová, Sections 4.3.2 and 4.4; compare Dembo and Montanari,
  *Ising models on locally tree-like graphs*, 2010, where the GHS inequality is used).

The same concavity gives, for the recursive distributional equation on random degrees, a unique
law supported on `[0, J]` which depends on `J` in a Lipschitz way, at every temperature.

## Main results

* `MeasureTheory.abs_iterate_cavity_sub_le`: decay at high temperature;
* `MeasureTheory.iterate_cavity_sub_le_of_nonneg`: decay for ferromagnets in positive fields;
* `MeasureTheory.existsUnique_isFixedPt_ferromagnet`: the invariant law on `[0, J]`;
* `MeasureTheory.tendsto_transportCost_iterate_ferromagnet`: convergence to it;
* `MeasureTheory.transportCost_le_of_isFixedPt_ferromagnet`: its dependence on `J`.
-/

@[expose] public section

open TauCeti

open Real Set Finset ProbabilityTheory Function
open scoped ENNReal NNReal

namespace MeasureTheory

section Graph

variable {ι : Type*} (c : ι → Finset ι) (J h : ι → ℝ)

/-- **Correlation decay at high temperature**: if `|tanh (J i)| ≤ q` and the two initial
conditions differ by at most `D`, then after `n` sweeps the messages differ by at most `q ^ n * D`
times the number of walks of length `n` starting at `i`. -/
theorem abs_iterate_cavity_sub_le {q D : ℝ} (hq : ∀ i, |tanh (J i)| ≤ q) (hq0 : 0 ≤ q)
    {u v : ι → ℝ} (huv : ∀ i, |u i - v i| ≤ D) (n : ℕ) (i : ι) :
    |(fun u i => artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k)))^[n] u i -
        (fun u i => artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k)))^[n] v i| ≤
      q ^ n * D * (fun N i => ∑ k ∈ c i, N k)^[n] (fun _ => (1 : ℝ)) i := by
  induction n generalizing i with
  | zero => simpa using huv i
  | succ n ih =>
    simp only [iterate_succ_apply']
    have hL := (lipschitzWith_artanh_mul_tanh (abs_tanh_lt_one (J i)).le).dist_le_mul
    simp only [dist_eq, coe_nnNorm, norm_eq_abs] at hL
    refine (hL _ _).trans ?_
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, pow_succ', mul_assoc, mul_assoc, mul_sum,
      mul_sum]
    refine (mul_le_mul (hq i) (abs_sum_le_sum_abs _ _) (abs_nonneg _) hq0).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => (ih k).trans_eq (mul_assoc _ _ _)) hq0)

/-- **Correlation decay for ferromagnets in positive fields**, on any graph and at any
temperature. Let `J, h ≥ 0` and `r * J i ≤ artanh (tanh (J i) * tanh (h i))`. Then the messages
from the free boundary and from the plus boundary are ordered and differ by at most
`(1 - r) ^ n * J i` after `n` sweeps. -/
theorem iterate_cavity_sub_le_of_nonneg (hJ : ∀ i, 0 ≤ J i) (hh : ∀ i, 0 ≤ h i) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrJ : ∀ i, r * J i ≤ artanh (tanh (J i) * tanh (h i)))
    (n : ℕ) (i : ι) :
    (fun u i => artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k)))^[n] 0 i ∈
        Icc 0 ((fun u i => artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k)))^[n] J i) ∧
      (fun u i => artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k)))^[n] J i -
          (fun u i => artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k)))^[n] 0 i ≤
        (1 - r) ^ n * J i := by
  set F : (ι → ℝ) → ι → ℝ := fun u i => artanh (tanh (J i) * tanh (h i + ∑ k ∈ c i, u k)) with hF
  have htJ : ∀ i, 0 ≤ tanh (J i) := fun i => Real.tanh_nonneg_iff.2 (hJ i)
  have harg : ∀ u : ι → ℝ, 0 ≤ u → ∀ i, 0 ≤ h i + ∑ k ∈ c i, u k := fun u hu i =>
    add_nonneg (hh i) (sum_nonneg fun k _ => hu k)
  have hmono : MonotoneOn F (Icc 0 J) := fun u _ v _ huv i =>
    monotone_artanh_mul_tanh (htJ i) (abs_lt.1 (abs_tanh_lt_one _)).2.le
      (add_le_add_right (sum_le_sum fun k _ => huv k) _)
  have hconc : ConcaveOn ℝ (Icc 0 J) F := by
    refine ⟨convex_Icc _ _, fun u hu v hv a b ha hb hab i => ?_⟩
    have := (concaveOn_artanh_mul_tanh (htJ i) (abs_lt.1 (abs_tanh_lt_one _)).2.le).2
      (harg u hu.1 i) (harg v hv.1 i) ha hb hab
    refine this.trans_eq (congrArg (fun x => artanh (tanh (J i) * tanh x)) ?_)
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← mul_sum]
    linear_combination h i * hab
  have h0 : r • J ≤ F 0 := fun i => by simpa [hF] using hrJ i
  have htop : F J ≤ J := fun i => (le_abs_self _).trans
    ((abs_artanh_tanh_mul_tanh_le _ _).trans_eq (abs_of_nonneg (hJ i)))
  obtain ⟨hx, hy, hxy, hrat⟩ := hconc.smul_iterate_le_iterate hmono h0 htop hr hr1 hJ n
  refine ⟨⟨hx.1 i, hxy i⟩, ?_⟩
  have h1 := hrat i
  have h2 := hy.2 i
  rw [Pi.smul_apply, smul_eq_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.2 hr1) n)]

end Graph

section RandomDegree

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {h : Ω → ℝ}
  {d : Ω → ℕ} {hmin : ℝ}

/-- The message of a ferromagnetic coupling is positive. -/
theorem artanh_tanh_mul_tanh_pos {J x : ℝ} (hJ : 0 < J) (hx : 0 < x) :
    0 < artanh (tanh J * tanh x) := by
  have h1 : 0 < tanh J := Real.tanh_pos_iff.2 hJ
  have h2 : 0 < tanh x := Real.tanh_pos_iff.2 hx
  have h3 : tanh J * tanh x < 1 := (abs_lt.1 (abs_tanh_lt_one J)).2.trans_le' <|
    mul_le_of_le_one_right h1.le (abs_lt.1 (abs_tanh_lt_one x)).2.le
  exact (mul_pos h1 h2).trans (self_lt_artanh (mul_pos h1 h2) h3)

omit [MeasurableSpace Ω] in
/-- The ferromagnetic cavity recursion on random degrees is monotone and concave on `[0, b]` for
every bound `b ≥ J` on the coupling. -/
private theorem isMonotoneConcaveRecursion_ferromagnet {J b : ℝ} (hJ : 0 ≤ J) (hJb : J ≤ b)
    (hb : 0 < b) (hmin0 : 0 ≤ hmin) (hh : ∀ ω, hmin ≤ h ω) :
    IsMonotoneConcaveRecursion
      (fun ω u => artanh (tanh J * tanh (h ω + ∑ i ∈ range (d ω), u i))) b
      (artanh (tanh J * tanh hmin) / b) := by
  have htJ : 0 ≤ tanh J := Real.tanh_nonneg_iff.2 hJ
  have htJ1 : tanh J ≤ 1 := (abs_lt.1 (abs_tanh_lt_one _)).2.le
  have harg : ∀ ω, ∀ u : ℕ → ℝ, 0 ≤ u → 0 ≤ h ω + ∑ i ∈ range (d ω), u i := fun ω u hu =>
    add_nonneg (hmin0.trans (hh ω)) (sum_nonneg fun i _ => hu i)
  refine ⟨fun ω => ⟨convex_Icc _ _, fun u hu v hv x y hx hy hxy => ?_⟩, fun ω u _ v _ huv => ?_,
    fun ω => ?_, fun ω => (le_abs_self _).trans ((abs_artanh_tanh_mul_tanh_le _ _).trans
      ((abs_of_nonneg hJ).le.trans hJb))⟩
  · have := (concaveOn_artanh_mul_tanh htJ htJ1).2 (harg ω u hu.1) (harg ω v hv.1) hx hy hxy
    refine this.trans_eq (congrArg (fun z => artanh (tanh J * tanh z)) ?_)
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← mul_sum]
    linear_combination h ω * hxy
  · exact monotone_artanh_mul_tanh htJ htJ1 (add_le_add_right (sum_le_sum fun i _ => huv i) _)
  · rw [div_mul_cancel₀ _ hb.ne']
    simpa using monotone_artanh_mul_tanh htJ htJ1 (hh ω)

/-- **The ferromagnet in positive fields has one invariant law of cavity biases on `[0, J]`**, at
every temperature, for random degrees with finite mean and random fields `h ≥ hmin > 0`. -/
theorem existsUnique_isFixedPt_ferromagnet {J : ℝ} (hJ : 0 < J) (hmin0 : 0 < hmin)
    (hhm : Measurable h) (hh : ∀ ω, hmin ≤ h ω) (hd : Measurable d)
    (hdfin : ∫⁻ ω, d ω ∂ρ ≠ ∞) :
    ∃! μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Icc 0 J) = 1) ∧
      (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map
        (fun p => artanh (tanh J * tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i))) = μ := by
  obtain ⟨q, hqsum, hqle⟩ := exists_lintegral_edist_cavityBias_le (ρ := ρ) (h := h)
    (J := fun _ => J) measurable_const hd
  have hF := isMonotoneConcaveRecursion_ferromagnet (h := h) (d := d) hJ.le le_rfl hJ hmin0.le hh
  refine hF.existsUnique_isFixedPt ?_ hJ (div_pos (artanh_tanh_mul_tanh_pos hJ hmin0) hJ)
    (q := q) ?_ fun u v _ _ => hqle u v
  · have := measurable_sum_range_comp hd
    fun_prop
  · rw [hqsum, lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_ne_top hdfin ENNReal.ofReal_ne_top

/-- **From every law on `[0, J]` the cavity recursion converges to the invariant one**, in
transport distance and at a geometric rate. -/
theorem tendsto_transportCost_iterate_ferromagnet {J : ℝ} (hJ : 0 < J) (hmin0 : 0 < hmin)
    (hhm : Measurable h) (hh : ∀ ω, hmin ≤ h ω) (hd : Measurable d) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ (Icc 0 J) = 1)
    (hν : ν (Icc 0 J) = 1) (hνfix : (ρ.prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p => artanh (tanh J * tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i))) = ν) :
    Filter.Tendsto (fun n => transportCost (fun z => edist z.1 z.2)
      ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ℕ => κ)).map
        fun p => artanh (tanh J * tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i)))^[n] μ) ν)
      Filter.atTop (nhds 0) := by
  set r := artanh (tanh J * tanh hmin) / J with hr
  have hr0 : 0 < r := div_pos (artanh_tanh_mul_tanh_pos hJ hmin0) hJ
  have hr1 : r ≤ 1 := (div_le_one hJ).2 <| (le_abs_self _).trans
    ((abs_artanh_tanh_mul_tanh_le _ _).trans_eq (abs_of_pos hJ))
  have hsm := measurable_sum_range_comp hd
  have hlim : Filter.Tendsto (fun n => ENNReal.ofReal (2 * J * (1 - r) ^ n)) Filter.atTop
      (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hr1)
      (sub_lt_self 1 hr0)).const_mul (2 * J)
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  -- keep the node function opaque, so that unification does not unfold `artanh`
  obtain ⟨g, hg⟩ : ∃ g : Ω → (ℕ → ℝ) → ℝ, g = fun ω u =>
      artanh (tanh J * tanh (h ω + ∑ i ∈ range (d ω), u i)) := ⟨_, rfl⟩
  have hF : IsMonotoneConcaveRecursion g J r := by
    rw [hg]
    exact isMonotoneConcaveRecursion_ferromagnet hJ.le le_rfl hJ hmin0.le hh
  have hgm : Measurable fun p : Ω × (ℕ → ℝ) => g p.1 p.2 := by
    rw [hg]
    fun_prop
  have hfix : (ρ.prod (Measure.infinitePi fun _ : ℕ => ν)).map (fun p => g p.1 p.2) = ν := by
    simpa only [hg] using hνfix
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have := hF.transportCost_iterate_le (ρ := ρ) hgm hJ hr0.le n μ ν hμ hν
  rw [iterate_fixed (f := fun κ => (ρ.prod (Measure.infinitePi fun _ : ℕ => κ)).map
    fun p => g p.1 p.2) hfix n] at this
  simpa only [hg] using this

/-- **The invariant law depends on the coupling in a Lipschitz way**: for `J₁ ≤ J₂` the invariant
laws are within `(J₂ - J₁) / r ^ 2`, where `r = artanh (tanh J₁ * tanh hmin) / J₂`. -/
theorem transportCost_le_of_isFixedPt_ferromagnet {J₁ J₂ : ℝ} (hJ₁ : 0 < J₁) (hJ : J₁ ≤ J₂)
    (hmin0 : 0 < hmin) (hhm : Measurable h) (hh : ∀ ω, hmin ≤ h ω) (hd : Measurable d)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Icc 0 J₂) = 1) (hν : ν (Icc 0 J₂) = 1)
    (hμfix : (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun p => artanh (tanh J₁ * tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i))) = μ)
    (hνfix : (ρ.prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p => artanh (tanh J₂ * tanh (h p.1 + ∑ i ∈ range (d p.1), p.2 i))) = ν) :
    transportCost (fun z => edist z.1 z.2) μ ν ≤
      ENNReal.ofReal ((J₂ - J₁) / (artanh (tanh J₁ * tanh hmin) / J₂) ^ 2) := by
  have hJ₂ := hJ₁.trans_le hJ
  have htJ : tanh J₁ ≤ tanh J₂ := Real.tanh_strictMono.monotone hJ
  have hF₁ := isMonotoneConcaveRecursion_ferromagnet (h := h) (d := d) hJ₁.le hJ hJ₂ hmin0.le hh
  have hF₂ := isMonotoneConcaveRecursion_ferromagnet (h := h) (d := d) hJ₂.le le_rfl hJ₂
    hmin0.le hh
  set r := artanh (tanh J₁ * tanh hmin) / J₂ with hr
  have hr0 : 0 < r := div_pos (artanh_tanh_mul_tanh_pos hJ₁ hmin0) hJ₂
  have hrr : r ≤ artanh (tanh J₂ * tanh hmin) / J₂ := by
    have htm : 0 ≤ tanh hmin := Real.tanh_nonneg_iff.2 hmin0.le
    refine div_le_div_of_nonneg_right ?_ hJ₂.le
    simpa only [mul_comm] using monotone_artanh_mul_tanh htm
      (abs_lt.1 (abs_tanh_lt_one _)).2.le hJ
  have hF₂' : IsMonotoneConcaveRecursion
      (fun ω u => artanh (tanh J₂ * tanh (h ω + ∑ i ∈ range (d ω), u i))) J₂ r :=
    ⟨hF₂.concaveOn, hF₂.monotoneOn, fun ω =>
      (mul_le_mul_of_nonneg_right hrr hJ₂.le).trans (hF₂.le_map_zero ω), hF₂.map_top_le⟩
  have hsm := measurable_sum_range_comp hd
  refine hF₁.transportCost_le_of_sub_le (by fun_prop) (by fun_prop) hF₂' hJ₂ hr0
    (fun ω u hu => ?_) hμ hν hμfix hνfix
  have hx : 0 ≤ h ω + ∑ i ∈ range (d ω), u i :=
    add_nonneg (hmin0.le.trans (hh ω)) (sum_nonneg fun i _ => hu.1 i)
  set x := h ω + ∑ i ∈ range (d ω), u i
  have htx : 0 ≤ tanh x := Real.tanh_nonneg_iff.2 hx
  have htx1 : tanh x ≤ 1 := (abs_lt.1 (abs_tanh_lt_one _)).2.le
  have hle : artanh (tanh J₁ * tanh x) ≤ artanh (tanh J₂ * tanh x) := by
    simpa only [mul_comm] using monotone_artanh_mul_tanh htx htx1 hJ
  have hlip := (lipschitzWith_artanh_mul_tanh (abs_tanh_lt_one x).le).dist_le_mul J₂ J₁
  rw [dist_eq, dist_eq, coe_nnNorm, norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hJ),
    mul_comm (tanh x), mul_comm (tanh x), abs_of_nonneg (sub_nonneg.2 hle),
    abs_of_nonneg htx] at hlip
  have := hlip.trans (mul_le_of_le_one_left (sub_nonneg.2 hJ) htx1)
  exact ⟨by linarith, hle⟩

end RandomDegree

end MeasureTheory

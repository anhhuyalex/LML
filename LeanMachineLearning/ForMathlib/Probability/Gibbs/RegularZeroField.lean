/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Dynamics.FixedPoints.Limit
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RegularFreeEntropy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RegularBethe
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp

/-!
# The zero field ferromagnet on random regular graphs

Krzakala–Zdeborová, Section 6.5, (6.14) for `q = 2` (Dembo–Montanari).  In a positive field `B`
the free entropy per vertex of the Ising model on a uniform random `d`-regular graph tends to the
Bethe free entropy of the regular tree at the unique fixed point of the cavity equation
(`SimpleGraph.tendsto_sum_isRegularOfDegree_log_partition_div`).  At `B = 0` the limit is the
Bethe free entropy at the *largest* fixed point `u` of `y = artanh (tanh J tanh ((d - 1) y))`, the
limit of the positive field fixed points as `B → 0+`.

## Main results

* `Real.exists_isGreatest_fixedPt_regularCavity`: the positive field fixed points converge to the
  largest zero field fixed point;
* `SimpleGraph.abs_sum_log_sum_exp_isingEnergy_field_sub_le`: the field moves `log Z / n` by at
  most `|B|`;
* `SimpleGraph.exists_tendsto_sum_isRegularOfDegree_log_partition_zero_field`: the zero field limit.
-/

@[expose] public section

open MeasureTheory Filter Set Finset Real
open scoped Topology

namespace Real

variable {J a B : ℝ}

/-- A fixed point of the zero field cavity map is below every one in a positive field. -/
private theorem le_of_isFixedPt_regularCavity (hJ : 0 < J) (hB : 0 < B) (ha : 0 ≤ a) {u y : ℝ}
    (hu : artanh (tanh J * tanh (B + a * u)) = u) (hu0 : 0 ≤ u) (hy0 : 0 ≤ y)
    (hy : artanh (tanh J * tanh (a * y)) = y) : y ≤ u := by
  obtain ⟨v, -, -, -, hit⟩ := exists_isFixedPt_regularCavity hJ hB ha
  set T : ℝ → ℝ := fun y => artanh (tanh J * tanh (B + a * y)) with hT
  have hmono : Monotone T := (monotone_artanh_mul_tanh (tanh_nonneg_iff.2 hJ.le)
    (abs_lt.1 (abs_tanh_lt_one _)).2.le).comp ((monotone_id.const_mul ha).const_add B)
  have huv : u = v := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n => ((Function.iterate_fixed (f := T) hu n).symm)) (hit u hu0)
  have hstep : y ≤ T y := by
    refine hy.symm.le.trans (monotone_artanh_mul_tanh (tanh_nonneg_iff.2 hJ.le)
      (abs_lt.1 (abs_tanh_lt_one _)).2.le ?_)
    exact le_add_of_nonneg_left hB.le
  refine huv ▸ ge_of_tendsto' (hit y hy0) fun n => ?_
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact hstep.trans (hmono ih) |>.trans_eq (Function.iterate_succ_apply' T n y).symm

/-- **The largest fixed point of the zero field cavity equation** is the limit of the positive field
fixed points as the field vanishes. -/
theorem exists_isGreatest_fixedPt_regularCavity (hJ : 0 < J) (ha : 0 ≤ a) {u : ℝ → ℝ}
    (hu0 : ∀ B, 0 < B → 0 ≤ u B) (hu : ∀ B, 0 < B → artanh (tanh J * tanh (B + a * u B)) = u B) :
    ∃ v, IsGreatest {y | 0 ≤ y ∧ artanh (tanh J * tanh (a * y)) = y} v ∧
      Tendsto u (𝓝[>] 0) (𝓝 v) := by
  set g : ℝ → ℝ := fun x => artanh (tanh J * tanh x) with hg
  have htabs : |tanh J| ≤ 1 := (abs_tanh_lt_one _).le
  have hcont : Continuous g := (lipschitzWith_artanh_mul_tanh htabs).continuous
  have hglip (x y : ℝ) : |g x - g y| ≤ |x - y| := by
    have h1 := (lipschitzWith_artanh_mul_tanh htabs).dist_le_mul x y
    rw [dist_eq, dist_eq, coe_nnNorm, norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_left (abs_nonneg _) htabs)
  have hle (x : ℝ) : g x ≤ J :=
    (le_abs_self _).trans ((abs_artanh_tanh_mul_tanh_le J x).trans_eq (abs_of_pos hJ))
  have hT₀ : Continuous fun y => g (a * y) := hcont.comp (continuous_const_mul a)
  have hSc : IsCompact {y | y ∈ Icc 0 J ∧ Function.IsFixedPt (fun y => g (a * y)) y} :=
    isCompact_Icc.inter_right (isClosed_eq hT₀ continuous_id)
  obtain ⟨v, hv⟩ := hSc.exists_isGreatest ⟨0, ⟨le_rfl, hJ.le⟩, by simp [Function.IsFixedPt, hg]⟩
  have hunif : TendstoUniformlyOn (fun (B : ℝ) y => g (B + a * y)) (fun y => g (a * y))
      (𝓝[>] 0) (Icc 0 J) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with B hB y _
    rw [dist_eq, abs_sub_comm]
    exact (hglip _ _).trans_lt (by rw [add_sub_cancel_right, abs_of_pos hB.1]; exact hB.2)
  have hfix : ∀ᶠ B in 𝓝[>] 0, u B ∈ Icc 0 J ∧ g (B + a * u B) = u B := by
    filter_upwards [self_mem_nhdsWithin] with B hB
    exact ⟨⟨hu0 B hB, (hu B hB) ▸ hle _⟩, hu B hB⟩
  have hvu : ∀ᶠ B in 𝓝[>] 0, v ≤ u B := by
    filter_upwards [self_mem_nhdsWithin] with B hB
    exact le_of_isFixedPt_regularCavity hJ hB ha (hu B hB) (hu0 B hB) hv.1.1.1 hv.1.2
  refine ⟨v, ⟨⟨hv.1.1.1, hv.1.2⟩, fun y hy => hv.2 ⟨⟨hy.1, ?_⟩, hy.2⟩⟩,
    tendsto_of_isGreatest_isFixedPt isCompact_Icc hT₀ hunif hfix hv hvu⟩
  exact hy.2 ▸ hle _

end Real

namespace SimpleGraph

variable {κ : Type*} {l : Filter κ} {V : κ → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- **The field changes `log Z` by at most `|B|` per vertex.** -/
theorem abs_log_sum_exp_isingEnergy_field_sub_le {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (B : ℝ) (J : Sym2 W → ℝ) :
    |log (∑ x, exp (G.isingEnergy (fun _ => B) J x)) -
        log (∑ x, exp (G.isingEnergy (fun _ => 0) J x))| ≤ |B| * Fintype.card W := by
  have h (x : W → ℤˣ) :
      |(∑ v, B * ((x v : ℤ) : ℝ)) - ∑ v : W, (0 : ℝ) * ((x v : ℤ) : ℝ)| ≤
        |B| * Fintype.card W := by
    simp only [zero_mul, sum_const_zero, sub_zero, ← mul_sum, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans_eq ?_) (abs_nonneg _)
    have h1 (v : W) : |((x v : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (x v) with h | h <;> simp [h]
    simp [h1]
  simpa only [isingEnergy_apply] using abs_log_sum_exp_sub_le_of_forall
    (fun x => ∑ e ∈ G.edgeFinset, J e * (e.map fun v => ((x v : ℤ) : ℝ)).mul) _ _ h

open Classical in
omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
/-- **The field changes the average of `log Z` per vertex by at most `|B|`**, over any set `𝒢` of
graphs on `W`. -/
theorem abs_sum_log_sum_exp_isingEnergy_field_sub_le {W : Type*} [Fintype W] [DecidableEq W]
    (𝒢 : Finset (SimpleGraph W)) (B : ℝ) (J : Sym2 W → ℝ) :
    |(∑ G ∈ 𝒢, log (∑ x, exp (G.isingEnergy (fun _ => B) J x))) / (#𝒢 * Fintype.card W) -
        (∑ G ∈ 𝒢, log (∑ x, exp (G.isingEnergy (fun _ => 0) J x))) /
          (#𝒢 * Fintype.card W)| ≤ |B| := by
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ #𝒢 * _)]
  by_cases hD : (#𝒢 : ℝ) * Fintype.card W = 0
  · simp [hD]
  refine div_le_of_le_mul₀ (by positivity) (abs_nonneg B) ?_
  calc |∑ G ∈ 𝒢, (log (∑ x, exp (G.isingEnergy (fun _ => B) J x)) -
          log (∑ x, exp (G.isingEnergy (fun _ => 0) J x)))|
      ≤ ∑ G ∈ 𝒢, |B| * Fintype.card W :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun G _ =>
          abs_log_sum_exp_isingEnergy_field_sub_le G B J)
    _ = |B| * (#𝒢 * Fintype.card W) := by rw [sum_const, nsmul_eq_mul]; ring

open Classical in
/-- **The free entropy of the zero field ferromagnet on uniform random regular graphs** is the
Bethe free entropy at the largest fixed point of the cavity equation (Dembo–Montanari): the limit
`B → 0+` of `tendsto_sum_isRegularOfDegree_log_partition_div`, using that `B` changes `log Z / n`
by at most `|B|` and that the positive field fixed points converge to the largest zero field one
(`tendsto_of_isGreatest_isFixedPt`). -/
theorem exists_tendsto_sum_isRegularOfDegree_log_partition_zero_field [l.IsCountablyGenerated]
    {d : ℕ} (hd1 : 1 ≤ d) (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) {J : ℝ} (hJ : 0 < J) :
    ∃ u, IsGreatest {y | 0 ≤ y ∧ artanh (tanh J * tanh (((d : ℝ) - 1) * y)) = y} u ∧
      Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d,
          log (∑ x, exp (G.isingEnergy (fun _ => 0) (fun _ => J) x))) /
        (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i)))
        l (𝓝 (regularBethe J d 0 (((d : ℝ) - 1) * u))) := by
  have ha : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (by exact_mod_cast hd1)
  have hex (B : ℝ) : ∃ u, 0 < B → 0 ≤ u ∧ artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u := by
    by_cases hB : 0 < B
    · obtain ⟨u, hu, hfix, -⟩ := exists_isFixedPt_regularCavity hJ hB ha
      exact ⟨u, fun _ => ⟨hu.1.le, hfix⟩⟩
    · exact ⟨0, fun h => absurd h hB⟩
  choose u hu using hex
  obtain ⟨v, hv, hlim⟩ := exists_isGreatest_fixedPt_regularCavity hJ ha
    (fun B hB => (hu B hB).1) fun B hB => (hu B hB).2
  refine ⟨v, hv, ?_⟩
  set F : ℝ → κ → ℝ := fun B i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d,
      log (∑ x, exp (G.isingEnergy (fun _ => B) (fun _ => J) x))) /
    (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i))
  have hF (B : ℝ) (i : κ) : |F B i - F 0 i| ≤ |B| :=
    abs_sum_log_sum_exp_isingEnergy_field_sub_le _ B _
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ,
      ∀ B, φ B = regularBethe J d B (B + ((d : ℝ) - 1) * u B) := ⟨_, fun _ => rfl⟩
  have hφ : Tendsto φ (𝓝[>] 0) (𝓝 (regularBethe J d 0 (((d : ℝ) - 1) * v))) := by
    have hb : Tendsto (fun B : ℝ => B) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hh : Tendsto (fun B => B + ((d : ℝ) - 1) * u B) (𝓝[>] 0)
        (𝓝 (((d : ℝ) - 1) * v)) := by
      simpa using hb.add (hlim.const_mul _)
    have hc : Tendsto (fun p : ℝ × ℝ => regularBethe J d p.1 p.2) (𝓝 ((0 : ℝ), ((d : ℝ) - 1) * v))
        (𝓝 (regularBethe J d 0 (((d : ℝ) - 1) * v))) :=
      (continuous_regularBethe J d).tendsto ((0 : ℝ), ((d : ℝ) - 1) * v)
    have hp : Tendsto (fun B : ℝ => (B, B + ((d : ℝ) - 1) * u B)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ), ((d : ℝ) - 1) * v)) := hb.prodMk_nhds hh
    exact (hc.comp hp).congr fun B => (hφdef B).symm
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨B, hφB, hB, hBε⟩ : ∃ B, Dist.dist (φ B) (regularBethe J d 0 (((d : ℝ) - 1) * v)) < ε / 3 ∧
      0 < B ∧ B < ε / 3 := by
    have h := (Metric.tendsto_nhds.1 hφ (ε / 3) (by linarith)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 3 by linarith))
    obtain ⟨B, h1, h2⟩ := h.exists
    exact ⟨B, h1, h2⟩
  have hFB : Tendsto (F B) l (𝓝 (φ B)) := by
    rw [hφdef]
    exact tendsto_sum_isRegularOfDegree_log_partition_div hd1 hn hev hJ hB (hu B hB).1
      (hu B hB).2
  filter_upwards [Metric.tendsto_nhds.1 hFB (ε / 3) (by linarith)] with i hi
  have h := (hF B i).trans_lt (by rwa [abs_of_pos hB])
  rw [abs_sub_comm, ← Real.dist_eq] at h
  exact (dist_triangle4 (F 0 i) (F B i) (φ B) _).trans_lt (by linarith only [h, hi, hφB, hBε])

end SimpleGraph

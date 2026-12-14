/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPartition
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Generic empirical-measure concentration for the quadratic transport cost

This file provides model-independent tools for Section 7.5 of Talagrand's *Mean Field Models for
Spin Glasses*:

* **Partition-of-unity bound on `[a, b]` (Talagrand (A.73)):** for probability measures supported
  on `[a, b]` and any `n ≥ 1`, there are `n + 1` Lipschitz tent functions `φ₀, …, φ_n : ℝ → ℝ`
  taking values in `[0, 1]` such that
  `Δ(μ, ν) ≤ (b - a) * (2 * (b - a) / n + (b - a) * ∑ i, |∫ φ i dμ - ∫ φ i dν|)`.
  This turns `E (∫ f dμ_N - ∫ f dν_N)² → 0` for all continuous `f` into `E Δ(μ_N, ν_N) → 0`
  (Corollary 7.5.6).
* **Merged permutation coupling (Talagrand, Lemmas 7.5.7, 7.5.8 and 7.5.12):** given two
  i.i.d. random families `X, X̃ : Ω → ι → ℝ` and a map `F : (ι → ℝ) → (ι → ℝ) → ℝ` whose law
  under an independent product weight `a` is permutation-invariant in the coordinates, coupling
  `F(a ∘ τ, X)` with `F(a, X̃)` along a measurable argmin permutation `τ` of
  `∑ k, (X k - X̃ (τ k))²` bounds `∫⁻ ω, Δ(L_a(F(a, X ω)), L_{a, ω'}(F(a, X ω'))) ∂P` directly
  by `C * ∫⁻ p, Δ(empiricalMeasure (X p.1), empiricalMeasure (X p.2)) ∂(P.prod P)` whenever
  `E_a (F(a, x) - F(a, y))² ≤ C * (card ι)⁻¹ ∑ k, (x k - y k)²`. This avoids Kantorovich
  duality (A.74) and Jensen's inequality for random measures.
* **Limsup contraction in `ℝ≥0∞`:** if `x ≤ c * x` with `c < 1` and `x ≠ ⊤`, then `x = 0`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset Topology
open scoped ENNReal

namespace MeasureTheory

section ENNRealContraction

/-- If `x ≤ c * x` in `ℝ≥0∞` with `c < 1` and `x ≠ ⊤`, then `x = 0`. -/
theorem eq_zero_of_le_mul_self {x c : ℝ≥0∞} (hx : x ≠ ⊤) (hc : c < 1) (h : x ≤ c * x) :
    x = 0 := by
  by_contra hx0
  have hlt : x * c < x * 1 := ENNReal.mul_lt_mul_right hx0 hx hc
  rw [mul_comm, mul_one] at hlt
  exact hlt.not_ge h

end ENNRealContraction

section TentPartition

/-- Piecewise-linear tent function on `[a, b]` centered at `a + i * (b - a) / n`, with support
width `2 * (b - a) / n` and values in `[0, 1]`. -/
noncomputable def tentFunction (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  max 0 (1 - |(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|)

theorem tentFunction_nonneg (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    0 ≤ tentFunction a b n i x :=
  le_max_left _ _

theorem tentFunction_le_one (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    tentFunction a b n i x ≤ 1 := by
  refine max_le zero_le_one ?_
  linarith [abs_nonneg ((x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n))]

theorem continuous_tentFunction (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    Continuous (tentFunction a b n i) := by
  unfold tentFunction
  fun_prop

theorem tentFunction_eq_zero_of_dist_ge {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n)
    (i : Fin (n + 1)) {x : ℝ}
    (hx : (b - a) / n ≤ |x - (a + (i : ℝ) * (b - a) / n)|) :
    tentFunction a b n i x = 0 := by
  have hstep : 0 < (b - a) / n := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hn)
  unfold tentFunction
  rw [max_eq_left]
  rw [abs_div, abs_of_pos hstep]
  have h1 : 1 ≤ |x - (a + (i : ℝ) * (b - a) / n)| / ((b - a) / n) :=
    (one_le_div hstep).2 hx
  linarith

/-- On `[a, b]`, the `n + 1` tent functions form a partition of unity. -/
theorem sum_tentFunction_eq_one {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Icc a b) :
    ∑ i : Fin (n + 1), tentFunction a b n i x = 1 := by
  have hstep : 0 < (b - a) / n := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hn)
  set t : ℝ := (x - a) / ((b - a) / n) with ht_def
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hx.1) hstep.le
  have htn : t ≤ n := by
    rw [ht_def, div_le_iff₀ hstep]
    have hmul : (n : ℝ) * ((b - a) / n) = b - a := by field_simp
    linarith [hx.2]
  have hval : ∀ i : Fin (n + 1), tentFunction a b n i x = max 0 (1 - |t - (i : ℝ)|) := fun i => by
    unfold tentFunction
    congr 3
    rw [ht_def]
    field_simp
    ring
  simp_rw [hval]
  -- Case 1: x = b, i.e., t = n
  by_cases htop : t = n
  · rw [htop]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro i _ hi
      have hlt : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) (by
        intro h; exact hi (Fin.ext h))
      have hge : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    · simp
  -- Case 2: 0 ≤ t < n; let k = ⌊t⌋₊ < n. Only i = k and i = k + 1 are nonzero.
  have htlt : t < n := lt_of_le_of_ne htn htop
  set k : ℕ := ⌊t⌋₊ with hk_def
  have hkn : k < n := (Nat.floor_lt ht0).2 htlt
  have hkt : (k : ℝ) ≤ t := Nat.floor_le ht0
  have htk1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  let ik : Fin (n + 1) := ⟨k, by omega⟩
  let ik1 : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hne : ik ≠ ik1 := by simp [ik, ik1]
  have hsum : ∑ i : Fin (n + 1), max 0 (1 - |t - (i : ℝ)|) =
      max 0 (1 - |t - (ik : ℝ)|) + max 0 (1 - |t - (ik1 : ℝ)|) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ ik1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase ik).erase ik1, max 0 (1 - |t - (i : ℝ)|) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i ≠ ik1 := (Finset.mem_erase.1 hi).1
      have hi0 : i ≠ ik := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      have hval_ne : (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1 := ⟨fun h => hi0 (Fin.ext h),
        fun h => hi1 (Fin.ext h)⟩
      rw [max_eq_left]
      rcases lt_or_gt_of_ne hval_ne.1 with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hge : (k : ℝ) + 2 ≤ (i : ℝ) := by
          exact_mod_cast (show k + 2 ≤ (i : ℕ) by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [hrest, add_zero]
  rw [hsum]
  have h1 : |t - (ik : ℝ)| = t - k := abs_of_nonneg (by simpa [ik] using sub_nonneg.2 hkt)
  have h2 : |t - (ik1 : ℝ)| = (k : ℝ) + 1 - t := by
    have : (ik1 : ℝ) = (k : ℝ) + 1 := by simp [ik1]
    rw [this, abs_of_nonpos (by linarith)]
    ring
  rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- **Moving a probability measure to the discrete measure weighted by a continuous partition of
unity.** If `φ i` are measurable nonnegative functions summing to `1` on a measurable set `S`, and
each `φ i` vanishes whenever `edist x (c i) > δ`, then for any probability measure `μ` supported
on `S`, `W₁(μ, ∑ (∫⁻ φ i dμ) • δ_{c i}) ≤ δ`. -/
theorem transportCost_edist_le_of_partitionOfUnity {Y ι : Type*} [MeasurableSpace Y]
    [PseudoEMetricSpace Y] [MeasurableSingletonClass Y] [Fintype ι]
    (φ : ι → Y → ℝ) (hφm : ∀ i, Measurable (φ i)) (hφ0 : ∀ i x, 0 ≤ φ i x)
    {S : Set Y} (hSm : MeasurableSet S) (hφ1 : ∀ x ∈ S, ∑ i, φ i x = 1) (c : ι → Y) {δ : ℝ≥0∞}
    (hsupp : ∀ i x, x ∈ S → φ i x ≠ 0 → edist x (c i) ≤ δ)
    (μ : Measure Y) [IsProbabilityMeasure μ] (hμS : μ Sᶜ = 0) :
    transportCost (fun x y : Y => edist x y) μ
        (∑ i, (∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i)) ≤ δ := by
  have hφ_le1 : ∀ i, ∀ x ∈ S, φ i x ≤ 1 := fun i x hx => by
    rw [← hφ1 x hx]
    exact Finset.single_le_sum (fun j _ => hφ0 j x) (Finset.mem_univ i)
  have hfin : ∀ i, ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ ≠ ⊤ := fun i => by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_)
      (by simp : (∫⁻ _ : Y, (1 : ℝ≥0∞) ∂μ) < ⊤))
    filter_upwards [ae_iff.2 hμS] with x hx
    exact ENNReal.ofReal_le_one.2 (hφ_le1 i x hx)
  have hμ_eq : μ = ∑ i, μ.withDensity (fun x => ENNReal.ofReal (φ i x)) := by
    ext A hA
    rw [← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]
    simp_rw [withDensity_apply _ hA]
    rw [← lintegral_finsetSum _ fun i _ => (hφm i).ennreal_ofReal]
    have hsum_ae : ∀ᵐ x ∂μ.restrict A,
        (∑ i, ENNReal.ofReal (φ i x)) = 1 := by
      filter_upwards [ae_restrict_of_ae (ae_iff.2 hμS)] with x hx
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hφ0 i x, hφ1 x hx, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hsum_ae, lintegral_one, Measure.restrict_apply_univ]
  have hsum_mass : ∑ i, ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ = 1 := by
    have := congrArg (fun m : Measure Y => m univ) hμ_eq
    rw [measure_univ, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype] at this
    simpa [withDensity_apply _ MeasurableSet.univ] using this.symm
  suffices H : transportCost (fun x y : Y => edist x y)
      (∑ i, μ.withDensity (fun x => ENNReal.ofReal (φ i x)))
      (∑ i, (∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i)) ≤ δ by
    rwa [← hμ_eq] at H
  refine (transportCost_sum_le (fun x y : Y => edist x y)
    (fun i => μ.withDensity (fun x => ENNReal.ofReal (φ i x)))
    (fun i => (∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i))).trans ?_
  calc ∑ i, transportCost (fun x y : Y => edist x y)
        (μ.withDensity (fun x => ENNReal.ofReal (φ i x)))
        ((∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i))
      ≤ ∑ i, δ * (∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (φ i x))) :=
          ⟨by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            exact (hfin i).lt_top⟩
        have : IsFiniteMeasure ((∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i)) :=
          ⟨by simp [smul_apply, (hfin i).lt_top]⟩
        have hTi : MeasurableSet (S ∩ {x | φ i x ≠ 0}) :=
          hSm.inter ((hφm i) (measurableSet_singleton (0 : ℝ)).compl)
        have hnull : (μ.withDensity (fun x => ENNReal.ofReal (φ i x)))
            (S ∩ {x | φ i x ≠ 0})ᶜ = 0 := by
          rw [withDensity_apply _ hTi.compl, setLIntegral_eq_zero_iff' hTi.compl
            (hφm i).ennreal_ofReal.aemeasurable]
          filter_upwards [ae_iff.2 hμS] with x hx hmem
          have hφzero : φ i x = 0 := by
            by_contra hne
            exact hmem ⟨hx, hne⟩
          simp [hφzero]
        have h := transportCost_edist_le_mul_of_mass_eq
          (μ.withDensity (fun x => ENNReal.ofReal (φ i x)))
          ((∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i))
          (by simp [withDensity_apply _ MeasurableSet.univ, smul_apply])
          (S := S ∩ {x | φ i x ≠ 0}) (T := {c i}) hnull
          (by simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl])
          (δ := δ) (fun x hx y hy => by rw [mem_singleton_iff.1 hy]; exact hsupp i x hx.1 hx.2)
        simpa [withDensity_apply _ MeasurableSet.univ] using h
    _ = δ * ∑ i, ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ := (Finset.mul_sum _ _ _).symm
    _ = δ := by rw [hsum_mass, mul_one]

/-- **Talagrand (A.73) for a continuous partition of unity.** For probability measures `μ`, `ν`
supported on `S` of diameter `≤ D` and a finite partition of unity `φ i` with centers `c i` and
radii `≤ δ`,
`W₁(μ, ν) ≤ 2 * δ + D * ∑ i, ENNReal.ofReal |∫ φ i dμ - ∫ φ i dν|`. -/
theorem transportCost_edist_le_of_partitionOfUnity_pair {Y ι : Type*} [MeasurableSpace Y]
    [PseudoEMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [StandardBorelSpace Y]
    [Nonempty Y] [Fintype ι]
    (φ : ι → Y → ℝ) (hφm : ∀ i, Measurable (φ i)) (hφ0 : ∀ i x, 0 ≤ φ i x)
    {S : Set Y} (hSm : MeasurableSet S) (hφ1 : ∀ x ∈ S, ∑ i, φ i x = 1) (c : ι → Y) {δ D : ℝ≥0∞}
    (hsupp : ∀ i x, x ∈ S → φ i x ≠ 0 → edist x (c i) ≤ δ)
    (hD : ∀ i j, edist (c i) (c j) ≤ D)
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    transportCost (fun x y : Y => edist x y) μ ν ≤
      2 * δ + D * ∑ i, ENNReal.ofReal |∫ x, φ i x ∂μ - ∫ x, φ i x ∂ν| := by
  have hφ_le1 : ∀ i, ∀ x ∈ S, φ i x ≤ 1 := fun i x hx => by
    rw [← hφ1 x hx]
    exact Finset.single_le_sum (fun j _ => hφ0 j x) (Finset.mem_univ i)
  have hint : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ], ρ Sᶜ = 0 → ∀ i, Integrable (φ i) ρ :=
    fun ρ _ hρS i => Integrable.of_bound (hφm i).aestronglyMeasurable 1 (by
      filter_upwards [ae_iff.2 hρS] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 i x)]
      exact hφ_le1 i x hx)
  set a : ι → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ
  set b : ι → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (φ i x) ∂ν
  have ha_eq : ∀ i, a i = ENNReal.ofReal (∫ x, φ i x ∂μ) := fun i =>
    (ofReal_integral_eq_lintegral_ofReal (hint μ hμS i) (Filter.Eventually.of_forall (hφ0 i))).symm
  have hb_eq : ∀ i, b i = ENNReal.ofReal (∫ x, φ i x ∂ν) := fun i =>
    (ofReal_integral_eq_lintegral_ofReal (hint ν hνS i) (Filter.Eventually.of_forall (hφ0 i))).symm
  have hsum : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ], ρ Sᶜ = 0 →
      ∑ i, ∫⁻ x, ENNReal.ofReal (φ i x) ∂ρ = 1 := fun ρ _ hρS => by
    rw [← lintegral_finsetSum _ fun i _ => (hφm i).ennreal_ofReal]
    have hae : ∀ᵐ x ∂ρ, (∑ i, ENNReal.ofReal (φ i x)) = 1 := by
      filter_upwards [ae_iff.2 hρS] with x hx
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hφ0 i x, hφ1 x hx, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, lintegral_one, measure_univ]
  set μ' : Measure Y := ∑ i, a i • Measure.dirac (c i)
  set ν' : Measure Y := ∑ i, b i • Measure.dirac (c i)
  have hfin : ∀ (w : ι → ℝ≥0∞), (∀ i, w i ≠ ⊤) →
      IsFiniteMeasure (∑ i, w i • Measure.dirac (c i)) := fun w hw => ⟨by
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun i _ => by simp [smul_apply, (hw i).lt_top]⟩
  have ha_ne : ∀ i, a i ≠ ⊤ := fun i => by rw [ha_eq i]; exact ENNReal.ofReal_ne_top
  have hb_ne : ∀ i, b i ≠ ⊤ := fun i => by rw [hb_eq i]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure μ' := hfin a ha_ne
  have : IsFiniteMeasure ν' := hfin b hb_ne
  have h1 := transportCost_edist_le_of_partitionOfUnity φ hφm hφ0 hSm hφ1 c hsupp μ hμS
  have h2 := transportCost_edist_le_of_partitionOfUnity φ hφm hφ0 hSm hφ1 c hsupp ν hνS
  rw [transportCost_edist_comm] at h2
  -- Couple μ' and ν' using the common part + product of the remainder on {c i}
  have h3 : transportCost (fun x y : Y => edist x y) μ' ν' ≤
      D * ∑ i, (a i - min (a i) (b i)) := by
    set w : ι → ℝ≥0∞ := fun i => min (a i) (b i)
    have hwa : ∀ i, w i ≤ a i := fun i => min_le_left _ _
    have hwb : ∀ i, w i ≤ b i := fun i => min_le_right _ _
    set X : Measure Y := ∑ i, w i • Measure.dirac (c i)
    set A' : Measure Y := ∑ i, (a i - w i) • Measure.dirac (c i)
    set B' : Measure Y := ∑ i, (b i - w i) • Measure.dirac (c i)
    have hsplit : ∀ (u : ι → ℝ≥0∞), (∀ i, w i ≤ u i) →
        ∑ i, u i • Measure.dirac (c i) = X + ∑ i, (u i - w i) • Measure.dirac (c i) :=
      fun u hu => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, add_tsub_cancel_of_le (hu i)]
    have hwfin : ∑ i, w i ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hwa i)
      (ENNReal.sum_lt_top.2 fun i _ => (ha_ne i).lt_top))
    have hab : ∑ i, a i = ∑ i, b i := by rw [hsum μ hμS, hsum ν hνS]
    have hmass : ∑ i, (a i - w i) = ∑ i, (b i - w i) := by
      have h1' : ∑ i, (a i - w i) + ∑ i, w i = ∑ i, a i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => tsub_add_cancel_of_le (hwa i)
      have h2' : ∑ i, (b i - w i) + ∑ i, w i = ∑ i, b i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => tsub_add_cancel_of_le (hwb i)
      exact (ENNReal.add_left_inj hwfin).1 (h1'.trans (hab.trans h2'.symm))
    have hmA : A' univ = ∑ i, (a i - w i) := by simp [A']
    have hmB : B' univ = ∑ i, (b i - w i) := by simp [B']
    have hfinA : ∑ i, (a i - w i) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
      (Finset.sum_le_sum fun i _ => tsub_le_self)
      (ENNReal.sum_lt_top.2 fun i _ => (ha_ne i).lt_top))
    have : IsFiniteMeasure A' := ⟨by rw [hmA]; exact hfinA.lt_top⟩
    have : IsFiniteMeasure B' := ⟨by rw [hmB, ← hmass]; exact hfinA.lt_top⟩
    have hsuppC : ∀ (u : ι → ℝ≥0∞),
        (∑ i, u i • Measure.dirac (c i)) (range c)ᶜ = 0 := fun u => by
      rw [← Measure.sum_fintype, Measure.sum_apply _ (Set.finite_range c).measurableSet.compl,
        tsum_fintype]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_apply, Measure.dirac_apply' _ (Set.finite_range c).measurableSet.compl]
      simp [mem_range_self i]
    rw [show μ' = X + A' from hsplit a hwa, show ν' = X + B' from hsplit b hwb]
    have hs := transportCost_sum_le (fun x y : Y => edist x y) (fun k : Bool => cond k X A')
      (fun k : Bool => cond k X B')
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at hs
    refine hs.trans ?_
    rw [transportCost_self, zero_add]
    have hAB := transportCost_edist_le_mul_of_mass_eq A' B' (by rw [hmA, hmB, hmass])
      (S := range c) (T := range c) (hsuppC _) (hsuppC _) (δ := D)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hD i j)
    rwa [hmA] at hAB
  have hdiff : ∀ i, a i - min (a i) (b i) ≤ ENNReal.ofReal |∫ x, φ i x ∂μ - ∫ x, φ i x ∂ν| := by
    intro i
    rw [ha_eq i, hb_eq i]
    rcases le_total (∫ x, φ i x ∂μ) (∫ x, φ i x ∂ν) with hle | hle
    · rw [min_eq_left (ENNReal.ofReal_le_ofReal hle), tsub_self]
      exact zero_le
    · rw [min_eq_right (ENNReal.ofReal_le_ofReal hle),
        ← ENNReal.ofReal_sub _ (integral_nonneg (hφ0 i)), abs_of_nonneg (sub_nonneg.2 hle)]
  have t1 := transportCost_edist_triangle μ μ' ν
  have t2 := transportCost_edist_triangle μ' ν' ν
  refine (t1.trans (add_le_add le_rfl t2)).trans ?_
  refine (add_le_add h1 (add_le_add h3 h2)).trans ?_
  calc δ + (D * ∑ i, (a i - min (a i) (b i)) + δ)
      = 2 * δ + D * ∑ i, (a i - min (a i) (b i)) := by rw [two_mul, add_comm (D * _), ← add_assoc]
    _ ≤ 2 * δ + D * ∑ i, ENNReal.ofReal |∫ x, φ i x ∂μ - ∫ x, φ i x ∂ν| := by
        gcongr with i
        exact hdiff i

/-- **Quadratic transport cost on `[a, b]` via tent functions.** For probability measures `μ, ν`
supported on `[a, b]` (`a < b`) and any `n ≥ 1`,
`Δ(μ, ν) ≤ (b - a) * (2 * (b - a) / n + (b - a) * ∑ i : Fin (n + 1), |∫ φ_i dμ - ∫ φ_i dν|)`. -/
theorem transportCost_edist_sq_le_sum_tentFunction {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    transportCost (fun x y : ℝ => edist x y ^ 2) μ ν ≤
      ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / n) +
        ENNReal.ofReal (b - a) * ∑ i : Fin (n + 1),
          ENNReal.ofReal |∫ x, tentFunction a b n i x ∂μ - ∫ x, tentFunction a b n i x ∂ν|) := by
  have hba : 0 < b - a := sub_pos.2 hab
  -- First bound Δ ≤ (b - a) * W₁ for measures supported on [a, b]
  have hΔW1 : transportCost (fun x y : ℝ => edist x y ^ 2) μ ν ≤
      ENNReal.ofReal (b - a) * transportCost (fun x y : ℝ => edist x y) μ ν := by
    rw [← transportCost_const_mul measurable_edist (ENNReal.ofReal_pos.2 hba).ne'
      ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun π hπ => ?_
    refine (transportCost_le hπ.1 hπ.2).trans ?_
    have hπ1 : ∀ᵐ p ∂π, p.1 ∈ Icc a b := by
      have : π (Prod.fst ⁻¹' (Icc a b)ᶜ) = 0 := by
        rw [← Measure.fst_apply measurableSet_Icc.compl, hπ.1, hμ]
      exact ae_iff.2 (by simpa [Set.preimage] using this)
    have hπ2 : ∀ᵐ p ∂π, p.2 ∈ Icc a b := by
      have : π (Prod.snd ⁻¹' (Icc a b)ᶜ) = 0 := by
        rw [← Measure.snd_apply measurableSet_Icc.compl, hπ.2, hν]
      exact ae_iff.2 (by simpa [Set.preimage] using this)
    refine lintegral_mono_ae (hπ1.and hπ2 |>.mono fun p ⟨hp1, hp2⟩ => ?_)
    rw [sq]
    refine mul_le_mul_left ?_ _
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith [hp1.2, hp2.1],
      by linarith [hp1.1, hp2.2]⟩)
  refine hΔW1.trans (mul_le_mul_right ?_ _)
  let c : Fin (n + 1) → ℝ := fun i => a + (i : ℝ) * (b - a) / n
  refine transportCost_edist_le_of_partitionOfUnity_pair (tentFunction a b n)
    (fun i => (continuous_tentFunction a b n i).measurable) (tentFunction_nonneg a b n)
    measurableSet_Icc (fun _ hx => sum_tentFunction_eq_one hab hn hx) c
    (δ := ENNReal.ofReal ((b - a) / n)) (D := ENNReal.ofReal (b - a)) ?_ ?_ μ ν hμ hν
  · intro i x _ hne
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    exact hne (tentFunction_eq_zero_of_dist_ge hab hn i hlt.le)
  · intro i j
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hi : c i ∈ Icc a b := by
      have hi_le : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
      constructor
      · dsimp [c]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (i : ℕ)) hba.le)
          (Nat.cast_nonneg n)]
      · dsimp [c]
        have hstep : (i : ℝ) * (b - a) / n ≤ b - a := by
          rw [div_le_iff₀ (Nat.cast_pos.2 hn), mul_comm (b - a)]
          exact mul_le_mul_of_nonneg_right hi_le hba.le
        linarith
    have hj : c j ∈ Icc a b := by
      have hj_le : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
      constructor
      · dsimp [c]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (j : ℕ)) hba.le)
          (Nat.cast_nonneg n)]
      · dsimp [c]
        have hstep : (j : ℝ) * (b - a) / n ≤ b - a := by
          rw [div_le_iff₀ (Nat.cast_pos.2 hn), mul_comm (b - a)]
          exact mul_le_mul_of_nonneg_right hj_le hba.le
        linarith
    exact abs_sub_le_iff.2 ⟨by linarith [hi.2, hj.1], by linarith [hi.1, hj.2]⟩

/-- **Lipschitz property of `tentFunction`.** `tentFunction a b n i` is `(n / (b - a))`-Lipschitz.
-/
theorem lipschitzWith_tentFunction {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (i : Fin (n + 1)) :
    LipschitzWith ((n : NNReal) / (b - a).toNNReal) (tentFunction a b n i) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hstep : 0 < (b - a) / n := div_pos hba (Nat.cast_pos.2 hn)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  unfold tentFunction
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : |max 0 (1 - |(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) -
      max 0 (1 - |(y - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|)| ≤
      |(1 - |(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) -
        (1 - |(y - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|)| := by
    have := abs_max_sub_max_le_abs (1 - |(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|)
      (1 - |(y - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) 0
    rwa [max_comm _ 0, max_comm _ 0] at this
  refine h1.trans ?_
  have h2 : |(1 - |(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) -
      (1 - |(y - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|)| =
      |(|(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) -
        (|(y - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|)| := by
    rw [show (1 - |(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) -
      (1 - |(y - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) =
      -(|(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)| -
        |(y - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) by ring, abs_neg]
  rw [h2]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← sub_div, show (x - (a + (i : ℝ) * (b - a) / n)) - (y - (a + (i : ℝ) * (b - a) / n)) =
    x - y by ring, abs_div, abs_of_pos hstep]
  have hK : (((n : NNReal) / (b - a).toNNReal : NNReal) : ℝ) = (n : ℝ) / (b - a) := by
    simp [Real.coe_toNNReal _ hba.le]
  rw [hK]
  have : |x - y| / ((b - a) / n) = (n : ℝ) / (b - a) * |x - y| := by field_simp
  rw [this]

/-- **Corollary 7.5.6 (generic form with measurable upper envelope).** If `μ_N` and `ν_N` are
random probability measures supported on `[a, b]` such that for every bounded Lipschitz function
`f : ℝ → ℝ`, `E (∫ f dμ_N - ∫ f dν_N)² → 0`, then there exist measurable functions
`g_N ≥ Δ(μ_N, ν_N)`
a.e. with `∫⁻ g_N ∂P_N → 0`. -/
theorem exists_measurable_ge_transportCost_edist_sq_tendsto_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {a b : ℝ} (hab : a < b)
    (μ ν : ∀ N, Ω N → Measure ℝ)
    (hμp : ∀ N ω, IsProbabilityMeasure (μ N ω)) (hνp : ∀ N ω, IsProbabilityMeasure (ν N ω))
    (hμ : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), μ N ω (Icc a b)ᶜ = 0)
    (hν : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), ν N ω (Icc a b)ᶜ = 0)
    (hmeas : ∀ (f : ℝ → ℝ) (K : NNReal), LipschitzWith K f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ N,
      Measurable (fun ω => ∫ x, f x ∂(μ N ω) - ∫ x, f x ∂(ν N ω)))
    (hlim : ∀ (f : ℝ → ℝ) (K : NNReal), LipschitzWith K f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      Tendsto (fun N => ∫ ω, (∫ x, f x ∂(μ N ω) - ∫ x, f x ∂(ν N ω)) ^ 2 ∂(P N))
        atTop (𝓝 0)) :
    ∃ g : ∀ N, Ω N → ℝ≥0∞,
      (∀ N, Measurable (g N)) ∧
      (∀ᶠ N in atTop, ∀ᵐ ω ∂(P N),
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ N ω) (ν N ω) ≤ g N ω) ∧
      Tendsto (fun N => ∫⁻ ω, g N ω ∂(P N)) atTop (𝓝 0) := by
  -- For each m ≥ 1, let U m N ω be the tent-function upper bound with grid size m.
  -- Taking g N ω = ⨅ m : ℕ, U (m + 1) N ω gives a measurable upper envelope whose integral
  -- is at most ∫⁻ U (m + 1) N for every m, hence tends to 0!
  let U (m N : ℕ) (ω : Ω N) : ℝ≥0∞ :=
    ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / (m + 1 : ℕ)) +
      ENNReal.ofReal (b - a) * ∑ i : Fin (m + 1 + 1), ENNReal.ofReal
        |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
          ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)|)
  have hUm : ∀ m N, Measurable (U m N) := fun m N =>
    measurable_const.mul (measurable_const.add (measurable_const.mul (Finset.measurable_sum _
      fun i _ => (continuous_abs.measurable.comp (hmeas _ _
        (lipschitzWith_tentFunction hab (Nat.succ_pos m) i)
        (fun x => ⟨tentFunction_nonneg a b (m + 1) i x, tentFunction_le_one a b (m + 1) i x⟩)
        N)).ennreal_ofReal)))
  refine ⟨fun N ω => ⨅ m : ℕ, U m N ω, fun N => Measurable.iInf (fun m => hUm m N), ?_, ?_⟩
  · filter_upwards [hμ, hν] with N hμN hνN
    filter_upwards [hμN, hνN] with ω h1 h2
    exact le_iInf fun m => @transportCost_edist_sq_le_sum_tentFunction _ _ hab (m + 1)
      (Nat.succ_pos m) (μ N ω) (ν N ω) (hμp N ω) (hνp N ω) h1 h2
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεt : ε = ⊤
    · exact Eventually.of_forall fun _ => hεt ▸ le_top
    have hba : 0 < b - a := sub_pos.2 hab
    have hDt : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hε2_pos : 0 < (ε / 2).toReal :=
      ENNReal.toReal_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.div_ne_top hεt two_ne_zero)
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * (b - a) ^ 2 / (ε / 2).toReal)
    have hfirst :
        ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / (m + 1 : ℕ))) ≤ ε / 2 := by
      have hreal : (b - a) * (2 * ((b - a) / (m + 1 : ℕ))) ≤ (ε / 2).toReal := by
        have hmR : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos m)
        have hlt : 2 * (b - a) ^ 2 / (ε / 2).toReal < (m + 1 : ℕ) :=
          hm_gt.trans (by exact_mod_cast Nat.lt_succ_self m)
        have h1 : 2 * (b - a) ^ 2 / ((m + 1 : ℕ) : ℝ) < (ε / 2).toReal :=
          (div_lt_iff₀ hmR).2 ((div_lt_iff₀ hε2_pos).1 hlt |>.trans_eq (mul_comm _ _))
        linarith [show (b - a) * (2 * ((b - a) / ((m + 1 : ℕ) : ℝ))) =
          2 * (b - a) ^ 2 / ((m + 1 : ℕ) : ℝ) by ring]
      calc ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / (m + 1 : ℕ)))
          = ENNReal.ofReal ((b - a) * (2 * ((b - a) / (m + 1 : ℕ)))) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hba.le]
        _ ≤ ENNReal.ofReal (ε / 2).toReal := ENNReal.ofReal_le_ofReal hreal
        _ = ε / 2 := ENNReal.ofReal_toReal (ENNReal.div_ne_top hεt two_ne_zero)
    have hterm : ∀ i : Fin (m + 1 + 1),
        Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal
          |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)| ∂(P N)) atTop (𝓝 0) := by
      intro i
      have hsq_lim := hlim (tentFunction a b (m + 1) i) (((m + 1 : ℕ) : NNReal) / (b - a).toNNReal)
        (lipschitzWith_tentFunction hab (Nat.succ_pos m) i)
        (fun x => ⟨tentFunction_nonneg a b (m + 1) i x, tentFunction_le_one a b (m + 1) i x⟩)
      have hsqrt_lim : Tendsto (fun N => ENNReal.ofReal (Real.sqrt
          (∫ ω, (∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)) ^ 2 ∂(P N)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N => Real.sqrt (∫ ω, (∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)) ^ 2 ∂(P N))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_lim
        simpa using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_lim
        (fun _ => zero_le) (fun N => ?_)
      have hm := hmeas (tentFunction a b (m + 1) i) (((m + 1 : ℕ) : NNReal) / (b - a).toNNReal)
        (lipschitzWith_tentFunction hab (Nat.succ_pos m) i)
        (fun x => ⟨tentFunction_nonneg a b (m + 1) i x, tentFunction_le_one a b (m + 1) i x⟩) N
      have hbd : ∀ ω, |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
          ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)| ≤ 1 := fun ω => by
        have hle1 : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
            0 ≤ ∫ x, tentFunction a b (m + 1) i x ∂ρ ∧
            ∫ x, tentFunction a b (m + 1) i x ∂ρ ≤ 1 := fun ρ _ =>
          ⟨integral_nonneg (tentFunction_nonneg a b (m + 1) i), by
            calc ∫ x, tentFunction a b (m + 1) i x ∂ρ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ρ :=
                  integral_mono (Integrable.of_bound
                    (continuous_tentFunction a b (m + 1) i).measurable.aestronglyMeasurable 1
                    (Eventually.of_forall fun x => by
                      rw [Real.norm_eq_abs, abs_of_nonneg (tentFunction_nonneg a b (m + 1) i x)]
                      exact tentFunction_le_one a b (m + 1) i x))
                    (integrable_const 1) (tentFunction_le_one a b (m + 1) i)
              _ = 1 := by simp⟩
        have h1 := @hle1 (μ N ω) (hμp N ω)
        have h2 := @hle1 (ν N ω) (hνp N ω)
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      have hint2 : Integrable (fun ω => (∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
          ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)) ^ 2) (P N) :=
        Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (sq_le_one_iff_abs_le_one _).2 (hbd ω))
      have hpow : (∫⁻ ω, ENNReal.ofReal |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
          ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)| ∂(P N)) ^ 2 ≤
          ENNReal.ofReal (∫ ω, (∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)) ^ 2 ∂(P N)) := by
        refine (pow_lintegral_le_lintegral_pow
          (f := fun ω => ENNReal.ofReal |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)|)
          ((continuous_abs.measurable.comp hm).ennreal_ofReal).aemeasurable two_ne_zero).trans ?_
        simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => sq_nonneg _)]
      have hsqrt_sq :
          ENNReal.ofReal (Real.sqrt (∫ ω, (∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
          ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)) ^ 2 ∂(P N))) ^ 2 =
          ENNReal.ofReal (∫ ω, (∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)) ^ 2 ∂(P N)) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      rw [← hsqrt_sq] at hpow
      exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hpow
    have hsum_lim : Tendsto (fun N => ENNReal.ofReal (b - a) * (ENNReal.ofReal (b - a) *
        ∑ i : Fin (m + 1 + 1), ∫⁻ ω, ENNReal.ofReal
          |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)| ∂(P N))) atTop (𝓝 0) := by
      have hs : Tendsto (fun N => ∑ i : Fin (m + 1 + 1), ∫⁻ ω, ENNReal.ofReal
          |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
            ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)| ∂(P N)) atTop (𝓝 0) := by
        have hsum_tendsto : ∀ (s : Finset (Fin (m + 1 + 1))),
            Tendsto (fun N => ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal
              |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
                ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)| ∂(P N)) atTop (𝓝 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            simp_rw [Finset.sum_insert hj]
            simpa using (hterm j).add ih
        exact hsum_tendsto Finset.univ
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hs (Or.inr hDt)) (Or.inr hDt)
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum_lim) (ε / 2) (ENNReal.half_pos hε.ne')]
      with N hN
    have hmi : ∀ i : Fin (m + 1 + 1), Measurable (fun ω => ENNReal.ofReal
        |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
          ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)|) := fun i =>
      (continuous_abs.measurable.comp (hmeas _ _
        (lipschitzWith_tentFunction hab (Nat.succ_pos m) i)
        (fun x => ⟨tentFunction_nonneg a b (m + 1) i x, tentFunction_le_one a b (m + 1) i x⟩)
        N)).ennreal_ofReal
    calc ∫⁻ ω, (⨅ k : ℕ, U k N ω) ∂(P N)
        ≤ ∫⁻ ω, U m N ω ∂(P N) := lintegral_mono fun ω => iInf_le (fun k => U k N ω) m
      _ = ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / (m + 1 : ℕ))) +
            ENNReal.ofReal (b - a) * (ENNReal.ofReal (b - a) * ∑ i : Fin (m + 1 + 1),
              ∫⁻ ω, ENNReal.ofReal |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) -
                ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)| ∂(P N)) := by
          dsimp only [U]
          simp_rw [mul_add]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ ((Finset.measurable_sum _ fun i _ => hmi i).const_mul _),
            lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i),
            lintegral_finsetSum _ fun i _ => hmi i]
      _ ≤ ε / 2 + ε / 2 := add_le_add hfirst hN
      _ = ε := ENNReal.add_halves ε

/-- **Corollary 7.5.6 (generic form).** If `μ_N` and `ν_N` are random probability measures
supported on `[a, b]` such that for every bounded Lipschitz function `f : ℝ → ℝ`,
`E (∫ f dμ_N - ∫ f dν_N)² → 0`, then `∫⁻ ω, Δ(μ_N ω, ν_N ω) ∂P_N → 0`. -/
theorem tendsto_lintegral_transportCost_edist_sq_of_tendsto_integral_sq
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {a b : ℝ} (hab : a < b)
    (μ ν : ∀ N, Ω N → Measure ℝ)
    (hμp : ∀ N ω, IsProbabilityMeasure (μ N ω)) (hνp : ∀ N ω, IsProbabilityMeasure (ν N ω))
    (hμ : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), μ N ω (Icc a b)ᶜ = 0)
    (hν : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), ν N ω (Icc a b)ᶜ = 0)
    (hmeas : ∀ (f : ℝ → ℝ) (K : NNReal), LipschitzWith K f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ N,
      Measurable (fun ω => ∫ x, f x ∂(μ N ω) - ∫ x, f x ∂(ν N ω)))
    (hlim : ∀ (f : ℝ → ℝ) (K : NNReal), LipschitzWith K f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      Tendsto (fun N => ∫ ω, (∫ x, f x ∂(μ N ω) - ∫ x, f x ∂(ν N ω)) ^ 2 ∂(P N))
        atTop (𝓝 0)) :
    Tendsto (fun N => ∫⁻ ω, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N ω) (ν N ω)
      ∂(P N)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hba : 0 < b - a := sub_pos.2 hab
  have hD0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.2 hba).ne'
  have hDt : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Pick n ≥ 1 so that (b - a) * (2 * (b - a) / n) < ε / 2
  have hε2_pos : 0 < (ε / 2).toReal :=
    ENNReal.toReal_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.div_ne_top hεt two_ne_zero)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (2 * (b - a) ^ 2 / (ε / 2).toReal)
  have hn_pos : 0 < n := by
    by_contra! h0
    have : n = 0 := Nat.le_zero.1 h0
    rw [this, Nat.cast_zero] at hn_gt
    exact absurd hn_gt (not_lt.2 (by positivity))
  have hfirst : ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / n)) ≤ ε / 2 := by
    have hreal : (b - a) * (2 * ((b - a) / n)) ≤ (ε / 2).toReal := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      have h1 : 2 * (b - a) ^ 2 / (n : ℝ) < (ε / 2).toReal :=
        (div_lt_iff₀ hnR).2 ((div_lt_iff₀ hε2_pos).1 hn_gt |>.trans_eq (mul_comm _ _))
      linarith [show (b - a) * (2 * ((b - a) / (n : ℝ))) = 2 * (b - a) ^ 2 / (n : ℝ) by ring]
    calc ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / n))
        = ENNReal.ofReal ((b - a) * (2 * ((b - a) / n))) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hba.le]
      _ ≤ ENNReal.ofReal (ε / 2).toReal := ENNReal.ofReal_le_ofReal hreal
      _ = ε / 2 := ENNReal.ofReal_toReal (ENNReal.div_ne_top hεt two_ne_zero)
  -- For each tent function φ_i, E |∫ φ_i dμ_N - ∫ φ_i dν_N| ≤ √(E (...)^2) → 0
  have hterm : ∀ i : Fin (n + 1),
      Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal
        |∫ x, tentFunction a b n i x ∂(μ N ω) - ∫ x, tentFunction a b n i x ∂(ν N ω)| ∂(P N))
        atTop (𝓝 0) := by
    intro i
    have hsq_lim := hlim (tentFunction a b n i) ((n : NNReal) / (b - a).toNNReal)
      (lipschitzWith_tentFunction hab hn_pos i)
      (fun x => ⟨tentFunction_nonneg a b n i x, tentFunction_le_one a b n i x⟩)
    have hsqrt_lim : Tendsto (fun N => ENNReal.ofReal (Real.sqrt
        (∫ ω, (∫ x, tentFunction a b n i x ∂(μ N ω) -
          ∫ x, tentFunction a b n i x ∂(ν N ω)) ^ 2 ∂(P N)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => Real.sqrt (∫ ω, (∫ x, tentFunction a b n i x ∂(μ N ω) -
          ∫ x, tentFunction a b n i x ∂(ν N ω)) ^ 2 ∂(P N))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa using ENNReal.tendsto_ofReal h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_lim
      (fun _ => zero_le) (fun N => ?_)
    have hm := hmeas (tentFunction a b n i) ((n : NNReal) / (b - a).toNNReal)
      (lipschitzWith_tentFunction hab hn_pos i)
      (fun x => ⟨tentFunction_nonneg a b n i x, tentFunction_le_one a b n i x⟩) N
    have hbd : ∀ ω, |∫ x, tentFunction a b n i x ∂(μ N ω) -
        ∫ x, tentFunction a b n i x ∂(ν N ω)| ≤ 1 := fun ω => by
      have hle1 : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
          0 ≤ ∫ x, tentFunction a b n i x ∂ρ ∧ ∫ x, tentFunction a b n i x ∂ρ ≤ 1 := fun ρ _ =>
        ⟨integral_nonneg (tentFunction_nonneg a b n i), by
          calc ∫ x, tentFunction a b n i x ∂ρ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ρ :=
                integral_mono (Integrable.of_bound
                  (continuous_tentFunction a b n i).measurable.aestronglyMeasurable 1
                  (Eventually.of_forall fun x => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (tentFunction_nonneg a b n i x)]
                    exact tentFunction_le_one a b n i x))
                  (integrable_const 1) (tentFunction_le_one a b n i)
            _ = 1 := by simp⟩
      have h1 := @hle1 (μ N ω) (hμp N ω)
      have h2 := @hle1 (ν N ω) (hνp N ω)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hint2 : Integrable (fun ω => (∫ x, tentFunction a b n i x ∂(μ N ω) -
        ∫ x, tentFunction a b n i x ∂(ν N ω)) ^ 2) (P N) :=
      Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_one_iff_abs_le_one _).2 (hbd ω))
    have hpow : (∫⁻ ω, ENNReal.ofReal |∫ x, tentFunction a b n i x ∂(μ N ω) -
        ∫ x, tentFunction a b n i x ∂(ν N ω)| ∂(P N)) ^ 2 ≤
        ENNReal.ofReal (∫ ω, (∫ x, tentFunction a b n i x ∂(μ N ω) -
          ∫ x, tentFunction a b n i x ∂(ν N ω)) ^ 2 ∂(P N)) := by
      refine (pow_lintegral_le_lintegral_pow
        (f := fun ω => ENNReal.ofReal |∫ x, tentFunction a b n i x ∂(μ N ω) -
          ∫ x, tentFunction a b n i x ∂(ν N ω)|)
        ((continuous_abs.measurable.comp hm).ennreal_ofReal).aemeasurable two_ne_zero).trans ?_
      simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => sq_nonneg _)]
    have hsqrt_sq : ENNReal.ofReal (Real.sqrt (∫ ω, (∫ x, tentFunction a b n i x ∂(μ N ω) -
        ∫ x, tentFunction a b n i x ∂(ν N ω)) ^ 2 ∂(P N))) ^ 2 =
        ENNReal.ofReal (∫ ω, (∫ x, tentFunction a b n i x ∂(μ N ω) -
          ∫ x, tentFunction a b n i x ∂(ν N ω)) ^ 2 ∂(P N)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rw [← hsqrt_sq] at hpow
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hpow
  -- Sum over i : Fin (n + 1)
  have hsum_lim : Tendsto (fun N => ENNReal.ofReal (b - a) * (ENNReal.ofReal (b - a) *
      ∑ i : Fin (n + 1), ∫⁻ ω, ENNReal.ofReal
        |∫ x, tentFunction a b n i x ∂(μ N ω) - ∫ x, tentFunction a b n i x ∂(ν N ω)| ∂(P N)))
      atTop (𝓝 0) := by
    have hs : Tendsto (fun N => ∑ i : Fin (n + 1), ∫⁻ ω, ENNReal.ofReal
        |∫ x, tentFunction a b n i x ∂(μ N ω) - ∫ x, tentFunction a b n i x ∂(ν N ω)| ∂(P N))
        atTop (𝓝 0) := by
      have hsum_tendsto : ∀ (s : Finset (Fin (n + 1))),
          Tendsto (fun N => ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal
            |∫ x, tentFunction a b n i x ∂(μ N ω) - ∫ x, tentFunction a b n i x ∂(ν N ω)| ∂(P N))
            atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          simpa using (hterm j).add ih
      exact hsum_tendsto Finset.univ
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hs (Or.inr hDt)) (Or.inr hDt)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum_lim) (ε / 2) (ENNReal.half_pos hε.ne'),
    hμ, hν] with N hN hμN hνN
  have hmi : ∀ i : Fin (n + 1), Measurable (fun ω => ENNReal.ofReal
      |∫ x, tentFunction a b n i x ∂(μ N ω) - ∫ x, tentFunction a b n i x ∂(ν N ω)|) := fun i =>
    (continuous_abs.measurable.comp (hmeas _ _ (lipschitzWith_tentFunction hab hn_pos i)
      (fun x => ⟨tentFunction_nonneg a b n i x, tentFunction_le_one a b n i x⟩) N)).ennreal_ofReal
  calc ∫⁻ ω, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N ω) (ν N ω) ∂(P N)
      ≤ ∫⁻ ω, ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / n) +
          ENNReal.ofReal (b - a) * ∑ i : Fin (n + 1), ENNReal.ofReal
            |∫ x, tentFunction a b n i x ∂(μ N ω) - ∫ x, tentFunction a b n i x ∂(ν N ω)|)
          ∂(P N) :=
        lintegral_mono_ae (hμN.and hνN |>.mono fun ω ⟨h1, h2⟩ =>
          @transportCost_edist_sq_le_sum_tentFunction _ _ hab _ hn_pos (μ N ω) (ν N ω)
            (hμp N ω) (hνp N ω) h1 h2)
    _ = ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / n)) +
          ENNReal.ofReal (b - a) * (ENNReal.ofReal (b - a) * ∑ i : Fin (n + 1),
            ∫⁻ ω, ENNReal.ofReal |∫ x, tentFunction a b n i x ∂(μ N ω) -
              ∫ x, tentFunction a b n i x ∂(ν N ω)| ∂(P N)) := by
        simp_rw [mul_add]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ ((Finset.measurable_sum _ fun i _ => hmi i).const_mul _),
          lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i),
          lintegral_finsetSum _ fun i _ => hmi i]
    _ ≤ ε / 2 + ε / 2 := add_le_add hfirst hN
    _ = ε := ENNReal.add_halves ε

end TentPartition

section PermutationCoupling

/-- Given a measurable choice of permutation `τ : Ω → Equiv.Perm ι` (with the discrete σ-algebra),
coupling `F (a ∘ τ ω') x` with `F a (X ω')` under `P ⊗ ρ^ι` bounds
`Δ(L_a(F(a, x)), L_{ω',a}(F(a, X ω')))` by
`∫⁻ ω', ∫⁻ a, edist (F a (x ∘ (τ ω')⁻¹)) (F a (X ω')) ^ 2 ∂ρ^ι ∂P`. -/
private theorem transportCost_edist_sq_map_le_of_perm_choice
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (X : Ω → ι → ℝ) (hX : Measurable X)
    (F : (ι → ℝ) → (ι → ℝ) → ℝ) (hF : Measurable (Function.uncurry F))
    (hperm : ∀ (τ : Equiv.Perm ι) (a x : ι → ℝ), F (a ∘ τ) x = F a (x ∘ τ.symm))
    (x : ι → ℝ) (τ : Ω → Equiv.Perm ι)
    (hτ : ∀ σ : Equiv.Perm ι, MeasurableSet {ω' | τ ω' = σ}) :
    let Q := Measure.pi fun _ : ι => ρ
    transportCost (fun u v : ℝ => edist u v ^ 2)
        (Q.map (fun a => F a x)) ((P.prod Q).map (fun p => F p.2 (X p.1))) ≤
      ∫⁻ ω', ∫⁻ a, edist (F a (x ∘ (τ ω').symm)) (F a (X ω')) ^ 2 ∂Q ∂P := by
  classical
  intro Q
  have hmp_perm : ∀ (σ : Equiv.Perm ι), MeasurePreserving (fun a : ι → ℝ => a ∘ σ) Q Q := by
    intro σ
    obtain ⟨c, hc, hmp⟩ := exists_measurePreserving_comp_perm_pi (ι := ι) ρ σ
    have heq : (fun a : ι → ℝ => c a) = fun a => a ∘ σ := funext fun a => funext fun k => hc a k
    exact heq ▸ hmp
  let U : Ω × (ι → ℝ) → ℝ := fun p => F (p.2 ∘ τ p.1) x
  let V : Ω × (ι → ℝ) → ℝ := fun p => F p.2 (X p.1)
  have hcomp_meas : Measurable (fun p : Ω × (ι → ℝ) => p.2 ∘ τ p.1) := by
    refine measurable_pi_iff.2 fun k => ?_
    have hfun : (fun p : Ω × (ι → ℝ) => (p.2 ∘ τ p.1) k) =
        fun p => ∑ σ : Equiv.Perm ι, if τ p.1 = σ then p.2 (σ k) else 0 := by
      ext p
      simp
    rw [hfun]
    refine Finset.measurable_sum _ fun σ _ => ?_
    exact Measurable.ite (measurable_fst (hτ σ))
      ((measurable_pi_apply (σ k)).comp measurable_snd) measurable_const
  have hU_meas : Measurable U := hF.comp (hcomp_meas.prodMk measurable_const)
  have hV_meas : Measurable V := hF.comp (measurable_snd.prodMk (hX.comp measurable_fst))
  have hF_x : Measurable (fun a : ι → ℝ => F a x) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hU_law : (P.prod Q).map U = Q.map (fun a => F a x) := by
    ext s hs
    rw [Measure.map_apply hU_meas hs, Measure.map_apply hF_x hs, Measure.prod_apply (hU_meas hs)]
    have hsec : ∀ ω', Q (Prod.mk ω' ⁻¹' (U ⁻¹' s)) = Q ((fun a => F a x) ⁻¹' s) := by
      intro ω'
      have hpre : Prod.mk ω' ⁻¹' (U ⁻¹' s) =
          (fun a : ι → ℝ => a ∘ τ ω') ⁻¹' ((fun a => F a x) ⁻¹' s) := rfl
      rw [hpre]
      exact (hmp_perm (τ ω')).measure_preimage (hF_x hs).nullMeasurableSet
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one]
  have hpair_meas : Measurable (fun p : Ω × (ι → ℝ) => edist (U p) (V p) ^ 2) :=
    (measurable_edist.comp (hU_meas.prodMk hV_meas)).pow_const 2
  refine (transportCost_le_lintegral (P := P.prod Q) (X := U) (Y := V)
    ⟨hU_meas.aemeasurable, hU_law⟩ ⟨hV_meas.aemeasurable, rfl⟩
    (measurable_edist.pow_const 2)).trans ?_
  rw [lintegral_prod _ hpair_meas.aemeasurable]
  exact le_of_eq (lintegral_congr fun ω' => lintegral_congr fun a => by
    dsimp only [U, V]; rw [hperm])

/-- Existence of a measurable optimal permutation matching two empirical measures. -/
private theorem exists_measurable_argmin_perm {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (X : Ω → ι → ℝ) (hX : Measurable X) :
    ∃ τ : Ω → Ω → Equiv.Perm ι,
      (∀ ω σ, MeasurableSet {ω' | τ ω ω' = σ}) ∧
      ∀ ω ω', (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (X ω k) (X ω' (τ ω ω' k)) ^ 2 =
        transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure (X ω)) (empiricalMeasure (X ω')) := by
  classical
  let cost : (ι → ℝ) → (ι → ℝ) → Equiv.Perm ι → ℝ≥0∞ := fun x y σ =>
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (x k) (y (σ k)) ^ 2
  -- Enumerate Equiv.Perm ι via Fin (Fintype.card (Equiv.Perm ι)) and pick the first minimizer
  let e : Fin (Fintype.card (Equiv.Perm ι)) ≃ Equiv.Perm ι := (Fintype.equivFin _).symm
  have hcost_meas : ∀ ω (σ : Equiv.Perm ι), Measurable (fun ω' : Ω => cost (X ω) (X ω') σ) :=
    fun ω σ => measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (measurable_edist.comp (measurable_const.prodMk
        ((measurable_pi_apply (σ k)).comp hX))).pow_const 2)
  let m : Ω → Ω → ℝ≥0∞ := fun ω ω' => ⨅ σ : Equiv.Perm ι, cost (X ω) (X ω') σ
  have hm_meas : ∀ ω, Measurable (fun ω' : Ω => m ω ω') := fun ω =>
    Measurable.iInf fun σ => hcost_meas ω σ
  have hmin_exists : ∀ ω ω', ∃ j : Fin (Fintype.card (Equiv.Perm ι)),
      cost (X ω) (X ω') (e j) = m ω ω' := fun ω ω' => by
    obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite (f := cost (X ω) (X ω'))
    exact ⟨e.symm σ, by simpa [m] using hσ⟩
  classical
  let S (ω ω' : Ω) : Finset (Fin (Fintype.card (Equiv.Perm ι))) :=
    Finset.univ.filter fun j => cost (X ω) (X ω') (e j) = m ω ω'
  have hSne : ∀ ω ω', (S ω ω').Nonempty := fun ω ω' =>
    let ⟨j, hj⟩ := hmin_exists ω ω'; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
  let firstIdx (ω ω' : Ω) : Fin (Fintype.card (Equiv.Perm ι)) := (S ω ω').min' (hSne ω ω')
  have hmem_first : ∀ ω ω', cost (X ω) (X ω') (e (firstIdx ω ω')) = m ω ω' := fun ω ω' =>
    (Finset.mem_filter.1 (Finset.min'_mem (S ω ω') (hSne ω ω'))).2
  have hle_first : ∀ ω ω' j, cost (X ω) (X ω') (e j) = m ω ω' → firstIdx ω ω' ≤ j :=
    fun ω ω' j hj => Finset.min'_le (S ω ω') j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  refine ⟨fun ω ω' => e (firstIdx ω ω'), fun ω σ => ?_, fun ω ω' => ?_⟩
  · set j₀ := e.symm σ
    have hset : {ω' | e (firstIdx ω ω') = σ} =
        {ω' | cost (X ω) (X ω') (e j₀) = m ω ω'} ∩
          ⋂ (j : Fin (Fintype.card (Equiv.Perm ι))) (_ : j < j₀),
            {ω' | cost (X ω) (X ω') (e j) ≠ m ω ω'} := by
      ext ω'
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      have hiff : e (firstIdx ω ω') = σ ↔ firstIdx ω ω' = j₀ := by
        constructor
        · intro h; exact e.injective (h.trans (e.apply_symm_apply σ).symm)
        · intro h; rw [h, e.apply_symm_apply]
      rw [hiff]
      constructor
      · intro h
        refine ⟨h ▸ hmem_first ω ω', fun j hj hjeq => hj.not_ge (h ▸ hle_first ω ω' j hjeq)⟩
      · rintro ⟨hj₀, hlt⟩
        refine le_antisymm (hle_first ω ω' j₀ hj₀) ?_
        by_contra! hlt'
        exact hlt _ hlt' (hmem_first ω ω')
    rw [hset]
    refine (measurableSet_eq_fun (hcost_meas ω (e j₀)) (hm_meas ω)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (hcost_meas ω (e j)) (hm_meas ω)).compl)
  · rw [transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2)]
    exact hmem_first ω ω'

/-- **Merged permutation coupling (Talagrand, Lemmas 7.5.7 + 7.5.8 and Lemma 7.5.12).**
Let `X : Ω → ι → ℝ` be a measurable random family on a probability space `(Ω, P)`, and let
`F : (ι → ℝ) → (ι → ℝ) → ℝ` be a measurable function of an independent product weight `a : ι → ℝ`
(with law `Q = Measure.pi fun _ => ρ`) and a parameter `x : ι → ℝ` such that:
1. For every permutation `τ : Equiv.Perm ι` and every `x`, `F (a ∘ τ) x = F a (x ∘ τ⁻¹)`.
2. For all `x, y` in a permutation-invariant set `A` carrying `X` a.s.,
   `∫⁻ a, edist (F a x) (F a y) ^ 2 ∂Q ≤ C * (card ι)⁻¹ * ∑ k, edist (x k) (y k) ^ 2`.

Then, writing `μ̄ ω = Q.map (fun a => F a (X ω))` and
`μ' = (P.prod Q).map (fun p => F p.2 (X p.1))`, we have
`∫⁻ ω, Δ(μ̄ ω, μ') ∂P ≤ C * ∫⁻ p, Δ(empiricalMeasure (X p.1), empiricalMeasure (X p.2)) ∂(P × P)`.

This avoids both Kantorovich duality (A.74) and Jensen's inequality for random measures. -/
theorem lintegral_transportCost_edist_sq_map_le_of_perm_invariant
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (X : Ω → ι → ℝ) (hX : Measurable X)
    (F : (ι → ℝ) → (ι → ℝ) → ℝ) (hF : Measurable (Function.uncurry F))
    (hperm : ∀ (τ : Equiv.Perm ι) (a x : ι → ℝ), F (a ∘ τ) x = F a (x ∘ τ.symm))
    {A : Set (ι → ℝ)} (hAperm : ∀ (τ : Equiv.Perm ι) {x : ι → ℝ}, x ∈ A → x ∘ τ ∈ A)
    (hXA : ∀ᵐ ω ∂P, X ω ∈ A)
    {C : ℝ≥0∞}
    (hC : ∀ x ∈ A, ∀ y ∈ A,
      ∫⁻ a, edist (F a x) (F a y) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
        C * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (x k) (y k) ^ 2)) :
    let Q := Measure.pi fun _ : ι => ρ
    ∫⁻ ω, transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map (fun a => F a (X ω)))
        ((P.prod Q).map (fun p => F p.2 (X p.1))) ∂P ≤
      C * ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (X p.1)) (empiricalMeasure (X p.2)) ∂(P.prod P) := by
  classical
  intro Q
  obtain ⟨τ, hτ_meas, hτ_opt⟩ := exists_measurable_argmin_perm X hX
  have hpt : ∀ ω, transportCost (fun x y : ℝ => edist x y ^ 2)
      (Q.map (fun a => F a (X ω))) ((P.prod Q).map (fun p => F p.2 (X p.1))) ≤
      ∫⁻ ω', ∫⁻ a, edist (F a (X ω ∘ (τ ω ω').symm)) (F a (X ω')) ^ 2 ∂Q ∂P := fun ω =>
    transportCost_edist_sq_map_le_of_perm_choice P ρ X hX F hF hperm (X ω) (τ ω) (hτ_meas ω)
  have hinner_le : ∀ ω, X ω ∈ A → ∀ ω', X ω' ∈ A →
      ∫⁻ a, edist (F a (X ω ∘ (τ ω ω').symm)) (F a (X ω')) ^ 2 ∂Q ≤
        C * transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure (X ω)) (empiricalMeasure (X ω')) := by
    intro ω hω ω' hω'
    refine (hC (X ω ∘ (τ ω ω').symm) (hAperm (τ ω ω').symm hω) (X ω') hω').trans_eq ?_
    congr 1
    rw [← hτ_opt ω ω']
    congr 1
    exact Fintype.sum_equiv (τ ω ω').symm _ _ fun k => by simp
  let Δfun : Ω × Ω → ℝ≥0∞ := fun p => transportCost (fun x y : ℝ => edist x y ^ 2)
    (empiricalMeasure (X p.1)) (empiricalMeasure (X p.2))
  have hmeas_Δ : Measurable Δfun := by
    have hΔ_eq : Δfun = fun p : Ω × Ω =>
        ⨅ σ : Equiv.Perm ι, (Fintype.card ι : ℝ≥0∞)⁻¹ *
          ∑ k : ι, edist (X p.1 k) (X p.2 (σ k)) ^ 2 := by
      ext p
      exact transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2)
        (X p.1) (X p.2)
    rw [hΔ_eq]
    refine Measurable.iInf fun σ => measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
    exact (measurable_edist.comp (((measurable_pi_apply k).comp (hX.comp measurable_fst)).prodMk
      ((measurable_pi_apply (σ k)).comp (hX.comp measurable_snd)))).pow_const 2
  have hstep1 : ∫⁻ ω, transportCost (fun x y : ℝ => edist x y ^ 2)
      (Q.map (fun a => F a (X ω))) ((P.prod Q).map (fun p => F p.2 (X p.1))) ∂P ≤
      ∫⁻ ω, ∫⁻ ω', ∫⁻ a, edist (F a (X ω ∘ (τ ω ω').symm)) (F a (X ω')) ^ 2 ∂Q ∂P ∂P :=
    lintegral_mono hpt
  have hstep2 : ∫⁻ ω, ∫⁻ ω', ∫⁻ a, edist (F a (X ω ∘ (τ ω ω').symm)) (F a (X ω')) ^ 2 ∂Q ∂P ∂P ≤
      ∫⁻ ω, ∫⁻ ω', C * Δfun (ω, ω') ∂P ∂P :=
    lintegral_mono_ae (hXA.mono fun ω hω =>
      lintegral_mono_ae (hXA.mono fun ω' hω' => hinner_le ω hω ω' hω'))
  have hstep3 : ∫⁻ ω, ∫⁻ ω', C * Δfun (ω, ω') ∂P ∂P = C * ∫⁻ p, Δfun p ∂(P.prod P) := by
    have h1 : ∀ ω, ∫⁻ ω', C * Δfun (ω, ω') ∂P = C * ∫⁻ ω', Δfun (ω, ω') ∂P := fun ω =>
      lintegral_const_mul C (hmeas_Δ.comp (measurable_const.prodMk measurable_id))
    simp_rw [h1]
    rw [lintegral_const_mul C hmeas_Δ.lintegral_prod_right',
      lintegral_prod Δfun hmeas_Δ.aemeasurable]
  exact hstep1.trans (hstep2.trans_eq hstep3)

/-- Pointwise a.e. version of `lintegral_transportCost_edist_sq_map_le_of_perm_invariant`:
`Δ(μ̄ ω, μ') ≤ C * ∫⁻ ω', Δ(empiricalMeasure (X ω), empiricalMeasure (X ω')) ∂P` for `P`-a.e. `ω`.
Because the right-hand side is measurable in `ω`, this allows adding bounds in `lintegral` without
proving measurability of `ω ↦ Δ(μ̄ ω, μ')`. -/
theorem ae_transportCost_edist_sq_map_le_of_perm_invariant
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (X : Ω → ι → ℝ) (hX : Measurable X)
    (F : (ι → ℝ) → (ι → ℝ) → ℝ) (hF : Measurable (Function.uncurry F))
    (hperm : ∀ (τ : Equiv.Perm ι) (a x : ι → ℝ), F (a ∘ τ) x = F a (x ∘ τ.symm))
    {A : Set (ι → ℝ)} (hAperm : ∀ (τ : Equiv.Perm ι) {x : ι → ℝ}, x ∈ A → x ∘ τ ∈ A)
    (hXA : ∀ᵐ ω ∂P, X ω ∈ A)
    {C : ℝ≥0∞}
    (hC : ∀ x ∈ A, ∀ y ∈ A,
      ∫⁻ a, edist (F a x) (F a y) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
        C * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (x k) (y k) ^ 2)) :
    let Q := Measure.pi fun _ : ι => ρ
    ∀ᵐ ω ∂P, transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map (fun a => F a (X ω)))
        ((P.prod Q).map (fun p => F p.2 (X p.1))) ≤
      C * ∫⁻ ω', transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (X ω)) (empiricalMeasure (X ω')) ∂P := by
  classical
  intro Q
  obtain ⟨τ, hτ_meas, hτ_opt⟩ := exists_measurable_argmin_perm X hX
  let Δfun : Ω × Ω → ℝ≥0∞ := fun p => transportCost (fun x y : ℝ => edist x y ^ 2)
    (empiricalMeasure (X p.1)) (empiricalMeasure (X p.2))
  have hmeas_Δ : Measurable Δfun := by
    have hΔ_eq : Δfun = fun p : Ω × Ω =>
        ⨅ σ : Equiv.Perm ι, (Fintype.card ι : ℝ≥0∞)⁻¹ *
          ∑ k : ι, edist (X p.1 k) (X p.2 (σ k)) ^ 2 := by
      ext p
      exact transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2)
        (X p.1) (X p.2)
    rw [hΔ_eq]
    refine Measurable.iInf fun σ => measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
    exact (measurable_edist.comp (((measurable_pi_apply k).comp (hX.comp measurable_fst)).prodMk
      ((measurable_pi_apply (σ k)).comp (hX.comp measurable_snd)))).pow_const 2
  filter_upwards [hXA] with ω hω
  have hpt := transportCost_edist_sq_map_le_of_perm_choice P ρ X hX F hF hperm (X ω) (τ ω)
    (hτ_meas ω)
  have hinner : ∀ᵐ ω' ∂P, ∫⁻ a, edist (F a (X ω ∘ (τ ω ω').symm)) (F a (X ω')) ^ 2 ∂Q ≤
      C * Δfun (ω, ω') := by
    filter_upwards [hXA] with ω' hω'
    refine (hC (X ω ∘ (τ ω ω').symm) (hAperm (τ ω ω').symm hω) (X ω') hω').trans_eq ?_
    congr 1
    dsimp only [Δfun]
    rw [← hτ_opt ω ω']
    congr 1
    exact Fintype.sum_equiv (τ ω ω').symm _ _ fun k => by simp
  refine hpt.trans ((lintegral_mono_ae hinner).trans_eq ?_)
  exact lintegral_const_mul C (hmeas_Δ.comp (measurable_const.prodMk measurable_id))

end PermutationCoupling

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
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
  by `C * ∫⁻ p, Δ(empiricalFiniteMeasure (X p.1), empiricalFiniteMeasure (X p.2)) ∂(P.prod P)`
  whenever
  `E_a (F(a, x) - F(a, y))² ≤ C * (card ι)⁻¹ ∑ k, (x k - y k)²`. This avoids Kantorovich
  duality (A.74) and Jensen's inequality for random measures.
* **Limsup contraction in `ℝ≥0∞`:** if `x ≤ c * x` with `c < 1` and `x ≠ ⊤`, then `x = 0`.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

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

theorem tentFunction_def (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    tentFunction a b n i x =
      max 0 (1 - |(x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n)|) :=
  rfl

theorem tentFunction_nonneg (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    0 ≤ tentFunction a b n i x :=
  le_max_left _ _

theorem tentFunction_le_one (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    tentFunction a b n i x ≤ 1 := by
  refine max_le zero_le_one ?_
  linarith [abs_nonneg ((x - (a + (i : ℝ) * (b - a) / n)) / ((b - a) / n))]

theorem continuous_tentFunction (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    Continuous (tentFunction a b n i) := by
  simp only [funext (tentFunction_def a b n i)]
  fun_prop

theorem tentFunction_eq_zero_of_dist_ge {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n)
    (i : Fin (n + 1)) {x : ℝ}
    (hx : (b - a) / n ≤ |x - (a + (i : ℝ) * (b - a) / n)|) :
    tentFunction a b n i x = 0 := by
  have hstep : 0 < (b - a) / n := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hn)
  rw [tentFunction_def, max_eq_left]
  rw [abs_div, abs_of_pos hstep]
  have h1 : 1 ≤ |x - (a + (i : ℝ) * (b - a) / n)| / ((b - a) / n) :=
    (one_le_div hstep).2 hx
  linarith

/-- Translates of the tent `max 0 (1 - |s|)` by the integers `0, …, n` add up to `1` on `[0, n]`:
the tent at `i` is the difference of the values of `s ↦ min 1 (max 0 s)` at `t + 1 - i` and at
`t - i`, so the sum telescopes. -/
private lemma sum_range_max_zero_one_sub_abs {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htn : t ≤ n) :
    ∑ i ∈ Finset.range (n + 1), max 0 (1 - |t - (i : ℝ)|) = 1 := by
  have htent : ∀ s : ℝ, max 0 (1 - |s|) = min 1 (max 0 (s + 1)) - min 1 (max 0 s) := fun s => by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h, max_eq_right h, max_eq_right (by linarith : 0 ≤ s + 1),
        min_eq_left (by linarith : 1 ≤ s + 1)]
      rcases le_total s 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right (by linarith)]
      · rw [min_eq_left h1, max_eq_left (by linarith), sub_self]
    · rw [abs_of_nonpos h, max_eq_left h, min_eq_right zero_le_one, sub_zero,
        min_eq_right (max_le zero_le_one (by linarith)), sub_neg_eq_add, add_comm]
  have hstep : ∀ i : ℕ, max 0 (1 - |t - (i : ℝ)|) =
      min 1 (max 0 (t + 1 - (i : ℝ))) - min 1 (max 0 (t + 1 - ((i + 1 : ℕ) : ℝ))) := fun i => by
    rw [htent, show t - (i : ℝ) + 1 = t + 1 - i by ring,
      show t - (i : ℝ) = t + 1 - ((i + 1 : ℕ) : ℝ) by push_cast; ring]
  rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_range_sub']
  push_cast
  have h1 : min 1 (max 0 (t + 1 - 0)) = 1 := min_eq_left (le_max_of_le_right (by linarith))
  have h2 : min 1 (max 0 (t + 1 - (n + 1))) = 0 := by
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  rw [h1, h2, sub_zero]

/-- On `[a, b]`, the `n + 1` tent functions form a partition of unity. -/
theorem sum_tentFunction_eq_one {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Icc a b) :
    ∑ i : Fin (n + 1), tentFunction a b n i x = 1 := by
  have hstep : 0 < (b - a) / n := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hn)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hba : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
  have hval : ∀ i : Fin (n + 1), tentFunction a b n i x =
      max 0 (1 - |(x - a) / ((b - a) / n) - ((i : ℕ) : ℝ)|) := fun i => by
    rw [tentFunction_def]
    congr 3
    field_simp
    ring
  simp_rw [hval]
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => max 0 (1 - |(x - a) / ((b - a) / n) - (i : ℝ)|)) (n + 1)]
  refine sum_range_max_zero_one_sub_abs (div_nonneg (sub_nonneg.2 hx.1) hstep.le) ?_
  rw [div_le_iff₀ hstep, mul_div_cancel₀ _ hn'.ne']
  linarith [hx.2]

section PartitionOfUnity

variable {Y ι : Type*} [MeasurableSpace Y] [Fintype ι] {φ : ι → Y → ℝ} {S : Set Y}

/-- The integrals of a partition of unity against a probability measure carried by `S` add up to
`1`. -/
private lemma sum_lintegral_ofReal_eq_one_of_sum_eq_one (hφm : ∀ i, Measurable (φ i))
    (hφ0 : ∀ i x, 0 ≤ φ i x) (hφ1 : ∀ x ∈ S, ∑ i, φ i x = 1) {μ : Measure Y}
    [IsProbabilityMeasure μ] (hμS : μ Sᶜ = 0) : ∑ i, ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ = 1 := by
  rw [← lintegral_finsetSum _ fun i _ => (hφm i).ennreal_ofReal]
  have hae : ∀ᵐ x ∂μ, (∑ i, ENNReal.ofReal (φ i x)) = 1 := by
    filter_upwards [ae_iff.2 hμS] with x hx
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hφ0 i x, hφ1 x hx, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_one, measure_univ]

/-- A measure carried by `S` is the sum of its parts with densities `φ i`, for a partition of unity
`φ` on `S`. -/
private lemma sum_withDensity_eq_of_sum_eq_one (hφm : ∀ i, Measurable (φ i))
    (hφ0 : ∀ i x, 0 ≤ φ i x) (hφ1 : ∀ x ∈ S, ∑ i, φ i x = 1) {μ : Measure Y} (hμS : μ Sᶜ = 0) :
    ∑ i, μ.withDensity (fun x => ENNReal.ofReal (φ i x)) = μ := by
  ext A hA
  rw [← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]
  simp_rw [withDensity_apply _ hA]
  rw [← lintegral_finsetSum _ fun i _ => (hφm i).ennreal_ofReal]
  have hae : ∀ᵐ x ∂μ.restrict A, (∑ i, ENNReal.ofReal (φ i x)) = 1 := by
    filter_upwards [ae_restrict_of_ae (ae_iff.2 hμS)] with x hx
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hφ0 i x, hφ1 x hx, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_one, Measure.restrict_apply_univ]

/-- If a nonnegative density `f` vanishes on `S` at every point further than `δ` from `c`, the
part of `μ` with density `f` is at transport cost at most `δ ∫ f dμ` from the point mass at `c`
with the same total mass. -/
private lemma transportCost_edist_withDensity_dirac_le [PseudoEMetricSpace Y]
    [MeasurableSingletonClass Y] {f : Y → ℝ} (hf : Measurable f) (hS : MeasurableSet S) {c : Y}
    {δ : ℝ≥0∞} (hsupp : ∀ x ∈ S, f x ≠ 0 → edist x c ≤ δ) {μ : Measure Y} (hμS : μ Sᶜ = 0)
    (hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤) :
    transportCost (fun z : Y × Y => edist z.1 z.2) (μ.withDensity fun x => ENNReal.ofReal (f x))
        ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) • Measure.dirac c) ≤
      δ * ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h1 : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity hfin
  have h2 : IsFiniteMeasure ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) • Measure.dirac c) :=
    ⟨by simp [smul_apply, hfin.lt_top]⟩
  have hT : MeasurableSet (S ∩ {x | f x ≠ 0}) := hS.inter (hf (measurableSet_singleton 0).compl)
  have hnull : (μ.withDensity fun x => ENNReal.ofReal (f x)) (S ∩ {x | f x ≠ 0})ᶜ = 0 := by
    rw [withDensity_apply _ hT.compl,
      setLIntegral_eq_zero_iff' hT.compl hf.ennreal_ofReal.aemeasurable]
    filter_upwards [ae_iff.2 hμS] with x hx hmem
    rw [by_contra fun hne => hmem ⟨hx, hne⟩, ENNReal.ofReal_zero]
  have h := transportCost_edist_le_mul_of_mass_eq (μ.withDensity fun x => ENNReal.ofReal (f x))
    ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) • Measure.dirac c)
    (by simp [withDensity_apply _ MeasurableSet.univ, smul_apply])
    (S := S ∩ {x | f x ≠ 0}) (T := {c}) hnull
    (by simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl])
    (δ := δ) (fun x hx y hy => by rw [mem_singleton_iff.1 hy]; exact hsupp x hx.1 hx.2)
  simpa [withDensity_apply _ MeasurableSet.univ] using h

end PartitionOfUnity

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
    transportCost (fun z : Y × Y => edist z.1 z.2) μ
        (∑ i, (∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i)) ≤ δ := by
  have hsum := sum_lintegral_ofReal_eq_one_of_sum_eq_one hφm hφ0 hφ1 hμS
  have hfin : ∀ i, ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ Finset.single_le_sum
      (f := fun i => ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) (fun _ _ => zero_le) (Finset.mem_univ i))
  calc transportCost (fun z : Y × Y => edist z.1 z.2) μ
        (∑ i, (∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i))
      = transportCost (fun z : Y × Y => edist z.1 z.2)
          (∑ i, μ.withDensity (fun x => ENNReal.ofReal (φ i x)))
          (∑ i, (∫⁻ x, ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac (c i)) := by
        rw [sum_withDensity_eq_of_sum_eq_one hφm hφ0 hφ1 hμS]
    _ ≤ ∑ i, transportCost (fun z : Y × Y => edist z.1 z.2)
          (μ.withDensity (fun x => ENNReal.ofReal (φ i x)))
          ((∫⁻ x,
              ENNReal.ofReal (φ i x) ∂μ) • Measure.dirac
                  (c i)) := transportCost_finset_sum_le Finset.univ _ _ _
    _ ≤ ∑ i, δ * ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ := Finset.sum_le_sum fun i _ =>
        transportCost_edist_withDensity_dirac_le (hφm i) hSm (hsupp i) hμS (hfin i)
    _ = δ := by rw [← Finset.mul_sum, hsum, mul_one]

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
    transportCost (fun z : Y × Y => edist z.1 z.2) μ ν ≤
      2 * δ + D * ∑ i, ENNReal.ofReal |∫ x, φ i x ∂μ - ∫ x, φ i x ∂ν| := by
  have hint : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ], ρ Sᶜ = 0 → ∀ i,
      ∫⁻ x, ENNReal.ofReal (φ i x) ∂ρ = ENNReal.ofReal (∫ x, φ i x ∂ρ) := fun ρ _ hρS i => by
    refine (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
      (hφm i).aestronglyMeasurable 1 ?_) (Filter.Eventually.of_forall (hφ0 i))).symm
    filter_upwards [ae_iff.2 hρS] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 i x), ← hφ1 x hx]
    exact Finset.single_le_sum (fun j _ => hφ0 j x) (Finset.mem_univ i)
  set a : ι → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (φ i x) ∂μ
  set b : ι → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (φ i x) ∂ν
  have ha : ∀ i, a i ≠ ⊤ := fun i => (hint μ hμS i).trans_ne ENNReal.ofReal_ne_top
  have hb : ∀ i, b i ≠ ⊤ := fun i => (hint ν hνS i).trans_ne ENNReal.ofReal_ne_top
  have hfin : ∀ w : ι → ℝ≥0∞, (∀ i, w i ≠ ⊤) →
      IsFiniteMeasure (∑ i, w i • Measure.dirac (c i)) := fun w hw => ⟨by
    simpa using fun i => (hw i).lt_top⟩
  have := hfin a ha
  have := hfin b hb
  have h1 := transportCost_edist_le_of_partitionOfUnity φ hφm hφ0 hSm hφ1 c hsupp μ hμS
  have h2 := transportCost_edist_le_of_partitionOfUnity φ hφm hφ0 hSm hφ1 c hsupp ν hνS
  rw [transportCost_edist_comm] at h2
  have h3 : transportCost (fun z : Y × Y => edist z.1 z.2) (∑ i, a i • Measure.dirac (c i))
      (∑ i, b i • Measure.dirac (c i)) ≤ D * ∑ i, (a i - min (a i) (b i)) :=
    transportCost_edist_le_mixture_weights_of_support (fun i => Measure.dirac (c i)) a b ha
      ((sum_lintegral_ofReal_eq_one_of_sum_eq_one hφm hφ0 hφ1 hμS).trans
        (sum_lintegral_ofReal_eq_one_of_sum_eq_one hφm hφ0 hφ1 hνS).symm)
      (T := range c) (fun i => by
        simp [Measure.dirac_apply' _ (Set.finite_range c).measurableSet.compl])
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hD i j)
  have hdiff : ∀ i, a i - min (a i) (b i) ≤
      ENNReal.ofReal |∫ x, φ i x ∂μ - ∫ x, φ i x ∂ν| := fun i => by
    simp only [a, b, hint μ hμS i, hint ν hνS i, tsub_min,
      ← ENNReal.ofReal_sub _ (integral_nonneg (hφ0 i))]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  calc transportCost (fun z : Y × Y => edist z.1 z.2) μ ν
      ≤ δ + (D * ∑ i, (a i - min (a i) (b i)) + δ) :=
        (transportCost_edist_triangle μ (∑ i, a i • Measure.dirac (c i)) ν).trans (add_le_add h1
          ((transportCost_edist_triangle _ (∑ i, b i • Measure.dirac (c i)) ν).trans
            (add_le_add h3 h2)))
    _ = 2 * δ + D * ∑ i, (a i - min (a i) (b i)) := by ring
    _ ≤ 2 * δ + D * ∑ i, ENNReal.ofReal |∫ x, φ i x ∂μ - ∫ x, φ i x ∂ν| := by
        gcongr with i
        exact hdiff i

/-- If `μ` is carried by `A`, `ν` by `B`, and `c ≤ c'` on `A × B`, then the transport cost of `μ`
and `ν` for `c` is at most the one for `c'`. -/
theorem transportCost_mono_of_ae_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {c c' : α × β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} {A : Set α} {B : Set β}
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hB : ∀ᵐ y ∂ν, y ∈ B) (h : ∀ x ∈ A, ∀ y ∈ B, c (x, y) ≤ c' (x, y)) :
    transportCost c μ ν ≤ transportCost c' μ ν := by
  refine le_transportCost fun π hπ =>
    (transportCost_le_lintegral hπ _).trans (lintegral_mono_ae ?_)
  rw [← hπ.fst_eq] at hA
  rw [← hπ.snd_eq] at hB
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hA,
    ae_of_ae_map measurable_snd.aemeasurable hB] with p h1 h2 using h _ h1 _ h2

/-- If `μ` is carried by `A`, `ν` by `B`, and the cost is at most `C` on `A × B`, then the transport
cost of `μ` and `ν` is at most `C`. -/
theorem transportCost_le_of_ae_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {c : α × β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} {B : Set β} (hA : ∀ᵐ x ∂μ, x ∈ A) (hB : ∀ᵐ y ∂ν, y ∈ B)
    {C : ℝ≥0∞} (hC : ∀ x ∈ A, ∀ y ∈ B, c (x, y) ≤ C) : transportCost c μ ν ≤ C :=
  (transportCost_mono_of_ae_mem (c' := fun _ => C) hA hB hC).trans
    ((transportCost_le_lintegral (isCoupling_prod μ ν) _).trans_eq (by simp))

/-- The centers of the tent functions on `[a, b]` lie in `[a, b]`. -/
private lemma tentFunction_center_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (i : Fin (n + 1)) :
    a + (i : ℝ) * (b - a) / n ∈ Icc a b := by
  have hle : (i : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 i.isLt) (Nat.cast_nonneg n)
  have h0 : 0 ≤ (i : ℝ) / n := by positivity
  rw [mul_div_right_comm]
  constructor <;> nlinarith

/-- **Quadratic transport cost on `[a, b]` via tent functions.** For probability measures `μ, ν`
supported on `[a, b]` (`a < b`) and any `n ≥ 1`,
`Δ(μ, ν) ≤ (b - a) * (2 * (b - a) / n + (b - a) * ∑ i : Fin (n + 1), |∫ φ_i dμ - ∫ φ_i dν|)`. -/
theorem transportCost_edist_sq_le_sum_tentFunction {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ ν ≤
      ENNReal.ofReal (b - a) * (2 * ENNReal.ofReal ((b - a) / n) +
        ENNReal.ofReal (b - a) * ∑ i : Fin (n + 1),
          ENNReal.ofReal |∫ x, tentFunction a b n i x ∂μ - ∫ x, tentFunction a b n i x ∂ν|) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hedist : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, edist x y ≤ ENNReal.ofReal (b - a) :=
    fun x hx y hy => by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le_of_le_of_le hx.1 hx.2 hy.1 hy.2)
  calc transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ ν
      ≤ transportCost (fun z : ℝ × ℝ => ENNReal.ofReal (b - a) * edist z.1 z.2) μ ν :=
        transportCost_mono_of_ae_mem (ae_iff.2 hμ) (ae_iff.2 hν) fun x hx y hy => by
          dsimp only; rw [sq]; exact mul_le_mul_left (hedist x hx y hy) _
    _ = ENNReal.ofReal (b - a) * transportCost (fun z : ℝ × ℝ => edist z.1 z.2) μ ν :=
        transportCost_const_mul (ENNReal.ofReal_pos.2 hba).ne' ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right ?_ _
  refine transportCost_edist_le_of_partitionOfUnity_pair (tentFunction a b n)
    (fun i => (continuous_tentFunction a b n i).measurable) (tentFunction_nonneg a b n)
    measurableSet_Icc (fun _ hx => sum_tentFunction_eq_one hab hn hx)
    (fun i : Fin (n + 1) => a + (i : ℝ) * (b - a) / n) (fun i x _ hne => ?_)
    (fun i j => hedist _ (tentFunction_center_mem_Icc hab.le n i) _
      (tentFunction_center_mem_Icc hab.le n j)) μ ν hμ hν
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (le_of_not_ge fun hge => hne ?_)
  exact tentFunction_eq_zero_of_dist_ge hab hn i hge

/-- **Lipschitz property of `tentFunction`.** `tentFunction a b n i` is `(n / (b - a))`-Lipschitz.
-/
theorem lipschitzWith_tentFunction {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (i : Fin (n + 1)) :
    LipschitzWith ((n : NNReal) / (b - a).toNNReal) (tentFunction a b n i) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hstep : 0 < (b - a) / n := div_pos hba (Nat.cast_pos.2 hn)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, tentFunction_def, tentFunction_def]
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

/-- If `∫⁻ g m i` tends to `c m` as `i` varies, for every `m`, and `c m` tends to `0`, then the
integrals of `⨅ m, g m i` tend to `0`. -/
private lemma tendsto_lintegral_iInf_zero {ι κ : Type*} {l : Filter ι} {l' : Filter κ} [l'.NeBot]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {g : κ → ∀ i, Ω i → ℝ≥0∞} {c : κ → ℝ≥0∞} (hc : Tendsto c l' (𝓝 0))
    (h : ∀ m, Tendsto (fun i => ∫⁻ ω, g m i ω ∂P i) l (𝓝 (c m))) :
    Tendsto (fun i => ∫⁻ ω, ⨅ m, g m i ω ∂P i) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨m, hm⟩ := (hc.eventually_lt_const hε).exists
  exact ((h m).eventually_lt_const hm).mono fun i hi =>
    (lintegral_mono fun ω => iInf_le (fun m => g m i ω) m).trans hi.le

/-- The difference of the means of a measurable function with values in `[0, 1]` under two
probability measures is at most `1` in absolute value. -/
private lemma abs_integral_sub_integral_le_one {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 1 := by
  have h : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], ∫ x, f x ∂ρ ∈ Icc (0 : ℝ) 1 := fun ρ _ =>
    ⟨integral_nonneg h0, (integral_mono_of_nonneg (ae_of_all _ h0) (integrable_const 1)
      (ae_of_all _ h1)).trans_eq (by simp)⟩
  simpa using abs_sub_le_of_le_of_le (h μ).1 (h μ).2 (h ν).1 (h ν).2

/-- The right-hand side of `transportCost_edist_sq_le_sum_tentFunction` has a mean that tends to
`2 (b - a)² / n` when each `∫⁻ |∫ φ_i dμ_N - ∫ φ_i dν_N|` tends to `0`. -/
private lemma tendsto_lintegral_const_mul_const_add_const_mul_sum {κ : Type*} [Fintype κ]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {c d : ℝ≥0∞} (hc : c ≠ ⊤) {h : κ → ∀ N, Ω N → ℝ≥0∞}
    (hm : ∀ i N, Measurable (h i N))
    (hlim : ∀ i, Tendsto (fun N => ∫⁻ ω, h i N ω ∂P N) atTop (𝓝 0)) :
    Tendsto (fun N => ∫⁻ ω, c * (d + c * ∑ i, h i N ω) ∂P N) atTop (𝓝 (c * d)) := by
  have heq : ∀ N, ∫⁻ ω, c * (d + c * ∑ i, h i N ω) ∂P N = c * (d + c * ∑ i, ∫⁻ ω, h i N ω ∂P N) :=
    fun N => by
      have hs := Finset.measurable_sum Finset.univ fun i _ => hm i N
      calc _ = c * ∫⁻ ω, (d + c * ∑ i, h i N ω) ∂P N :=
            lintegral_const_mul _ ((hs.const_mul c).const_add d)
        _ = c * (d + ∫⁻ ω, c * ∑ i, h i N ω ∂P N) := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = _ := by rw [lintegral_const_mul _ hs, lintegral_finsetSum _ fun i _ => hm i N]
  simp_rw [heq]
  have hs : Tendsto (fun N => ∑ i, ∫⁻ ω, h i N ω ∂P N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hlim i
  simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
    (ENNReal.Tendsto.const_mul hs (Or.inr hc))) (Or.inr hc)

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
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (μ N ω) (ν N ω) ≤ g N ω) ∧
      Tendsto (fun N => ∫⁻ ω, g N ω ∂(P N)) atTop (𝓝 0) := by
  let h : ∀ m : ℕ, Fin (m + 1 + 1) → ∀ N, Ω N → ℝ≥0∞ := fun m i N ω => ENNReal.ofReal
    |∫ x, tentFunction a b (m + 1) i x ∂(μ N ω) - ∫ x, tentFunction a b (m + 1) i x ∂(ν N ω)|
  let U : ℕ → ∀ N, Ω N → ℝ≥0∞ := fun m N ω => ENNReal.ofReal (b - a) *
    (2 * ENNReal.ofReal ((b - a) / (m + 1 : ℕ)) + ENNReal.ofReal (b - a) * ∑ i, h m i N ω)
  have h01 : ∀ m i x, 0 ≤ tentFunction a b (m + 1) i x ∧ tentFunction a b (m + 1) i x ≤ 1 :=
    fun m i x => ⟨tentFunction_nonneg a b (m + 1) i x, tentFunction_le_one a b (m + 1) i x⟩
  have hDm := fun m i => hmeas _ _ (lipschitzWith_tentFunction hab (Nat.succ_pos m) i) (h01 m i)
  have hhm : ∀ m i N, Measurable (h m i N) := fun m i N => (hDm m i N).norm.ennreal_ofReal
  refine ⟨fun N ω => ⨅ m, U m N ω, fun N => Measurable.iInf fun m => measurable_const.mul
    (measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun i _ => hhm m i N))),
    ?_, tendsto_lintegral_iInf_zero (l' := atTop) ?_ fun m =>
      tendsto_lintegral_const_mul_const_add_const_mul_sum ENNReal.ofReal_ne_top (hhm m) fun i =>
        tendsto_lintegral_ofReal_abs_zero_of_tendsto_integral_sq (fun N => ?_)
          (hlim _ _ (lipschitzWith_tentFunction hab (Nat.succ_pos m) i) (h01 m i))⟩
  · filter_upwards [hμ, hν] with N hμN hνN
    filter_upwards [hμN, hνN] with ω h1 h2
    have := hμp N ω
    have := hνp N ω
    exact le_iInf fun m => transportCost_edist_sq_le_sum_tentFunction hab (Nat.succ_pos m) _ _ h1 h2
  · have hδ : Tendsto (fun m : ℕ => (b - a) / (m + 1 : ℕ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 1)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hδ)
      (Or.inr ENNReal.ofNat_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
  · refine MemLp.of_bound (hDm m i N).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    have := hμp N ω
    have := hνp N ω
    exact abs_integral_sub_integral_le_one (fun x => (h01 m i x).1) fun x => (h01 m i x).2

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
    Tendsto (fun N => ∫⁻ ω, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (μ N ω) (ν N ω)
      ∂(P N)) atTop (𝓝 0) := by
  obtain ⟨g, -, hge, hg⟩ := exists_measurable_ge_transportCost_edist_sq_tendsto_zero hab μ ν hμp hνp
    hμ hν hmeas hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) (hge.mono fun N hN => lintegral_mono_ae hN)

end TentPartition

section PermutationCoupling

variable {Ω ι α β γ : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace α]
  [EMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β]
  [PseudoEMetricSpace γ] [MeasurableSpace γ] [OpensMeasurableSpace γ] [SecondCountableTopology γ]

omit [EMetricSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] in
/-- Given a measurable choice of permutation `τ : Ω → Equiv.Perm ι` (with the discrete σ-algebra),
coupling `F (a ∘ τ ω') x` with `F a (X ω')` under `P ⊗ ρ^ι` bounds
`Δ(L_a(F(a, x)), L_{ω',a}(F(a, X ω')))` by
`∫⁻ ω', ∫⁻ a, edist (F a (x ∘ (τ ω')⁻¹)) (F a (X ω')) ^ 2 ∂ρ^ι ∂P`. -/
private theorem transportCost_edist_sq_map_le_of_perm_choice
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Measure α) [IsProbabilityMeasure ρ]
    (X : Ω → ι → β) (hX : Measurable X)
    (F : (ι → α) → (ι → β) → γ) (hF : Measurable (Function.uncurry F))
    (hperm : ∀ (τ : Equiv.Perm ι) (a : ι → α) (x : ι → β), F (a ∘ τ) x = F a (x ∘ τ.symm))
    (x : ι → β) (τ : Ω → Equiv.Perm ι)
    (hτ : ∀ σ : Equiv.Perm ι, MeasurableSet {ω' | τ ω' = σ}) :
    transportCost (fun z : γ × γ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : ι => ρ).map fun a => F a x)
        ((P.prod (Measure.pi fun _ : ι => ρ)).map fun p => F p.2 (X p.1)) ≤
      ∫⁻ ω', ∫⁻ a, edist (F a (x ∘ (τ ω').symm)) (F a (X ω')) ^ 2
        ∂(Measure.pi fun _ : ι => ρ) ∂P := by
  set Q := Measure.pi fun _ : ι => ρ
  have hmp_perm : ∀ (σ : Equiv.Perm ι), MeasurePreserving (fun a : ι → α => a ∘ σ) Q Q := by
    intro σ
    obtain ⟨c, hc, hmp⟩ := exists_measurePreserving_comp_perm_pi (ι := ι) ρ σ
    have heq : (fun a : ι → α => c a) = fun a => a ∘ σ := funext fun a => funext fun k => hc a k
    exact heq ▸ hmp
  let U : Ω × (ι → α) → γ := fun p => F (p.2 ∘ τ p.1) x
  let V : Ω × (ι → α) → γ := fun p => F p.2 (X p.1)
  have hcomp_meas : Measurable (fun p : Ω × (ι → α) => p.2 ∘ τ p.1) := by
    let _ : MeasurableSpace (Equiv.Perm ι) := ⊤
    have h : Measurable fun q : Equiv.Perm ι × (ι → α) => q.2 ∘ q.1 :=
      measurable_from_prod_countable_right fun σ =>
        measurable_pi_iff.2 fun k => measurable_pi_apply (σ k)
    exact h.comp (((measurable_to_countable' hτ).comp measurable_fst).prodMk measurable_snd)
  have hU_meas : Measurable U := hF.comp (hcomp_meas.prodMk measurable_const)
  have hV_meas : Measurable V := hF.comp (measurable_snd.prodMk (hX.comp measurable_fst))
  have hF_x : Measurable (fun a : ι → α => F a x) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hU_law : (P.prod Q).map U = Q.map (fun a => F a x) := by
    ext s hs
    rw [Measure.map_apply hU_meas hs, Measure.map_apply hF_x hs, Measure.prod_apply (hU_meas hs)]
    have hsec : ∀ ω', Q (Prod.mk ω' ⁻¹' (U ⁻¹' s)) = Q ((fun a => F a x) ⁻¹' s) := by
      intro ω'
      have hpre : Prod.mk ω' ⁻¹' (U ⁻¹' s) =
          (fun a : ι → α => a ∘ τ ω') ⁻¹' ((fun a => F a x) ⁻¹' s) := rfl
      rw [hpre]
      exact (hmp_perm (τ ω')).measure_preimage (hF_x hs).nullMeasurableSet
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one]
  have hpair_meas : Measurable (fun p : Ω × (ι → α) => edist (U p) (V p) ^ 2) :=
    (measurable_edist.comp (hU_meas.prodMk hV_meas)).pow_const 2
  refine (transportCost_le_lintegral_of_hasLaw_of_hasLaw (P := P.prod Q) (X := U) (Y := V)
    ⟨hU_meas.aemeasurable, hU_law⟩ ⟨hV_meas.aemeasurable, rfl⟩
    (measurable_edist.pow_const 2)).trans ?_
  rw [lintegral_prod _ hpair_meas.aemeasurable]
  exact le_of_eq (lintegral_congr fun ω' => lintegral_congr fun a => by
    dsimp only [U, V]; rw [hperm])

/-- Existence of a measurable optimal permutation matching two empirical measures: the first
minimizer `argmin` of the matching cost over `Equiv.Perm ι` (`measurable_argmin`). -/
private theorem exists_measurable_argmin_perm (X : Ω → ι → β) (hX : Measurable X) :
    ∃ τ : Ω → Ω → Equiv.Perm ι,
      (∀ ω σ, MeasurableSet {ω' | τ ω ω' = σ}) ∧
      ∀ ω ω', (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (X ω k) (X ω' (τ ω ω' k)) ^ 2 =
        transportCost (fun z : β × β => edist z.1 z.2 ^ 2)
          (empiricalFiniteMeasure (X ω)) (empiricalFiniteMeasure (X ω')) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm ι) := ⊤
  let cost (ω ω' : Ω) (σ : Equiv.Perm ι) : ℝ≥0∞ :=
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (X ω k) (X ω' (σ k)) ^ 2
  have hcost : ∀ ω, Measurable (cost ω) := fun ω => measurable_pi_iff.2 fun σ =>
    measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (measurable_edist.comp (measurable_const.prodMk
        ((measurable_pi_apply (σ k)).comp hX))).pow_const 2)
  refine ⟨fun ω ω' => argmin (cost ω ω'), fun ω σ =>
    show MeasurableSet ((argmin ∘ cost ω) ⁻¹' {σ}) from measurable_argmin.comp (hcost ω) trivial,
    fun ω ω' => ?_⟩
  rw [transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2)]
  exact le_antisymm (le_iInf fun σ => (argmin_spec (cost ω ω')).trans_le (Function.min_le _ σ))
    (iInf_le _ _)

/-- **Merged permutation coupling, for almost every `ω`.** Under the hypotheses of
`lintegral_transportCost_edist_sq_map_le_of_perm_invariant` below,
`Δ(μ̄ ω, μ') ≤ C * ∫⁻ ω', Δ(empiricalFiniteMeasure (X ω), empiricalFiniteMeasure (X ω')) ∂P` for
`P`-a.e. `ω`.
Because the right-hand side is measurable in `ω`, this allows adding bounds in `lintegral` without
proving measurability of `ω ↦ Δ(μ̄ ω, μ')`. -/
theorem ae_transportCost_edist_sq_map_le_of_perm_invariant
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Measure α) [IsProbabilityMeasure ρ]
    (X : Ω → ι → β) (hX : Measurable X)
    (F : (ι → α) → (ι → β) → γ) (hF : Measurable (Function.uncurry F))
    (hperm : ∀ (τ : Equiv.Perm ι) (a : ι → α) (x : ι → β), F (a ∘ τ) x = F a (x ∘ τ.symm))
    {A : Set (ι → β)} (hAperm : ∀ (τ : Equiv.Perm ι) {x : ι → β}, x ∈ A → x ∘ τ ∈ A)
    (hXA : ∀ᵐ ω ∂P, X ω ∈ A)
    {C : ℝ≥0∞}
    (hC : ∀ x ∈ A, ∀ y ∈ A,
      ∫⁻ a, edist (F a x) (F a y) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
        C * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (x k) (y k) ^ 2)) :
    ∀ᵐ ω ∂P, transportCost (fun z : γ × γ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : ι => ρ).map fun a => F a (X ω))
        ((P.prod (Measure.pi fun _ : ι => ρ)).map fun p => F p.2 (X p.1)) ≤
      C * ∫⁻ ω', transportCost (fun z : β × β => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (X ω)) (empiricalFiniteMeasure (X ω')) ∂P := by
  set Q := Measure.pi fun _ : ι => ρ
  obtain ⟨τ, hτ_meas, hτ_opt⟩ := exists_measurable_argmin_perm X hX
  filter_upwards [hXA] with ω hω
  have hinner : ∀ᵐ ω' ∂P, ∫⁻ a, edist (F a (X ω ∘ (τ ω ω').symm)) (F a (X ω')) ^ 2 ∂Q ≤
      C * transportCost (fun z : β × β => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (X ω)) (empiricalFiniteMeasure (X ω')) := by
    filter_upwards [hXA] with ω' hω'
    refine (hC (X ω ∘ (τ ω ω').symm) (hAperm (τ ω ω').symm hω) (X ω') hω').trans_eq ?_
    rw [← hτ_opt ω ω']
    congr 2
    exact Fintype.sum_equiv (τ ω ω').symm _ _ fun k => by simp
  have hΔ : Measurable fun p : Ω × Ω => transportCost (fun z : β × β => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure (X p.1)) (empiricalFiniteMeasure (X p.2)) :=
    measurable_prod_transportCost_empiricalMeasure (measurable_edist.pow_const 2) hX hX
  have hpt := transportCost_edist_sq_map_le_of_perm_choice P ρ X hX F hF hperm (X ω) (τ ω)
    (hτ_meas ω)
  calc _ ≤ ∫⁻ ω', ∫⁻ a, edist (F a (X ω ∘ (τ ω ω').symm)) (F a (X ω')) ^ 2 ∂Q ∂P := hpt
    _ ≤ ∫⁻ ω', C * transportCost (fun z : β × β => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (X ω)) (empiricalFiniteMeasure
            (X ω')) ∂P := lintegral_mono_ae hinner
    _ = _ := lintegral_const_mul C (hΔ.comp measurable_prodMk_left :)

/-- **Merged permutation coupling (Talagrand, Lemmas 7.5.7 + 7.5.8 and Lemma 7.5.12).**
Let `X : Ω → ι → β` be a measurable random family on a probability space `(Ω, P)`, and let
`F : (ι → α) → (ι → β) → γ` be a measurable function of an independent product weight `a : ι → α`
(with law `Q = Measure.pi fun _ => ρ`) and a parameter `x : ι → β` such that:
1. For every permutation `τ : Equiv.Perm ι` and every `x`, `F (a ∘ τ) x = F a (x ∘ τ⁻¹)`.
2. For all `x, y` in a permutation-invariant set `A` carrying `X` a.s.,
   `∫⁻ a, edist (F a x) (F a y) ^ 2 ∂Q ≤ C * (card ι)⁻¹ * ∑ k, edist (x k) (y k) ^ 2`.

Then, writing `μ̄ ω = Q.map (fun a => F a (X ω))` and
`μ' = (P.prod Q).map (fun p => F p.2 (X p.1))`, we have
`∫⁻ ω, Δ(μ̄ ω, μ') ∂P ≤ C * ∫⁻ p, Δ(empiricalFiniteMeasure (X p.1), empiricalFiniteMeasure (X p.2))
∂(P × P)`.

This avoids both Kantorovich duality (A.74) and Jensen's inequality for random measures. -/
theorem lintegral_transportCost_edist_sq_map_le_of_perm_invariant
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Measure α) [IsProbabilityMeasure ρ]
    (X : Ω → ι → β) (hX : Measurable X)
    (F : (ι → α) → (ι → β) → γ) (hF : Measurable (Function.uncurry F))
    (hperm : ∀ (τ : Equiv.Perm ι) (a : ι → α) (x : ι → β), F (a ∘ τ) x = F a (x ∘ τ.symm))
    {A : Set (ι → β)} (hAperm : ∀ (τ : Equiv.Perm ι) {x : ι → β}, x ∈ A → x ∘ τ ∈ A)
    (hXA : ∀ᵐ ω ∂P, X ω ∈ A)
    {C : ℝ≥0∞}
    (hC : ∀ x ∈ A, ∀ y ∈ A,
      ∫⁻ a, edist (F a x) (F a y) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
        C * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (x k) (y k) ^ 2)) :
    ∫⁻ ω, transportCost (fun z : γ × γ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : ι => ρ).map fun a => F a (X ω))
        ((P.prod (Measure.pi fun _ : ι => ρ)).map fun p => F p.2 (X p.1)) ∂P ≤
      C * ∫⁻ p, transportCost (fun z : β × β => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (X p.1)) (empiricalFiniteMeasure (X p.2)) ∂(P.prod P) := by
  have hΔ : Measurable fun p : Ω × Ω => transportCost (fun z : β × β => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure (X p.1)) (empiricalFiniteMeasure (X p.2)) :=
    measurable_prod_transportCost_empiricalMeasure (measurable_edist.pow_const 2) hX hX
  refine (lintegral_mono_ae (ae_transportCost_edist_sq_map_le_of_perm_invariant P ρ X hX F hF hperm
    hAperm hXA hC)).trans_eq ?_
  rw [lintegral_const_mul C hΔ.lintegral_prod_right', lintegral_prod _ hΔ.aemeasurable]

end PermutationCoupling

end MeasureTheory

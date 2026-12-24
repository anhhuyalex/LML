/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvNormMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import LeanMachineLearning.ForMathlib.Probability.Moments.GrowthCentredMoment
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MaxMagnetization

/-!
# Norm moments of the smoothed Gibbs measure (Talagrand, Lemma 4.5.9)

Talagrand, *Spin Glasses*, Section 4.5, Lemma 4.5.9 and its proof (4.151)–(4.153).

* `integral_norm_pow_hopfieldSmoothedGibbs_le`: for any rows `η i` in a finite-dimensional space
  `E` of dimension `d ≥ 1`, `⟨‖z‖^(2k)⟩⁻ ≤ 2^(2k-1) (T^k + ((d + 2k)/(β N))^k)` with
  `T = max_σ ‖m(σ)‖²`. The smoothed Gibbs measure is `Ḡ = G' ∗ γ`, the magnetization Gibbs measure
  `G'` lives in the ball of radius `√T` (4.153), and `γ` is the Gaussian of variance `1/(β N)`.
* `integral_integral_norm_pow_hopfieldSmoothedGibbs_le` (4.151): for the pivot pattern array,
  `M ≤ N`, `β ≥ 1` and `k ≤ N`, `E ⟨‖z‖^(2k)⟩⁻ ≤ 128^k`, using `E T^k ≤ 32^k` (4.149).
* `integral_integral_sub_pow_le_of_integral_integral_norm_pow_le`: crude moments
  `E ⟨(g - a)^(4j)⟩ ≤ (1536 (c₀ + |a|))^(4j)` of any `g` of quadratic growth from the norm moments,
  for any random probability measures. It gives the moments under `Ḡ`
  (`integral_integral_sub_pow_hopfieldSmoothedGibbs_le`) and, with the sup norm on pairs, under
  `Ḡ ⊗ Ḡ` (`integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le`, for two replicas).

The Gaussian moment is computed exactly from the `χ²` moments
(`integral_norm_pow_map_smul_stdGaussian_le`), instead of the book's bound through
`∫ exp (β N ‖y‖²/4) dγ = 2^{M/2}` and Hölder's inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- **Talagrand (4.152)–(4.153).** For rows `η i` in a finite-dimensional inner product space `E`
of dimension `d ≥ 1`, `β > 0` and `N = |ι| > 0`, `‖z‖^(2k)` is integrable under the smoothed
Gibbs measure `Ḡ` and `⟨‖z‖^(2k)⟩⁻ ≤ 2^(2k-1) (T^k + ((d + 2k)/(β N))^k)`, where
`T = max_σ ‖N⁻¹ ∑ σ i η i‖²` is the largest squared magnetization. -/
theorem integral_norm_pow_hopfieldSmoothedGibbs_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (η : ι → E) {β : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι)
    (h : ι → ℝ) (k : ℕ) :
    Integrable (fun z => ‖z‖ ^ (2 * k)) (hopfieldSmoothedGibbs β h η) ∧
    ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h η ≤ 2 ^ (2 * k - 1) *
      ((⨆ σ : ι → ℤˣ, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2) ^ k +
        ((finrank ℝ E + 2 * k) / (β * Fintype.card ι)) ^ k) := by
  set T := ⨆ σ : ι → ℤˣ, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2
  have hT0 : 0 ≤ T := le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => 1) (by positivity)
  -- (4.153): `G'` lives in the ball of radius `√T`
  have hsupp : ∀ᵐ x ∂hopfieldMagnetizationGibbs β h η, ‖x‖ ≤ √T := by
    rw [hopfieldMagnetizationGibbs_def]
    refine (ae_map_iff (measurable_of_finite _).aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet).2 (ae_of_all _ fun σ => ?_)
    exact (Real.le_sqrt (norm_nonneg _) hT0).2 (le_ciSup_of_le (Finite.bddAbove_range _) σ le_rfl)
  obtain ⟨hgI, hg⟩ := integral_norm_pow_map_smul_stdGaussian_le (E := E)
    (Real.sqrt (β * Fintype.card ι))⁻¹ k
  obtain ⟨hI, hle⟩ := integral_norm_pow_conv_le hsupp (2 * k) hgI
  rw [hopfieldSmoothedGibbs_def]
  refine ⟨hI, hle.trans ?_⟩
  have hc : ((Real.sqrt (β * Fintype.card ι))⁻¹) ^ 2 * (finrank ℝ E + 2 * k) =
      (finrank ℝ E + 2 * k) / (β * Fintype.card ι) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
  rw [hc] at hg
  rw [pow_mul, Real.sq_sqrt hT0]
  gcongr

/-- The pointwise bound (4.152)–(4.153) for the rows `A (η i)` with a linear contraction `A`. The
magnetization for these rows is `A (m(σ))`. -/
private theorem integral_norm_pow_hopfieldSmoothedGibbs_map_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ] (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι)
    {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ} (hA : ‖A‖ ≤ 1) {β : ℝ} (hβ : 0 < β)
    (h : ι → ℝ) (k : ℕ) :
    ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h
        (fun i => A (WithLp.toLp 2 fun j => ((η i j : ℤ) : ℝ))) ≤
      2 ^ (2 * k - 1) * ((⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization η σ‖ ^ 2) ^ k +
        ((Fintype.card κ + 2 * k) / (β * Fintype.card ι)) ^ k) := by
  have h1 := (integral_norm_pow_hopfieldSmoothedGibbs_le
    (fun i => A (WithLp.toLp 2 fun j => ((η i j : ℤ) : ℝ))) hβ hN h k).2
  rw [finrank_euclideanSpace] at h1
  refine h1.trans ?_
  have hle : (⨆ σ : ι → ℤˣ, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
      A (WithLp.toLp 2 fun j => ((η i j : ℤ) : ℝ))‖ ^ 2) ≤
      ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization η σ‖ ^ 2 := by
    refine ciSup_mono (Finite.bddAbove_range _) fun σ => ?_
    have h2 := (A.le_of_opNorm_le hA (hopfieldMagnetization η σ)).trans_eq (one_mul _)
    rw [hopfieldMagnetization_def, map_smul, map_sum] at h2
    simp only [map_smul] at h2
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  gcongr
  exact Real.iSup_nonneg fun σ => by positivity

/-- `((M + 2 k) / (β N))^k ≤ 24^k (1 + (k / N)^k)` for `M ≤ N` and `β ≥ 1`. -/
private theorem add_div_pow_le_mul_one_add_pow {M N β : ℝ} (hM0 : 0 ≤ M) (hN : 0 < N) (hM : M ≤ N)
    (hβ : 1 ≤ β) (k : ℕ) :
    ((M + 2 * k) / (β * N)) ^ k ≤ 24 ^ k * (1 + ((k : ℝ) / N) ^ k) := by
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hc1 : (M + 2 * k) / (β * N) ≤ 1 + 2 * ((k : ℝ) / N) := by
    have e : (1 + 2 * ((k : ℝ) / N)) * (β * N) = β * N + 2 * β * k := by
      field_simp
    rw [div_le_iff₀ (by positivity), e]
    nlinarith
  calc ((M + 2 * k) / (β * N)) ^ k ≤ (1 + 2 * ((k : ℝ) / N)) ^ k :=
        pow_le_pow_left₀ (by positivity) hc1 k
    _ ≤ 2 ^ (k - 1) * (1 ^ k + (2 * ((k : ℝ) / N)) ^ k) := add_pow_le zero_le_one
        (by positivity) k
    _ ≤ 2 ^ k * (2 ^ k * (1 + ((k : ℝ) / N) ^ k)) := by
        rw [one_pow, mul_pow]
        gcongr
        · norm_num
        · omega
        · nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := k), pow_nonneg (by positivity :
            0 ≤ (k : ℝ) / N) k]
    _ = 4 ^ k * (1 + ((k : ℝ) / N) ^ k) := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := by gcongr; norm_num

/-- **Talagrand, Lemma 4.5.9 (4.151).** For the pattern array with pivot column `k₀` equal to `1`
and independent uniform signs elsewhere, `M = |κ| ≤ N = |ι|` and `β ≥ 1`, the disorder average of
`⟨‖z‖^(2k)⟩⁻` under the smoothed Gibbs measure `Ḡ` for the rows `A (η i)`, with a linear
contraction `A`, is integrable, at most `96^k (1 + (k/N)^k)` for
every `k` (the analogue of (4.148)), and at most `128^k` for `k ≤ N` ((4.151)). -/
theorem integral_integral_norm_pow_hopfieldSmoothedGibbs_le {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι)
    {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ} (hA : ‖A‖ ≤ 1) {β : ℝ} (hβ : 1 ≤ β)
    (h : ι → ℝ) (k : ℕ) :
    Integrable (fun ω => ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω]) P ∧
    ∫ ω, ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω] ∂P ≤
      96 ^ k * (1 + ((k : ℝ) / Fintype.card ι) ^ k) ∧
    (k ≤ Fintype.card ι → ∫ ω, ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω] ∂P ≤
      128 ^ k) := by
  have : Nonempty κ := ⟨k₀⟩
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  refine ⟨integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun a =>
    ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h
      (fun i => A (WithLp.toLp 2 fun j => ((a (i, j) : ℤ) : ℝ) : EuclideanSpace ℝ κ)), ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · norm_num
  set T : Ω → ℝ := fun ω =>
    ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 with hTdef
  set c : ℝ := (Fintype.card κ + 2 * k) / (β * N) with hc
  have hM' : (Fintype.card κ : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hM
  obtain ⟨hTI, -⟩ := integral_iSup_norm_sq_hopfieldMagnetization_pow_le k₀ hN hpiv hind hlaw k
  have hT := integral_iSup_norm_sq_hopfieldMagnetization_pow_le_of_card_le k₀ hN hpiv hind hlaw hM k
  -- the pointwise bound (4.152)–(4.153), averaged over the disorder
  have hbase : ∫ ω, ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω] ∂P ≤
      2 ^ (2 * k - 1) * (∫ ω, T ω ^ k ∂P + c ^ k) := by
    have hpt := fun ω => integral_norm_pow_hopfieldSmoothedGibbs_map_le (fun i j => ζ (i, j) ω)
      hN hA (one_pos.trans_le hβ) h k
    calc ∫ ω, ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h
          mappedPatternRows[A; ζ, ω] ∂P
        ≤ ∫ ω, 2 ^ (2 * k - 1) * (T ω ^ k + c ^ k) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun z => by positivity)
            ((hTI.add (integrable_const _)).const_mul _) (ae_of_all _ hpt)
      _ = 2 ^ (2 * k - 1) * (∫ ω, T ω ^ k ∂P + c ^ k) := by
          simp [integral_const_mul, integral_add hTI (integrable_const _), hTdef]
  have h4 : (2 : ℝ) ^ (2 * k - 1) * 2 = 4 ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]; norm_num
  refine ⟨hbase.trans ?_, fun hk => hbase.trans ?_⟩
  · set r : ℝ := ((k : ℝ) / N) ^ k with hr
    calc 2 ^ (2 * k - 1) * (∫ ω, T ω ^ k ∂P + c ^ k)
        ≤ 2 ^ (2 * k - 1) * (24 ^ k * (1 + r) + 24 ^ k * (1 + r)) := by
          gcongr
          · exact hT.1
          · exact add_div_pow_le_mul_one_add_pow (Nat.cast_nonneg _) hNpos hM' hβ k
      _ = 96 ^ k * (1 + r) := by
          rw [← two_mul, ← mul_assoc, ← mul_assoc, h4, ← mul_pow]; norm_num
  · -- `k ≤ N`: `c ≤ 3` and `E T^k ≤ 32^k`
    have hc3 : c ≤ 3 := by
      rw [hc, div_le_iff₀ (by positivity)]
      have h2 : (k : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hk
      nlinarith
    calc 2 ^ (2 * k - 1) * (∫ ω, T ω ^ k ∂P + c ^ k)
        ≤ 2 ^ (2 * k - 1) * (32 ^ k + 32 ^ k) := by
          gcongr
          · exact hT.2 hk
          · exact hc3.trans (by norm_num)
      _ = 128 ^ k := by
          rw [← two_mul, ← mul_assoc, h4, ← mul_pow]; norm_num

/-- **Functions of polynomial growth are `Ḡ`-integrable.** For rows `η i` in a finite-dimensional
space of dimension `≥ 1`, `β > 0` and `N > 0`, every a.e.-strongly measurable `f` with
`|f z| ≤ C (1 + ‖z‖^(2n))` is integrable under the smoothed Gibbs measure. -/
theorem integrable_hopfieldSmoothedGibbs_of_abs_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (η : ι → E) {β : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι)
    (h : ι → ℝ) {f : E → ℝ} (hf : AEStronglyMeasurable f (hopfieldSmoothedGibbs β h η))
    {C : ℝ} (n : ℕ) (hfC : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ (2 * n))) :
    Integrable f (hopfieldSmoothedGibbs β h η) :=
  (((integrable_const 1).add (integral_norm_pow_hopfieldSmoothedGibbs_le η hβ hN h n).1).const_mul
    C).mono' hf (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfC z)

/-- `(1 + x)^n ≤ 2^n (1 + x^n)` for `x ≥ 0`. -/
private theorem one_add_pow_le_two_pow_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  calc (1 + x) ^ n ≤ 2 ^ (n - 1) * (1 ^ n + x ^ n) := add_pow_le zero_le_one hx n
    _ ≤ 2 ^ n * (1 + x ^ n) := by
        rw [one_pow]
        gcongr
        · norm_num
        · omega

/-- A function of quadratic growth, `|g z| ≤ c₀ (1 + ‖z‖²)`, satisfies
`|(g z - a)^n| ≤ (2 (c₀ + |a|))^n (1 + ‖z‖^(2n))`. -/
theorem abs_sub_pow_le_of_abs_le_one_add_sq {E : Type*} [NormedAddCommGroup E] {g : E → ℝ}
    {c₀ : ℝ} (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) (a : ℝ) (n : ℕ) (z : E) :
    |(g z - a) ^ n| ≤ (2 * (c₀ + |a|)) ^ n * (1 + ‖z‖ ^ (2 * n)) := by
  have hc₀ : 0 ≤ c₀ := by simpa using (abs_nonneg _).trans (hg 0)
  have h1 : |g z - a| ≤ (c₀ + |a|) * (1 + ‖z‖ ^ 2) := by
    have := abs_sub (g z) a
    nlinarith [hg z, abs_nonneg a, sq_nonneg ‖z‖]
  rw [abs_pow]
  calc |g z - a| ^ n ≤ ((c₀ + |a|) * (1 + ‖z‖ ^ 2)) ^ n := pow_le_pow_left₀ (abs_nonneg _) h1 n
    _ = (c₀ + |a|) ^ n * (1 + ‖z‖ ^ 2) ^ n := mul_pow _ _ _
    _ ≤ (c₀ + |a|) ^ n * (2 ^ n * (1 + (‖z‖ ^ 2) ^ n)) := by
        gcongr; exact one_add_pow_le_two_pow_mul (sq_nonneg _) n
    _ = (2 * (c₀ + |a|)) ^ n * (1 + ‖z‖ ^ (2 * n)) := by rw [← pow_mul, mul_pow]; ring

private theorem integrable_sub_pow_of_integrable_norm_sq_pow {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {g : E → ℝ}
    (hg : AEStronglyMeasurable g μ) {c : ℝ}
    (hbound : ∀ᵐ z ∂μ, |g z| ≤ c * (1 + ‖z‖ ^ 2)) (a : ℝ) {n : ℕ}
    (hnorm : Integrable (fun z : E => ‖z‖ ^ (2 * n)) μ) :
    Integrable (fun z => (g z - a) ^ n) μ := by
  have hbase : Integrable (fun z : E => ‖‖z‖ ^ 2 - (0 : ℝ)‖ ^ n) μ := by
    convert hnorm using 1
    funext z
    rw [sub_zero, Real.norm_of_nonneg (sq_nonneg ‖z‖), pow_mul]
  have hcenter :=
    integrable_norm_sub_pow_of_integrable_norm_sub_pow
      (X := fun z : E => ‖z‖ ^ 2) (continuous_norm.pow 2).aestronglyMeasurable hbase (-1)
  have henv : Integrable (fun z : E => (1 + ‖z‖ ^ 2) ^ n) μ := by
    have heq (z : E) : ‖‖z‖ ^ 2 - (-1 : ℝ)‖ = 1 + ‖z‖ ^ 2 := by
      rw [sub_neg_eq_add, Real.norm_of_nonneg (by positivity), add_comm]
    simpa only [heq] using hcenter
  have h := (integrable_and_integral_norm_sub_pow_le_of_ae_norm_le_mul hg
    (B := fun z => 1 + ‖z‖ ^ 2) (by simpa only [Real.norm_eq_abs] using hbound) henv a).1
  refine (integrable_norm_iff ((hg.sub aestronglyMeasurable_const).pow n)).1 ?_
  change Integrable (fun z => ‖(g z - a) ^ n‖) μ
  simpa only [norm_pow] using h

/-- **Functions of quadratic growth have all moments under `Ḡ`.** For rows `η i` in a
finite-dimensional space of dimension `≥ 1`, `β > 0`, `N > 0`, a measurable `g` with
`|g z| ≤ c₀ (1 + ‖z‖²)` and any `a`, every power `(g - a)^n` is `Ḡ`-integrable. -/
theorem integrable_sub_pow_hopfieldSmoothedGibbs {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (η : ι → E) {β : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι)
    (h : ι → ℝ) {g : E → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) (a : ℝ) (n : ℕ) :
    Integrable (fun z => (g z - a) ^ n) (hopfieldSmoothedGibbs β h η) :=
  integrable_sub_pow_of_integrable_norm_sq_pow hgm.aestronglyMeasurable (ae_of_all _ hg) a
    (integral_norm_pow_hopfieldSmoothedGibbs_le η hβ hN h n).1

/-- **Crude moments from norm moments.** For random probability measures `ν ω` on a normed group,
`g` of quadratic growth `|g z| ≤ c₀ (1 + ‖z‖²)`, any `a` and `j ≥ 1`: if
`E ⟨‖z‖^(8j)⟩ ≤ 2 · 96^(4j) (1 + 4^(4j))`, then `E ⟨(g - a)^(4j)⟩ ≤ (1536 (c₀ + |a|))^(4j)`. -/
theorem integral_integral_sub_pow_le_of_integral_integral_norm_pow_le {Ω F : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup F] [MeasurableSpace F] {P : Measure Ω}
    [IsProbabilityMeasure P] (ν : Ω → Measure F) [∀ ω, IsProbabilityMeasure (ν ω)] {g : F → ℝ}
    {c₀ : ℝ} (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) (a : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hgi : ∀ ω, Integrable (fun z => (g z - a) ^ (4 * j)) (ν ω))
    (hzi : ∀ ω, Integrable (fun z => ‖z‖ ^ (2 * (4 * j))) (ν ω))
    (hzI : Integrable (fun ω => ∫ z, ‖z‖ ^ (2 * (4 * j)) ∂ν ω) P)
    (hz : ∫ ω, ∫ z, ‖z‖ ^ (2 * (4 * j)) ∂ν ω ∂P ≤ 2 * (96 ^ (4 * j) * (1 + 4 ^ (4 * j)))) :
    ∫ ω, ∫ z, (g z - a) ^ (4 * j) ∂ν ω ∂P ≤ (1536 * (c₀ + |a|)) ^ (4 * j) := by
  have hc₀ : 0 ≤ c₀ := by simpa using (abs_nonneg _).trans (hg 0)
  set n := 4 * j with hn
  set C : ℝ := (2 * (c₀ + |a|)) ^ n with hC
  -- pointwise, `⟨(g - a)^n⟩ ≤ C (1 + ⟨‖z‖^(2n)⟩)`
  have hpt : ∀ ω, ∫ z, (g z - a) ^ n ∂ν ω ≤ C * (1 + ∫ z, ‖z‖ ^ (2 * n) ∂ν ω) := fun ω => by
    calc ∫ z, (g z - a) ^ n ∂ν ω
        ≤ ∫ z, C * (1 + ‖z‖ ^ (2 * n)) ∂ν ω :=
          integral_mono (hgi ω) (((integrable_const 1).add (hzi ω)).const_mul C) fun z =>
            (le_abs_self _).trans (abs_sub_pow_le_of_abs_le_one_add_sq hg a n z)
      _ = C * (1 + ∫ z, ‖z‖ ^ (2 * n) ∂ν ω) := by
          rw [integral_const_mul, integral_add (integrable_const 1) (hzi ω)]; simp
  have h5 : (5 : ℝ) ≤ 2 ^ n := by
    calc (5 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
  have h1 : (1 : ℝ) ≤ 384 ^ n := one_le_pow₀ (by norm_num)
  calc ∫ ω, ∫ z, (g z - a) ^ n ∂ν ω ∂P
      ≤ ∫ ω, C * (1 + ∫ z, ‖z‖ ^ (2 * n) ∂ν ω) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun z => by
          rw [hn, pow_mul]; positivity) (((integrable_const 1).add hzI).const_mul C)
          (ae_of_all _ hpt)
    _ = C * (1 + ∫ ω, ∫ z, ‖z‖ ^ (2 * n) ∂ν ω ∂P) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hzI]; simp
    _ ≤ C * (1 + 2 * (96 ^ n * (1 + 4 ^ n))) := by gcongr
    _ ≤ C * (2 ^ n * 384 ^ n) := by
        gcongr
        have e : (96 : ℝ) ^ n * 4 ^ n = 384 ^ n := by rw [← mul_pow]; norm_num
        have h96 : (96 : ℝ) ^ n ≤ 384 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have h5' := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 384 ^ n)
        rw [mul_add, mul_one, e]
        linarith
    _ = (1536 * (c₀ + |a|)) ^ n := by
        rw [hC, ← mul_pow, ← mul_pow]; congr 1; ring

/-- `((4j)/N)^(4j) ≤ 4^(4j)` for `j ≤ N`, the regime of (4.151). -/
private theorem div_pow_le_four_pow {j N : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    (((4 * j : ℕ) : ℝ) / N) ^ (4 * j) ≤ 4 ^ (4 * j) := by
  gcongr
  rw [div_le_iff₀ (by exact_mod_cast hN)]
  push_cast
  have : (j : ℝ) ≤ N := by exact_mod_cast hj
  linarith

/-- **Crude moments of a function of quadratic growth (the bound behind (4.146) in
Proposition 4.5.10).** For the pivot pattern array, `M ≤ N`, `β ≥ 1`, a measurable `g` with
`|g z| ≤ c₀ (1 + ‖z‖²)`, any `a` and `j ≤ N`, `E ⟨(g - a)^(4j)⟩⁻ ≤ (1536 (c₀ + |a|))^(4j)`, and the
disorder average is integrable. The rows are `A (η i)` for a linear contraction `A`. -/
theorem integral_integral_sub_pow_hopfieldSmoothedGibbs_le {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hA : ‖A‖ ≤ 1) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) (a : ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    Integrable (fun ω => ∫ z, (g z - a) ^ (4 * j) ∂hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω]) P ∧
    ∫ ω, ∫ z, (g z - a) ^ (4 * j) ∂hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω] ∂P ≤
      (1536 * (c₀ + |a|)) ^ (4 * j) := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  refine ⟨integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun b =>
    ∫ z, (g z - a) ^ (4 * j) ∂hopfieldSmoothedGibbs β h
      (fun i => A (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)), ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  obtain ⟨hzI, hz, -⟩ := integral_integral_norm_pow_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw
    hM hA hβ h (4 * j)
  refine integral_integral_sub_pow_le_of_integral_integral_norm_pow_le _ hg a hj0
    (fun ω => integrable_sub_pow_hopfieldSmoothedGibbs _ hβ0 hN h hgm hg a _)
    (fun ω => (integral_norm_pow_hopfieldSmoothedGibbs_le _ hβ0 hN h _).1) hzI (hz.trans ?_)
  have h1 := div_pow_le_four_pow hN hj
  have h2 : (0 : ℝ) ≤ 96 ^ (4 * j) * (1 + 4 ^ (4 * j)) := by positivity
  calc (96 : ℝ) ^ (4 * j) * (1 + (((4 * j : ℕ) : ℝ) / Fintype.card ι) ^ (4 * j))
      ≤ 96 ^ (4 * j) * (1 + 4 ^ (4 * j)) := by gcongr
    _ ≤ 2 * (96 ^ (4 * j) * (1 + 4 ^ (4 * j))) := by linarith

/-- **Lemma 4.5.9 for two replicas, pointwise.** Under `Ḡ ⊗ Ḡ`, with the sup norm on `E × E`,
`‖·‖^(2k)` is integrable and `⟨‖(z¹, z²)‖^(2k)⟩ ≤ 2 ⟨‖z‖^(2k)⟩⁻`. -/
theorem integral_norm_pow_prod_hopfieldSmoothedGibbs_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (η : ι → E) {β : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι)
    (h : ι → ℝ) (k : ℕ) :
    Integrable (fun p : E × E => ‖p‖ ^ (2 * k))
        ((hopfieldSmoothedGibbs β h η).prod (hopfieldSmoothedGibbs β h η)) ∧
      ∫ p, ‖p‖ ^ (2 * k) ∂(hopfieldSmoothedGibbs β h η).prod (hopfieldSmoothedGibbs β h η) ≤
        2 * ∫ z, ‖z‖ ^ (2 * k) ∂hopfieldSmoothedGibbs β h η := by
  have hi := (integral_norm_pow_hopfieldSmoothedGibbs_le η hβ hN h k).1
  obtain ⟨hI, hle⟩ := integral_norm_pow_prod_le (2 * k) hi hi
  exact ⟨hI, hle.trans_eq (two_mul _).symm⟩

/-- **Functions of quadratic growth have all moments under `Ḡ ⊗ Ḡ`.** For a measurable `g` on
`E × E` with `|g p| ≤ c₀ (1 + ‖p‖²)` (sup norm) and any `a`, every power `(g - a)^n` is
`Ḡ ⊗ Ḡ`-integrable. -/
theorem integrable_sub_pow_prod_hopfieldSmoothedGibbs {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (η : ι → E) {β : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι)
    (h : ι → ℝ) {g : E × E → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ p, |g p| ≤ c₀ * (1 + ‖p‖ ^ 2)) (a : ℝ) (n : ℕ) :
    Integrable (fun p => (g p - a) ^ n)
      ((hopfieldSmoothedGibbs β h η).prod (hopfieldSmoothedGibbs β h η)) :=
  integrable_sub_pow_of_integrable_norm_sq_pow hgm.aestronglyMeasurable (ae_of_all _ hg) a
    (integral_norm_pow_prod_hopfieldSmoothedGibbs_le η hβ hN h n).1

/-- **Crude moments under `Ḡ ⊗ Ḡ` (the bound behind the two-replica (4.146) for (4.156)).** For the
pivot pattern array, `M ≤ N`, `β ≥ 1`, a measurable `g` on pairs with `|g p| ≤ c₀ (1 + ‖p‖²)`, any
`a` and `j ≤ N`, `E ⟨(g - a)^(4j)⟩_{Ḡ⊗Ḡ} ≤ (1536 (c₀ + |a|))^(4j)`, and the disorder average is
integrable. The rows are `A (η i)` for a linear contraction `A`. -/
theorem integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hA : ‖A‖ ≤ 1) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ p, |g p| ≤ c₀ * (1 + ‖p‖ ^ 2)) (a : ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    Integrable (fun ω => ∫ p, (g p - a) ^ (4 * j) ∂(hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω]).prod
      (hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω])) P ∧
    ∫ ω, ∫ p, (g p - a) ^ (4 * j) ∂(hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω]).prod
      (hopfieldSmoothedGibbs β h
      mappedPatternRows[A; ζ, ω]) ∂P ≤
      (1536 * (c₀ + |a|)) ^ (4 * j) := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  let G : (ι × κ → ℤˣ) → Measure (EuclideanSpace ℝ κ) := fun b => hopfieldSmoothedGibbs β h
    (fun i => A (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))
  have hint : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  refine ⟨hint fun b => ∫ p, (g p - a) ^ (4 * j) ∂(G b).prod (G b), ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  obtain ⟨hzI, hz, -⟩ := integral_integral_norm_pow_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw
    hM hA hβ h (4 * j)
  refine integral_integral_sub_pow_le_of_integral_integral_norm_pow_le
    (fun ω => (G fun p => ζ p ω).prod (G fun p => ζ p ω)) hg a hj0
    (fun ω => integrable_sub_pow_prod_hopfieldSmoothedGibbs _ hβ0 hN h hgm hg a _)
    (fun ω => (integral_norm_pow_prod_hopfieldSmoothedGibbs_le _ hβ0 hN h _).1)
    (hint fun b => ∫ p, ‖p‖ ^ (2 * (4 * j)) ∂(G b).prod (G b)) ?_
  calc ∫ ω, ∫ p, ‖p‖ ^ (2 * (4 * j)) ∂(G fun p => ζ p ω).prod (G fun p => ζ p ω) ∂P
      ≤ ∫ ω, 2 * ∫ z, ‖z‖ ^ (2 * (4 * j)) ∂G (fun p => ζ p ω) ∂P :=
        integral_mono (hint fun b => ∫ p, ‖p‖ ^ (2 * (4 * j)) ∂(G b).prod (G b))
          (hzI.const_mul 2) fun ω =>
            (integral_norm_pow_prod_hopfieldSmoothedGibbs_le _ hβ0 hN h _).2
    _ ≤ 2 * (96 ^ (4 * j) * (1 + 4 ^ (4 * j))) := by
        rw [integral_const_mul]
        have := div_pow_le_four_pow hN hj
        have hz' : ∫ ω, ∫ z, ‖z‖ ^ (2 * (4 * j)) ∂G (fun p => ζ p ω) ∂P ≤
            96 ^ (4 * j) * (1 + 4 ^ (4 * j)) := hz.trans (by gcongr)
        linarith

end SpinGlasses

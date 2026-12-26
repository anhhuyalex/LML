/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ChainingTail
public import LeanMachineLearning.ForMathlib.Probability.Moments.GenericChaining
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers

/-!
# Dudley's entropy integral on a pseudometric space

Let `X t`, `t : T`, be indexed by a pseudometric space, with sub-Gaussian increments of variance
proxy `dist s t ^ 2`, and let `s` be a countable set of points. Then
`𝔼 sup_{t ∈ s} (X t - X t₀)₊ ≤ 100 ∫ √(log N(ε)) dε`, where `N(ε)` is the external covering number
of `s`. The increments need no Gaussian process behind them: only the metric and the tail of each
increment enter. The integrand is `⊤` where there is no finite cover.

The proof compares the chaining sum over the entropy numbers `e n`, the least radii at which `s`
is covered by `2 ^ 2 ^ n` balls, with the integral: `√(2 ^ n) ≤ (5 / 4) √(log N(ε))` for
`ε < e n`.

The same radii give the tail: `ℙ(sup (X t - X t₀) > 60 ∫ √(log N) + 15 x D) ≤ exp (-x²)` for
`x ≥ 1`, where `D` bounds the distance to `t₀`.

## Main results

* `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber`
* `ProbabilityTheory.measure_exists_lintegral_coveringNumber_lt_sub_le`

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 5.25 and
  Section 6.4.
* R. M. Dudley, *The sizes of compact subsets of Hilbert space and continuity of Gaussian
  processes*, J. Functional Analysis 1 (1967).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {T : Type*} [PseudoMetricSpace T] {s : Set T}

/-- The radius of `s` around one of its points is at most ten times the entropy integral. -/
private lemma iSup_edist_le_lintegral_coveringNumber {t₀ : T} (ht₀ : t₀ ∈ s) :
    ⨆ t ∈ s, edist t t₀ ≤ 10 * ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  let σ (n : ℕ) : ℝ≥0∞ := if n = 0 then (⨆ t ∈ s, edist t t₀) / 2 else 0
  have hσ (n : ℕ) (ε : ℝ≥0) (hε : (ε : ℝ≥0∞) < σ n) :
      ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ externalCoveringNumber ε s := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact two_le_externalCoveringNumber ht₀ hε
    simp [σ, hn] at hε
  have h := (le_tsum _ 0).trans (tsum_sqrt_two_pow_mul_le_lintegral_sqrt_log hσ)
  simp only [σ, pow_zero, NNReal.sqrt_one, ENNReal.coe_one, one_mul, ite_eq_left] at h
  have h2 := mul_le_mul_right h 2
  rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ← mul_assoc,
    show (2 : ℝ≥0∞) * 5 = 10 by norm_num] at h2

/-- The radii of the chaining nets, with the sum controlled by the entropy integral and each
radius by the radius of `s` around `t₀`. -/
private lemma exists_nets_of_lintegral_coveringNumber {t₀ : T} (ht₀ : t₀ ∈ s) {D η : ℝ≥0}
    (hD : ∀ t ∈ s, nnDist t t₀ ≤ D) (hη : 0 < η)
    (hI : ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≠ ∞) :
    ∃ (r : ℕ → ℝ≥0) (C : ℕ → Finset T), (∀ n, (C n).card ≤ 2 ^ 2 ^ n) ∧ C 0 = {t₀} ∧
      (∀ n, ∀ t ∈ s, ∃ c ∈ C n, nnDist t c ≤ r n) ∧ (∀ n ≠ 0, r n ≤ 2 * D + η) ∧
      ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (r (n + 1) + r n) ≤
        20 * (∫⁻ ε in Ioi (0 : ℝ),
          (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
          4 * η := by
  set I := ∫⁻ ε in Ioi (0 : ℝ),
    (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) with hIdef
  let σ (n : ℕ) : ℝ≥0∞ := if n = 0 then (⨆ t ∈ s, edist t t₀) / 2 else
    ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε s ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞)
  have hσ (n : ℕ) (ε : ℝ≥0) (hε : (ε : ℝ≥0∞) < σ n) :
      ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ externalCoveringNumber ε s := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact two_le_externalCoveringNumber ht₀ hε
    refine (not_le.1 fun hle => hε.not_ge ?_).le
    simpa only [σ, ite_eq_right hn] using iInf₂_le ε hle
  have hsum : ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * σ n ≤ 5 * I :=
    tsum_sqrt_two_pow_mul_le_lintegral_sqrt_log hσ
  have hfin (n : ℕ) : σ n ≠ ∞ := fun htop => by
    have hw : (NNReal.sqrt (2 ^ n) : ℝ≥0∞) ≠ 0 := by simp
    have hle := (le_tsum _ n).trans hsum
    rw [htop, ENNReal.mul_top hw, top_le_iff] at hle
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hI hle
  choose r C hcard hcov hr h0 using fun n =>
    exists_nets_of_entropy (s := s) (t₀ := t₀) (σ := σ) (δ := fun n => (η : ℝ≥0∞) * 4⁻¹ ^ n)
      (fun n => mul_ne_zero (by simpa using hη.ne')
        (pow_ne_zero n (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)))
      rfl hfin (fun n hn => ite_eq_right hn) n
  refine ⟨r, C, hcard, h0 0 rfl, hcov, fun n hn => ?_, ?_⟩
  · have hσD : σ n ≤ D := by
      simpa only [σ, ite_eq_right hn] using iInf_externalCoveringNumber_le_of_forall_nnDist_le hD n
    have h4 : (4⁻¹ : ℝ≥0∞) ^ n ≤ 1 :=
      pow_le_one₀ zero_le (ENNReal.inv_le_one.2 (by norm_num))
    rw [← ENNReal.coe_le_coe]
    push_cast
    exact (hr n).trans (add_le_add (mul_le_mul_right hσD 2) (mul_le_of_le_one_right' h4))
  refine (tsum_sqrt_two_pow_mul_radius_le hr).trans ?_
  calc 2 * (2 * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * σ n + 2 * η)
      ≤ 2 * (2 * (5 * I) + 2 * η) := by gcongr
    _ = 20 * I + 4 * η := by ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}

/-- **Dudley's entropy integral** ([van Handel], Corollary 5.25 and Section 6.4) on a pseudometric
space: if the increments `X s - X t` are sub-Gaussian with variance proxy `dist s t ^ 2`, then for
a countable set `s` of points containing `t₀`, the expected supremum of `X t - X t₀` over `t ∈ s`
is at most `100 ∫ √(log N(ε)) dε`, where `N(ε)` is the external covering number of `s`. -/
theorem lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber (hs : s.Countable) {t₀ : T}
    (ht₀ : t₀ ∈ s) (h : ∀ a b, HasSubgaussianMGF (fun ω => X a ω - X b ω) (nnDist a b ^ 2) μ) :
    ∫⁻ ω, ⨆ t ∈ s, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ ≤
      100 * ∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  set I := ∫⁻ ε in Ioi (0 : ℝ),
    (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) with hI
  rcases eq_or_ne I ∞ with hItop | hItop
  · simp [hItop]
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hDtop : ⨆ t ∈ s, edist t t₀ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hItop)
      (iSup_edist_le_lintegral_coveringNumber ht₀)
  have hD (t : T) (ht : t ∈ s) : nnDist t t₀ ≤ (⨆ t ∈ s, edist t t₀).toNNReal := by
    rw [← ENNReal.coe_le_coe, ← eDist_nnDist, ENNReal.coe_toNNReal hDtop]
    exact le_iSup₂ (f := fun t (_ : t ∈ s) => edist t t₀) t ht
  obtain ⟨r, C, hcard, h0, hcov, -, hsum⟩ := exists_nets_of_lintegral_coveringNumber ht₀ hD
    (div_pos hη (by norm_num : (0 : ℝ≥0) < 20)) hItop
  refine (lintegral_iSup_ofReal_sub_le_tsum_radius hs h hcard h0 hcov).trans ?_
  refine (mul_le_mul_right hsum 5).trans_eq ?_
  have h20 : (20 : ℝ≥0∞) * (η / 20 : ℝ≥0) = η := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat,
      ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top]
  rw [← hI, ← h20]
  ring

/-- A strict inequality in `ℝ≥0∞` leaves room for a small multiple of any constant. -/
private lemma exists_nnreal_add_lt_of_lt (c : ℝ≥0) {a b : ℝ≥0∞} (h : a < b) :
    ∃ η : ℝ≥0, 0 < η ∧ a + ((c * η : ℝ≥0) : ℝ≥0∞) < b := by
  obtain ⟨δ, hδ, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h
  refine ⟨δ / (c + 1), div_pos hδ (add_pos_of_nonneg_of_pos zero_le one_pos),
    lt_of_le_of_lt ?_ hlt⟩
  refine add_le_add le_rfl (ENNReal.coe_le_coe.2 ?_)
  rw [← mul_div_assoc, div_le_iff₀ (add_pos_of_nonneg_of_pos zero_le one_pos), mul_comm c,
    mul_add_one]
  exact le_self_add

/-- The tail of the entropy integral bound over a finite set of points. -/
private lemma measure_exists_mem_finset_lt_sub_le (F : Finset T) (hF : ∀ t ∈ F, t ∈ s) {t₀ : T}
    (ht₀ : t₀ ∈ s) {D x η : ℝ≥0} (hD : ∀ t ∈ s, nnDist t t₀ ≤ D) (hx : 1 ≤ x) (hη : 0 < η)
    (h : ∀ a b, HasSubgaussianMGF (fun ω => X a ω - X b ω) (nnDist a b ^ 2) μ)
    (hI : ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≠ ∞) :
    μ {ω | ∃ t ∈ F, 60 * (∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
        15 * x * D + ((12 + 5 * x) * η : ℝ≥0) < ENNReal.ofReal (X t ω - X t₀ ω)} ≤
      ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  set I := ∫⁻ ε in Ioi (0 : ℝ),
    (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) with hIdef
  obtain ⟨r, C, hcard, h0, hcov, hr, hsum⟩ :=
    exists_nets_of_lintegral_coveringNumber ht₀ hD hη hI
  obtain ⟨net, hfin, hncard, hnet0, hex, hdist⟩ :=
    exists_admissible_net_of_cover F hcard h0 fun n t ht => hcov n t (hF t ht)
  have hradius (n : ℕ) (i : F) : nnDist (net n i) t₀ ≤ 3 * D + η := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hnet0]
    refine (nnDist_triangle_left _ _ (i : T)).trans
      ((add_le_add (hdist n i) (hD i (hF i i.property))).trans ?_)
    exact (add_le_add_left (hr n hn) D).trans_eq (by ring)
  set S := (20 * I + 4 * η).toNNReal with hSdef
  have hStop : 20 * I + 4 * η ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hI,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top⟩
  have hS (i : F) : ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * nnDist (net (n + 1) i) (net n i) ≤ S := by
    rw [hSdef, ENNReal.coe_toNNReal hStop]
    refine le_trans (tsum_le_tsum fun n => mul_le_mul_right ?_ _) hsum
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.2 ((nnDist_triangle_left _ _ (i : T)).trans
      (add_le_add (hdist (n + 1) i) (hdist n i)))
  refine (measure_mono fun ω hω => ?_).trans
    (measure_exists_lt_sub_le_of_admissible (d := nnDist) h hfin hncard hradius hS hx)
  obtain ⟨t, ht, hlt⟩ := hω
  refine ⟨⟨t, ht⟩, F.card, ?_⟩
  rw [hex _ le_rfl]
  have hsplit : 60 * I + 15 * x * D + ((12 + 5 * x) * η : ℝ≥0) =
      ((3 * S + 5 * x * (3 * D + η) : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rw [hSdef, ENNReal.coe_toNNReal hStop]
    ring
  rw [hsplit, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at hlt
  exact_mod_cast hlt

/-- **The chaining tail inequality** ([van Handel], Theorem 5.29) on a pseudometric space: if the
increments `X a - X b` are sub-Gaussian with variance proxy `dist a b ^ 2`, `s` is a countable set
containing `t₀` and within `D` of it, then for `x ≥ 1` the probability that some `X t - X t₀` with
`t ∈ s` exceeds `60 ∫ √(log N(ε)) dε + 15 x D` is at most `exp (-x²)`. -/
theorem measure_exists_lintegral_coveringNumber_lt_sub_le (hs : s.Countable) {t₀ : T}
    (ht₀ : t₀ ∈ s) {D x : ℝ≥0} (hD : ∀ t ∈ s, nnDist t t₀ ≤ D) (hx : 1 ≤ x)
    (h : ∀ a b, HasSubgaussianMGF (fun ω => X a ω - X b ω) (nnDist a b ^ 2) μ) :
    μ {ω | ∃ t ∈ s, 60 * (∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
        15 * x * D < ENNReal.ofReal (X t ω - X t₀ ω)} ≤
      ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2)) := by
  set I := ∫⁻ ε in Ioi (0 : ℝ),
    (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) with hIdef
  rcases eq_or_ne I ∞ with hItop | hItop
  · simp [hItop]
  classical
  obtain ⟨τ, rfl⟩ := hs.exists_eq_range ⟨t₀, ht₀⟩
  let F (p : ℕ × ℕ) : Finset T := (Finset.range p.1).image τ
  let B (p : ℕ × ℕ) : Set Ω := {ω | ∃ t ∈ F p, 60 * I + 15 * x * D +
    ((12 + 5 * x) * (p.2 + 1 : ℝ≥0)⁻¹ : ℝ≥0) < ENNReal.ofReal (X t ω - X t₀ ω)}
  let A (m : ℕ) : Set Ω := B (m, m)
  have hmono : ∀ p q : ℕ × ℕ, p.1 ≤ q.1 → p.2 ≤ q.2 → B p ⊆ B q := by
    rintro p q h1 h2 ω ⟨t, ht, hlt⟩
    refine ⟨t, Finset.image_subset_image (Finset.range_mono h1) ht, lt_of_le_of_lt ?_ hlt⟩
    gcongr
  have hsub : {ω | ∃ t ∈ range τ, 60 * I + 15 * x * D < ENNReal.ofReal (X t ω - X t₀ ω)} ⊆
      ⋃ m, A m := by
    rintro ω ⟨_, ⟨k, rfl⟩, hlt⟩
    obtain ⟨η, hη, hηlt⟩ := exists_nnreal_add_lt_of_lt (12 + 5 * x) hlt
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (K := ℝ≥0) hη
    refine mem_iUnion.2 ⟨max (k + 1) j, hmono (k + 1, j) _ (le_max_left _ _) (le_max_right _ _)
      ⟨τ k, Finset.mem_image_of_mem τ (Finset.self_mem_range_succ k), lt_of_le_of_lt ?_ hηlt⟩⟩
    rw [one_div] at hj
    gcongr
  have hA : Monotone A := fun a b hab => hmono (a, a) (b, b) hab hab
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  exact iSup_le fun m => measure_exists_mem_finset_lt_sub_le (F (m, m))
    (fun t ht => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
      exact mem_range_self k)
    ht₀ hD hx (by positivity) h hItop

end ProbabilityTheory

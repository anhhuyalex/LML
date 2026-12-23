/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SideChannelVariance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikeModel

/-!
# Overlap concentration for the perturbed spiked Wigner model

The spiked Wigner observations `√(λ / N) x*_i x*_j + z_ij`, `i ≤ j`, are perturbed by side
observations `√t x*_i + z'_i`. For a product prior on `[-R, R]^N` and every `s > 0`, the overlap
`x* · x / N` concentrates on average over `t ∈ [s, 2 s]`:
`∫_s^{2s} E⟨(x* · x / N - E⟨x* · x / N⟩)²⟩ dt → 0` as `N → ∞`.

## Main results

* `ProbabilityTheory.tendsto_intervalIntegral_variance_overlap_spikeWigner`.

## References

* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- At most `card ι` pairs `k ≤ l` contain a given index. -/
theorem card_filter_symPairs_mem_le (i : ι) :
    (Finset.univ.filter fun p : SymPairs ι => p.val.1 = i ∨ p.val.2 = i).card ≤ Fintype.card ι := by
  refine le_trans (Finset.card_le_card (t := Finset.univ.image fun j : ι =>
    (⟨(min i j, max i j), min_le_max⟩ : SymPairs ι)) fun p hp => ?_) Finset.card_image_le
  obtain ⟨⟨a, b⟩, hab⟩ := p
  replace hab : a ≤ b := hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.mk.injEq,
    Prod.mk.injEq] at hp ⊢
  rcases hp with rfl | rfl
  exacts [⟨b, min_eq_left hab, max_eq_right hab⟩, ⟨a, min_eq_right hab, max_eq_left hab⟩]

/-- Changing one coordinate of the signal moves the kernel of the perturbed spiked Wigner
channel by a bounded amount. -/
private theorem abs_spikeKernel_sub_le {R lam t : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (i : ι) (ξ x : ι → Icc (-R) R) (y : Icc (-R) R) :
    |∑ k, Sum.elim (fun _ : SymPairs ι => √(lam / Fintype.card ι)) (fun _ : ι => √t) k ^ 2 *
        (Sum.elim (fun (p : SymPairs ι) (x : ι → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
            (fun j x => (x j : ℝ)) k ξ -
          Sum.elim (fun (p : SymPairs ι) (x : ι → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
            (fun j x => (x j : ℝ)) k (Function.update ξ i y)) *
        Sum.elim (fun (p : SymPairs ι) (x : ι → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
          (fun j x => (x j : ℝ)) k x| ≤ 2 * lam * R ^ 4 + 2 * t * R ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hb (z : Icc (-R) R) : |(z : ℝ)| ≤ R := abs_le.2 z.property
  have hmul (z z' : Icc (-R) R) : |(z : ℝ) * z'| ≤ R * R := by
    rw [abs_mul]; exact mul_le_mul (hb z) (hb z') (abs_nonneg _) hR
  set ξ' := Function.update ξ i y with hξ'
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sq_sqrt (div_nonneg hlam hN.le), sq_sqrt ht]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hterm (p : SymPairs ι) : |lam / Fintype.card ι * ((ξ p.val.1 : ℝ) * ξ p.val.2 -
        (ξ' p.val.1 : ℝ) * ξ' p.val.2) * ((x p.val.1 : ℝ) * x p.val.2)| ≤
        if p.val.1 = i ∨ p.val.2 = i then lam / Fintype.card ι * (2 * R ^ 4) else 0 := by
      split_ifs with h
      · rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlam hN.le), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlam hN.le)
        refine (mul_le_mul ((abs_sub _ _).trans (add_le_add (hmul _ _) (hmul _ _)))
          (hmul _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
        ring
      · rw [not_or] at h
        rw [hξ', Function.update_of_ne h.1, Function.update_of_ne h.2, sub_self, mul_zero,
          zero_mul, abs_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hterm p).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_symPairs_mem_le i))
      (mul_nonneg (div_nonneg hlam hN.le) (by positivity))).trans_eq ?_
    field_simp
  · rw [Finset.sum_eq_single i]
    · rw [abs_mul, abs_mul, abs_of_nonneg ht]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) ht) (hb _) (abs_nonneg _)
        (mul_nonneg ht (by positivity))).trans_eq ?_
      ring
    · intro j _ hj
      rw [hξ', Function.update_of_ne hj, sub_self, mul_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ i)).elim

/-- The variance of the log-partition function of the perturbed spiked Wigner channel is
`O(card ι)`. -/
private theorem variance_logZ_spikeWigner_le {R lam s t : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (hts : t ≤ 3 * s) (μ : Measure (Icc (-R) R)) [IsProbabilityMeasure μ] :
    Var[fun p => separableLogZ (Measure.pi fun _ : ι => μ)
        (Sum.elim (fun _ : SymPairs ι => √(lam / Fintype.card ι)) fun _ : ι => √t)
        (Sum.elim (fun (p : SymPairs ι) x => (x p.val.1 : ℝ) * x p.val.2) fun j x => (x j : ℝ))
        p.1 p.2;
      (Measure.pi fun _ : ι => μ).prod
        (Measure.pi fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)] ≤
      Fintype.card ι * (2 * max R (R * R) ^ 2 * (lam + 3 * s) +
        (2 * lam * R ^ 4 + 6 * s * R ^ 2) ^ 2) := by
  have : Nonempty (Icc (-R) R) := ⟨⟨0, by simpa using hR, hR⟩⟩
  have hb (z : Icc (-R) R) : |(z : ℝ)| ≤ R := abs_le.2 z.property
  have hu : ∀ k : SymPairs ι ⊕ ι, Measurable (Sum.elim
      (fun (p : SymPairs ι) (x : ι → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
      (fun j x => (x j : ℝ)) k) := by
    rintro (p | j)
    exacts [(measurable_subtypeVal.comp (measurable_pi_apply _)).mul
      (measurable_subtypeVal.comp (measurable_pi_apply _)),
      measurable_subtypeVal.comp (measurable_pi_apply _)]
  have hub : ∀ (k : SymPairs ι ⊕ ι) x, |Sum.elim
      (fun (p : SymPairs ι) (x : ι → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
      (fun j x => (x j : ℝ)) k x| ≤ max R (R * R) := by
    rintro (p | j) x
    · rw [Sum.elim_inl, abs_mul]
      exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) hR).trans (le_max_right _ _)
    · exact (hb _).trans (le_max_left _ _)
  have ht' : 2 * t * R ^ 2 ≤ 6 * s * R ^ 2 := by
    have := mul_le_mul_of_nonneg_right hts (sq_nonneg R)
    linarith only [this]
  refine (variance_separableLogZ_pi_le (fun _ : ι => μ) hu hub _
    (c := fun _ => 2 * lam * R ^ 4 + 6 * s * R ^ 2) fun i ξ y x =>
      (abs_spikeKernel_sub_le hR hlam ht i ξ x y).trans (add_le_add le_rfl ht')).trans ?_
  have hsum : ∑ k, Sum.elim (fun _ : SymPairs ι => √(lam / Fintype.card ι))
      (fun _ : ι => √t) k ^ 2 ≤ Fintype.card ι * (lam + 3 * s) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sq_sqrt (div_nonneg hlam (Nat.cast_nonneg _)),
      sq_sqrt ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg _))
    have hc : (Fintype.card (SymPairs ι) : ℝ) ≤ Fintype.card ι * Fintype.card ι := by
      have h := Fintype.card_subtype_le fun p : ι × ι => p.1 ≤ p.2
      rw [Fintype.card_prod] at h
      exact_mod_cast h
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [mul_div_assoc', div_le_iff₀ h0, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hc hlam
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * max R (R * R) ^ 2 by positivity)
  linarith only [h]

/-- The finite-size bound for the unnormalised overlap. -/
private theorem intervalIntegral_quenchedPosterior_sq_sideOverlap_spikeWigner_le {R lam s δ : ℝ}
    (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (μ : Measure (Icc (-R) R)) [IsProbabilityMeasure μ] :
    let ν := Measure.pi fun _ : ι => μ
    let a := fun t : ℝ =>
      Sum.elim (fun _ : SymPairs ι => √(lam / Fintype.card ι)) fun _ : ι => √t
    let u := Sum.elim
      (fun (p : SymPairs ι) (x : ι → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
      fun j x => (x j : ℝ)
    let Q := fun (p : (ι → Icc (-R) R) × (SymPairs ι ⊕ ι → ℝ)) (x : ι → Icc (-R) R) =>
      ∑ j, (p.1 j : ℝ) * x j
    let B := max R (R * R)
    let C := 3 * B ^ 2 + 2 * B / √(s / 2)
    let V := 2 * B ^ 2 * (lam + 3 * s) + (2 * lam * R ^ 4 + 6 * s * R ^ 2) ^ 2
    let N : ℝ := Fintype.card ι
    ∫ t in s..2 * s, quenchedPosterior ν (a t) u
        (fun p x => (Q p x - quenchedPosterior ν (a t) u Q) ^ 2) ≤
      4 * (N * C + 8 * δ * (N * C) ^ 2 + 36 * (2 * (N * V) + 5 * B ^ 2 * s * N) * s / δ ^ 2 +
        B ^ 2 * N / 2) := by
  intro ν a u Q B C V N
  have : Nonempty (Icc (-R) R) := ⟨⟨0, by simpa using hR, hR⟩⟩
  have hb (z : Icc (-R) R) : |(z : ℝ)| ≤ R := abs_le.2 z.property
  have h := intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le (ν := ν)
    (b := fun _ : SymPairs ι => √(lam / Fintype.card ι))
    (w := fun (p : SymPairs ι) (x : ι → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
    (v := fun (j : ι) x => (x j : ℝ)) (B := B) (V := N * V)
    (fun p => (measurable_subtypeVal.comp (measurable_pi_apply _)).mul
      (measurable_subtypeVal.comp (measurable_pi_apply _)))
    (fun j => measurable_subtypeVal.comp (measurable_pi_apply _))
    (hR.trans (le_max_left _ _))
    (fun p x => by
      rw [abs_mul]
      exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) hR).trans (le_max_right _ _))
    (fun j x => (hb _).trans (le_max_left _ _)) hs hδ hδs fun t ht =>
      variance_logZ_spikeWigner_le (ι := ι) hR hlam (by linarith [ht.1]) (by linarith [ht.2]) μ
  simp only [sideOverlap_def, Finset.sum_map, Function.Embedding.inr_apply, Sum.elim_inr] at h
  exact h

/-- Rescaling the overlap by `N` divides its variance by `N²`. -/
private theorem quenchedPosterior_sq_div_sub {α K : Type*} [MeasurableSpace α] [Fintype K]
    (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (Q : α × (K → ℝ) → α → ℝ) (N : ℝ) :
    quenchedPosterior ν a u (fun p x =>
        (Q p x / N - quenchedPosterior ν a u (fun p x => Q p x / N)) ^ 2) =
      (N ^ 2)⁻¹ * quenchedPosterior ν a u (fun p x => (Q p x - quenchedPosterior ν a u Q) ^ 2) := by
  have h : quenchedPosterior ν a u (fun p x => Q p x / N) = quenchedPosterior ν a u Q / N := by
    simp only [quenchedPosterior_def, integral_div]
  rw [h]
  simp only [quenchedPosterior_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun x => ?_))
  ring

/-- The bound of `intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le`, divided by `N²`, at
`δ = (s / 2) N^{-1/3}`, tends to `0`. -/
private theorem tendsto_sideBound_div_sq {s B C V : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => 4 * (N * C + 8 * (s / 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) * (N * C) ^ 2 +
        36 * (2 * (N * V) + 5 * B ^ 2 * s * N) * s / (s / 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 +
        B ^ 2 * N / 2) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have h := (((h1.const_mul C).add (h3.const_mul (4 * s * C ^ 2))).add
    (h3.const_mul (144 * (2 * V + 5 * B ^ 2 * s) / s))).add (h1.const_mul (B ^ 2 / 2))
  have h' := h.const_mul 4
  simp only [mul_zero, add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 := (rpow_pos_of_pos hN0 _).ne'
  have e3 : ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = (N : ℝ)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hN0.le,
      show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  set r := (N : ℝ) ^ (-(1 / 3 : ℝ)) with hrd
  have eN : (N : ℝ) = (r ^ 3)⁻¹ := by rw [e3, inv_inv]
  rw [eN]
  field_simp
  ring

/-- **Overlap concentration for the perturbed spiked Wigner model**: with a product prior on
`[-R, R]^N`, the variance of the overlap `x* · x / N` under the posterior, the signal and the
noise, averaged over the signal-to-noise ratio `t ∈ [s, 2 s]` of the side channel, tends to
`0`. -/
theorem tendsto_intervalIntegral_variance_overlap_spikeWigner {R lam s : ℝ} (hR : 0 ≤ R)
    (hlam : 0 ≤ lam) (hs : 0 < s) (μ : Measure (Icc (-R) R)) [IsProbabilityMeasure μ] :
    let ν := fun N : ℕ => Measure.pi fun _ : Fin N => μ
    let a := fun (N : ℕ) (t : ℝ) =>
      Sum.elim (fun _ : SymPairs (Fin N) => √(lam / N)) fun _ : Fin N => √t
    let u := fun N : ℕ => Sum.elim
      (fun (p : SymPairs (Fin N)) (x : Fin N → Icc (-R) R) => (x p.val.1 : ℝ) * x p.val.2)
      fun j x => (x j : ℝ)
    let q := fun (N : ℕ) (p : (Fin N → Icc (-R) R) × (SymPairs (Fin N) ⊕ Fin N → ℝ))
      (x : Fin N → Icc (-R) R) => (∑ j, (p.1 j : ℝ) * x j) / N
    Tendsto (fun N => ∫ t in s..2 * s, quenchedPosterior (ν N) (a N t) (u N)
      (fun p x => (q N p x - quenchedPosterior (ν N) (a N t) (u N) (q N)) ^ 2)) atTop (𝓝 0) := by
  intro ν a u q
  have : Nonempty (Icc (-R) R) := ⟨⟨0, by simpa using hR, hR⟩⟩
  set B := max R (R * R) with hB
  set C := 3 * B ^ 2 + 2 * B / √(s / 2) with hC
  set V := 2 * B ^ 2 * (lam + 3 * s) + (2 * lam * R ^ 4 + 6 * s * R ^ 2) ^ 2 with hV
  refine squeeze_zero' (.of_forall fun N => intervalIntegral.integral_nonneg (by linarith)
    fun t _ => ?_) ?_ (tendsto_sideBound_div_sq (B := B) (C := C) (V := V) hs)
  · rw [quenchedPosterior_def]
    exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  filter_upwards [eventually_gt_atTop 0] with N hN
  set δ := s / 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) with hδd
  have hδ : 0 < δ := mul_pos (by positivity) (rpow_pos_of_pos (by exact_mod_cast hN) _)
  have hδs : δ ≤ s / 2 := mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num))
  have h := intervalIntegral_quenchedPosterior_sq_sideOverlap_spikeWigner_le (ι := Fin N) hR hlam
    hs hδ hδs μ
  rw [Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (sq_nonneg (N : ℝ)))
  rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact quenchedPosterior_sq_div_sub _ _ _ _ _

end ProbabilityTheory

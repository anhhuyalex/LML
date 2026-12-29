/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPStateEvolution
import LeanMachineLearning.ForMathlib.Probability.Moments.PseudoLipschitzAverage
public import Mathlib.Probability.Independence.Integration
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPParameters
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPAverages
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPBlocks

/-!
# State evolution for test functions of quadratic growth

State evolution for bounded test functions does not control the second moments of the iterates.
They converge too, because the iterates are close in mean square to their Gaussian
approximations, whose second moments follow from the law of large numbers for the signal and the
noises. With bounded test functions, this gives state evolution for every pseudo-Lipschitz test
function of order `2`.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampMemField_goeAction_sq`: the empirical second moments of
  the iterates converge in probability to their state evolution values.
* `ProbabilityTheory.tendsto_measureReal_ampMemField_goeAction_of_pseudoLipschitz`: state
  evolution for pseudo-Lipschitz test functions of order `2`.

## References

Pseudo-Lipschitz test functions are those of Theorem 1 of each of:

* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-- Empirical averages which are close in mean square have the same limit of their second
moments. -/
private theorem tendsto_average_sq_of_close {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {x y : ∀ n, ι n → ℝ} {E : ℝ}
    (hy : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, y n i ^ 2) atTop (𝓝 E))
    (h : Tendsto (fun n => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (x n i - y n i) ^ 2)) atTop
      (𝓝 0)) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, x n i ^ 2) atTop (𝓝 E) := by
  set d := fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (x n i - y n i) ^ 2 with hd
  set a := fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, y n i ^ 2 with ha
  have h0 (n : ℕ) : 0 ≤ (Fintype.card (ι n) : ℝ)⁻¹ := by positivity
  have hd0 (n) : 0 ≤ d n := mul_nonneg (h0 n) (sum_nonneg fun _ _ => sq_nonneg _)
  have ha0 (n) : 0 ≤ a n := mul_nonneg (h0 n) (sum_nonneg fun _ _ => sq_nonneg _)
  have hbound (n) : |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, x n i ^ 2 - a n| ≤
      d n + 2 * (√(d n) * √(a n)) := by
    have h1 : (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, x n i ^ 2 - a n =
        d n + 2 * ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (x n i - y n i) * y n i) := by
      simp only [hd, ha, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h2 : |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (x n i - y n i) * y n i| ≤
        √(d n) * √(a n) := by
      rw [abs_mul, abs_of_nonneg (h0 n), ← Real.sqrt_mul (hd0 n)]
      refine Real.le_sqrt_of_sq_le ?_
      have := sum_mul_sq_le_sq_mul_sq univ (fun i => x n i - y n i) (y n)
      rw [mul_pow, sq_abs]
      refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans_eq ?_
      simp only [hd, ha]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (hd0 n), abs_mul, abs_two]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 zero_le_two)
  have hd1 : Tendsto d atTop (𝓝 0) := by
    have := h.pow 2
    rw [zero_pow two_ne_zero] at this
    exact this.congr fun n => Real.sq_sqrt (hd0 n)
  have h3 : Tendsto (fun n => d n + 2 * (√(d n) * √(a n))) atTop (𝓝 0) := by
    have h' := hd1.add ((h.mul hy.sqrt).const_mul 2)
    rw [zero_mul, mul_zero, add_zero] at h'
    exact h'
  have h4 := squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) h3
  simpa using h4.add hy

/-- The average of the squares of `m s + r ⬝ z`, expanded into the averages of `s²`, `s z_j` and
`z_j z_l - δ_{jl}`. -/
private theorem average_sq_linear_eq {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (s : ι → ℝ) (z : ι → κ → ℝ) (r : κ → ℝ) (m : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (m * s i + ∑ j, r j * z i j) ^ 2 =
      m ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, s i ^ 2) +
      2 * m * ∑ j, r j * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, s i * z i j) +
      ∑ j, ∑ l, r j * r l * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, z i j * z i l -
        if j = l then 1 else 0) + r ⬝ᵥ r := by
  have h1 (i : ι) : (m * s i + ∑ j, r j * z i j) ^ 2 = m ^ 2 * s i ^ 2 +
      2 * m * ∑ j, r j * (s i * z i j) +
      ∑ j, ∑ l, r j * r l * (z i j * z i l) := by
    have h2 : (∑ j, r j * z i j) ^ 2 = ∑ j, ∑ l, r j * r l * (z i j * z i l) := by
      rw [sq, Fintype.sum_mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
    have h3 : ∑ j, r j * (s i * z i j) = s i * ∑ j, r j * z i j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h3, ← h2]
    ring
  have h4 : ∑ j, ∑ l, r j * r l * (if j = l then (1 : ℝ) else 0) = r ⬝ᵥ r := by
    simp [dotProduct]
  have h5 : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, r j * (s i * z i j) =
      ∑ j, r j * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, s i * z i j) := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_sum, mul_left_comm]
  have h6 : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, ∑ l, r j * r l * (z i j * z i l) =
      ∑ j, ∑ l, r j * r l * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, z i j * z i l) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun l _ => by rw [← mul_sum, mul_left_comm]
  simp only [h1, sum_add_distrib, mul_add, ← mul_sum univ _ (m ^ 2),
    ← mul_sum univ _ (2 * m), mul_left_comm (Fintype.card ι : ℝ)⁻¹ (m ^ 2),
    mul_left_comm (Fintype.card ι : ℝ)⁻¹ (2 * m), h5, h6, mul_sub, sum_sub_distrib, h4]
  ring

/-- The second moment of `m s + r ⬝ z` when the averages of `s²`, `s z_j` and `z_j z_l` converge
to `A`, `0` and `δ_{jl}` and `‖r‖²` converges. -/
private theorem tendsto_average_sq_linear {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {s : ∀ n, ι n → ℝ} {z : ∀ n, ι n → κ → ℝ}
    {r : ℕ → κ → ℝ} {m A q : ℝ}
    (hs : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, s n i ^ 2) atTop (𝓝 A))
    (hsz : ∀ j, Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, s n i * z n i j) atTop (𝓝 0))
    (hz : ∀ j l, Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, z n i j * z n i l) atTop
      (𝓝 (if j = l then 1 else 0)))
    (hr : Tendsto (fun n => r n ⬝ᵥ r n) atTop (𝓝 q)) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (m * s n i + ∑ j, r n j * z n i j) ^ 2)
      atTop (𝓝 (m ^ 2 * A + q)) := by
  have hrb (j : κ) : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => r n j) := by
    refine (hr.add_const 1).isBoundedUnder_le.mono_le
      (Eventually.of_forall fun n => ?_)
    have h1 : r n j ^ 2 ≤ r n ⬝ᵥ r n := by
      rw [sq]
      exact single_le_sum (f := fun j => r n j * r n j) (fun _ _ => mul_self_nonneg _)
        (mem_univ j)
    simp only [Function.comp_apply, Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (h1.trans (by nlinarith [sq_nonneg (r n ⬝ᵥ r n)]))
      (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) zero_le_one)
  have h2 : Tendsto (fun n => ∑ j, r n j * ((Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i, s n i * z n i j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun j _ =>
      isBoundedUnder_le_mul_tendsto_zero (hrb j) (hsz j)
  have h3 : Tendsto (fun n => ∑ j, ∑ l, r n j * r n l * ((Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i, z n i j * z n i l - if j = l then 1 else 0)) atTop (𝓝 0) := by
    have h4 (j l : κ) : Tendsto (fun n => r n j * (r n l * ((Fintype.card (ι n) : ℝ)⁻¹ *
        ∑ i, z n i j * z n i l - if j = l then 1 else 0))) atTop (𝓝 0) :=
      isBoundedUnder_le_mul_tendsto_zero (hrb j) (isBoundedUnder_le_mul_tendsto_zero (hrb l)
        (by simpa using (hz j l).sub_const (if j = l then (1 : ℝ) else 0)))
    simpa [mul_assoc] using tendsto_finsetSum univ fun j _ =>
      tendsto_finsetSum univ fun l _ => h4 j l
  have h := (((hs.const_mul (m ^ 2)).add (h2.const_mul (2 * m))).add h3).add hr
  simp only [mul_zero, add_zero] at h
  exact h.congr fun n => (average_sq_linear_eq (s n) (z n) (r n) m).symm

section Iterates

variable {J S : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f : ∀ k, S → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {g : ℕ → ∀ k, S → (Fin k → ℝ) → ℝ}
  {g' : ℕ → ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {B L M : ℕ → ℝ≥0}

local notation "ν̄" => ∑ j, c j • ν j

/-- Almost surely, the empirical second moments of the signal and the noises converge to those of
independent variables. -/
private theorem ae_tendsto_signal_noise_moments (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j))) {K : ℕ} {e : ∀ n, ι n → J × ℕ}
    (hfib : ∀ n (h : J × ℕ → ℝ),
      ∑ i, h (e n i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b n i = j}), h (j, a)) :
    ∀ᵐ ω ∂Measure.infinitePi fun p : J × ℕ =>
        (ν p.1).prod (Measure.pi fun _ : Fin K => gaussianReal 0 1),
      Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, σ (ω (e n i)).1 ^ 2) atTop
          (𝓝 (∫ s, σ s ^ 2 ∂ν̄)) ∧
        (∀ j, Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ *
          ∑ i, σ (ω (e n i)).1 * (ω (e n i)).2 j) atTop (𝓝 0)) ∧
        ∀ j l, Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ *
          ∑ i, (ω (e n i)).2 j * (ω (e n i)).2 l) atTop (𝓝 (if j = l then 1 else 0)) := by
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  set γ := Measure.pi fun _ : Fin K => gaussianReal 0 1 with hγ
  have hz (j : Fin K) (a : J) : MemLp (fun y : S × (Fin K → ℝ) => y.2 j) 2 ((ν a).prod γ) :=
    memLp_snd_apply_prod_pi_gaussianReal j
  have hsg (a : J) : MemLp (fun y : S × (Fin K → ℝ) => σ y.1) 2 ((ν a).prod γ) :=
    .of_bound (hσ.comp measurable_fst).aestronglyMeasurable R
      (Measure.quasiMeasurePreserving_fst.ae (hR a))
  have hlln {F : S × (Fin K → ℝ) → ℝ} (hFm : Measurable F)
      (hF : ∀ a, Integrable F ((ν a).prod γ)) :=
    ae_tendsto_average_blocks_of_integrable (ν := ν) (b := b) (c := c) (e := e) hcard hfib hc
      hFm hF
  have h1 := hlln (F := fun y => σ y.1 ^ 2) (by fun_prop) fun a => (hsg a).integrable_sq
  have h2 := ae_all_iff.2 fun j => hlln (F := fun y => σ y.1 * y.2 j) (by fun_prop)
    fun a => (hsg a).integrable_mul (hz j a)
  have h3 := ae_all_iff.2 fun j => ae_all_iff.2 fun l => hlln (F := fun y => y.2 j * y.2 l)
    (by fun_prop) fun a => (hz j a).integrable_mul (hz l a)
  have e1 : ∫ y, σ y.1 ^ 2 ∂(ν̄).prod γ = ∫ s, σ s ^ 2 ∂ν̄ := by
    rw [integral_fun_fst (fun s => σ s ^ 2)]
    simp
  have h0 (i : Fin K) : ∫ z, z i ∂γ = 0 := by
    have h := integral_comp_eval (μ := fun _ : Fin K => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    rwa [integral_id_gaussianReal] at h
  have e2 (j : Fin K) : ∫ y, σ y.1 * y.2 j ∂(ν̄).prod γ = 0 := by
    rw [integral_prod_mul σ fun z : Fin K → ℝ => z j, h0, mul_zero]
  have e3 (j l : Fin K) : ∫ y, y.2 j * y.2 l ∂(ν̄).prod γ = if j = l then 1 else 0 := by
    rw [integral_fun_snd (fun z : Fin K → ℝ => z j * z l), probReal_univ, one_smul]
    split_ifs with h
    · subst h
      have h := integral_comp_eval (μ := fun _ : Fin K => gaussianReal 0 1) (i := j)
        (f := fun x : ℝ => x * x) (by fun_prop)
      rw [hγ, h]
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at this
      simpa [sq] using this
    · have hind : IndepFun (fun z : Fin K → ℝ => z j) (fun z => z l)
          (Measure.pi fun _ : Fin K => gaussianReal 0 1) :=
        (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id).indepFun h
      rw [hγ, IndepFun.integral_fun_mul_eq_mul_integral hind
        (measurable_pi_apply j).aestronglyMeasurable
        (measurable_pi_apply l).aestronglyMeasurable, ← hγ, h0, h0, mul_zero]
  filter_upwards [h1, h2, h3] with ω a1 a2 a3
  exact ⟨e1 ▸ a1, fun j => e2 j ▸ a2 j, fun j l => e3 j l ▸ a3 j l⟩

/-- **The second moments of the iterates**: the empirical average of the sum of the squares of the
iterates at the times `1, …, K` converges in probability to its state evolution value. -/
theorem tendsto_measureReal_ampMemField_goeAction_sq (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hp : IsAmpMemParameters lam lamSeq f f' g g' B L M) {K : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ∑ a : Fin K,
              ampMemField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i ^ 2 -
            ∑ a : Fin K, (ampMemMean (ν̄) σ lam f a ^ 2 * ∫ s, σ s ^ 2 ∂ν̄ +
              ampMemCov (ν̄) σ lam f a a)|}) atTop (𝓝 0) := by
  refine tendsto_measureReal_ampMemField_of_isAmpClose (ν := ν) (b := b) (c := c) hσ hR hcard hc
    hp (Φ := fun n _ h => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ∑ a : Fin K, h a i ^ 2)
    (fun n => by fun_prop) (fun χ hχ e _ _ hfib => ?_) hε
  filter_upwards [ae_tendsto_signal_noise_moments (ν := ν) (K := K) hσ hR
    (fun j => (hcard j).comp hχ) (fun j => (hc j).comp hχ) hfib] with ω ⟨h1, h2, h3⟩ w hcl
  obtain ⟨r, hr, hg⟩ : ∃ r : ℕ → Fin K → Fin K → ℝ, (∀ t : Fin K, Tendsto (fun n =>
        √((Fintype.card (ι (χ n)) : ℝ)⁻¹ * ∑ i,
          (ampMemField (lamSeq (χ n)) (fun k i => g (χ n) k (ω (e n i)).1)
              (fun k i => g' (χ n) k (ω (e n i)).1) (answerAction (w n))
              (WithLp.toLp 2 fun i => σ (ω (e n i)).1) (t + 1) i -
            (ampMemMean (ν̄) σ lam f t * σ (ω (e n i)).1 +
              ∑ j, r n t j * (ω (e n i)).2 j)) ^ 2)) atTop (𝓝 0)) ∧
      ∀ a : Fin K, Tendsto (fun n => r n a ⬝ᵥ r n a) atTop (𝓝 (ampMemCov (ν̄) σ lam f a a)) :=
    ⟨_, fun t => hcl.iterate t t.isLt, fun a => hcl.gram a a.isLt a a.isLt⟩
  simp only [sum_comm (s := (univ : Finset (ι (χ _)))), mul_sum univ _ (_ : ℝ)⁻¹]
  refine tendsto_finsetSum univ fun a _ => ?_
  simp only [← mul_sum]
  exact tendsto_average_sq_of_close (tendsto_average_sq_linear h1 h2 h3 (hg a)) (hr a)

omit [DecidableEq J] [Nonempty J] in
/-- The second moment of a Gaussian channel: signal and noise are independent. -/
private theorem integral_sq_mul_add_eval [IsProbabilityMeasure (ν̄)] (hσ : Measurable σ)
    (hR : ∀ᵐ s ∂ν̄, |σ s| ≤ R) {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q.PosSemidef)
    (m : ℝ) (a : Fin K) :
    ∫ q, (m * σ q.1 + q.2 a) ^ 2 ∂(ν̄).prod (multivariateGaussian 0 Q) =
      m ^ 2 * ∫ s, σ s ^ 2 ∂ν̄ + Q a a := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) Q with hγ
  have h := measurePreserving_eval_multivariateGaussian (μ := 0) hQ (i := a)
  have hz : MemLp (fun z : EuclideanSpace ℝ (Fin K) => z a) 2 γ :=
    (memLp_id_gaussianReal 2).comp_measurePreserving h
  have h0 : ∫ z, z a ∂γ = 0 := by
    rw [← integral_map (φ := fun z : EuclideanSpace ℝ (Fin K) => z a) (f := fun x => x)
      h.measurable.aemeasurable (by fun_prop), h.map_eq, integral_id_gaussianReal]
    rfl
  have h2 : ∫ z, z a ^ 2 ∂γ = Q a a := by
    rw [← variance_of_integral_eq_zero h.measurable.aemeasurable h0]
    exact variance_eval_multivariateGaussian hQ a
  have hs : MemLp (fun q : S × EuclideanSpace ℝ (Fin K) => σ q.1) 2 ((ν̄).prod γ) :=
    .of_bound (hσ.comp measurable_fst).aestronglyMeasurable R
      (Measure.quasiMeasurePreserving_fst.ae hR)
  have hz' : MemLp (fun q : S × EuclideanSpace ℝ (Fin K) => q.2 a) 2 ((ν̄).prod γ) :=
    hz.comp_measurePreserving measurePreserving_snd
  have i1 := hs.integrable_sq.const_mul (m ^ 2)
  have i2 : Integrable (fun q : S × EuclideanSpace ℝ (Fin K) => 2 * m * (σ q.1 * q.2 a))
      ((ν̄).prod γ) := (hs.integrable_mul hz').const_mul (2 * m)
  have hexp : (fun q : S × EuclideanSpace ℝ (Fin K) => (m * σ q.1 + q.2 a) ^ 2) =
      fun q => m ^ 2 * σ q.1 ^ 2 + 2 * m * (σ q.1 * q.2 a) + q.2 a ^ 2 := by
    funext q
    ring
  have i12 : Integrable (fun q : S × EuclideanSpace ℝ (Fin K) =>
      m ^ 2 * σ q.1 ^ 2 + 2 * m * (σ q.1 * q.2 a)) ((ν̄).prod γ) := i1.add i2
  rw [hexp, integral_add i12 hz'.integrable_sq, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_prod_mul σ fun z : EuclideanSpace ℝ (Fin K) => z a, h0, mul_zero,
    mul_zero, add_zero, integral_fun_fst (fun s => σ s ^ 2), integral_fun_snd (fun z :
      EuclideanSpace ℝ (Fin K) => z a ^ 2), h2]
  simp

/-- **State evolution for pseudo-Lipschitz test functions**: the empirical average of a function of
quadratic growth, pseudo-Lipschitz in the iterates, converges in probability to its state evolution
value. -/
theorem tendsto_measureReal_ampMemField_goeAction_of_pseudoLipschitz (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hp : IsAmpMemParameters lam lamSeq f f' g g' B L M) {K : ℕ}
    {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ} (hC : 0 ≤ C)
    (hψC : ∀ x v, |ψ (x, v)| ≤ C * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampMemField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i) -
            ∫ q, ψ (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0
                (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))|}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hl := hp.limit
  have hQ := posSemidef_ampMemCov (ν := ν̄) (lam := lam) hσ (fun k => hl.measurable 0 k)
    (hl.abs_le 0) K
  have hRm : ∀ᵐ s ∂ν̄, |σ s| ≤ R := by
    exact ae_finsetSum_measure_iff.2 fun j _ => Measure.ae_smul_measure (hR j) (c j)
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
    (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a') with hγ
  set X := fun (q : S × EuclideanSpace ℝ (Fin K)) (a : Fin K) =>
    ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a with hXdef
  have hX (a : Fin K) : MemLp (fun q => X q a) 2 ((ν̄).prod γ) := by
    refine MemLp.add (.const_mul (.of_bound (hσ.comp measurable_fst).aestronglyMeasurable R
      (Measure.quasiMeasurePreserving_fst.ae hRm)) _) ?_
    exact ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian (μ := 0) hQ (i := a))).comp_measurePreserving
        measurePreserving_snd
  refine tendsto_measureReal_average_of_pseudoLipschitz (ρ := (ν̄).prod γ) (X := X) (Y := Prod.fst)
    hX measurable_fst (fun φ hφm ⟨Cφ, hφC⟩ ⟨Lφ, hφL⟩ δ hδ =>
      tendsto_measureReal_ampMemField_goeAction (ν := ν) (b := b) (c := c) hσ hR hcard hc hp hφm
        hφC hφL hδ) (fun δ hδ => ?_) hψm hC hψC hψL hε
  have hsum : ∫ q, ∑ a, X q a ^ 2 ∂(ν̄).prod γ = ∑ a : Fin K,
      (ampMemMean (ν̄) σ lam f a ^ 2 * ∫ s, σ s ^ 2 ∂ν̄ + ampMemCov (ν̄) σ lam f a a) := by
    rw [integral_finsetSum _ fun a _ => (hX a).integrable_sq]
    exact sum_congr rfl fun a _ => integral_sq_mul_add_eval (ν := ν) hσ hRm hQ _ a
  rw [hsum]
  exact tendsto_measureReal_ampMemField_goeAction_sq (ν := ν) (b := b) (c := c) hσ hR hcard hc hp
    hδ

end Iterates

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance

/-!
# Sums of a random number of independent identically distributed terms

For a number of terms `n ∼ ρ` independent of the i.i.d. terms `t k ∼ ν`, the sum
`∑_{k < n} b (t k)` has mean `𝔼[n] 𝔼[b]` (Wald's identity) and variance
`𝔼[n] Var b + Var n (𝔼 b)²` (the Blackwell–Girshick identity).  These are the identities (6.21) and
(6.23) of Krzakala–Zdeborová, used for the second moment of the number of solutions.

## Main results

* `ProbabilityTheory.integrable_and_integral_sum_range_infinitePi`: Wald's identity;
* `ProbabilityTheory.memLp_and_variance_sum_range_infinitePi`: the variance of the sum.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] {ρ : Measure ℕ} {ν : Measure T}
  [IsProbabilityMeasure ν]

/-- The random sum only depends on the almost everywhere class of the summand. -/
private theorem ae_sum_range_congr [SFinite ρ] {b b' : T → E} (h : b =ᵐ[ν] b') :
    (fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k))
      =ᵐ[ρ.prod (Measure.infinitePi fun _ : ℕ => ν)] fun z => ∑ k ∈ range z.1, b' (z.2 k) := by
  have hk : ∀ᵐ t ∂Measure.infinitePi fun _ : ℕ => ν, ∀ k, b (t k) = b' (t k) :=
    ae_all_iff.2 fun k =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hk] with z hz
  exact sum_congr rfl fun k _ => hz k

private theorem stronglyMeasurable_sum_range {b : T → E} (hb : StronglyMeasurable b) :
    StronglyMeasurable fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k) :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun n (t : ℕ → T) => ∑ k ∈ range n, b (t k)) (fun _ => continuous_of_discreteTopology)
    fun n => (range n).stronglyMeasurable_fun_sum fun k _ =>
      hb.comp_measurable (measurable_pi_apply k)

/-- **Wald's identity.**  For a number of terms `n ∼ ρ` with a finite mean, independent of the
i.i.d. terms `t k ∼ ν`, and an integrable `b`, the sum `∑_{k < n} b (t k)` is integrable with mean
`𝔼[n] • 𝔼[b]`. -/
theorem integrable_and_integral_sum_range_infinitePi [NormedSpace ℝ E] [CompleteSpace E]
    [SFinite ρ] {b : T → E} (hb : Integrable b ν) (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) :
    Integrable (fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k))
        (ρ.prod (Measure.infinitePi fun _ : ℕ => ν)) ∧
      ∫ z : ℕ × (ℕ → T), ∑ k ∈ range z.1, b (z.2 k) ∂ρ.prod (Measure.infinitePi fun _ : ℕ => ν) =
        (∫ n, (n : ℝ) ∂ρ) • ∫ y, b y ∂ν := by
  wlog hbm : StronglyMeasurable b generalizing b
  · have h := ae_sum_range_congr (ρ := ρ) hb.1.ae_eq_mk
    obtain ⟨hi, he⟩ := this (hb.congr hb.1.ae_eq_mk) hb.1.stronglyMeasurable_mk
    exact ⟨hi.congr h.symm, by rw [integral_congr_ae h, he, integral_congr_ae hb.1.ae_eq_mk]⟩
  set P : Measure (ℕ → T) := Measure.infinitePi fun _ : ℕ => ν
  have hmp (k : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
  have hi (k : ℕ) : Integrable (fun t : ℕ → T => b (t k)) P :=
    (hmp k).integrable_comp_of_integrable hb
  have he (k : ℕ) : ∫ t, b (t k) ∂P = ∫ y, b y ∂ν := by
    have h := integral_map (μ := P) (f := b) (measurable_pi_apply k).aemeasurable
      hbm.aestronglyMeasurable
    rwa [(hmp k).map_eq, eq_comm] at h
  have hn (k : ℕ) : ∫ t, ‖b (t k)‖ ∂P = ∫ y, ‖b y‖ ∂ν := by
    have h := integral_map (μ := P) (f := fun y => ‖b y‖) (measurable_pi_apply k).aemeasurable
      hbm.norm.aestronglyMeasurable
    rwa [(hmp k).map_eq, eq_comm] at h
  have hfib (n : ℕ) : Integrable (fun t : ℕ → T => ∑ k ∈ range n, b (t k)) P :=
    integrable_finsetSum _ fun k _ => hi k
  have hint : Integrable (fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k)) (ρ.prod P) := by
    refine (integrable_prod_iff (stronglyMeasurable_sum_range hbm).aestronglyMeasurable).2
      ⟨ae_of_all _ hfib, (hρ.mul_const (∫ y, ‖b y‖ ∂ν)).mono'
        measurable_from_nat.aestronglyMeasurable (ae_of_all _ fun n => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ t, ‖∑ k ∈ range n, b (t k)‖ ∂P ≤ ∫ t, ∑ k ∈ range n, ‖b (t k)‖ ∂P :=
          integral_mono (hfib n).norm (integrable_finsetSum _ fun k _ => (hi k).norm)
            fun _ => norm_sum_le _ _
      _ = n * ∫ y, ‖b y‖ ∂ν := by
          rw [integral_finsetSum _ fun k _ => (hi k).norm]
          simp [hn]
  refine ⟨hint, ?_⟩
  have hfibe (n : ℕ) : ∫ t, ∑ k ∈ range n, b (t k) ∂P = (n : ℝ) • ∫ y, b y ∂ν := by
    rw [integral_finsetSum _ fun k _ => hi k]
    simp [he, Nat.cast_smul_eq_nsmul]
  rw [integral_prod _ hint]
  simp_rw [hfibe]
  exact integral_smul_const _ _

/-- The second moment of a sum of `n` i.i.d. terms. -/
private theorem integral_sq_sum_range_infinitePi {b : T → ℝ} (hb : MemLp b 2 ν)
    (hbm : Measurable b) (n : ℕ) :
    ∫ t, (∑ k ∈ range n, b (t k)) ^ 2 ∂Measure.infinitePi (fun _ : ℕ => ν) =
      n * Var[b; ν] + (n : ℝ) ^ 2 * (∫ y, b y ∂ν) ^ 2 := by
  set P : Measure (ℕ → T) := Measure.infinitePi fun _ : ℕ => ν with hP
  have hmp (k : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
  have hL (k : ℕ) : MemLp (fun t : ℕ → T => b (t k)) 2 P := hb.comp_measurePreserving (hmp k)
  have hind : iIndepFun (fun k (t : ℕ → T) => b (t k)) P := iIndepFun_infinitePi fun _ => hbm
  have hvar : Var[fun t : ℕ → T => ∑ k ∈ range n, b (t k); P] = n * Var[b; ν] := by
    have h := IndepFun.variance_sum (s := range n) (X := fun k (t : ℕ → T) => b (t k))
      (fun k _ => hL k) fun i _ j _ hij => hind.indepFun hij
    have hk (k : ℕ) : Var[fun t : ℕ → T => b (t k); P] = Var[b; ν] :=
      (hmp k).variance_fun_comp hbm.aemeasurable
    simp only [hk, sum_const, card_range, nsmul_eq_mul] at h
    convert h using 2
    exact (Finset.sum_fn _ _).symm
  have hmean : ∫ t, ∑ k ∈ range n, b (t k) ∂P = n * ∫ y, b y ∂ν := by
    have hk (k : ℕ) : ∫ t, b (t k) ∂P = ∫ y, b y ∂ν := by
      have h := integral_map (μ := P) (f := b) (measurable_pi_apply k).aemeasurable
        hbm.aestronglyMeasurable
      rwa [(hmp k).map_eq, eq_comm] at h
    rw [integral_finsetSum _ fun k _ => (hL k).integrable one_le_two]
    simp [hk]
  have h := variance_eq_sub (memLp_finsetSum (range n) fun k _ => hL k)
  rw [hvar, hmean] at h
  simp only [Pi.pow_apply] at h
  rw [h]
  ring

/-- **The variance of a sum of a random number of i.i.d. terms** (Blackwell–Girshick): for a number
of terms `n ∼ ρ` with a finite second moment, independent of the i.i.d. terms `t k ∼ ν`, and a
square integrable `b`, the variance of `∑_{k < n} b (t k)` is `𝔼[n] Var b + Var n (𝔼 b)²`. -/
theorem memLp_and_variance_sum_range_infinitePi [IsProbabilityMeasure ρ] {b : T → ℝ}
    (hb : MemLp b 2 ν) (hρ : MemLp (fun n : ℕ => (n : ℝ)) 2 ρ) :
    MemLp (fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k)) 2
        (ρ.prod (Measure.infinitePi fun _ : ℕ => ν)) ∧
      Var[fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k);
          ρ.prod (Measure.infinitePi fun _ : ℕ => ν)] =
        (∫ n, (n : ℝ) ∂ρ) * Var[b; ν] + Var[fun n : ℕ => (n : ℝ); ρ] * (∫ y, b y ∂ν) ^ 2 := by
  wlog hbm : Measurable b generalizing b
  · have h0 := hb.aestronglyMeasurable.aemeasurable.ae_eq_mk
    have h := ae_sum_range_congr (ρ := ρ) h0
    obtain ⟨hi, he⟩ := this (hb.ae_eq h0) hb.aestronglyMeasurable.aemeasurable.measurable_mk
    exact ⟨hi.ae_eq h.symm, by
      rw [variance_congr h, he, variance_congr h0, integral_congr_ae h0]⟩
  set P : Measure (ℕ → T) := Measure.infinitePi fun _ : ℕ => ν with hP
  have hmp (k : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
  have hL (k : ℕ) : MemLp (fun t : ℕ → T => b (t k)) 2 P := hb.comp_measurePreserving (hmp k)
  have hfib (n : ℕ) : MemLp (fun t : ℕ → T => ∑ k ∈ range n, b (t k)) 2 P :=
    memLp_finsetSum _ fun k _ => hL k
  have hsq := integral_sq_sum_range_infinitePi hb hbm
  have hn1 : Integrable (fun n : ℕ => (n : ℝ)) ρ := hρ.integrable one_le_two
  have hn2 := hρ.integrable_sq
  have hsqi : Integrable (fun n : ℕ => (n : ℝ) * Var[b; ν] + (n : ℝ) ^ 2 * (∫ y, b y ∂ν) ^ 2) ρ :=
    (hn1.mul_const _).add (hn2.mul_const _)
  have hmeas := (stronglyMeasurable_sum_range hbm.stronglyMeasurable).aestronglyMeasurable
    (μ := ρ.prod P)
  have hL2 : MemLp (fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k)) 2 (ρ.prod P) := by
    refine (memLp_two_iff_integrable_sq hmeas).2 ((integrable_prod_iff (hmeas.pow 2)).2
      ⟨ae_of_all _ fun n => (hfib n).integrable_sq, hsqi.congr (ae_of_all _ fun n => ?_)⟩)
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact (hsq n).symm
  refine ⟨hL2, ?_⟩
  have hmean := (integrable_and_integral_sum_range_infinitePi (ρ := ρ) (ν := ν)
    (hb.integrable one_le_two) hn1).2
  rw [variance_eq_sub hL2, variance_eq_sub hρ, hmean]
  simp only [Pi.pow_apply, smul_eq_mul]
  rw [integral_prod _ hL2.integrable_sq]
  simp only [hP, hsq]
  rw [integral_add (hn1.mul_const _) (hn2.mul_const _), integral_mul_const, integral_mul_const]
  ring

end ProbabilityTheory

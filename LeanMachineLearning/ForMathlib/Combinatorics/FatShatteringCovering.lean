/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
import LeanMachineLearning.ForMathlib.Data.Finset.MaximalPairwise
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import LeanMachineLearning.ForMathlib.Probability.Moments.SampleExtraction
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.InformationTheory.Hamming.VarshamovGilbert

/-!
# Covering numbers and the combinatorial dimension

Let `F` be a class of functions bounded by `1`, `μ` a probability measure, `p ≥ 2` and
`0 < ε ≤ 2`, and let `d` bound the size of the sets which `F` shatters at scale `ε / 34`. Every
`G ⊆ F` which is `ε`-separated in `L^p(μ)` has `log #G ≤ 15 p² d log (4 / ε)`. The bound does not
depend on the size of the domain: a random sample of about `(2 / ε) ^ (2 p) log #G` points keeps
the functions separated, and the Sauer–Shelah analogue on the sample gives an inequality for
`log #G` which can be solved. Conversely a shattered set of `n` points carries `2 ^ (n / 8)`
separated functions.

## Main results

* `FunctionClass.log_card_le_of_separated`: the packing number bound.
* `FunctionClass.exists_finset_cover_of_shatters_card_le`: the covering number bound.
* `FunctionClass.exists_finset_cover_sample_of_shatters_card_le`: the covering number bound on a
  finite sample, without measurability.
* `FunctionClass.exists_finset_separated_of_shatters`: the lower bound.
* `Set.exists_finset_cover_of_vcDimSet_le`: covering numbers of classes of sets of
  finite VC dimension (Dudley).

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorems 7.16, 7.30
  and 7.45, Lemma 7.40.
* S. Mendelson and R. Vershynin, *Entropy and the combinatorial dimension*, Invent. Math. 152
  (2003).
-/

public section

open Finset MeasureTheory Real TauCeti.Probability
open scoped ENNReal

namespace FunctionClass

variable {X : Type*} {F : Set (X → ℝ)} {ε p : ℝ} {d : ℕ}

/-- The logarithm of the sample size in the first case: the sample is no larger than the
dimension. -/
private lemma le_of_sample_le_dim {L : ℝ} {r : ℕ} (hp : 2 ≤ p) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hr0 : 0 < r) (hr : r ≤ d) (h : L ≤ p * d * log (68 * exp 1 * r / (ε * d))) :
    L ≤ 15 * p ^ 2 * d * log (4 / ε) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hr0.trans_le hr
  have h4 : (2 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hε2]
  have hbase : 68 * exp 1 * r / (ε * d) ≤ (4 / ε) ^ 7 := by
    have h1 : 68 * exp 1 * r / (ε * d) ≤ 17 * exp 1 * (4 / ε) := by
      rw [div_le_iff₀ (mul_pos hε hd0),
        show 17 * exp 1 * (4 / ε) * (ε * d) = 68 * exp 1 * d by field_simp; ring]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hr) (by positivity)
    have h2 : 17 * exp 1 ≤ (4 / ε) ^ 6 := by
      refine le_trans ?_ (pow_le_pow_left₀ two_pos.le h4 6)
      linarith only [exp_one_lt_d9]
    refine h1.trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hlog : log (68 * exp 1 * r / (ε * d)) ≤ 7 * log (4 / ε) := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
    refine (log_le_log (by positivity) hbase).trans_eq ?_
    rw [log_pow]
    norm_num
  have hΛ : 0 ≤ log (4 / ε) := log_nonneg (one_le_two.trans h4)
  refine h.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_)
  have h7 : p * 7 ≤ 15 * p ^ 2 := by
    have := mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ p)
    linarith only [this, hp]
  have := mul_le_mul_of_nonneg_right h7 (mul_nonneg hd0.le hΛ)
  linarith only [this]

private lemma log_136_mul_le {p Λ : ℝ} (hp : 2 ≤ p) (hΛ : log 2 ≤ Λ) :
    log (136 * p) ≤ 5 * p * Λ := by
  have h1 : 136 * p ≤ 2 ^ (8 + p) := by
    rw [rpow_add two_pos]
    have h2 : p ≤ (2 : ℝ) ^ p := by
      have h3 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (by linarith : 1 ≤ p)
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at h3
      linarith only [h3]
    exact mul_le_mul (by norm_num) h2 (by linarith) (by positivity)
  refine (log_le_log (by positivity) h1).trans ?_
  rw [log_rpow two_pos]
  exact mul_le_mul (by linarith) hΛ (log_nonneg one_le_two) (by linarith)

private lemma log_const_add {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    log (272 * exp 1 / ε) - 1 + log (2 * p) = log (136 * p) + log (4 / ε) := by
  have h1 : 272 * exp 1 / ε * (2 * p) = exp 1 * (136 * p * (4 / ε)) := by ring
  have h2 : log (272 * exp 1 / ε) + log (2 * p) = 1 + (log (136 * p) + log (4 / ε)) := by
    rw [← log_mul (by positivity) (by positivity), h1]
    rw [log_mul (exp_pos 1).ne' (by positivity), log_exp]
    rw [log_mul (by positivity : 136 * p ≠ 0) (by positivity : 4 / ε ≠ 0)]
  linarith only [h2]

/-- The second case: the sample has at most `4 (2 / ε) ^ (2 p) L` points, and the inequality for
`L` can be solved. -/
private lemma le_of_sample_le_log {L r : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hd : 0 < d) (hL : 0 < L) (hr0 : 0 < r) (hr : r ≤ 4 * (2 / ε) ^ (2 * p) * L)
    (h : L ≤ p * d * log (68 * exp 1 * r / (ε * d))) :
    L ≤ 15 * p ^ 2 * d * log (4 / ε) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  set u := L / d with hu
  have hu0 : 0 < u := div_pos hL hd0
  set Λ := log (4 / ε) with hΛ
  have h4 : (2 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hε2]
  have h2Λ : log 2 ≤ Λ := log_le_log two_pos h4
  have hXpos : (0 : ℝ) < (2 / ε) ^ (2 * p) := rpow_pos_of_pos (div_pos two_pos hε) _
  have hX : log ((2 / ε) ^ (2 * p)) ≤ 2 * p * Λ := by
    rw [log_rpow (div_pos two_pos hε)]
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos two_pos hε)
      (by gcongr; norm_num)) (by positivity)
  have hstep : u ≤ p * (log (272 * exp 1 / ε) + log ((2 / ε) ^ (2 * p)) + log u) := by
    have hle : 68 * exp 1 * r / (ε * d) ≤ 272 * exp 1 / ε * (2 / ε) ^ (2 * p) * u := by
      rw [div_le_iff₀ (mul_pos hε hd0), show 272 * exp 1 / ε * (2 / ε) ^ (2 * p) * u * (ε * d) =
        68 * exp 1 * (4 * (2 / ε) ^ (2 * p) * L) by rw [hu]; field_simp; ring]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    have hlog := log_le_log (by positivity) hle
    rw [log_mul (by positivity) hu0.ne', log_mul (by positivity) hXpos.ne'] at hlog
    rw [hu, div_le_iff₀ hd0]
    refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hlog (by positivity)) ?_)
    rw [← hu]
    ring
  have hlogu : log u ≤ u / (2 * p) - 1 + log (2 * p) := by
    have h1 := log_le_sub_one_of_pos (div_pos hu0 (by positivity : (0 : ℝ) < 2 * p))
    rw [log_div hu0.ne' (by positivity)] at h1
    linarith only [h1]
  have hconst := log_const_add hε hp0
  have h136 := log_136_mul_le hp h2Λ
  have hΛ0 : 0 ≤ Λ := (log_nonneg one_le_two).trans h2Λ
  have hhalf : p * (u / (2 * p)) = u / 2 := by field_simp
  have hsolve : u ≤ 15 * p ^ 2 * Λ := by
    have h1 := hstep.trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hX) hlogu) hp0.le)
    have h2 : u ≤ p * (log (136 * p) + Λ + 2 * p * Λ) + u / 2 := by
      rw [← hconst, ← hhalf]
      refine h1.trans_eq ?_
      ring
    have h3 := mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left h136 Λ) (2 * p * Λ)) hp0.le
    have h4' : p * Λ * 2 ≤ p * Λ * p := mul_le_mul_of_nonneg_left hp (mul_nonneg hp0.le hΛ0)
    linarith only [h2, h3, h4']
  rw [hu, div_le_iff₀ hd0] at hsolve
  linarith only [hsolve]

private lemma half_rpow_le {ε p : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) : (ε / 2) ^ p ≤ ε ^ p / 4 := by
  rw [div_rpow hε.le two_pos.le]
  refine div_le_div_of_nonneg_left (by positivity) four_pos ?_
  exact le_trans (by norm_num) (rpow_le_rpow_of_exponent_le one_le_two hp)

/-- The union bound over at most `exp (2 L)` pairs of functions sampled at `r` points. -/
private lemma mul_exp_lt_one_of_le_exp {m r : ℕ} {L ε p : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hm : (m : ℝ) ≤ exp (2 * L)) (hr : 2 * L < r * (ε / 2) ^ (2 * p)) :
    m * exp (-2 * r * (ε ^ p - (ε / 2) ^ p) ^ 2 / (2 ^ p - 0) ^ 2) < 1 := by
  have hexp : -2 * r * (ε ^ p - (ε / 2) ^ p) ^ 2 / (2 ^ p - 0) ^ 2 < -(2 * L) := by
    have hsq : (ε / 2) ^ (2 * p) = (ε ^ p) ^ 2 / (2 ^ p) ^ 2 := by
      rw [two_mul, rpow_add (div_pos hε two_pos), div_rpow hε.le two_pos.le]
      ring
    have h34 : 3 / 4 * ε ^ p ≤ ε ^ p - (ε / 2) ^ p := by
      linarith only [half_rpow_le hp hε]
    have h2 := pow_le_pow_left₀ (by positivity) h34 2
    have h3 : 9 / 16 * (ε / 2) ^ (2 * p) ≤ (ε ^ p - (ε / 2) ^ p) ^ 2 / (2 ^ p) ^ 2 := by
      rw [hsq, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ h2) (by positivity)
      ring
    rw [sub_zero, mul_div_assoc]
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) r)
    have h5 : (0 : ℝ) ≤ r * (ε / 2) ^ (2 * p) := by positivity
    linarith only [h4, h5, hr]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (exp_pos _).le) ?_
  rw [← exp_add, exp_lt_one_iff]
  linarith only [hexp]

/-- **A separated family survives sampling**: for functions bounded by `1` which are
`ε`-separated in `L^p(μ)`, `r` points can be chosen on which they are `ε / 2`-separated on
average, as soon as `2 log #G < r (ε / 2) ^ (2 p)`. -/
private lemma exists_sample_separated {mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {r : ℕ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hm : ∀ f ∈ G, AEMeasurable f μ) (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ 1)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal (ε ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hG : 0 < #G) (hr : 2 * log #G < r * (ε / 2) ^ (2 * p)) :
    ∃ x : Fin r → X, ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      (ε / 2) ^ p * r < ∑ k, |f (x k) - g (x k)| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hφ (a : (X → ℝ) × (X → ℝ)) (ha : a ∈ G.offDiag) (x : X) :
      |a.1 x - a.2 x| ^ p ∈ Set.Icc 0 ((2 : ℝ) ^ p) := by
    rw [mem_offDiag] at ha
    refine ⟨by positivity, rpow_le_rpow (abs_nonneg _) ?_ hp0⟩
    exact (abs_sub _ _).trans
      ((add_le_add (hbound _ ha.1 x) (hbound _ ha.2.1 x)).trans_eq (by norm_num))
  have hmeas (a : (X → ℝ) × (X → ℝ)) (ha : a ∈ G.offDiag) :
      AEMeasurable (fun x => |a.1 x - a.2 x| ^ p) μ := by
    rw [mem_offDiag] at ha
    exact (continuous_abs.measurable.comp_aemeasurable
      ((hm _ ha.1).sub (hm _ ha.2.1))).pow_const p
  have hint (a : (X → ℝ) × (X → ℝ)) (ha : a ∈ G.offDiag) :
      ε ^ p ≤ ∫ x, |a.1 x - a.2 x| ^ p ∂μ := by
    have hi : Integrable (fun x => |a.1 x - a.2 x| ^ p) μ :=
      Integrable.of_mem_Icc 0 (2 ^ p) (hmeas a ha) (ae_of_all _ (hφ a ha))
    rw [mem_offDiag] at ha
    have h := hsep _ ha.1 _ ha.2.1 ha.2.2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => by positivity)).1 h
  have hhalf := half_rpow_le hp hε
  have hsmall := mul_exp_lt_one_of_le_exp (m := #G.offDiag) (L := log #G) hp hε (by
    rw [two_mul, exp_add, exp_log (by exact_mod_cast hG)]
    exact_mod_cast (offDiag_card G).trans_le (Nat.sub_le _ _)) hr
  obtain ⟨x, hx⟩ := exists_forall_mul_lt_sum_of_le_integral (μ := μ) (r := r)
    (t := fun _ => (ε / 2) ^ p) (γ := ε ^ p - (ε / 2) ^ p) hmeas
    (fun a ha => ae_of_all _ (hφ a ha))
    (by linarith only [hhalf, (rpow_pos_of_pos hε p).le])
    (fun a ha => (add_sub_cancel _ _).trans_le (hint a ha)) hsmall
  exact ⟨x, fun f hf g hg hfg => hx (f, g) (mem_offDiag.2 ⟨hf, hg, hfg⟩)⟩

/-- Two functions which are `ε / 2`-separated on a sample differ by more than `ε / 34` at some
point, so the class shatters a point and the dimension is positive. -/
private lemma pos_of_separated_sample {G : Finset (X → ℝ)} {r : ℕ} (hp : 0 < p) (hε : 0 < ε)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) (ε / 34) I → #I ≤ d) {x : Fin r → X}
    {f g : X → ℝ} (hf : f ∈ G) (hg : g ∈ G)
    (h : (ε / 2) ^ p * r < ∑ k, |f (x k) - g (x k)| ^ p) : 0 < d := by
  obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin r => (ε / 2) ^ p)
    (g := fun k => |f (x k) - g (x k)| ^ p) (by simpa [mul_comm] using h)
  have hgap : ε / 34 ≤ |f (x k) - g (x k)| := by
    have := (rpow_lt_rpow_iff (by positivity) (abs_nonneg _) hp).1 hk
    linarith only [this, hε]
  have hsh : Shatters (G : Set (X → ℝ)) (ε / 34) {x k} := by
    rcases le_abs.1 hgap with h | h
    · exact shatters_singleton_of_add_le hg hf (by linarith only [h])
    exact shatters_singleton_of_add_le hf hg (by linarith only [h])
  exact Nat.lt_of_lt_of_le Nat.one_pos ((card_singleton _).symm.trans_le (hd _ hsh))

/-- On a sample of `r` points the Sauer–Shelah analogue bounds a separated class. -/
private lemma log_card_le_of_sample {G : Finset (X → ℝ)} {r : ℕ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hε2 : ε ≤ 2) (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ 1)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) (ε / 34) I → #I ≤ d) {x : Fin r → X}
    (hx : ∀ f ∈ G, ∀ g ∈ G, f ≠ g → (ε / 2) ^ p * r < ∑ k, |f (x k) - g (x k)| ^ p)
    (hr0 : 0 < r) (hdr : d ≤ r) (hd0 : 0 < d) (hG : 0 < #G) :
    log #G ≤ p * d * log (68 * exp 1 * r / (ε * d)) := by
  have hp0 : 0 < p := by linarith
  set G' := G.image (fun f => f ∘ x) with hG'
  have hinj : Set.InjOn (fun f : X → ℝ => f ∘ x) G := fun f hf g hg hfg => by
    by_contra hne
    refine (hx f hf g hg hne).not_ge ?_
    refine le_of_eq_of_le (sum_eq_zero fun k _ => ?_) (by positivity)
    rw [show f (x k) = g (x k) from congrFun hfg k, sub_self, abs_zero, zero_rpow hp0.ne']
  have hcard : #G' = #G := card_image_of_injOn hinj
  have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
  set ν : Measure (Fin r) := (empiricalFiniteMeasure (id : Fin r → Fin r) : Measure (Fin r))
  have hint (φ : Fin r → ℝ≥0∞) : ∫⁻ k, φ k ∂ν = (r : ℝ≥0∞)⁻¹ * ∑ k, φ k := by
    rw [lintegral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin]
    rfl
  have hsep' : ∀ f ∈ G', ∀ g ∈ G', f ≠ g →
      ENNReal.ofReal ((17 * (ε / 34)) ^ p) ≤ ∫⁻ k, ENNReal.ofReal (|f k - g k| ^ p) ∂ν := by
    simp only [hG', mem_image]
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
    have h := (hx f hf g hg fun h => hne (by rw [h])).le
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
    rw [show 17 * (ε / 34) = ε / 2 by ring, hint,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hrR,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hrR).2 (by
      simpa only [mul_comm, Function.comp_apply] using h))
  have hd' : ∀ I : Finset (Fin r), Shatters (G' : Set (Fin r → ℝ)) (ε / 34) I → #I ≤ d := by
    intro I hI
    obtain ⟨I', hI', h⟩ := hI.exists_of_comp (F := (G : Set (X → ℝ))) (x := x) (by positivity)
      fun g hg => by simpa [hG'] using hg
    exact hI' ▸ hd I' h
  have hbound' : ∀ f ∈ G', ∀ k, |f k| ≤ 1 := by
    simp only [hG', mem_image]
    rintro _ ⟨f, hf, rfl⟩ k
    exact hbound f hf (x k)
  have h := card_rpow_le_exp_pow_of_separated (μ := ν) hp (by positivity : (0 : ℝ) < ε / 34)
    (by linarith) (by rwa [Fintype.card_fin]) hbound' hsep' hd'
  rw [hcard, Fintype.card_fin] at h
  have hGR : (0 : ℝ) < #G := by exact_mod_cast hG
  have hlog := log_le_log (rpow_pos_of_pos hGR _) h
  rw [log_rpow hGR, log_pow, show 2 * exp 1 * r / (ε / 34 * d) = 68 * exp 1 * r / (ε * d) by
    field_simp; ring, inv_mul_le_iff₀ hp0] at hlog
  exact hlog.trans_eq (by ring)

/-- **The packing number bound** ([van Handel], Theorems 7.30 and 7.45): let the functions of `G`
be bounded by `1` and `ε`-separated in `L^p(μ)`, `p ≥ 2`, with `0 < ε ≤ 2`, and let every set
which `G` shatters at scale `ε / 34` have at most `d` points. Then
`log #G ≤ 15 p² d log (4 / ε)`. -/
theorem log_card_le_of_separated {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {G : Finset (X → ℝ)} (hp : 2 ≤ p) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hm : ∀ f ∈ G, AEMeasurable f μ) (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ 1)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal (ε ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) (ε / 34) I → #I ≤ d) :
    log #G ≤ 15 * p ^ 2 * d * log (4 / ε) := by
  have h4 : (2 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hε2]
  have hrhs : 0 ≤ 15 * p ^ 2 * d * log (4 / ε) := by
    have := log_nonneg (one_le_two.trans h4)
    positivity
  rcases le_or_gt #G 1 with hG | hG
  · refine le_trans ?_ hrhs
    exact log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hG)
  have hG0 : 0 < #G := by omega
  set L := log #G with hL
  have hL2 : log 2 ≤ L := log_le_log two_pos (by exact_mod_cast hG)
  set Y := (2 / ε) ^ (2 * p) with hY
  have hY1 : 1 ≤ Y := one_le_rpow ((one_le_div hε).2 hε2) (by linarith)
  set r₀ := ⌊2 * Y * L⌋₊ + 1 with hr₀
  have hlog2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hr₀lo : 2 * Y * L < r₀ := by
    rw [hr₀]
    push_cast
    exact Nat.lt_floor_add_one _
  have hYL : L ≤ Y * L := le_mul_of_one_le_left (by linarith) hY1
  have hr₀hi : (r₀ : ℝ) ≤ 4 * Y * L := by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ 2 * Y * L from
      mul_nonneg (by positivity) (by linarith))
    rw [hr₀]
    push_cast
    linarith only [h1, hYL, hL2, hlog2]
  set r := max d r₀ with hr
  have hr0 : 0 < r := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hsample : 2 * L < r * (ε / 2) ^ (2 * p) := by
    have hinv : Y * (ε / 2) ^ (2 * p) = 1 := by
      rw [hY, ← mul_rpow (by positivity) (by positivity),
        show 2 / ε * (ε / 2) = 1 by field_simp, one_rpow]
    have hlt : 2 * Y * L < r := hr₀lo.trans_le (by exact_mod_cast le_max_right d r₀)
    have h := mul_lt_mul_of_pos_right hlt (rpow_pos_of_pos (div_pos hε two_pos) (2 * p))
    exact lt_of_eq_of_lt (by linear_combination (-2 * L) * hinv) h
  obtain ⟨x, hx⟩ := exists_sample_separated (r := r) hp hε hm hbound hsep hG0 hsample
  have hd0 : 0 < d := by
    obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.1 hG
    exact pos_of_separated_sample (by linarith) hε hd hf hg (hx f hf g hg hfg)
  have h := log_card_le_of_sample hp hε hε2 hbound hd hx hr0 (le_max_left _ _) hd0 hG0
  rcases le_total r₀ d with hcase | hcase
  · have hrd : r = d := max_eq_left hcase
    exact le_of_sample_le_dim hp hε hε2 hr0 hrd.le h
  have hrr : r = r₀ := max_eq_right hcase
  refine le_of_sample_le_log hp hε hε2 hd0 (lt_of_lt_of_le (log_pos one_lt_two) hL2)
    (by exact_mod_cast hr0) ?_ h
  rw [hrr]
  exact hr₀hi

/-- **The covering number bound** ([van Handel], Theorem 7.30): a class of functions bounded by
`1`, shattering at scale `ε / 34` only sets of at most `d` points, has in `L^p(μ)`, `p ≥ 2`, an
`ε`-net `G` with `log #G ≤ 15 p² d log (4 / ε)`. -/
theorem exists_finset_cover_of_shatters_card_le {mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hm : ∀ f ∈ F, AEMeasurable f μ) (hbound : ∀ f ∈ F, ∀ x, |f x| ≤ 1)
    (hd : ∀ I : Finset X, Shatters F (ε / 34) I → #I ≤ d) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧ log #G ≤ 15 * p ^ 2 * d * log (4 / ε) ∧
      ∀ f ∈ F, ∃ g ∈ G, ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ < ENNReal.ofReal (ε ^ p) := by
  set R : (X → ℝ) → (X → ℝ) → Prop := fun f g =>
    ENNReal.ofReal (ε ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ with hR
  have hsymm (f g) (h : R f g) : R g f := by simpa only [hR, abs_sub_comm] using h
  have hirr (f) : ¬ R f f := by
    simp [hR, zero_rpow (by linarith : p ≠ 0), rpow_pos_of_pos hε p]
  obtain ⟨G, hGF, hcard, hcov⟩ := exists_finset_cover_of_log_card_le (F := F) (R := R)
    (B := 15 * p ^ 2 * d * log (4 / ε)) hsymm hirr fun G hGF hG =>
      log_card_le_of_separated hp hε hε2 (fun f hf => hm f (hGF hf))
        (fun f hf => hbound f (hGF hf)) (fun f hf g hg h => hG hf hg h)
        fun I hI => hd I (hI.mono hGF)
  exact ⟨G, hGF, hcard, fun f hf => (hcov f hf).imp fun g hg => ⟨hg.1, not_le.1 hg.2⟩⟩

/-- **A binary code of every length**: there are `2 ^ (n / 8)` words of length `n` which differ
pairwise in an eighth of the letters (Varshamov–Gilbert for `n ≥ 8`, two words below). -/
private lemma exists_finset_hammingDist (n : ℕ) :
    ∃ C : Finset (Fin n → Bool), (2 : ℝ) ^ ((n : ℝ) / 8) ≤ #C ∧
      (C : Set (Fin n → Bool)).Pairwise fun w w' => n ≤ 8 * hammingDist w w' := by
  rcases le_or_gt 8 n with h8 | h8
  · obtain ⟨C, -, hC, hsep⟩ := TauCeti.exists_finset_varshamovGilbert h8
    refine ⟨C, le_trans (le_add_of_nonneg_right zero_le_one) hC, hsep.imp fun w w' h => ?_⟩
    omega
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact ⟨{fun _ => false}, by simp [h0], by simp⟩
  have hne : (fun _ : Fin n => false) ≠ fun _ => true := fun h =>
    Bool.false_ne_true (congrFun h ⟨0, h0⟩)
  have hdist : hammingDist (fun _ : Fin n => false) (fun _ => true) = n := by
    simp [hammingDist]
  have h8' : n ≤ 8 * n := Nat.le_mul_of_pos_left _ (by norm_num)
  refine ⟨{fun _ => false, fun _ => true}, ?_, ?_⟩
  · have h1 : (n : ℝ) / 8 ≤ 1 := by
      have : (n : ℝ) ≤ 8 := by exact_mod_cast h8.le
      linarith only [this]
    rw [card_pair hne]
    exact (rpow_le_rpow_of_exponent_le one_le_two h1).trans_eq (by simp)
  intro a ha b hb hab
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rwa [hdist]
  · rwa [hammingDist_comm, hdist]
  exact absurd rfl hab

/-- **Covering a class on a sample**: for finitely many points `z i`, a class which takes values in
`[-1, 1]` at the points and shatters at scale `ε / 34` only sets of at most `d` points has an
`ε`-net for the averaged `L^p` distance on the sample, with the same bound as
`exists_finset_cover_of_shatters_card_le`. No measurability is needed. -/
theorem exists_finset_cover_sample_of_shatters_card_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → X) (hp : 2 ≤ p) (hε : 0 < ε) (hε2 : ε ≤ 2) (hbound : ∀ f ∈ F, ∀ i, |f (z i)| ≤ 1)
    (hd : ∀ I : Finset X, Shatters F (ε / 34) I → #I ≤ d) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧ log #G ≤ 15 * p ^ 2 * d * log (4 / ε) ∧
      ∀ f ∈ F, ∃ g ∈ G, ∑ i, |f (z i) - g (z i)| ^ p < Fintype.card ι * ε ^ p := by
  classical
  let mι : MeasurableSpace ι := ⊤
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨G, hG, hcard, hcov⟩ := exists_finset_cover_of_shatters_card_le (F := (· ∘ z) '' F)
    (μ := (empiricalFiniteMeasure (id : ι → ι) : Measure ι)) hp hε hε2
    (fun f _ => (measurable_of_finite f).aemeasurable) (Set.forall_mem_image.2 hbound)
    (d := d) fun I hI => by
      obtain ⟨I', hI', h⟩ := hI.exists_of_comp (F := F) (by positivity) fun _ hg => hg
      exact hI' ▸ hd I' h
  choose! s hsF hs using fun g (hg : g ∈ (· ∘ z) '' F) => hg
  have hinj : Set.InjOn s G := fun g hg g' hg' h => by
    rw [← hs g (hG hg), h, hs g' (hG hg')]
  refine ⟨G.image s, ?_, by rwa [card_image_of_injOn hinj], fun f hf => ?_⟩
  · rw [coe_image]
    exact Set.image_subset_iff.2 fun g hg => hsF g (hG hg)
  obtain ⟨g, hg, hlt⟩ := hcov _ (Set.mem_image_of_mem _ hf)
  refine ⟨s g, mem_image_of_mem s hg, ?_⟩
  have hgz (i : ι) : s g (z i) = g i := congr_fun (hs g (hG hg)) i
  rw [lintegral_empiricalFiniteMeasure_of_measurableSingletonClass,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hn] at hlt
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity),
    inv_mul_lt_iff₀ hn] at hlt
  simpa only [hgz, id, Function.comp_apply] using hlt

/-- **The lower bound** ([van Handel], Lemma 7.40): if `F` shatters the set `I` at scale `ε`, then
`F` contains at least `2 ^ (#I / 8)` functions which pairwise differ by at least `ε` on an eighth
of `I`, in the sense that `#I ε ^ p ≤ 8 ∑ x ∈ I, |f x - g x| ^ p`. -/
theorem exists_finset_separated_of_shatters {I : Finset X} (hI : Shatters F ε I) (hε : 0 < ε)
    (hp : 0 ≤ p) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧ (2 : ℝ) ^ ((#I : ℝ) / 8) ≤ #G ∧
      ∀ f ∈ G, ∀ g ∈ G, f ≠ g → #I * ε ^ p ≤ 8 * ∑ x ∈ I, |f x - g x| ^ p := by
  classical
  obtain ⟨h, hh⟩ := shatters_iff.1 hI
  set e := I.equivFin with he
  let J (w : Fin #I → Bool) : Finset X := I.filter fun x => ∃ hx : x ∈ I, w (e ⟨x, hx⟩) = true
  have hJmem (w : Fin #I → Bool) (i : Fin #I) : (e.symm i : X) ∈ J w ↔ w i = true := by
    simp only [J, mem_filter]
    exact ⟨fun ⟨_, _, h⟩ => by simpa using h,
      fun h => ⟨coe_mem _, coe_mem _, by simpa using h⟩⟩
  choose f hfF hlow hup using fun w => hh (J w) (filter_subset _ _)
  have key (w w' : Fin #I → Bool) (i : Fin #I) (hw : w i = true) (hw' : w' i = false) :
      ε ≤ |f w (e.symm i) - f w' (e.symm i)| := by
    have h1 := hlow w _ ((hJmem w i).2 hw)
    have h2 := hup w' _ (coe_mem (e.symm i)) (by simp [hJmem, hw'])
    rw [abs_sub_comm]
    exact le_trans (by linarith only [h1, h2]) (le_abs_self _)
  have hgap (w w' : Fin #I → Bool) (i : Fin #I) (hi : w i ≠ w' i) :
      ε ≤ |f w (e.symm i) - f w' (e.symm i)| := by
    cases hw : w i <;> cases hw' : w' i
    · exact absurd (hw.trans hw'.symm) hi
    · rw [abs_sub_comm]
      exact key w' w i hw' hw
    · exact key w w' i hw hw'
    exact absurd (hw.trans hw'.symm) hi
  have hfinj : Function.Injective f := fun w w' hww => by
    funext i
    by_contra hi
    have h := hgap w w' i hi
    rw [hww, sub_self, abs_zero] at h
    exact h.not_gt hε
  obtain ⟨C, hCcard, hCsep⟩ := exists_finset_hammingDist #I
  refine ⟨C.image f, ?_, by rwa [card_image_of_injective _ hfinj], ?_⟩
  · rw [coe_image]
    exact Set.image_subset_iff.2 fun w _ => hfF w
  simp only [mem_image]
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
  have hcount : (hammingDist w w' : ℝ) * ε ^ p ≤ ∑ x ∈ I, |f w x - f w' x| ^ p := by
    have hsum : ∑ x ∈ I, |f w x - f w' x| ^ p =
        ∑ i, |f w (e.symm i) - f w' (e.symm i)| ^ p := by
      rw [← sum_coe_sort I fun x => |f w x - f w' x| ^ p]
      exact (Equiv.sum_comp e.symm fun x : I => |f w x - f w' x| ^ p).symm
    rw [hsum, hammingDist, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity)
    exact rpow_le_rpow hε.le (hgap w w' i (mem_filter.1 hi).2) hp
  have h8 : (#I : ℝ) ≤ 8 * hammingDist w w' := by
    exact_mod_cast hCsep hw hw' fun h => hne (by rw [h])
  have := mul_le_mul_of_nonneg_right h8 (rpow_pos_of_pos hε p).le
  linarith only [this, hcount]

end FunctionClass

namespace Set

open FunctionClass

variable {X : Type*} {ε : ℝ} {d : ℕ}

/-- **Covering numbers of VC classes** (Dudley; [van Handel], Theorem 7.16): a class of measurable
sets of VC dimension at most `d` has, for every probability measure `μ` and `0 < ε ≤ 2`, a
subfamily `G` with `log #G ≤ 60 d log (4 / ε)` such that every member of the class differs from
one of `G` on a set of measure less than `ε²`. -/
theorem exists_finset_cover_of_vcDimSet_le {mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] {C : Set (Set X)} (hC : ∀ s ∈ C, MeasurableSet s)
    (hvc : C.vcDimSet ≤ d) (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ G : Finset (Set X), (G : Set (Set X)) ⊆ C ∧ log #G ≤ 60 * d * log (4 / ε) ∧
      ∀ s ∈ C, ∃ t ∈ G, μ.real (symmDiff s t) < ε ^ 2 := by
  set F : Set (X → ℝ) := (fun s => s.indicator 1) '' C with hF
  have hbound : ∀ f ∈ F, ∀ x, |f x| ≤ 1 := by
    rintro _ ⟨s, -, rfl⟩ x
    by_cases hx : x ∈ s <;> simp [hx]
  have hm : ∀ f ∈ F, AEMeasurable f μ := by
    rintro _ ⟨s, hs, rfl⟩
    exact (measurable_one.indicator (hC s hs)).aemeasurable
  have hd : ∀ I : Finset X, Shatters F (ε / 34) I → #I ≤ d := by
    intro I hI
    have h := (Set.vcDimSet_le_iff.1 hvc) I (hI.exists_mem_iff_of_indicator (by positivity))
    exact_mod_cast h
  obtain ⟨G, hGF, hcard, hcov⟩ := exists_finset_cover_of_shatters_card_le (μ := μ) le_rfl hε hε2
    hm hbound hd
  choose! set hsetC hseteq using fun g (hg : g ∈ G) => hGF hg
  have hinj : Set.InjOn set G := fun a ha b hb hab => by
    rw [← hseteq a ha, ← hseteq b hb, hab]
  refine ⟨G.image set, ?_, ?_, fun s hs => ?_⟩
  · rw [coe_image]
    exact Set.image_subset_iff.2 fun g hg => hsetC g hg
  · rw [card_image_of_injOn hinj]
    exact hcard.trans_eq (by ring)
  obtain ⟨g, hg, hlt⟩ := hcov _ ⟨s, hs, rfl⟩
  refine ⟨set g, Finset.mem_image_of_mem set hg, ?_⟩
  have hpt (x : X) :
      ENNReal.ofReal (|s.indicator 1 x - (set g).indicator (1 : X → ℝ) x| ^ (2 : ℝ)) =
        (symmDiff s (set g)).indicator 1 x := by
    by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ set g <;> simp [h1, h2, Set.mem_symmDiff]
  replace hlt : ∫⁻ x, ENNReal.ofReal
      (|s.indicator 1 x - (set g).indicator (1 : X → ℝ) x| ^ (2 : ℝ)) ∂μ <
        ENNReal.ofReal (ε ^ (2 : ℝ)) := by
    simpa only [hseteq g hg] using hlt
  simp only [hpt] at hlt
  rw [lintegral_indicator_one ((hC s hs).symmDiff (hC _ (hsetC g hg))), rpow_two] at hlt
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hlt

end Set

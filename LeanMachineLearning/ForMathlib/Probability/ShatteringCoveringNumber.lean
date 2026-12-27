/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.RandomField.MetricEntropy
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimCovering
import LeanMachineLearning.ForMathlib.Probability.ProductCovering
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Covering numbers of classes which shatter large sets

A class of functions which shatters `N` points at scale `γ` needs exponentially many balls in `L²`
of the uniform law on these points, at every scale `ε < γ / 2` and with arbitrary centers. The bound
`γ / 2` is the natural one: a single function halfway between the two levels has distance `γ / 2`
from all functions which only take the two levels. For classes of sets it follows that the covering
numbers are bounded uniformly in the law if and only if the VC dimension is finite.

## Main results

* `FunctionClass.Shatters.exp_le_card_of_forall_exists_sum_sq_le`: the lower bound.
* `FunctionClass.Shatters.ofReal_exp_le_canonicalCoveringNumber`: the same for covering numbers.
* `Set.vcDimSet_ne_top_tfae_canonicalCoveringNumber`: the characterization for classes of sets.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.9(a), (b).
-/

public section

open Finset MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability

namespace FunctionClass

variable {X : Type*} {F : Set (X → ℝ)} {γ : ℝ}

/-- Below the level `h`, the clipped position of `v` between `h` and `h + γ` is at most the distance
from `v`, in units of `γ`. -/
private lemma clip_sq_le {h u v : ℝ} (hγ : 0 < γ) (hu : u ≤ h) :
    max 0 (min 1 ((v - h) / γ)) ^ 2 ≤ (u - v) ^ 2 / γ ^ 2 := by
  rw [← div_pow, sq_le_sq, abs_of_nonneg (le_max_left _ _)]
  refine max_le (abs_nonneg _) ((min_le_right _ _).trans ?_)
  rw [abs_div, abs_of_pos hγ]
  gcongr
  rw [abs_sub_comm]
  exact (sub_le_sub_left hu _).trans (le_abs_self _)

/-- Above the level `h + γ`, the same for the position counted from the upper level. -/
private lemma one_sub_clip_sq_le {h u v : ℝ} (hγ : 0 < γ) (hu : h + γ ≤ u) :
    (1 - max 0 (min 1 ((v - h) / γ))) ^ 2 ≤ (u - v) ^ 2 / γ ^ 2 := by
  have h0 : 0 ≤ 1 - max 0 (min 1 ((v - h) / γ)) :=
    sub_nonneg.2 (max_le zero_le_one (min_le_left _ _))
  rw [← div_pow, sq_le_sq, abs_of_nonneg h0, sub_le_comm]
  refine le_trans (le_min (sub_le_self _ (by positivity)) ?_) (le_max_right _ _)
  rw [abs_div, abs_of_pos hγ, sub_le_iff_le_add, ← add_div]
  refine (one_le_div hγ).2 ?_
  linarith only [hu, le_abs_self (u - v)]

/-- **Covering a class which shatters `N` points takes exponentially many balls**: let `F` shatter
`I` at scale `γ`, and let every function of `F` have distance at most `ε ≤ γ / 2` in `L²` of the
uniform law on `I` from one of finitely many functions, which need not belong to `F`. Then their
number is at least `exp (2 N (1 / 4 - (ε / γ)²)²)`, where `N = #I`. -/
theorem Shatters.exp_le_card_of_forall_exists_sum_sq_le {I : Finset X} (hI : Shatters F γ I)
    (hγ : 0 < γ) {ε : ℝ} (hε : 0 ≤ ε) (hεγ : ε ≤ γ / 2) {G : Finset (X → ℝ)}
    (hG : ∀ f ∈ F, ∃ g ∈ G, ∑ x ∈ I, (f x - g x) ^ 2 ≤ #I * ε ^ 2) :
    exp (2 * #I * (1 / 4 - (ε / γ) ^ 2) ^ 2) ≤ #G := by
  obtain ⟨h, hh⟩ := shatters_iff.1 hI
  -- the position of `g x` between the levels `h x` and `h x + γ`
  let t (g : X → ℝ) (x : X) : ℝ := max 0 (min 1 ((g x - h x) / γ))
  have ht (g : X → ℝ) (x : X) : t g x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let φ (g : X → ℝ) (x : I) (w : Bool) : ℝ := if w then (1 - t g x) ^ 2 else t g x ^ 2
  have hεγ' : (ε / γ) ^ 2 ≤ 1 / 4 := by
    have h1 : ε / γ ≤ 1 / 2 := (div_le_iff₀ hγ).2 (by linarith only [hεγ])
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by norm_num)
  have key := exp_le_card_of_ae_exists_sum_le (fun _ : I => uniformOn (Set.univ : Set Bool))
    (C := G) (φ := φ) (a := 0) (b := 1) (m := #I * (1 / 4)) (r := #I * (ε / γ) ^ 2)
    (fun g _ x => (measurable_of_finite _).aemeasurable)
    (fun g _ x => .of_forall fun w => by
      have h1 := ht g x
      cases w
      · exact ⟨sq_nonneg _, pow_le_one₀ h1.1 h1.2⟩
      · exact ⟨sq_nonneg _, pow_le_one₀ (sub_nonneg.2 h1.2) (sub_le_self _ h1.1)⟩)
    (by gcongr) (fun g _ => ?_) (.of_forall fun w => ?_)
  · refine le_trans (le_of_eq ?_) key
    congr 1
    rcases (Nat.cast_nonneg (α := ℝ) #I).eq_or_lt with h0 | h0
    · simp [← h0]
    · simp only [Pi.one_apply, Pi.zero_apply, sub_zero, one_pow, sum_const, card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_one]
      field_simp
  · have h1 (x : I) : 1 / 4 ≤ ∫ w, φ g x w ∂uniformOn (Set.univ : Set Bool) := by
      rw [TauCeti.Probability.integral_uniformOn_univ]
      simp only [φ, Fintype.card_bool, Fintype.sum_bool, smul_eq_mul]
      norm_num
      linarith only [sq_nonneg (2 * t g x - 1), show (2 * t g x - 1) ^ 2 =
        2 * ((1 - t g x) ^ 2 + t g x ^ 2) - 1 by ring]
    exact (le_of_eq (by simp)).trans (sum_le_sum fun x _ => h1 x)
  · obtain ⟨f, hf, hlow, hup⟩ := hh ((univ.filter fun x : I => w x = false).map
      (Function.Embedding.subtype _)) fun x hx => by
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact y.property
    obtain ⟨g, hg, hle⟩ := hG f hf
    refine ⟨g, hg, ?_⟩
    have h1 (x : I) : φ g x (w x) ≤ (f x - g x) ^ 2 / γ ^ 2 := by
      cases hw : w x
      · exact clip_sq_le hγ (hlow x (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ x, hw⟩)))
      · refine one_sub_clip_sq_le hγ (hup x x.property fun hx => ?_)
        obtain ⟨y, hy, hyx⟩ := mem_map.1 hx
        have := (mem_filter.1 hy).2
        rw [show y = x from Subtype.ext hyx, hw] at this
        exact Bool.noConfusion this
    refine (sum_le_sum fun x _ => h1 x).trans ?_
    rw [← sum_div, div_pow, mul_div_assoc',
      Finset.sum_coe_sort I fun x => (f x - g x) ^ 2]
    gcongr

/-- **Lower bound for covering numbers**: if the functions `f t` shatter `N` points at scale `γ`,
the covering number at scale `ε ≤ γ / 2` in `L²` of the uniform law on these points is at least
`exp (2 N (1 / 4 - (ε / γ)²)²)`. -/
theorem Shatters.ofReal_exp_le_canonicalCoveringNumber {T : Type*} [MeasurableSpace X]
    {f : T → X → ℝ} (hf : ∀ t, Measurable (f t)) {I : Finset X} (hne : I.Nonempty)
    (hI : Shatters (Set.range f) γ I) (hγ : 0 < γ) {ε : ℝ} (hε : 0 ≤ ε) (hεγ : ε ≤ γ / 2) :
    ENNReal.ofReal (exp (2 * #I * (1 / 4 - (ε / γ) ^ 2) ^ 2)) ≤
      canonicalCoveringNumber f (empiricalFiniteMeasure (Subtype.val : I → X) : Measure X) ε := by
  classical
  have hN : (0 : ℝ) < #I := by exact_mod_cast hne.card_pos
  set B := exp (2 * #I * (1 / 4 - (ε / γ) ^ 2) ^ 2) with hB
  suffices h : ((⌈B⌉₊ : ℕ) : ℕ∞) ≤ canonicalCoveringNumber f
      (empiricalFiniteMeasure (Subtype.val : I → X) : Measure X) ε by
    refine le_trans ?_ (ENat.toENNReal_le.2 h)
    exact (ENNReal.ofReal_le_ofReal (Nat.le_ceil B)).trans_eq (by simp)
  refine le_canonicalCoveringNumber_iff.2 fun C hC => ENat.natCast_le_natCast.2 (Nat.ceil_le.2 ?_)
  refine (hI.exp_le_card_of_forall_exists_sum_sq_le hγ hε hεγ (G := C.image f) ?_).trans
    (by exact_mod_cast card_image_le)
  rintro _ ⟨t, rfl⟩
  obtain ⟨c, hc, h⟩ := hC t
  refine ⟨f c, mem_image_of_mem f hc, ?_⟩
  have hm : Measurable fun x => (f t x - f c x) ^ 2 := ((hf t).sub (hf c)).pow_const 2
  rw [canonicalDist_def, sqrt_le_left hε,
    integral_empiricalFiniteMeasure hm.stronglyMeasurable] at h
  rw [Fintype.card_coe, smul_eq_mul, inv_mul_le_iff₀ hN] at h
  exact (Finset.sum_coe_sort I fun x => (f t x - f c x) ^ 2).symm.trans_le h

end FunctionClass

namespace Set

open FunctionClass Filter

variable {X : Type*} [MeasurableSpace X] {C : Set (Set X)}

/-- **The distribution-free covering numbers are finite exactly for classes of finite VC
dimension.** For a class of measurable sets the following are equivalent: the VC dimension is
finite; for every `ε > 0` the covering numbers in `L²(μ)` at scale `ε` are bounded uniformly in the
law `μ`; this holds for one `ε < 1 / 2`. -/
theorem vcDimSet_ne_top_tfae_canonicalCoveringNumber (hC : ∀ A ∈ C, MeasurableSet A) :
    [C.vcDimSet ≠ ⊤,
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ μ : Measure X, IsProbabilityMeasure μ →
        canonicalCoveringNumber (fun A : C => A.val.indicator (1 : X → ℝ)) μ ε ≤ K,
      ∃ ε < (1 / 2 : ℝ), ∃ K : ℕ, ∀ μ : Measure X, IsProbabilityMeasure μ →
        canonicalCoveringNumber (fun A : C => A.val.indicator (1 : X → ℝ)) μ ε ≤ K].TFAE := by
  classical
  tfae_have 1 → 2 := fun h ε hε => by
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
    have hε' : 0 < min ε 2 := lt_min hε two_pos
    refine ⟨⌊exp ((2 + 2) * d * log (2 * √(1 + 2 / 2) / min ε 2))⌋₊, fun μ hμ => ?_⟩
    obtain ⟨G, hGC, hcard, hG⟩ := exists_finset_cover_of_vcDimSet_le (μ := μ)
      (fun A hA => (hC A hA).nullMeasurableSet) hd.ge hε' (min_le_right _ _) two_pos
    refine (canonicalCoveringNumber_le_card (C := G.subtype (· ∈ C)) fun A => ?_).trans ?_
    · obtain ⟨B, hB, hlt⟩ := hG A A.property
      refine ⟨⟨B, hGC hB⟩, mem_subtype.2 hB, ?_⟩
      have h1 (x : X) : (A.val.indicator (1 : X → ℝ) x - B.indicator 1 x) ^ 2 =
          (symmDiff A.val B).indicator 1 x := by
        by_cases h1 : x ∈ A.val <;> by_cases h2 : x ∈ B <;> simp [h1, h2, Set.mem_symmDiff]
      rw [canonicalDist_def]
      simp only [h1]
      rw [integral_indicator_one ((hC _ A.property).symmDiff (hC _ (hGC hB)))]
      exact sqrt_le_iff.2 ⟨hε.le, hlt.le.trans (by gcongr; exact min_le_left _ _)⟩
    · rw [card_subtype, filter_true_of_mem fun A hA => hGC hA]
      refine ENat.natCast_le_natCast.2 (Nat.le_floor ?_)
      rcases Nat.eq_zero_or_pos #G with h0 | h0
      · simp [h0, (exp_pos _).le]
      · exact (log_le_iff_le_exp (by exact_mod_cast h0)).1 hcard
  tfae_have 2 → 3 := fun h => ⟨1 / 4, by norm_num, h _ (by norm_num)⟩
  tfae_have 3 → 1 := fun ⟨ε, hε, K, hK⟩ htop => by
    set δ := max ε 0 with hδ
    have hδ2 : δ < 1 / 2 := max_lt hε (by norm_num)
    have hδ0 : 0 ≤ δ := le_max_right _ _
    have hpos : 0 < 2 * (1 / 4 - δ ^ 2) ^ 2 := by
      have : 0 < 1 / 4 - δ ^ 2 := by nlinarith only [hδ2, hδ0]
      positivity
    have hlim : Tendsto (fun N : ℕ => exp (N * (2 * (1 / 4 - δ ^ 2) ^ 2))) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    obtain ⟨N, h1, hN⟩ := ((hlim.eventually_gt_atTop (K : ℝ)).and (eventually_gt_atTop 0)).exists
    obtain ⟨I, hI, hs⟩ := (Set.natCast_lt_vcDimSet_iff (n := N - 1) (C := C)).1
      (htop ▸ ENat.natCast_lt_top _)
    replace hI : #I = N := by omega
    have hne : I.Nonempty := card_pos.1 (by omega)
    have : Nonempty I := hne.to_subtype
    have hrange : Set.range (fun A : C => A.val.indicator (1 : X → ℝ)) =
        (fun A => A.indicator 1) '' C := by
      rw [Set.image_eq_range]
    have h2 := Shatters.ofReal_exp_le_canonicalCoveringNumber
      (fun A : C => measurable_one.indicator (hC _ A.property)) hne (γ := 1)
      (hrange ▸ (shatters_image_indicator_iff one_pos le_rfl).2 hs) one_pos hδ0 hδ2.le
    have h3 := (canonicalCoveringNumber_antitone (le_max_left ε 0)).trans
      (hK (empiricalFiniteMeasure (Subtype.val : I → X) : Measure X) inferInstance)
    have h4 := h2.trans (by exact_mod_cast h3 : _ ≤ ((K : ℕ) : ENNReal))
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff K.cast_nonneg, div_one, hI] at h4
    exact (h1.trans_le ((le_of_eq (by ring_nf)).trans h4)).false
  tfae_finish

end Set

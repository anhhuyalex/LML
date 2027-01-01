/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.CountableUnionBound
import LeanMachineLearning.ForMathlib.Probability.Moments.MixedTailChaining
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Entropy bounds for processes with increments of sub-gamma type

Let `X t`, `t : T`, be a process, and let `f` and `g` be maps of `T` into two metric spaces. Let the
increments `X s - X t` have a drift of at most `a d(f s, f t)`, a Gaussian part of the size
`σ d(f s, f t)` and an exponential part of the size `c d(g s, g t)`. This file bounds the supremum
of `X t - X t₀` by the entropy numbers, and by the entropy integrals, of both images.

The example is a quadratic form in Gaussian variables, as a function of its matrix: the two
distances are the Hilbert–Schmidt norm and the operator norm.

## Main results

* `ProbabilityTheory.exists_admissible_net_of_two_covers`: one sequence of nets for two distances.
* `ProbabilityTheory.measure_exists_lt_sub_le_of_entropyNumbers`,
  `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_of_entropyNumbers`: the tail and the mean from the
  entropy numbers.
* `ProbabilityTheory.measure_exists_lt_sub_le_of_lintegral_log`,
  `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_of_lintegral_log`: the tail and the mean from the
  entropy integrals.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.1 and 13.10.
-/

public section

open MeasureTheory Metric Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}
  {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {f : T → E₁} {g : T → E₂}
  {t₀ : T} {a σ c u : ℝ≥0}

/-- **Admissible nets for two distances.** Covers of the images of a finite set `F` under two maps,
with at most `2 ^ 2 ^ n` balls of the radii `r n` and `q n`, give an admissible sequence of nets in
`F`. The cells of both covers are intersected, and the net of the level `n + 1` has one point in
each cell. -/
theorem exists_admissible_net_of_two_covers (f : T → E₁) (g : T → E₂) (F : Finset T) (t₀ : T)
    {C : ℕ → Finset E₁} {D : ℕ → Finset E₂} {r q : ℕ → ℝ≥0} (hC : ∀ n, (C n).card ≤ 2 ^ 2 ^ n)
    (hD : ∀ n, (D n).card ≤ 2 ^ 2 ^ n) (hCr : ∀ n, ∀ t ∈ F, ∃ c ∈ C n, nnDist (f t) c ≤ r n)
    (hDq : ∀ n, ∀ t ∈ F, ∃ c ∈ D n, nnDist (g t) c ≤ q n) :
    ∃ net : ℕ → F → T, (∀ n, (range (net n)).Finite) ∧ (∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n) ∧
      (∀ i, net 0 i = t₀) ∧ (∀ n > F.card, ∀ i, net n i = i) ∧
      ∀ n (i : F), nnDist (f i) (f (net (n + 1) i)) ≤ 2 * r n ∧
        nnDist (g i) (g (net (n + 1) i)) ≤ 2 * q n := by
  choose c hcC hcr using fun (n : ℕ) (i : F) ↦ hCr n i i.property
  choose e heD heq using fun (n : ℕ) (i : F) ↦ hDq n i i.property
  let cell (n : ℕ) (i : F) : C n × D n := (⟨c n i, hcC n i⟩, ⟨e n i, heD n i⟩)
  have hrep (n : ℕ) : ∃ rep : C n × D n → T, ∀ i, ∃ j : F, rep (cell n i) = j ∧
      cell n j = cell n i := by
    classical
    refine ⟨fun p ↦ if h : ∃ j, cell n j = p then h.choose else t₀, fun i ↦ ?_⟩
    have h : ∃ j, cell n j = cell n i := ⟨i, rfl⟩
    exact ⟨h.choose, dite_eq_left h, h.choose_spec⟩
  choose rep hrep using hrep
  let net : ℕ → F → T
    | 0, _ => t₀
    | n + 1, i => if n < F.card then rep n (cell n i) else i
  have hlt {n : ℕ} (hn : n < F.card) : net (n + 1) = rep n ∘ cell n :=
    funext fun i ↦ ite_eq_left hn
  have hge {n : ℕ} (hn : ¬n < F.card) : net (n + 1) = (↑) := funext fun i ↦ ite_eq_right hn
  refine ⟨net, fun n ↦ finite_range _, fun n ↦ ?_, fun i ↦ rfl, fun n hn i ↦ ?_, fun n i ↦ ?_⟩
  · rcases n with _ | n
    · refine (ncard_le_ncard (t := {t₀}) (range_subset_iff.2 fun i ↦ rfl)).trans ?_
      simp
    by_cases hn : n < F.card
    · rw [hlt hn]
      refine (ncard_le_ncard (range_comp_subset_range _ _) (finite_range _)).trans ?_
      rw [← Nat.card_coe_set_eq]
      refine (Finite.card_range_le _).trans ?_
      have h1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      simp only [Nat.card_prod, h1, pow_add]
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Nat.mul_le_mul (hC n) (hD n)
    · rw [hge hn, ← Nat.card_coe_set_eq]
      refine (Finite.card_range_le _).trans ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (n + 1) < 2 ^ 2 ^ (n + 1) := Nat.lt_two_pow_self
      omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    rw [Nat.succ_eq_add_one, hge (by omega)]
  · by_cases hn : n < F.card
    · obtain ⟨j, hj, hji⟩ := hrep n i
      rw [hlt hn, Function.comp_apply, hj]
      have h1 : c n j = c n i := congrArg (fun p ↦ (p.1 : E₁)) hji
      have h2 : e n j = e n i := congrArg (fun p ↦ (p.2 : E₂)) hji
      rw [two_mul, two_mul]
      refine ⟨(nnDist_triangle_right _ _ (c n i)).trans (add_le_add (hcr n i) ?_),
        (nnDist_triangle_right _ _ (e n i)).trans (add_le_add (heq n i) ?_)⟩
      · exact h1 ▸ hcr n j
      · exact h2 ▸ heq n j
    · rw [hge hn, nnDist_self, nnDist_self]
      exact ⟨zero_le, zero_le⟩

/-- The chaining sum for radii shifted by one level, if a weight is at most `K` times the one
before. -/
private lemma tsum_mul_shift_le {w ρ r : ℕ → ℝ≥0∞} {K : ℝ≥0∞} (hw : ∀ n, w (n + 1) ≤ K * w n)
    (h0 : ρ 0 ≤ r 0) (hρ : ∀ n, ρ (n + 1) ≤ 2 * r n) :
    ∑' n, w n * (ρ (n + 1) + ρ n) ≤ (3 + 2 * K) * ∑' n, w n * r n := by
  have h1 : ∑' n, w n * ρ (n + 1) ≤ 2 * ∑' n, w n * r n := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun n ↦ (mul_le_mul_right (hρ n) _).trans_eq (by ring)
  have h2 : ∑' n, w (n + 1) * ρ (n + 1) ≤ 2 * K * ∑' n, w n * r n := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun n ↦ (mul_le_mul' (hw n) (hρ n)).trans_eq (by ring)
  have h3 : w 0 * ρ 0 ≤ ∑' n, w n * r n := 
    (mul_le_mul_right h0 _).trans (le_tsum (fun n ↦ w n * r n) 0)
  simp only [mul_add]
  rw [tsum_add, tsum_eq_zero_add' (f := fun n ↦ w n * ρ n) CompleteLattice.summable]
  refine (add_le_add h1 (add_le_add h3 h2)).trans_eq (by ring)

/-- The chaining sum of the links, for links of length at most `ρ (n + 1) + ρ n` in the first
distance and `τ (n + 1) + τ n` in the second one. -/
private lemma tsum_links_le {x y ρ τ r q : ℕ → ℝ≥0} (hx : ∀ n, x n ≤ ρ (n + 1) + ρ n)
    (hy : ∀ n, y n ≤ τ (n + 1) + τ n) (hρ0 : ρ 0 ≤ r 0) (hρ : ∀ n, ρ (n + 1) ≤ 2 * r n)
    (hτ0 : τ 0 ≤ q 0) (hτ : ∀ n, τ (n + 1) ≤ 2 * q n) :
    ∑' n, ((a * x n + NNReal.sqrt (2 * (4 * 2 ^ n)) * (σ * x n) + 4 * 2 ^ n * (c * y n) : ℝ≥0) :
      ℝ≥0∞) ≤ 5 * a * ∑' n, (r n : ℝ≥0∞) + 17 * σ * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * r n +
        28 * c * ∑' n, 2 ^ n * (q n : ℝ≥0∞) := by
  have hsum {w : ℕ → ℝ≥0∞} {K : ℝ≥0∞} {ρ r : ℕ → ℝ≥0} (h0 : ρ 0 ≤ r 0)
      (hρ : ∀ n, ρ (n + 1) ≤ 2 * r n) (hw : ∀ n, w (n + 1) ≤ K * w n) :
      ∑' n, w n * ((ρ (n + 1) : ℝ≥0∞) + ρ n) ≤ (3 + 2 * K) * ∑' n, w n * r n :=
    tsum_mul_shift_le (ρ := fun n ↦ ρ n) (r := fun n ↦ r n) hw (ENNReal.coe_le_coe.2 h0)
      fun n ↦ by exact_mod_cast ENNReal.coe_le_coe.2 (hρ n)
  have hsum1 := hsum (w := fun _ ↦ 1) (K := 1) hρ0 hρ fun n ↦ by simp
  have hsum2 := hsum (w := fun n ↦ (NNReal.sqrt (2 ^ n) : ℝ≥0∞))
    (K := ((3 / 2 : ℝ≥0) : ℝ≥0∞)) hρ0 hρ
    fun n ↦ by
      rw [← ENNReal.coe_mul, pow_succ, NNReal.sqrt_mul, mul_comm]
      refine ENNReal.coe_le_coe.2 (mul_le_mul_left (NNReal.sqrt_le_iff_le_sq.2 ?_) _)
      rw [← NNReal.coe_le_coe]
      norm_num
  have hsum3 := hsum (w := fun n ↦ (2 : ℝ≥0∞) ^ n) (K := 2) hτ0 hτ fun n ↦ (pow_succ' 2 n).le
  have hsqrt (n : ℕ) : NNReal.sqrt (2 * (4 * 2 ^ n)) ≤ 17 / 6 * NNReal.sqrt (2 ^ n) := by
    rw [← mul_assoc, NNReal.sqrt_mul]
    refine mul_le_mul_left (NNReal.sqrt_le_iff_le_sq.2 ?_) _
    rw [← NNReal.coe_le_coe]
    norm_num
  have hterm (n : ℕ) : ((a * x n +
      NNReal.sqrt (2 * (4 * 2 ^ n)) * (σ * x n) +
      4 * 2 ^ n * (c * y n) : ℝ≥0) : ℝ≥0∞) ≤
      a * (1 * ((ρ (n + 1) : ℝ≥0∞) + ρ n)) +
        ((17 / 6 : ℝ≥0) : ℝ≥0∞) * σ *
          ((NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ((ρ (n + 1) : ℝ≥0∞) + ρ n)) +
        4 * c * (2 ^ n * ((τ (n + 1) : ℝ≥0∞) + τ n)) := by
    have : a * x n +
      NNReal.sqrt (2 * (4 * 2 ^ n)) * (σ * x n) +
      4 * 2 ^ n * (c * y n) ≤
      a * (1 * (ρ (n + 1) + ρ n)) +
        17 / 6 * σ * (NNReal.sqrt (2 ^ n) * (ρ (n + 1) + ρ n)) +
        4 * c * (2 ^ n * (τ (n + 1) + τ n)) := by
      rw [one_mul]
      refine add_le_add (add_le_add (mul_le_mul_right (hx n) _) ?_) ?_
      · exact (mul_le_mul' (hsqrt n) (mul_le_mul_right (hx n) σ)).trans_eq (by ring)
      · exact (mul_le_mul_right (mul_le_mul_right (hy n) c) _).trans_eq (by ring)
    exact_mod_cast ENNReal.coe_le_coe.2 this
  refine (tsum_le_tsum hterm).trans ?_
  have hsplit (x y z : ℕ → ℝ≥0∞) (α β γ : ℝ≥0∞) : ∑' n, (α * x n + β * y n + γ * z n) =
      α * ∑' n, x n + β * ∑' n, y n + γ * ∑' n, z n := by
    simp only [tsum_add, ENNReal.tsum_mul_left]
  rw [hsplit]
  have e1 : (17 / 6 : ℝ≥0) * (3 + 2 * (3 / 2)) = (17 : ℝ≥0) := by
    rw [← NNReal.coe_inj]; push_cast; norm_num
  have e1' : ((17 / 6 : ℝ≥0) : ℝ≥0∞) * (3 + 2 * ((3 / 2 : ℝ≥0) : ℝ≥0∞)) = 17 := by
    exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) e1
  refine (add_le_add (add_le_add (mul_le_mul_right hsum1 _) (mul_le_mul_right hsum2 _))
    (mul_le_mul_right hsum3 _)).trans_eq ?_
  rw [← e1']
  simp only [one_mul]
  ring

/-- The bound for a finite set and given covers of its two images. -/
private lemma measure_exists_mem_lt_sub_le_of_two_covers {S : ℝ≥0}
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist (f s) (f t))
      ((σ * nnDist (f s) (f t)) ^ 2) (c * nnDist (g s) (g t)) μ)
    (F : Finset T) {C : ℕ → Finset E₁} {D : ℕ → Finset E₂} {r q : ℕ → ℝ≥0}
    (hC : ∀ n, (C n).card ≤ 2 ^ 2 ^ n) (hD : ∀ n, (D n).card ≤ 2 ^ 2 ^ n)
    (hCr : ∀ n, ∀ t ∈ F, ∃ c ∈ C n, nnDist (f t) c ≤ r n)
    (hDq : ∀ n, ∀ t ∈ F, ∃ c ∈ D n, nnDist (g t) c ≤ q n)
    (hr0 : ∀ t ∈ F, nnDist (f t) (f t₀) ≤ r 0) (hq0 : ∀ t ∈ F, nnDist (g t) (g t₀) ≤ q 0)
    (hS : 5 * a * ∑' n, (r n : ℝ≥0∞) + 17 * σ * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * r n +
      28 * c * ∑' n, 2 ^ n * (q n : ℝ≥0∞) ≤ S) (hu : 1 ≤ u) :
    μ {ω | ∃ t ∈ F, (u * S : ℝ) < X t ω - X t₀ ω} ≤ ENNReal.ofReal (exp (-u)) := by
  obtain ⟨net, hfin, hcard, h0, hex, hdist⟩ :=
    exists_admissible_net_of_two_covers f g F t₀ hC hD hCr hDq
  let ρ (r : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 := if n = 0 then r 0 else 2 * r (n - 1)
  have hρ1 (n : ℕ) (i : F) : nnDist (f i) (f (net n i)) ≤ ρ r n := by
    rcases n with _ | n
    · simpa [ρ, h0] using hr0 i i.property
    · simpa [ρ] using (hdist n i).1
  have hρ2 (n : ℕ) (i : F) : nnDist (g i) (g (net n i)) ≤ ρ q n := by
    rcases n with _ | n
    · simpa [ρ, h0] using hq0 i i.property
    · simpa [ρ] using (hdist n i).2
  have hl1 (n : ℕ) (i : F) : nnDist (f (net (n + 1) i)) (f (net n i)) ≤ ρ r (n + 1) + ρ r n :=
    (nnDist_triangle_left _ _ (f i)).trans (add_le_add (hρ1 _ i) (hρ1 _ i))
  have hl2 (n : ℕ) (i : F) : nnDist (g (net (n + 1) i)) (g (net n i)) ≤ ρ q (n + 1) + ρ q n :=
    (nnDist_triangle_left _ _ (g i)).trans (add_le_add (hρ2 _ i) (hρ2 _ i))
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_lt_sub_le_of_admissible_of_hasSubgammaMGF (X := X) (t₀ := t₀) (S := S)
      (a := fun s t ↦ a * nnDist (f s) (f t)) (d := fun s t ↦ σ * nnDist (f s) (f t))
      (b := fun s t ↦ c * nnDist (g s) (g t)) (net := net) (fun s t ↦ by simpa using h s t)
      hfin hcard h0 (fun i ↦ ?_) hu)
  · obtain ⟨t, ht, htS⟩ := hω
    refine ⟨⟨t, ht⟩, F.card + 1, ?_⟩
    rwa [hex _ (by omega)]
  refine (tsum_links_le (a := a) (σ := σ) (c := c) (fun n ↦ hl1 n i) (fun n ↦ hl2 n i)
    (by simp [ρ]) (fun n ↦ by simp [ρ]) (by simp [ρ]) fun n ↦ by simp [ρ]).trans hS

/-- Covers whose radii are close to given bounds for the entropy numbers. -/
private lemma exists_finset_covers_of_iInf_le {E : Type*} [PseudoMetricSpace E] {f : T → E}
    (F : Finset T) {e : ℕ → ℝ≥0∞} (h₀ : ∀ t, edist (f t) (f t₀) ≤ e 0)
    (he : ∀ n ≠ 0, ⨅ (ε : ℝ≥0)
      (_ : externalCoveringNumber ε (range f) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞) ≤ e n)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ (r : ℕ → ℝ≥0) (C : ℕ → Finset E), (∀ n, (C n).card ≤ 2 ^ 2 ^ n) ∧
      (∀ n, ∀ t ∈ F, ∃ c ∈ C n, nnDist (f t) c ≤ r n) ∧ (∀ t ∈ F, nnDist (f t) (f t₀) ≤ r 0) ∧
      ∀ n, (r n : ℝ≥0∞) ≤ e n + η * 4⁻¹ ^ n := by
  set R := F.sup fun t ↦ nnDist (f t) (f t₀) with hR
  have hRt (t : T) (ht : t ∈ F) : nnDist (f t) (f t₀) ≤ R :=
    Finset.le_sup (f := fun t ↦ nnDist (f t) (f t₀)) ht
  have hn (n : ℕ) (hn : n ≠ 0) : ∃ (r : ℝ≥0) (C : Finset E), C.card ≤ 2 ^ 2 ^ n ∧
      (∀ t ∈ F, ∃ c ∈ C, nnDist (f t) c ≤ r) ∧ (r : ℝ≥0∞) ≤ e n + η * 4⁻¹ ^ n := by
    set ι := ⨅ (ε : ℝ≥0)
      (_ : externalCoveringNumber ε (f '' F) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞) with hι
    have hιR : ι ≤ R := iInf_externalCoveringNumber_le_of_forall_nnDist_le (t₀ := f t₀)
      (forall_mem_image.2 hRt) n
    have hιe : ι ≤ e n := le_trans (iInf_mono fun ε ↦ iInf_mono' fun h ↦
      ⟨(externalCoveringNumber_mono_set (image_subset_range f F)).trans h, le_rfl⟩) (he n hn)
    have hlt : ι < ι + η * 4⁻¹ ^ n :=
      ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.coe_ne_top hιR)
        (mul_ne_zero (by simpa using hη.ne') (by simp))
    nth_rewrite 1 [hι] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨r, hr, hrlt⟩ := hlt
    obtain ⟨C, hC, hcov⟩ := exists_finset_cover_of_externalCoveringNumber_le hr
    exact ⟨r, C, hC, fun t ht ↦ hcov _ (mem_image_of_mem f ht),
      hrlt.le.trans (add_le_add_left hιe _)⟩
  choose! r C hC hcov hr using hn
  refine ⟨fun n ↦ if n = 0 then R else r n, fun n ↦ if n = 0 then {f t₀} else C n,
    fun n ↦ ?_, fun n t ht ↦ ?_, fun t ht ↦ by simpa using hRt t ht, fun n ↦ ?_⟩ <;>
    rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simpa [hn] using hC n hn
  · simpa using hRt t ht
  · simpa [hn] using hcov n hn t ht
  · simp only [ite_true]
    rw [hR, ENNReal.coe_finset_sup]
    refine (Finset.sup_le fun t _ ↦ ?_).trans le_self_add
    rw [← eDist_nnDist]
    exact h₀ t
  · simpa [hn] using hr n hn

/-- The errors `η / 4 ^ n` of the radii have a small sum. -/
private lemma tsum_mul_radius_le {w e : ℕ → ℝ≥0∞} {r : ℕ → ℝ≥0} {η : ℝ≥0} (hw : ∀ n, w n ≤ 2 ^ n)
    (hr : ∀ n, (r n : ℝ≥0∞) ≤ e n + η * 4⁻¹ ^ n) :
    ∑' n, w n * (r n : ℝ≥0∞) ≤ ∑' n, w n * e n + 2 * η := by
  have hgeo : ∑' n : ℕ, (η : ℝ≥0∞) * 2⁻¹ ^ n = 2 * η := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact mul_comm _ _
  have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc]
    rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [← hgeo, ← tsum_add]
  refine tsum_le_tsum fun n ↦ (mul_le_mul_right (hr n) _).trans ?_
  rw [mul_add, mul_left_comm, ← h24, mul_pow]
  exact add_le_add_right (mul_le_mul_right (mul_le_mul_left (hw n) _) _) _

/-- The level `u (E + K η)` decreases to `u E` as `η` decreases to zero. -/
private lemma isGLB_image_mul_add (u K : ℝ≥0) (E : ℝ≥0∞) :
    IsGLB ((fun η : ℝ≥0 ↦ (u : ℝ≥0∞) * (E + K * η)) '' Ioi 0) (u * E) := by
  refine ⟨forall_mem_image.2 fun η _ ↦ mul_le_mul_right le_self_add _, fun b hb ↦
    ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  have hK : 0 < u * K + 1 := by positivity
  refine (hb (mem_image_of_mem _ (mem_Ioi.2 (div_pos hε hK)))).trans ?_
  rw [mul_add]
  gcongr
  have h1 : u * (K * (ε / (u * K + 1))) ≤ ε := by
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hK, mul_comm]
    gcongr
    exact le_self_add
  exact_mod_cast h1

/-- **Chaining with entropy numbers of two distances.** Let `X s - X t - a d₁(s, t)` be sub-gamma
with the variance factor `(σ d₁(s, t)) ^ 2` and the scale `c d₂(s, t)`, where `d₁` and `d₂` are the
distances of the images under two maps `f` and `g`. Let `e₁ n` and `e₂ n` be at least the `n`-th
entropy numbers of the images for `n ≥ 1`, and at least the radii around the images of `t₀` for
`n = 0`. With `E = 5 a ∑ e₁ n + 17 σ ∑ √(2 ^ n) e₁ n + 28 c ∑ 2 ^ n e₂ n`, the supremum of
`X t - X t₀` exceeds `u E` with probability at most `exp (-u)`, for all `u ≥ 1`. -/
theorem measure_exists_lt_sub_le_of_entropyNumbers [Countable T]
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist (f s) (f t))
      ((σ * nnDist (f s) (f t)) ^ 2) (c * nnDist (g s) (g t)) μ)
    {e₁ e₂ : ℕ → ℝ≥0∞} (h₁ : ∀ t, edist (f t) (f t₀) ≤ e₁ 0) (h₂ : ∀ t, edist (g t) (g t₀) ≤ e₂ 0)
    (he₁ : ∀ n ≠ 0, ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (range f) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)),
      (ε : ℝ≥0∞) ≤ e₁ n)
    (he₂ : ∀ n ≠ 0, ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (range g) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)),
      (ε : ℝ≥0∞) ≤ e₂ n) (hu : 1 ≤ u) :
    μ {ω | ∃ t, u * (5 * a * ∑' n, e₁ n + 17 * σ * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * e₁ n +
      28 * c * ∑' n, 2 ^ n * e₂ n) < ENNReal.ofReal (X t ω - X t₀ ω)} ≤
        ENNReal.ofReal (exp (-u)) := by
  simp only [ofPred_exists]
  refine measure_iUnion_le_of_forall_finset fun F ↦ ?_
  have hset (E : ℝ≥0∞) : ⋃ t ∈ F, {ω | u * E < ENNReal.ofReal (X t ω - X t₀ ω)} =
      {ω | u * E < ⨆ t ∈ F, ENNReal.ofReal (X t ω - X t₀ ω)} := by
    ext ω
    simp [lt_iSup_iff]
  rw [hset]
  refine μ.measure_setOf_lt_le_of_isGLB (S := (fun η : ℝ≥0 ↦ (u : ℝ≥0∞) * (_ +
    (2 * (5 * a + 17 * σ + 28 * c) : ℝ≥0) * η)) '' Ioi 0) (forall_mem_image.2 fun η hη ↦ ?_)
    (isGLB_image_mul_add _ _ _)
  obtain ⟨r, C, hC, hCr, hr0, hr⟩ := exists_finset_covers_of_iInf_le F h₁ he₁ hη
  obtain ⟨q, D, hD, hDq, hq0, hq⟩ := exists_finset_covers_of_iInf_le F h₂ he₂ hη
  set S' := 5 * a * ∑' n, (r n : ℝ≥0∞) + 17 * σ * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * r n +
      28 * c * ∑' n, 2 ^ n * (q n : ℝ≥0∞) with hS'
  have hle : S' ≤ 5 * a * ∑' n, e₁ n + 17 * σ * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * e₁ n +
      28 * c * ∑' n, 2 ^ n * e₂ n + (2 * (5 * a + 17 * σ + 28 * c) : ℝ≥0) * η := by
    have h1 := tsum_mul_radius_le (w := fun _ ↦ 1) (fun n ↦ one_le_pow₀ one_le_two) hr
    have h2 := tsum_mul_radius_le (w := fun n ↦ (NNReal.sqrt (2 ^ n) : ℝ≥0∞)) (fun n ↦ by
      exact_mod_cast NNReal.sqrt_le_iff_le_sq.2
        (le_self_pow₀ (one_le_pow₀ (one_le_two (α := ℝ≥0))) two_ne_zero)) hr
    have h3 := tsum_mul_radius_le (w := fun n ↦ (2 : ℝ≥0∞) ^ n) (fun n ↦ le_rfl) hq
    simp only [one_mul] at h1
    refine (add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _))
      (mul_le_mul_right h3 _)).trans_eq ?_
    push_cast
    ring
  rcases eq_or_ne S' ∞ with htop | htop
  · rw [htop, top_le_iff] at hle
    have hu0 : (u : ℝ≥0∞) ≠ 0 := by simpa using (zero_lt_one.trans_le hu).ne'
    rw [hle, ENNReal.mul_top hu0]
    simp
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_exists_mem_lt_sub_le_of_two_covers
    (S := S'.toNNReal) h F hC hD hCr hDq hr0 hq0 (ENNReal.coe_toNNReal htop).ge hu)
  have hω' := (mul_le_mul_right hle (u : ℝ≥0∞)).trans_lt hω
  simp only [lt_iSup_iff] at hω'
  obtain ⟨t, ht, hlt⟩ := hω'
  exact ⟨t, ht, mul_toNNReal_lt_of_mul_lt_ofReal htop hlt⟩

/-- **The mean for entropy numbers of two distances** (Boucheron, Lugosi and Massart, Exercise 13.1,
in a corrected form). The sums start with the radii `e₁ 0` and `e₂ 0`, which are missing in the
book. -/
theorem lintegral_iSup_ofReal_sub_le_of_entropyNumbers [Countable T]
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist (f s) (f t))
      ((σ * nnDist (f s) (f t)) ^ 2) (c * nnDist (g s) (g t)) μ)
    {e₁ e₂ : ℕ → ℝ≥0∞} (h₁ : ∀ t, edist (f t) (f t₀) ≤ e₁ 0) (h₂ : ∀ t, edist (g t) (g t₀) ≤ e₂ 0)
    (he₁ : ∀ n ≠ 0, ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (range f) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)),
      (ε : ℝ≥0∞) ≤ e₁ n)
    (he₂ : ∀ n ≠ 0, ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (range g) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)),
      (ε : ℝ≥0∞) ≤ e₂ n) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ ≤ 2 * (5 * a * ∑' n, e₁ n +
      17 * σ * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * e₁ n + 28 * c * ∑' n, 2 ^ n * e₂ n) := by
  refine (lintegral_iSup_le_of_forall_measure_exists_lt_le (κ := 1) (h t₀ t₀).measure_univ_le_one
    fun u hu ↦ ?_).trans_eq (by rw [ENNReal.coe_one, one_add_one_eq_two])
  refine (measure_exists_lt_sub_le_of_entropyNumbers h h₁ h₂ he₁ he₂ hu).trans ?_
  exact le_mul_of_one_le_left zero_le (by simp)

/-- The entropy numbers of the image of a map, with the radius around one point as the first
one. -/
private lemma exists_entropyNumbers {E : Type*} [PseudoMetricSpace E] (f : T → E) (t₀ : T) :
    ∃ e : ℕ → ℝ≥0∞, (∀ t, edist (f t) (f t₀) ≤ e 0) ∧
      (∀ n ≠ 0, ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (range f) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)),
        (ε : ℝ≥0∞) ≤ e n) ∧
      ∀ n (ε : ℝ≥0), (ε : ℝ≥0∞) < e n / 2 →
        ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ externalCoveringNumber ε (range f) := by
  refine ⟨fun n ↦ if n = 0 then ⨆ x ∈ range f, edist x (f t₀) else
    ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (range f) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞),
    fun t ↦ ?_, fun n hn ↦ by simp [hn], fun n ε hε ↦ ?_⟩
  · exact le_iSup₂ (f := fun x (_ : x ∈ range f) ↦ edist x (f t₀)) (f t) (mem_range_self t)
  refine two_pow_two_pow_le_externalCoveringNumber (n := n) (mem_range_self t₀)
    (lt_of_lt_of_le hε ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simpa only [ite_eq_right hn] using ENNReal.half_le_self

/-- **Chaining with the entropy integrals of two distances** (Boucheron, Lugosi and Massart,
Exercise 13.10, for general processes). The Gaussian part of the increments contributes the integral
of the square root of the entropy in the distance `d₁`, and the exponential part the integral of the
entropy in the distance `d₂`. -/
theorem measure_exists_lt_sub_le_of_lintegral_log [Countable T]
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist (f s) (f t))
      ((σ * nnDist (f s) (f t)) ^ 2) (c * nnDist (g s) (g t)) μ) (t₀ : T) (hu : 1 ≤ u) :
    μ {ω | ∃ t, u * (170 * (a + σ) * (∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log
        (externalCoveringNumber ε.toNNReal (range f) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
      168 * c * ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log
        (externalCoveringNumber ε.toNNReal (range g) : ℝ≥0∞)).toENNReal) <
          ENNReal.ofReal (X t ω - X t₀ ω)} ≤ ENNReal.ofReal (exp (-u)) := by
  obtain ⟨e₁, h₁, he₁, hN₁⟩ := exists_entropyNumbers f t₀
  obtain ⟨e₂, h₂, he₂, hN₂⟩ := exists_entropyNumbers g t₀
  refine le_trans (measure_mono fun ω hω ↦ hω.imp fun t ht ↦
    lt_of_le_of_lt (mul_le_mul_right ?_ _) ht)
    (measure_exists_lt_sub_le_of_entropyNumbers h h₁ h₂ he₁ he₂ hu)
  have hhalf (w e : ℕ → ℝ≥0∞) : ∑' n, w n * e n = 2 * ∑' n, w n * (e n / 2) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_left_comm, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hI₁ := mul_le_mul_right (tsum_sqrt_two_pow_mul_le_lintegral_sqrt_log hN₁) 2
  have hI₂ := mul_le_mul_right (tsum_two_pow_mul_le_lintegral_log hN₂) 2
  rw [← hhalf, ← mul_assoc] at hI₁ hI₂
  have hone : ∑' n, e₁ n ≤ ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * e₁ n :=
    tsum_le_tsum fun n ↦ le_mul_of_one_le_left zero_le (ENNReal.one_le_coe_iff.2
      (NNReal.le_sqrt_iff_sq_le.2 (by simpa using one_le_pow₀ (one_le_two (α := ℝ≥0)))))
  refine (add_le_add (add_le_add (mul_le_mul_right (hone.trans hI₁) _) (mul_le_mul_right hI₁ _))
    (mul_le_mul_right hI₂ _)).trans ?_
  set I := ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log
        (externalCoveringNumber ε.toNNReal (range f) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)
  set J := ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log
        (externalCoveringNumber ε.toNNReal (range g) : ℝ≥0∞)).toENNReal
  calc _ = (50 * a + 170 * σ) * I + 168 * c * J := by ring
    _ ≤ (170 * a + 170 * σ) * I + 168 * c * J := by gcongr; norm_num
    _ = 170 * (a + σ) * I + 168 * c * J := by ring

/-- **The mean for the entropy integrals of two distances.** -/
theorem lintegral_iSup_ofReal_sub_le_of_lintegral_log [Countable T]
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω ↦ X s ω - X t ω - a * dist (f s) (f t))
      ((σ * nnDist (f s) (f t)) ^ 2) (c * nnDist (g s) (g t)) μ) (t₀ : T) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ ≤
      2 * (170 * (a + σ) * (∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log
        (externalCoveringNumber ε.toNNReal (range f) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
      168 * c * ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log
        (externalCoveringNumber ε.toNNReal (range g) : ℝ≥0∞)).toENNReal) := by
  refine (lintegral_iSup_le_of_forall_measure_exists_lt_le (κ := 1) (h t₀ t₀).measure_univ_le_one
    fun u hu ↦ ?_).trans_eq (by rw [ENNReal.coe_one, one_add_one_eq_two])
  refine (measure_exists_lt_sub_le_of_lintegral_log h t₀ hu).trans ?_
  exact le_mul_of_one_le_left zero_le (by simp)

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.SpinGlasses.Perceptron.CavityConstraint.GoodEvent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AbsoluteMaximumTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.OneSiteField

/-!
# The interpolating system of the cavity in `M` on the discrete cube

The Gibbs weight of a configuration in the system `smartPathEnergy` is the product of the field on
the last spin and of the average over the auxiliary Gaussian variables `ξ` of the Boltzmann factors
of the constraints. On a configuration whose other spins satisfy all constraints with a margin of
two, that average is close to one. Hence two independent configurations are not much more
concentrated than two uniform ones (Talagrand, *Mean Field Models for Spin Glasses*, Volume II,
Lemma 9.3.9 and Proposition 9.3.10). Together with the good event of Lemma 9.3.8, at small density
the overlap of two configurations is rarely larger than any given level, with an exponentially
small probability of failure for the disorder (9.47).
-/

public section

open MeasureTheory ProbabilityTheory Real Finset

namespace SpinGlasses

open scoped IsingPerturbation

/-- At most a fraction `2 exp (-N c² / 2)` of the pairs of sign vectors have an overlap of absolute
value at least `c`. -/
private theorem card_filter_le_abs_overlap_le {N : ℕ} (hN : N ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ((univ.filter fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => c ≤ |overlap[N, p.1, p.2]|).card : ℝ) ≤
      2 * (4 ^ N * exp (-(N * c ^ 2 / 2))) := by
  set F := univ.filter fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => c ≤ overlap[N, p.1, p.2] with hF
  have hFc : (F.card : ℝ) ≤ 4 ^ N * exp (-(N * c ^ 2 / 2)) := by
    set μ := uniformOn (Set.univ : Set (Fin N → ℤˣ))
    have h1 (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) : (μ.prod μ).real {p} = (4 ^ N)⁻¹ := by
      have h2 (σ : Fin N → ℤˣ) : μ.real {σ} = (2 ^ N)⁻¹ := by
        simp [μ, measureReal_def, uniformOn_univ]
      rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by simp, measureReal_prod_prod, h2, h2, ← mul_inv,
        ← mul_pow]
      norm_num
    have h := measureReal_prod_uniformOn_le_overlap_le hN hc
    rw [show {q : (Fin N → ℤˣ) × (Fin N → ℤˣ) | c ≤ overlap[N, q.1, q.2]} = (F : Set _) by
      ext; simp [hF], ← sum_measureReal_singleton, sum_congr rfl fun p _ => h1 p, sum_const,
      nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀' (by positivity)] at h
    exact h
  have hG : (univ.filter fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) =>
      c ≤ -overlap[N, p.1, p.2]).card = F.card :=
    card_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)) fun p => by simp [hF, dotProduct]
  have hsub := card_le_card (show (univ.filter fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) =>
      c ≤ |overlap[N, p.1, p.2]|) ⊆ F ∪ univ.filter fun p => c ≤ -overlap[N, p.1, p.2] by
    intro p hp
    rw [mem_union]
    exact (le_abs.1 (mem_filter.1 hp).2).imp (fun h => mem_filter.2 ⟨mem_univ _, h⟩)
      fun h => mem_filter.2 ⟨mem_univ _, h⟩)
  have := (hsub.trans (card_union_le _ _)).trans_eq (by rw [hG, ← two_mul])
  exact (Nat.cast_le.2 this).trans (by push_cast; linarith)

variable {N M : ℕ} {u : ℝ → ℝ} {t τ : ℝ} {ω : SmartPathDisorder N M}

/-- If the spins other than the last one satisfy a constraint with a margin of two and the
Gaussian variables of that constraint are at most `√(N + 1)`, then the interpolating field
satisfies it. -/
theorem le_smartPathField (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : SmartPathState N M} {k : Fin M}
    (hg : |ω.1.2 k| ≤ √(N + 1 : ℕ)) (hξ : |x.2 k| ≤ √(N + 1 : ℕ))
    (hS : τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1.1 i : ℤ) : ℝ)) :
    τ ≤ smartPathField t ω x k := by
  have hb {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : |a| ≤ √(N + 1 : ℕ)) :
      |√(s / (N + 1)) * a| ≤ 1 := by
    have hN : (0 : ℝ) < √(N + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hs0,
      show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; rfl, div_mul_eq_mul_div,
      div_le_one hN]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 hs1)).trans ha
  have h1 : |√(t / (N + 1)) * ω.1.2 k * ((x.1.2 : ℤ) : ℝ)| ≤ 1 := by
    rcases Int.units_eq_one_or x.1.2 with h | h <;> simpa [h] using hb ht0 ht1 hg
  have h2 := hb (s := 1 - t) (by linarith) (by linarith) hξ
  rw [smartPathField_eq, smartPathFieldNoAux_eq]
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]

private theorem integrable_exp_sum_smartPathField (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (σ : PerceptronSpin N) :
    Integrable (fun ξ => exp (∑ k, u (smartPathField t ω (σ, ξ) k)))
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  have hm : Measurable fun ξ : Fin M → ℝ => exp (∑ k, u (smartPathField t ω (σ, ξ) k)) := by
    simp only [smartPathField_eq, smartPathFieldNoAux_eq]
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
  exact sum_nonpos fun k _ => hu0 _

/-- **The average over the auxiliary variables is close to one on good configurations**
(Talagrand, Volume II, Lemma 9.3.9). -/
theorem one_sub_le_integral_exp_sum_smartPathField (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (huτ : ∀ y, τ ≤ y → u y = 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : ∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) (σ : PerceptronSpin N)
    (hS : ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ.1 i : ℤ) : ℝ)) :
    1 - M * exp (-((N + 1 : ℕ) / 2)) ≤
      ∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
        ∂Measure.pi fun _ : Fin M => gaussianReal 0 1 := by
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1
  set E : Set (Fin M → ℝ) := {ξ | ∃ k, √(N + 1 : ℕ) ≤ |ξ k|} with hE
  have hEm : MeasurableSet E := by
    rw [show E = ⋃ k, {ξ | √(N + 1 : ℕ) ≤ |ξ k|} by ext; simp [hE]]
    exact .iUnion fun k => measurableSet_le measurable_const (by fun_prop)
  have htail : γ.real E ≤ M * exp (-((N + 1 : ℕ) / 2)) := by
    have h := measureReal_pi_gaussianReal_exists_le_abs_sub_le (fun _ : Fin M => 0) (fun _ => 1)
      (Real.sqrt_nonneg (N + 1 : ℕ))
    simpa only [sub_zero, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (N + 1)), NNReal.coe_one,
      mul_one, neg_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hint : Integrable (fun ξ => exp (∑ k, u (smartPathField t ω (σ, ξ) k))) γ :=
    integrable_exp_sum_smartPathField hu hu0 σ
  have hind : ∫ ξ, Eᶜ.indicator 1 ξ ∂γ ≤ ∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k)) ∂γ := by
    refine integral_mono ((integrable_const 1).indicator hEm.compl) hint fun ξ => ?_
    by_cases hξ : ξ ∈ Eᶜ
    swap
    · rw [Set.indicator_of_notMem hξ]
      exact (exp_pos _).le
    rw [Set.indicator_of_mem hξ]
    have h0 : ∑ k, u (smartPathField t ω (σ, ξ) k) = 0 := sum_eq_zero fun k _ => by
      refine huτ _ (le_smartPathField ht0 ht1 (hg k) (le_of_lt (lt_of_not_ge fun h => ?_)) (hS k))
      exact hξ ⟨k, h⟩
    rw [h0, exp_zero, Pi.one_apply]
  rw [integral_indicator_one hEm.compl, probReal_compl_eq_one_sub hEm] at hind
  linarith

/-- **Pairs of configurations of the interpolating system** (Talagrand, Volume II, Lemma 9.3.9 and
Proposition 9.3.10). Let all spin configurations in `A` satisfy all constraints with a margin of
two. Then the Gibbs weight of the pairs whose spins other than the last one lie in `Q`, relative to
the square of the partition function, is at most `4 |Q| / |A|²`. -/
theorem sum_smartPath_weight_mul_card_sq_le (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (huτ : ∀ y, τ ≤ y → u y = 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : ∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) (hM : M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2)
    (A : Finset (Fin N → ℤˣ))
    (hA : ∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ))
    (Q : Finset ((Fin N → ℤˣ) × (Fin N → ℤˣ))) :
    let W : PerceptronSpin N → ℝ := fun σ =>
      (∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
        ∂Measure.pi fun _ : Fin M => gaussianReal 0 1) *
      exp (√(1 - t) * ω.2 * ((σ.2 : ℤ) : ℝ))
    (∑ p ∈ univ.filter (fun p : PerceptronSpin N × PerceptronSpin N => (p.1.1, p.2.1) ∈ Q),
        W p.1 * W p.2) * (A.card : ℝ) ^ 2 ≤ 4 * Q.card * (∑ σ, W σ) ^ 2 := by
  intro W
  set B := univ.filter fun p : PerceptronSpin N × PerceptronSpin N => (p.1.1, p.2.1) ∈ Q with hB
  have hBc : B.card = 4 * Q.card := by
    rw [show B = (Q ×ˢ (univ : Finset (ℤˣ × ℤˣ))).map
        (Equiv.prodProdProdComm _ _ _ _).toEmbedding by
      ext p
      simp [hB, Finset.mem_map_equiv, Equiv.prodProdProdComm_symm],
      card_map, card_product, card_univ, Fintype.card_prod, Fintype.card_units_int, mul_comm]
  have h := sum_mul_mul_card_sq_le (α := PerceptronSpin N) (g := Prod.map id fun e => -e)
    (ε := Prod.snd) (A := A ×ˢ univ) (B := B) (c := 1 / 2)
    (w := fun σ => ∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
      ∂Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (Function.Involutive.prodMap (fun _ => rfl) neg_involutive) (fun _ => rfl)
    (fun σ => integral_nonneg fun _ => (exp_pos _).le)
    (fun σ => by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun ξ => ?_)).trans (by simp)
      exact exp_le_one_iff.2 (sum_nonpos fun k _ => hu0 _))
    (by norm_num)
    (fun σ hσ => (by linarith : (1 : ℝ) / 2 ≤ 1 - M * exp (-((N + 1 : ℕ) / 2))).trans
      (one_sub_le_integral_exp_sum_smartPathField hu hu0 huτ ht0 ht1 hg σ
        (hA _ (mem_product.1 hσ).1)))
    (fun σ hσ => mem_product.2 ⟨(mem_product.1 hσ).1, mem_univ _⟩)
    (fun p hp => by simpa [hB] using hp)
    (fun p hp => by simpa [hB] using hp) (√(1 - t) * ω.2)
  rw [hBc, card_product, card_univ, Fintype.card_units_int] at h
  rw [show (1 / 2 : ℝ) * ((A.card * 2 : ℕ) : ℝ) = A.card by push_cast; ring] at h
  exact_mod_cast h

/-- **Overlaps are rarely large on a good disorder** (Talagrand, Volume II, Proposition 9.3.10,
(9.47)). Let at least a fraction `exp (-N c² / 8)` of the configurations of the spins other than the
last one satisfy all constraints with a margin of two. Then the Gibbs weight of the pairs whose
overlap on these spins is at least `c` in absolute value, relative to the square of the partition
function, is at most `8 exp (-N c² / 4)`. -/
theorem sum_smartPath_weight_overlap_le (hN : N ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hu : Measurable u)
    (hu0 : ∀ y, u y ≤ 0) (huτ : ∀ y, τ ≤ y → u y = 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : ∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) (hM : M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2)
    (A : Finset (Fin N → ℤˣ))
    (hA : ∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ))
    (hAc : 2 ^ N * exp (-(N * c ^ 2 / 8)) ≤ A.card) :
    let W : PerceptronSpin N → ℝ := fun σ =>
      (∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
        ∂Measure.pi fun _ : Fin M => gaussianReal 0 1) *
      exp (√(1 - t) * ω.2 * ((σ.2 : ℤ) : ℝ))
    ∑ p ∈ univ.filter (fun p : PerceptronSpin N × PerceptronSpin N =>
        c ≤ |overlap[N, p.1.1, p.2.1]|), W p.1 * W p.2 ≤
      8 * exp (-(N * c ^ 2 / 4)) * (∑ σ, W σ) ^ 2 := by
  intro W
  set Q := univ.filter fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => c ≤ |overlap[N, p.1, p.2]|
    with hQ
  have h := sum_smartPath_weight_mul_card_sq_le hu hu0 huτ ht0 ht1 hg hM A hA Q
  rw [show (univ.filter fun p : PerceptronSpin N × PerceptronSpin N => (p.1.1, p.2.1) ∈ Q) =
    univ.filter fun p => c ≤ |overlap[N, p.1.1, p.2.1]| by ext; simp [hQ]] at h
  have hA0 : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAc
  refine le_of_mul_le_mul_right (h.trans ?_) (pow_pos hA0 2)
  have hQc : (Q.card : ℝ) ≤ 2 * (4 ^ N * exp (-(N * c ^ 2 / 2))) :=
    card_filter_le_abs_overlap_le hN hc
  have hexp : exp (-(N * c ^ 2 / 2)) =
      exp (-(N * c ^ 2 / 4)) * (exp (-(N * c ^ 2 / 8)) * exp (-(N * c ^ 2 / 8))) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  have h4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by
    rw [← mul_pow]
    norm_num
  have hkey : 4 * (Q.card : ℝ) ≤ 8 * exp (-(N * c ^ 2 / 4)) * (A.card : ℝ) ^ 2 :=
    calc 4 * (Q.card : ℝ) ≤ 4 * (2 * (4 ^ N * exp (-(N * c ^ 2 / 2)))) :=
          mul_le_mul_of_nonneg_left hQc (by norm_num)
      _ = 8 * exp (-(N * c ^ 2 / 4)) * (2 ^ N * exp (-(N * c ^ 2 / 8))) ^ 2 := by
          rw [hexp, h4]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAc 2)
          (by positivity)
  exact (mul_le_mul_of_nonneg_right hkey (sq_nonneg _)).trans_eq (by ring)

/-- A union bound for the bad disorder, with the level of the good event on the cube rescaled from
`N + 1` spins to `N`. -/
private theorem measureReal_bad_disorder_le {N M : ℕ} (hN : N ≠ 0) (τ r : ℝ) :
    (patternLaw[M, N].prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).real
        {d | ¬ (2 ^ N * r ≤ ((univ.filter fun σ : Fin N → ℤˣ => ∀ k,
            τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, d.1 k i * ((σ i : ℤ) : ℝ)).card : ℝ) ∧
          ∀ k, |d.2 k| ≤ √(N + 1 : ℕ))} ≤
      patternLaw[M, N].real {x | ({σ : Fin N → ℤˣ | ∀ a, (τ + 2) * √(N + 1 : ℕ) / √N ≤
          patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N ≤ r} +
        M * exp (-((N + 1 : ℕ) / 2)) := by
  have hN' : (0 : ℝ) < √N := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  have hN1 : (0 : ℝ) < √(N + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
  set S := {x : Fin M → Fin N → ℝ | ({σ : Fin N → ℤˣ | ∀ a, (τ + 2) * √(N + 1 : ℕ) / √N ≤
    patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N ≤ r}
  set E : Set (Fin M → ℝ) := {a | ∃ k, √(N + 1 : ℕ) ≤ |a k|}
  have hfield (σ : Fin N → ℤˣ) (x : Fin N → ℝ) :
      (τ + 2) * √(N + 1 : ℕ) / √N ≤ patternField[N, σ, x] ↔
        τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, x i * ((σ i : ℤ) : ℝ) := by
    have h : patternField[N, σ, x] = (∑ i, x i * ((σ i : ℤ) : ℝ)) / √N := by
      rw [dotProduct, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [h, div_le_div_iff_of_pos_right hN', inv_mul_eq_div, le_div_iff₀ hN1]
  have htail := measureReal_pi_gaussianReal_exists_le_abs_sub_le (fun _ : Fin M => 0) (fun _ => 1)
    (Real.sqrt_nonneg (N + 1 : ℕ))
  simp only [sub_zero, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (N + 1)), NNReal.coe_one,
    mul_one, neg_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htail
  refine (measureReal_mono (s₂ := S ×ˢ Set.univ ∪ Set.univ ×ˢ E) fun d hd => ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (le_of_eq ?_) (le_trans (le_of_eq ?_) htail)))
  · by_contra hc
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hc
    refine hd ⟨?_, fun k => le_of_lt (lt_of_not_ge fun h => hc.2 ⟨k, h⟩)⟩
    have h := (lt_of_not_ge hc.1 : r < _)
    rw [lt_div_iff₀ (by positivity), Set.ncard_eq_toFinset_card', mul_comm] at h
    refine h.le.trans_eq (congrArg (Nat.cast ∘ Finset.card) ?_)
    ext σ
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, hfield]
  · rw [measureReal_prod_prod, probReal_univ, mul_one]
  · rw [measureReal_prod_prod, probReal_univ, one_mul]

/-- **The overlap bound for the Gibbs measure** (Talagrand, Volume II, Proposition 9.3.10, (9.47)),
under the hypotheses of `sum_smartPath_weight_overlap_le`. -/
theorem measureReal_prod_smartPath_tilted_overlap_le (hN : N ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0) (huτ : ∀ y, τ ≤ y → u y = 0) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hg : ∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ))
    (hM : M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2) (A : Finset (Fin N → ℤˣ))
    (hA : ∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ))
    (hAc : 2 ^ N * exp (-(N * c ^ 2 / 8)) ≤ A.card) :
    (((smartPathBase N M).tilted (smartPathEnergy u t ω)).prod
        ((smartPathBase N M).tilted (smartPathEnergy u t ω))).real
        {p | c ≤ |overlap[N, p.1.1.1, p.2.1.1]|} ≤ 8 * exp (-(N * c ^ 2 / 4)) := by
  set G := (smartPathBase N M).tilted (smartPathEnergy u t ω) with hG
  set Z : PerceptronSpin N → ℝ := fun σ => ∫ ξ, exp (smartPathEnergy u t ω (σ, ξ))
    ∂Measure.pi fun _ : Fin M => gaussianReal 0 1 with hZ
  have hint : Integrable (fun x => exp (smartPathEnergy u t ω x))
      ((Measure.count : Measure (PerceptronSpin N)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    rw [← smartPathBase_eq]
    exact integrable_exp_perceptron_smart_path_energy hu hu0 ω t
  have hZW (σ : PerceptronSpin N) : Z σ = (∫ ξ, exp (∑ k, u (smartPathField t ω (σ, ξ) k))
      ∂Measure.pi fun _ : Fin M => gaussianReal 0 1) *
      exp (√(1 - t) * ω.2 * ((σ.2 : ℤ) : ℝ)) := by
    rw [hZ, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [smartPathEnergy_eq]
    rw [← exp_add]
    ring_nf
  have hZ0 (σ : PerceptronSpin N) : 0 < Z σ := by
    rw [hZW]
    exact mul_pos (integral_exp_pos (integrable_exp_sum_smartPathField hu hu0 σ)) (exp_pos _)
  have hmap : G.map Prod.fst = Measure.count.tilted fun σ => log (Z σ) := by
    rw [hG, smartPathBase_eq]
    exact map_fst_tilted_prod hint
  have hsingle (σ : PerceptronSpin N) : (G.map Prod.fst).real {σ} = Z σ / ∑ σ', Z σ' := by
    have h1 : ∫ σ', exp (log (Z σ')) ∂Measure.count = ∑ σ', Z σ' := by
      rw [integral_count]
      exact sum_congr rfl fun σ' _ => exp_log (hZ0 σ')
    rw [hmap, measureReal_def, tilted_apply_eq_ofReal_integral, ENNReal.toReal_ofReal
      (integral_nonneg fun _ => by positivity), integral_singleton, h1, exp_log (hZ0 σ)]
    simp [measureReal_def]
  set F := univ.filter fun p : PerceptronSpin N × PerceptronSpin N =>
    c ≤ |overlap[N, p.1.1, p.2.1]| with hF
  have hpush : (G.prod G).real {p | c ≤ |overlap[N, p.1.1.1, p.2.1.1]|} =
      ((G.map Prod.fst).prod (G.map Prod.fst)).real (F : Set _) := by
    rw [Measure.map_prod_map _ _ measurable_fst measurable_fst,
      map_measureReal_apply (by fun_prop) (Set.toFinite _).measurableSet]
    congr 1
    ext p
    simp [hF]
  have hW := sum_smartPath_weight_overlap_le hN hc hu hu0 huτ ht0 ht1 hg hM A hA hAc
  simp only [← hZW] at hW
  rw [hpush, ← sum_measureReal_singleton]
  have hZs : 0 < ∑ σ, Z σ := sum_pos (fun σ _ => hZ0 σ) univ_nonempty
  have hpair (p : PerceptronSpin N × PerceptronSpin N) :
      ((G.map Prod.fst).prod (G.map Prod.fst)).real {p} = Z p.1 * Z p.2 / (∑ σ, Z σ) ^ 2 := by
    rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by simp, measureReal_prod_prod, hsingle, hsingle,
      div_mul_div_comm, sq]
  rw [sum_congr rfl fun p _ => hpair p, ← sum_div, div_le_iff₀ (pow_pos hZs 2)]
  exact hW

private theorem le_mul_exp_div (x : ℝ) {a : ℝ} (ha : 0 < a) : x ≤ a * exp (x / a) := by
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (x / a)) ha.le
  rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this
  linarith

private theorem mul_exp_neg_half_le_half {N M : ℕ} {L : ℝ} (hL : 4 ≤ L) (hML : (M : ℝ) * L ≤ N) :
    M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2 := by
  have h1 : (N : ℝ) * exp (-(N / 2)) ≤ 2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact le_mul_exp_div _ two_pos
  have hhalf : exp (-((N + 1 : ℕ) / 2)) ≤ exp (-(N / 2)) :=
    exp_le_exp.2 (by push_cast; linarith)
  nlinarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_right hML (exp_pos (-((N : ℝ) / 2))).le,
    mul_le_mul_of_nonneg_left hL
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (exp_pos (-((N : ℝ) / 2))).le)]

/-- **The disorder of the interpolating system is rarely bad** (Talagrand, Volume II, Lemma 9.3.8).
At small density, except with an exponentially small probability, at least a fraction
`exp (-ε N)` of the configurations satisfy all constraints with a margin of two and all auxiliary
Gaussian variables are at most `√(N + 1)`. The constant does not depend on the level `τ`. -/
theorem exists_forall_measureReal_bad_disorder_le {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (τ α : ℝ) (N M : ℕ), 0 ≤ α → L * α * (1 + τ ^ 2) ≤ 1 → (M : ℝ) ≤ α * N →
      (M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2) ∧
      (patternLaw[M, N].prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).real
        {d | ¬ (2 ^ N * exp (-(ε * N)) ≤ ((univ.filter fun σ : Fin N → ℤˣ => ∀ k,
            τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, d.1 k i * ((σ i : ℤ) : ℝ)).card : ℝ) ∧
          ∀ k, |d.2 k| ≤ √(N + 1 : ℕ))} ≤ L * exp (-(N / L)) := by
  obtain ⟨L₀, hL₀, h⟩ := exists_forall_measureReal_ncard_halfspace_le_exp hε
  refine ⟨max (17 * L₀) (L₀ + 4), by positivity, fun τ α N M hα hsmall hM => ?_⟩
  set L := max (17 * L₀) (L₀ + 4) with hL
  have hL4 : 4 ≤ L := le_trans (by linarith) (le_max_right _ _)
  have hLL₀ : L₀ ≤ L := le_trans (by linarith) (le_max_right _ _)
  have hαL : α * L ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ L by linarith) hα) (sq_nonneg τ)]
  have hML : (M : ℝ) * L ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ L by linarith),
      mul_le_mul_of_nonneg_right hαL (Nat.cast_nonneg (α := ℝ) N)]
  have hMN : (M : ℝ) ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) (Nat.cast_nonneg (α := ℝ) M)]
  refine ⟨mul_exp_neg_half_le_half hL4 hML, ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · have hM0 : M = 0 := by exact_mod_cast le_antisymm (by simpa using hMN) (Nat.cast_nonneg M)
    subst hM0
    simp [show 0 ≤ L by linarith]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
  set τ' := (τ + 2) * √(N + 1 : ℕ) / √N with hτ'
  have hτ2 : τ' ^ 2 ≤ 2 * (τ + 2) ^ 2 := by
    rw [hτ', div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      div_le_iff₀ hN']
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hN1 (sq_nonneg (τ + 2))]
  have hsmall' : L₀ * α * (1 + τ' ^ 2) ≤ 1 := by
    have h17 : 17 * L₀ ≤ L := le_max_left _ _
    have hτ17 : 1 + τ' ^ 2 ≤ 17 * (1 + τ ^ 2) := by nlinarith [sq_nonneg (τ - 4), sq_nonneg τ]
    refine le_trans ?_ hsmall
    calc L₀ * α * (1 + τ' ^ 2) ≤ L₀ * α * (17 * (1 + τ ^ 2)) :=
          mul_le_mul_of_nonneg_left hτ17 (by positivity)
      _ = 17 * L₀ * α * (1 + τ ^ 2) := by ring
      _ ≤ L * α * (1 + τ ^ 2) := by gcongr
  have hbad := h τ' α N M hα hsmall' hM
  have htail : (M : ℝ) * exp (-((N + 1 : ℕ) / 2)) ≤ 4 * exp (-(N / 4)) := by
    have h4 : (N : ℝ) * exp (-(N / 2)) ≤ 4 * exp (-(N / 4)) := by
      have := mul_le_mul_of_nonneg_right (le_mul_exp_div (N : ℝ) four_pos)
        (exp_pos (-((N : ℝ) / 2))).le
      rwa [mul_assoc, ← exp_add, show (N : ℝ) / 4 + -(N / 2) = -(N / 4) by ring] at this
    refine (mul_le_mul hMN (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _)).trans h4
    push_cast
    linarith
  have hmono {a : ℝ} (ha : 0 < a) (haL : a ≤ L) : exp (-(N / a)) ≤ exp (-(N / L)) :=
    exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha haL))
  refine (measureReal_bad_disorder_le hN τ _).trans ((add_le_add hbad htail).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hmono hL₀ hLL₀) hL₀.le)
    (mul_le_mul_of_nonneg_left (hmono four_pos hL4) (by norm_num))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end SpinGlasses

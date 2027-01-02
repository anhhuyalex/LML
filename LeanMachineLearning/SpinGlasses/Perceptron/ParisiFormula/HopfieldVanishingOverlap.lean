/-
Copyright (c) 2027 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumLimit
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldLinearForm
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldPatternComparison
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldFreeEnergyConcentration
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldRetainedPatterns
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldRetrieval
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldUniqueField
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticUniformField

/-!
# The Hopfield model without retrieval

The Hopfield model with the patterns `x a`, `a < M N`, has the energy
`b / 2 ∑ₐ (N^{-1/2} σ · x a)²`. Let `M N / N → α > 0`, and let the patterns consist of random signs.
The limit `P` of the free energy per spin is the supremum of `Q h - h² / (2 b)` over `h ∈ [-b, b]`,
where `Q h` is the limit for Gaussian patterns in the uniform field `h`. If `h = 0` is the only
maximizer, then for every `η > 0` there is `d > 0` such that, with probability tending to `1`, the
configurations with `|N⁻¹ σ · x a| > η` for some `a` have a Gibbs mass of at most `exp (-d N)`. So
the configuration has no macroscopic overlap with any pattern. This applies to all `b ≤ 1` and all
loads.

The proof increases the coefficient of one pattern from `b` to `c > b`. For a configuration with a
large overlap with this pattern the weight increases by the factor `exp ((c - b) η² N / 2)`. But the
limit of the free energy increases by at most `(c - b) κ`, where `κ > 0` is arbitrary and `c - b` is
small, by `SpinGlasses.exists_gt_tendsto_iSup_teacherParisiValue_le`. The sum over the patterns has
only `M N` terms.

## Main results

* `SpinGlasses.exists_eventually_measureReal_lt_sum_sum_exp_le`: the upper bound for the partition
  functions with a larger coefficient for one pattern, with an exponentially small probability of
  failure.
* `SpinGlasses.exists_tendsto_measureReal_lt_gibbs_large_overlap`: no macroscopic overlaps if
  `h = 0` is the only maximizer, for independent bounded entries.
* `SpinGlasses.exists_tendsto_measureReal_lt_gibbs_large_overlap_rademacher`: the same for random
  signs, in terms of the limits for Gaussian patterns in a uniform field.
* `SpinGlasses.exists_tendsto_measureReal_lt_gibbs_large_overlap_rademacher_of_le_one`: no
  macroscopic overlaps for `b ≤ 1`, at every load.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306: the limit of the free energy for random signs. They do not
  consider the overlaps; no source was found for the results of this file.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped Matrix NNReal RealInnerProductSpace

namespace SpinGlasses

open HopfieldLinear
open scoped IsingPerturbation

variable {b c T : ℝ} {N m : ℕ}

/-- The sum of the squares of the fields if the pattern `a₀` is multiplied by `√(c / b)`. -/
private theorem sum_half_mul_sq_patternField_weight (hb : 0 < b) (hc : 0 ≤ c) (a₀ : Fin m)
    (x : Fin m → Fin N → ℝ) (σ : Fin N → ℤˣ) :
    ∑ a, b / 2 * patternField[N, σ, fun i => (if a = a₀ then √(c / b) else 1) * x a i] ^ 2 =
      ∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        (c - b) / 2 * patternField[N, σ, x a₀] ^ 2 := by
  have h (a : Fin m) :
      b / 2 * patternField[N, σ, fun i => (if a = a₀ then √(c / b) else 1) * x a i] ^ 2 =
        b / 2 * patternField[N, σ, x a] ^ 2 +
          if a = a₀ then (c - b) / 2 * patternField[N, σ, x a] ^ 2 else 0 := by
    have e (r : ℝ) : patternField[N, σ, fun i => r * x a i] = r * patternField[N, σ, x a] := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    split_ifs
    · rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    · ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Linearization for the model with a larger coefficient for one pattern.** The members of the
cover are indexed by the pattern `a₀` and by `k` further patterns with large coordinates. -/
private theorem sum_inv_two_pow_mul_sum_exp_le (hb : 0 < b) (hbc : b ≤ c) [Nonempty (Fin m)]
    {δ Q : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hT : 4 * (m + c * Q) ≤ T) (hk : T ≤ (k + 1) * (δ * √N) ^ 2)
    (x : Fin m × Fin N → ℝ)
    (hx : ∀ σ : Fin N → ℤˣ, ∑ a, patternField[N, σ, fun i => x (a, i)] ^ 2 ≤ Q) :
    ∑ a₀, (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
        ∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
          (c - b) / 2 * patternField[N, σ, fun i => x (a₀, i)] ^ 2) ≤
      2 * ∑ j : Fin m × (Fin k → Fin m), ∫ p, Real.exp (∑ l, x l *
        ((if l.1 = j.1 then √(c / b) else 1) * coef[b, N, {z | ‖z‖ ^ 2 ≤ T ∧
          ∀ a ∉ insert j.1 (Finset.univ.image j.2), |z a| ≤ δ * √N}] l p)) ∂signGaussian[N, m] := by
  have hc : 0 ≤ c := hb.le.trans hbc
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun a₀ _ => ?_
  have h := inv_two_pow_mul_sum_exp_le_two_mul_sum_integral (T := T) hb.le
    (D := fun j : Fin k → Fin m => {z | ‖z‖ ^ 2 ≤ T ∧
      ∀ a ∉ insert a₀ (Finset.univ.image j), |z a| ≤ δ * √N})
    (fun j => measurableSet_ballOutside _ _ _) (fun j z hz => hz.1)
    (fun z hz => (exists_forall_notMem_image_abs_le (by positivity) (hz.trans hk)).imp fun j hj =>
      ⟨hz, fun a ha => hj a fun h => ha (Finset.mem_insert_of_mem h)⟩)
    (fun l => (if l.1 = a₀ then √(c / b) else 1) * x l) fun σ => by
      have e := sum_half_mul_sq_patternField_weight hb hc a₀ (fun a i => x (a, i)) σ
      rw [← Finset.mul_sum, ← Finset.mul_sum] at e
      have h1 := Finset.single_le_sum (f := fun a => patternField[N, σ, fun i => x (a, i)] ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hbc)
      have h3 := mul_le_mul_of_nonneg_left (hx σ) hc
      linarith
  simp only [sum_half_mul_sq_patternField_weight hb hc a₀ (fun a i => x (a, i))] at h
  refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun j _ => integral_congr_ae
    (.of_forall fun p => congrArg _ (Finset.sum_congr rfl fun l _ => by ring))))

/-- **The bound for a fixed number of spins.** Let `G` bound the mean free energy of the Gaussian
model with at most `k + 1` retained patterns, whose fields have the energy `c y² / 2`. -/
private theorem measureReal_lt_sum_sum_exp_le (hb : 0 < b) (hbc : b ≤ c) (hN : N ≠ 0)
    [Nonempty (Fin m)] {ρ : Fin m × Fin N → Measure ℝ} [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ}
    (h0 : ∀ k, ∫ y, y ∂ρ k = 0) (h1 : ∀ k, ∫ y, y ^ 2 ∂ρ k = 1) (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R)
    {a L Λ δ B G t u : ℝ} {k : ℕ} (ha : (m : ℝ) ≤ a * N) (hL : L = 4 * (a + c * Λ))
    (hL0 : 0 ≤ L) (hδ : 0 ≤ δ) (hk : L ≤ (k + 1) * δ ^ 2)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hG : ∀ S : Finset (Fin m), S.card ≤ k + 1 → ∫ x : Fin m × Fin N → ℝ,
      ∫ g : Fin m × Fin N → ℝ, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S, c / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2))
      ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi ρ ≤ G)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    (Measure.pi ρ).real {x | (∀ σ : Fin N → ℤˣ,
        ∑ a, patternField[N, σ, fun i => x (a, i)] ^ 2 ≤ Λ * N) ∧
      Real.exp (Real.log 2 + (Real.log 2 + G + Real.exp (2 * (√b * δ) * 1) * B *
          (√b * δ * (c * (L * N))) + (Real.log (m ^ (k + 1)) / t +
            2 * R ^ 2 * (c * (L * N)) * t)) + u * N) <
        ∑ a₀, (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (
          ∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2 +
            (c - b) / 2 * patternField[N, σ, fun i => x (a₀, i)] ^ 2)} ≤
      Real.exp (-(u ^ 2 / (2 * ((2 * R) ^ 2 * (c * L) + 1)) * N)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hc : 0 ≤ c := hb.le.trans hbc
  have hT0 : 0 ≤ L * N := by positivity
  have hw (j : Fin m × (Fin k → Fin m)) (a : Fin m) :
      b * (if a = j.1 then √(c / b) else 1) ^ 2 ≤ c := by
    split_ifs
    · rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hb.ne']
    · simpa using hbc
  have hmean := integral_log_sum_linear_le (T := L * N) (J := Fin m × (Fin k → Fin m)) (P := G)
    hb.le hc hN hT0 h0 h1 hR (fun j => insert j.1 (Finset.univ.image j.2)) hw
    (fun j a ha => ite_eq_right fun h => ha (h ▸ Finset.mem_insert_self _ _)) hδ hB
    (fun j => hG _ ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1))) ht0 ht1
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm m,
    ← pow_succ, Nat.cast_pow] at hmean
  have h := measureReal_le_log_sum_linear_le (T := L * N) hb.le hc hT0 hR
    (fun j => measurableSet_ballOutside _ _ _) (fun j z hz => hz.1) hw hmean (u := u * N)
    (by positivity) (v := Real.toNNReal (((2 * R) ^ 2 * (c * L) + 1) * N)) (by
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith)
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq ?_)
  · have h := hx.2.trans_le (sum_inv_two_pow_mul_sum_exp_le (T := L * N) hb hbc hδ
      (by rw [hL]; linarith) (by
        rw [mul_pow, Real.sq_sqrt N.cast_nonneg, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk N.cast_nonneg) x hx.1)
    have hI := pos_of_mul_pos_right ((Real.exp_pos _).trans h) zero_le_two
    rw [← Real.lt_log_iff_exp_lt (by positivity), Real.log_mul two_ne_zero hI.ne'] at h
    change _ ≤ _
    linarith
  · rw [Real.coe_toNNReal _ (by positivity)]
    congr 1
    field_simp

/-- The bound per spin for the iterated product of the laws of the entries. -/
private theorem measureReal_lt_sum_sum_exp_le_add (hb : 0 < b) (hbc : b ≤ c) (hN : N ≠ 0)
    [Nonempty (Fin m)] {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    {R : ℝ} (hR0 : 0 < R) (h0 : ∀ a i, ∫ y, y ∂ρ a i = 0) (h1 : ∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1)
    (hR : ∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) {a L Λ δ B P t u : ℝ} {k : ℕ} (ha : (m : ℝ) ≤ a * N)
    (hΛ : Λ = 16 * (4 + (Real.log 2 + a * Real.log 5 + R ^ 2 / 2) ^ 2))
    (hL : L = 4 * (a + c * Λ)) (hL0 : 0 ≤ L) (hδ : 0 ≤ δ) (hk : L ≤ (k + 1) * δ ^ 2)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hP : ∀ S : Finset (Fin m), S.card ≤ k + 1 → ∫ x : Fin m → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g,
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a ∈ S, c / 2 *
        patternField[N, σ, x a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
      ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤ P) (ht0 : 0 < t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    (Measure.pi fun a => Measure.pi (ρ a)).real {x |
        Real.exp (N * (P + (Real.exp (2 * (√b * δ)) * B * (√b * δ * (c * L)) +
          2 * R ^ 2 * (c * L) * t) + (2 * Real.log 2 / N +
            (k + 1 : ℕ) / t * (Real.log (a * N + 0) / N)) + u)) <
        ∑ a₀, (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
          (c - b) / 2 * patternField[N, σ, x a₀] ^ 2)} ≤
      Real.exp (-N) + Real.exp (-(u ^ 2 / (2 * ((2 * R) ^ 2 * (c * L) + 1)) * N)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Fin.pos_iff_nonempty.2 inferInstance)
  have hmp := measurePreserving_curry_symm ρ
  have hmγ := measurePreserving_curry_symm fun (_ : Fin m) (_ : Fin N) => gaussianReal 0 1
  have hE := measureReal_lt_sum_sum_exp_le (ρ := fun p => ρ p.1 p.2) (u := u) (t := t)
    (G := N * P) hb hbc hN (fun p => h0 p.1 p.2) (fun p => h1 p.1 p.2) (fun p => hR p.1 p.2) ha
    hL hL0 hδ hk hB (fun S hS => by
      have h2 := hP S hS
      rw [integral_const_mul, inv_mul_le_iff₀ hN0] at h2
      refine le_trans (le_of_eq ?_) h2
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [← hmγ.integral_comp']
      rfl) ht0 ht1 hu
  rw [measureReal_def, ← hmp.measure_preimage_equiv, ← measureReal_def] at hE
  have hF := measureReal_not_forall_sum_sq_patternField_le hN hR0 h0 hR ha
  rw [← hΛ] at hF
  refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hF hE))
  by_cases h : ∀ σ : Fin N → ℤˣ, ∑ a, patternField[N, σ, x a] ^ 2 ≤ Λ * N
  · refine .inr ⟨h, lt_of_le_of_lt (Real.exp_le_exp.2 ?_) hx⟩
    have hlog : Real.log (m ^ (k + 1)) / t ≤ (k + 1 : ℕ) * Real.log (a * N + 0) / t := by
      rw [Real.log_pow]
      gcongr
      rwa [add_zero]
    refine (add_le_add_left (add_le_add_right (add_le_add_right (add_le_add_left hlog _) _) _)
      _).trans_eq ?_
    field_simp
    ring_nf
  · exact .inl h

/-- **The model with a larger coefficient for one pattern.** Let `0 < b ≤ c` and `M N / N → α > 0`.
Let `P` be the limit as `K → ∞` of the suprema over `s ∈ (-1, 1)` of the variational value at the
overlap `s` for the activation `min (b y² / 2) K`, plus `c s² / 2`. For every `R` and `ε > 0` there
is `d > 0` such that for all large `N` and all independent entries of the patterns with mean `0`,
variance `1` and values in `[-R, R]` the following holds with probability at least `1 - exp (-d N)`:
the sum over the patterns `a₀` of the partition functions with the coefficient `c` in the place of
`b` for the pattern `a₀` is at most `exp (N (P + ε))`. -/
theorem exists_eventually_measureReal_lt_sum_sum_exp_le {α : ℝ} {M : ℕ → ℕ} (hb : 0 < b)
    (hbc : b ≤ c) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + c / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ᶠ N : ℕ in atTop, ∀ (ρ : Fin (M N) → Fin N → Measure ℝ)
      [∀ a i, IsProbabilityMeasure (ρ a i)], (∀ a i, ∫ y, y ∂ρ a i = 0) →
      (∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1) → (∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) →
      (Measure.pi fun a => Measure.pi (ρ a)).real {x | Real.exp (N * (P + ε)) <
        ∑ a₀, (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
          (c - b) / 2 * patternField[N, σ, x a₀] ^ 2)} ≤ Real.exp (-(d * N)) := by
  have hc : 0 ≤ c := hb.le.trans hbc
  obtain ⟨r, hrR, hr0⟩ : ∃ r, R ≤ r ∧ 0 < r := ⟨max R 1, le_max_left _ _, by positivity⟩
  set Λ := 16 * (4 + (Real.log 2 + (α + 1) * Real.log 5 + r ^ 2 / 2) ^ 2) with hΛ
  set L := 4 * (α + 1 + c * Λ) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨δ, t, B, hδ0, ht0, ht1, hB, herr⟩ := exists_replacement_error_le b hr0
    (by positivity : 0 ≤ c * L) (by positivity : 0 < ε / 4)
  obtain ⟨k, hk⟩ := exists_nat_ge (L / δ ^ 2)
  have hk' : L ≤ (k + 1) * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hk
    linarith [sq_nonneg δ]
  have hlim : Tendsto (fun N : ℕ => 2 * Real.log 2 / N +
      (k + 1 : ℕ) / t * (Real.log ((α + 1) * N + 0) / N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log 2)).add
      ((tendsto_log_mul_natCast_add_div_natCast (by positivity : 0 < α + 1) 0).const_mul
        (((k + 1 : ℕ) : ℝ) / t))
  obtain ⟨d, hd, hdN⟩ := Real.exists_eventually_exp_neg_add_exp_neg_le one_pos
    (by positivity : 0 < (ε / 4) ^ 2 / (2 * ((2 * r) ^ 2 * (c * L) + 1)))
  refine ⟨d, hd, ?_⟩
  filter_upwards [hM.eventually_le_const (lt_add_one α),
    hlim.eventually_le_const (by positivity : 0 < ε / 4), hdN, eventually_ne_atTop 0,
    (tendsto_id.atTop_of_tendsto_natCast_div hα hM).eventually_ge_atTop 1,
    eventually_forall_integral_integral_log_sum_exp_add_sum_sq_le hb.le hc hP hα hM (k + 1) r
      (by positivity : 0 < ε / 4)] with N hMN hlog hdN hN0 hM1 hPN ρ hρ h0 h1 hR
  have hne : Nonempty (Fin (M N)) := ⟨⟨0, hM1⟩⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have hRr (a : Fin (M N)) (i : Fin N) : ∀ᵐ y ∂ρ a i, |y| ≤ r :=
    (hR a i).mono fun y hy => hy.trans hrR
  have h := measureReal_lt_sum_sum_exp_le_add (u := ε / 4) hb hbc hN0 hr0 h0 h1 hRr
    ((div_le_iff₀ hN).1 hMN) hΛ hL hL0.le hδ0.le hk' hB (hPN ρ h0 h1 hRr) ht0 ht1 (by positivity)
  rw [one_mul] at hdN
  exact (measureReal_mono fun x hx => lt_of_le_of_lt (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (by linarith) hN.le)) hx).trans (h.trans hdN)

/-- **The weight of the configurations with a large overlap.** If one of the patterns has an overlap
of more than `η`, then a larger coefficient `c` for this pattern increases the weight by at least
the factor `exp ((c - b) η² N / 2)`. -/
private theorem exp_mul_sum_filter_exp_le (hbc : b ≤ c) {η : ℝ} (hη : 0 ≤ η)
    (x : Fin m → Fin N → ℝ) :
    Real.exp (N * ((c - b) / 2 * η ^ 2)) * ((2 ^ N)⁻¹ *
        ∑ σ : Fin N → ℤˣ with ∃ a, η * √N < |patternField[N, σ, x a]|,
          Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) ≤
      ∑ a₀, (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
        (c - b) / 2 * patternField[N, σ, x a₀] ^ 2) := by
  rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun σ hσ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ =>
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)) (by positivity)
  obtain ⟨a₀, ha₀⟩ := (Finset.mem_filter.1 hσ).2
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a₀))
  rw [← Real.exp_add, add_comm]
  have h := pow_le_pow_left₀ (by positivity) ha₀.le 2
  rw [sq_abs, mul_pow, Real.sq_sqrt N.cast_nonneg] at h
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (c - b) / 2)
  exact Real.exp_le_exp.2 (add_le_add_right (by linarith) _)

/-- **No macroscopic overlaps if `h = 0` is the only maximizer.** Let `b > 0` and
`M N / N → α > 0`, and let the entries of the patterns be independent with mean `0`, variance `1`
and values in `[-R, R]`. Let `P` be the limit as `K → ∞` of the suprema over `s ∈ (-1, 1)` of the
variational value for `min (b y² / 2) K` plus `b s² / 2`, and let `Q h` be the limit with `h s` in
the place of `b s² / 2`. Let `Q h - h² / (2 b) < P` for all `h ≠ 0` in `[-b, b]`, and for every
`ε > 0` let the free energy per spin be at least `P - ε` with probability tending to `1`. This holds
if it converges to `P`. Then for every `η > 0` there is `d > 0`, which does not
depend on the laws of the entries, such that with probability tending to `1` the configurations with
`|N⁻¹ σ · x a| > η` for some `a` have a Gibbs mass of at most `exp (-d N)`. -/
theorem exists_tendsto_measureReal_lt_gibbs_large_overlap {α : ℝ} {M : ℕ → ℕ} (hb : 0 < b)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P : ℝ} {Q : ℝ → ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P))
    (hQ : ∀ h, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 (Q h)))
    (hlt : ∀ h ∈ Icc (-b) b, h ≠ 0 → Q h - h ^ 2 / (2 * b) < P) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ (μ : ∀ N, Fin (M N) → Fin N → Measure ℝ)
      [∀ N a i, IsProbabilityMeasure (μ N a i)], (∀ N a i, ∫ y, y ∂μ N a i = 0) →
      (∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) → (∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R) →
      (∀ ε > 0, Tendsto (fun N : ℕ => (Measure.pi fun a => Measure.pi (μ N a)).real
        {x | (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x < P - ε}) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => (Measure.pi fun a => Measure.pi (μ N a)).real {x |
        Real.exp (-(d * N)) < (Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2).real
            {σ | ∃ a, η * √N < |patternField[N, σ, x a]|}}) atTop (𝓝 0) := by
  obtain ⟨c, hbc, P', hP'le, hP'⟩ := exists_gt_tendsto_iSup_teacherParisiValue_le hb hα hP hQ hlt
    (by positivity : 0 < η ^ 2 / 4)
  obtain ⟨g, hg⟩ : ∃ g, g = (c - b) * (η ^ 2 / 4) / 3 := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ div_pos (mul_pos (sub_pos.2 hbc) (by positivity)) three_pos
  obtain ⟨d, hd, h⟩ := exists_eventually_measureReal_lt_sum_sum_exp_le hb hbc.le hP' hα hM R hg0
  refine ⟨g, hg0, fun μ _ h0 h1 hR hL => ?_⟩
  have hexp : Tendsto (fun N : ℕ => Real.exp (-(d * N))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  refine squeeze_zero' (.of_forall fun N => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hexp.add (hL g hg0))
  filter_upwards [h, eventually_ne_atTop 0] with N h hN0
  refine (measureReal_exp_neg_lt_gibbs_le hN0 _ b g (P - g)
    fun x σ => ∃ a, η * √N < |patternField[N, σ, x a]|).trans (add_le_add_left ?_ _)
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans
    (h _ (h0 N) (h1 N) (hR N))
  refine lt_of_le_of_lt ?_ ((mul_lt_mul_of_pos_left hx (Real.exp_pos _)).trans_le
    (exp_mul_sum_filter_exp_le hbc.le hη.le x))
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
  have e : (c - b) / 2 * η ^ 2 = 6 * g := by rw [hg]; ring
  have e' : (c - b) * (η ^ 2 / 4) = 3 * g := by rw [hg]; ring
  linarith

/-- **No macroscopic overlaps for random signs if `h = 0` is the only maximizer.** Let `b > 0` and
`M N / N → α > 0`. Let `Q h` be the limit of the free energy per spin for Gaussian patterns in the
uniform field `h`. If `Q h - h² / (2 b) < Q 0` for all `h ≠ 0` in `[-b, b]`, then for random signs
as patterns and every `η > 0` there is `d > 0` such that with probability tending to `1` the
configurations with `|N⁻¹ σ · x a| > η` for some `a` have a Gibbs mass of at most `exp (-d N)`. -/
theorem exists_tendsto_measureReal_lt_gibbs_large_overlap_rademacher {α : ℝ} {M : ℕ → ℕ}
    (hb : 0 < b) (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {Q : ℝ → ℝ}
    (hQ : ∀ h : ℝ, Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ *
      ∑ σ : Fin N → ℤˣ, Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) +
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) - Q h| ∂patternLaw[M N, N]) atTop (𝓝 0))
    (hlt : ∀ h ∈ Icc (-b) b, h ≠ 0 → Q h - h ^ 2 / (2 * b) < Q 0) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, Tendsto (fun N : ℕ =>
      (Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure).real {x |
        Real.exp (-(d * N)) < (Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2).real
            {σ | ∃ a, η * √N < |patternField[N, σ, x a]|}}) atTop (𝓝 0) := by
  have hQ' (h : ℝ) : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue
      (Measure.dirac ()) (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 (Q h)) := by
    obtain ⟨L, hL, hlim⟩ :=
      exists_tendsto_integral_abs_log_sum_exp_add_uniform_field_half_mul_sq_sub b h hα
    have hi : ∀ᶠ N : ℕ in atTop, Integrable (fun x : Fin (M N) → Fin N → ℝ => (N : ℝ)⁻¹ *
        Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) +
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2))) patternLaw[M N, N] := by
      filter_upwards [eventually_ne_atTop 0] with N hN
      refine Integrable.const_mul ?_ _
      simp only [log_inv_two_pow_mul_sum_exp]
      exact integrable_log_sum_exp fun σ => integrable_energy_add_sum_sq hN
        (fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)) σ
    exact eq_of_tendsto_integral_norm_sub (E := ℝ) hi (hQ h) (hlim M hM) ▸ hL
  obtain ⟨P, hP, -⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
    (e := fun s => b / 2 * s ^ 2) b hα (by fun_prop)
  have hQP : Q 0 ≤ P := by
    simpa using sub_sq_div_le_of_tendsto_iSup_teacherParisiValue hb 0 hP (hQ' 0)
  obtain ⟨d, hd, hmain⟩ := exists_tendsto_measureReal_lt_gibbs_large_overlap hb hα hM hP hQ'
    (fun h hh h0 => (hlt h hh h0).trans_le hQP) 1 hη
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hs : ∀ᵐ y ∂rademacherMeasure, |y| = 1 := HasLaw.id.ae_norm_eq_one_of_rademacherMeasure
  exact ⟨d, hd, hmain (fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
    (fun _ _ _ => hs.mono fun _ hy => hy.le) fun ε hε =>
      tendsto_measureReal_perceptronFreeEnergy_half_mul_sq_lt (R := 1)
        (fun _ _ _ => hs.mono fun _ hy => hy.le)
        (tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le hb.le hP hα hM
          (μ := fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
          (fun _ _ _ => hs.mono fun _ hy => hy.le) fun _ _ => hs) (sub_lt_self P hε)⟩

/-- **No macroscopic overlaps for `b ≤ 1`, at every load.** Let `0 < b ≤ 1` and `M N / N → α > 0`,
and let the entries of the patterns be independent uniform signs. Then for every `η > 0` there is
`d > 0` such that with probability tending to `1` the configurations with `|N⁻¹ σ · x a| > η` for
some `a` have a Gibbs mass of at most `exp (-d N)`. -/
theorem exists_tendsto_measureReal_lt_gibbs_large_overlap_rademacher_of_le_one {α : ℝ}
    {M : ℕ → ℕ} (hb : 0 < b) (hb1 : b ≤ 1) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, Tendsto (fun N : ℕ =>
      (Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure).real {x |
        Real.exp (-(d * N)) < (Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2).real
            {σ | ∃ a, η * √N < |patternField[N, σ, x a]|}}) atTop (𝓝 0) := by
  choose Q hQ hlim using fun h : ℝ =>
    exists_tendsto_integral_abs_log_sum_exp_add_uniform_field_half_mul_sq_sub b h hα
  exact exists_tendsto_measureReal_lt_gibbs_large_overlap_rademacher hb hα hM
    (fun h => hlim h M hM) (fun h _ h0 =>
      sub_sq_div_lt_of_tendsto_iSup_teacherParisiValue hb hb1 hα h0 (hQ 0) (hQ h)) hη

end SpinGlasses

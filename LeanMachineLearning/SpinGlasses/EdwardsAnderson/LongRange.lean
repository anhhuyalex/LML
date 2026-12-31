/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CharacterEnergy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights
import LeanMachineLearning.ForMathlib.Combinatorics.TorusShellSum
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraph
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraphComparison
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.Superadditivity
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.VarianceComparison

/-!
# Spin glasses with long-range interactions

Consider Ising spins on a finite group, for example a discrete torus, and independent centred
Gaussian couplings with the variance `β² f (x - y) / ∑ f` for the pair `{x, y}`. If `∑ f` is large
compared with the maximum of `f`, then no coupling has a large share of the variance at a spin, and
the free energy is close to that of the Sherrington–Kirkpatrick model with the same number of spins.

On a torus of dimension `d` this holds for the power laws `f x = |x| ^ (-α)` with `0 ≤ α ≤ d`: the
free energy converges to the Parisi formula at every temperature when the side of the torus tends to
infinity. For `α > d` the sum of `f` is bounded and the argument does not apply.

## Main results

* `SpinGlasses.tendsto_inv_card_mul_integral_log_parisiInfimum`: the Parisi formula for every family
  of models with transitive symmetries in which the variances become small.
* `SpinGlasses.abs_integral_log_sub_le_of_translation_invariant`: the bound on a finite group.
* `SpinGlasses.abs_integral_log_torus_sub_le`: the bound for power laws on a torus.
* `SpinGlasses.abs_integral_log_torus_euclidean_sub_le`: the bound for powers of the Euclidean
  distance.
* `SpinGlasses.tendsto_integral_log_torus_parisiInfimum`: the Parisi formula for power laws.

## References

* [A. Aronow, P. Lopatto, E. Marinari, G. Parisi, *The local overlap law for the Edwards–Anderson
  model in high dimension*, arXiv:2612.47098, 2026], Theorem 3.1, for the limit of the free energy
  without a rate, under weaker assumptions: no symmetry, and conditions on the rows only in the
  mean.
* [T. Mori, *Instability of the mean-field states and generalization of phase separation in
  long-range interacting systems*, arXiv:1106.4920], Section VI, obtains the result with the replica
  method, which is not rigorous. There the couplings, not the variances, decay like `|x| ^ (-α)`,
  so the condition is `α ≤ d / 2`.
* [M. Okuyama, M. Ohzeki, *Mean-field theory is exact for Ising spin glass models with Kac potential
  in non-additive limit on Nishimori line*, arXiv:2301.13051], for `α < d` on the Nishimori line,
  and for centred couplings at high temperature or in dimension one.
* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], for the method.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

/-- The mean log-partition function of a spin glass with independent centred Gaussian couplings of
the variances `w e`, one for each unordered pair, for the uniform probability measure on the
configurations. -/
local notation "𝐅[" V ", " w "]" => ∫ z, Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x
  fun e => Real.sqrt (w e) * z e) ∂uniformOn (Set.univ : Set (V → ℤˣ)))
    ∂Measure.pi fun _ : Sym2 V => gaussianReal 0 1

/-- The mean of the logarithm of the partition function per spin for equal variances `β² / |V|`, in
terms of the free energy on the complete graph with the vertices `0, …, |V| - 1`. -/
private theorem inv_card_mul_integral_log_eq {V : Type*} [Fintype V] [Nonempty V] {β : ℝ}
    (hβ : 0 ≤ β) :
    (Fintype.card V : ℝ)⁻¹ * 𝐅[V, fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹] =
      -edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin (Fintype.card V))) (gaussianReal 0 1)
        (β / √(Fintype.card V)) - Real.log 2 := by
  classical
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [integral_log_eq_edwardsAndersonFreeEnergy (G := ⊤) (t := β / √(Fintype.card V))
    (by positivity) fun a b hab => by simp [hab, div_eq_mul_inv, mul_pow]]
  rw [← edwardsAndersonFreeEnergy_congr (H := (⊤ : SimpleGraph V))
    (SimpleGraph.Iso.completeGraph (Fintype.equivFin V)) (gaussianReal 0 1)]
  rw [← mul_neg, inv_mul_cancel_left₀ hN, neg_add']

/-- **The Parisi formula for spin glasses with many small variances.** For every `i` consider
independent centred Gaussian couplings on the finite set `V i`, one for each unordered pair, with
the variances `β² w i e`. Suppose that, eventually along the filter `l`, `w i ≥ 0`, the rows of the
matrix `w i` have the sum `1`, the permutations that preserve `w i` act transitively, and the sums
of the squares of the rows are at most `s i`, where `s i` tends to `0`. Then, for every `β`, the
mean of the logarithm of the partition function per spin, for the uniform probability measure on
the configurations, converges to the minimum of the Parisi functional of the
Sherrington–Kirkpatrick model at `β`, minus `log 2`. -/
theorem tendsto_inv_card_mul_integral_log_parisiInfimum {κ : Type*} {l : Filter κ}
    {V : κ → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {w : ∀ i, Sym2 (V i) → ℝ}
    (h0 : ∀ᶠ i in l, ∀ e, 0 ≤ w i e) (h1 : ∀ᶠ i in l, ∀ x, ∑ y, w i s(x, y) = 1)
    (htr : ∀ᶠ i in l, ∀ x y, ∃ π : Equiv.Perm (V i), π x = y ∧ ∀ e, w i (e.map π) = w i e)
    {s : κ → ℝ} (hs : ∀ᶠ i in l, ∀ x, ∑ y, w i s(x, y) ^ 2 ≤ s i) (hs0 : Tendsto s l (𝓝 0))
    (β : ℝ) :
    Tendsto (fun i => (Fintype.card (V i) : ℝ)⁻¹ * 𝐅[V i, fun e => β ^ 2 * w i e]) l
      (𝓝 (parisiInfimum (fun x => β ^ 2 * x) (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) -
        Real.log 2)) := by
  wlog hβ : 0 ≤ β generalizing β
  · simpa only [neg_sq] using this (-β) (by linarith)
  -- the number of spins tends to infinity, because `1 / |V i| ≤ s i`
  have hcard : Tendsto (fun i => Fintype.card (V i)) l atTop := by
    refine tendsto_natCast_atTop_iff (R := ℝ).1 ?_
    have h : Tendsto (fun i => (Fintype.card (V i) : ℝ)⁻¹) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' (.of_forall fun i => by positivity) ?_ hs0,
        .of_forall fun i => Set.mem_Ioi.2 (by positivity)⟩
      filter_upwards [h1, hs] with i h1 hs
      obtain ⟨x⟩ := (inferInstance : Nonempty (V i))
      exact (Weights.inv_card_le_sum_sq (h1 x)).trans (hs x)
    exact h.inv_tendsto_nhdsGT_zero.congr fun i => inv_inv _
  have h2 := ((tendsto_edwardsAndersonFreeEnergy_top_parisiInfimum β).comp hcard).neg.sub_const
    (Real.log 2)
  rw [neg_neg] at h2
  have h3 : Tendsto (fun i => (1 + 4 * β ^ 2) * s i ^ (1 / 5 : ℝ)) l (𝓝 0) := by
    simpa using (hs0.rpow_const (p := (1 / 5 : ℝ)) (.inr (by norm_num))).const_mul (1 + 4 * β ^ 2)
  have h4 := squeeze_zero_norm' (f := fun i => (Fintype.card (V i) : ℝ)⁻¹ *
    𝐅[V i, fun e => β ^ 2 * w i e] - (Fintype.card (V i) : ℝ)⁻¹ *
      𝐅[V i, fun _ => β ^ 2 * (Fintype.card (V i) : ℝ)⁻¹]) ?_ h3
  · have h5 := h4.add h2
    rw [zero_add] at h5
    refine h5.congr fun i => ?_
    simp only [inv_card_mul_integral_log_eq hβ, Function.comp_apply]
    ring
  · filter_upwards [h0, h1, htr, hs] with i h0 h1 htr hs
    have hN : (0 : ℝ) < Fintype.card (V i) := by positivity
    refine (Real.norm_eq_abs _).trans_le ?_
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN), inv_mul_le_iff₀ hN]
    exact abs_integral_log_sub_le_rpow_sum_sq h0 h1 htr β hs

/-- **Translation-invariant variances satisfy the assumptions of the comparison.** Let
`0 ≤ f ≤ M` be a function on a finite group that is not `0`, and let `w s(x, y) = f (x - y) / ∑ f`.
Then `w ≥ 0`, the rows of `w` have the sum `1`, the permutations that preserve `w` act transitively,
and the sums of the squares of the rows are at most `M / ∑ f`. -/
theorem translation_invariant_variances_properties {V : Type*} [Fintype V] [AddGroup V]
    {f : V → ℝ} (h0 : ∀ x, 0 ≤ f x) {M : ℝ} (hM : ∀ x, f x ≤ M) (hf : 0 < ∑ x, f x)
    {w : Sym2 V → ℝ} (hw : ∀ x y, w s(x, y) = f (x - y) / ∑ x, f x) :
    (∀ e, 0 ≤ w e) ∧ (∀ x, ∑ y, w s(x, y) = 1) ∧
      (∀ x y, ∃ π : Equiv.Perm V, π x = y ∧ ∀ e, w (e.map π) = w e) ∧
        ∀ x, ∑ y, w s(x, y) ^ 2 ≤ M / ∑ x, f x := by
  have hsum (x : V) : ∑ y, f (x - y) = ∑ y, f y := (Equiv.subLeft x).sum_comp f
  refine ⟨fun e => ?_, fun x => ?_, fun x y => ⟨Equiv.addRight (-x + y), by simp, fun e => ?_⟩,
    fun x => ?_⟩
  · induction e with
    | _ x y => exact hw x y ▸ div_nonneg (h0 _) hf.le
  · simp only [hw]
    rw [← Finset.sum_div, hsum, div_self hf.ne']
  · induction e with
    | _ a b => simp [hw]
  · simp only [hw, div_pow, ← Finset.sum_div]
    rw [div_le_div_iff₀ (by positivity) hf, sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hf.le
    rw [← hsum x, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => (sq _).trans_le (mul_le_mul_of_nonneg_right (hM _) (h0 _))

/-- **Translation-invariant variances.** Let `V` be a finite group, let `0 ≤ f ≤ M` be a function
that is not `0`, and let `w s(x, y) = f (x - y) / ∑ f`. So `f` is even. For independent centred
Gaussian couplings with the variances `β² w e`, one for each unordered pair `e`, the mean of the
logarithm of the partition function per spin differs from the one with all variances equal to
`β² / |V|` by at most `(1 + 4 β²) (M / ∑ f) ^ (1 / 5)`. -/
theorem abs_integral_log_sub_le_of_translation_invariant {V : Type*} [Fintype V] [AddGroup V]
    {f : V → ℝ} (h0 : ∀ x, 0 ≤ f x) {M : ℝ} (hM : ∀ x, f x ≤ M)
    (hf : 0 < ∑ x, f x) {w : Sym2 V → ℝ} (hw : ∀ x y, w s(x, y) = f (x - y) / ∑ x, f x) (β : ℝ) :
    |(Fintype.card V : ℝ)⁻¹ * 𝐅[V, fun e => β ^ 2 * w e] -
      (Fintype.card V : ℝ)⁻¹ * 𝐅[V, fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹]| ≤
        (1 + 4 * β ^ 2) * (M / ∑ x, f x) ^ (1 / 5 : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card V := by positivity
  obtain ⟨hw0, hw1, htr, hs⟩ := translation_invariant_variances_properties h0 hM hf hw
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN), inv_mul_le_iff₀ hN]
  exact abs_integral_log_sub_le_rpow_sum_sq hw0 hw1 htr β hs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The sum over a torus of a function that is at least `c |x| ^ (-α)`, where `α` is at most the
dimension. -/
private theorem mul_log_le_sum_torus {L : ℕ} [NeZero L] {α : ℝ} (hα : α ≤ Fintype.card ι)
    {f : (ι → ZMod L) → ℝ} (h0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ≠ 0, c * ((Finset.univ.sup fun i => (x i).valMinAbs.natAbs : ℕ) : ℝ) ^ (-α) ≤ f x) :
    c * Real.log ((L / 2 : ℕ) + 1) ≤ ∑ x, f x := by
  refine (mul_le_mul_of_nonneg_left (log_le_sum_torus_rpow_neg hα) hc.le).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun x hx => hf x (Finset.mem_filter.1 hx).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => h0 x)

/-- **Power laws on a torus.** On the torus `(ℤ / L) ^ ι` of dimension `d ≥ 1`, let `|x|` be the
largest distance of a coordinate of `x` to `0`. Let `0 ≤ f ≤ M` with
`f x ≥ c |x| ^ (-α)` for `x ≠ 0`, where `c > 0` and `α ≤ d`. For the variances
`β² f (x - y) / ∑ f`, the mean of the logarithm of the partition function per spin differs from the
one of the Sherrington–Kirkpatrick model with the same number of spins by at most
`(1 + 4 β²) (M / (c log (⌊L / 2⌋ + 1))) ^ (1 / 5)`. -/
theorem abs_integral_log_torus_sub_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α : ℝ}
    (hα : α ≤ Fintype.card ι) {f : (ι → ZMod L) → ℝ} (h0 : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : ∀ x, f x ≤ M) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ≠ 0, c * ((Finset.univ.sup fun i => (x i).valMinAbs.natAbs : ℕ) : ℝ) ^ (-α) ≤ f x)
    {w : Sym2 (ι → ZMod L) → ℝ} (hw : ∀ x y, w s(x, y) = f (x - y) / ∑ x, f x) (β : ℝ) :
    |(Fintype.card (ι → ZMod L) : ℝ)⁻¹ * 𝐅[ι → ZMod L, fun e => β ^ 2 * w e] -
      (Fintype.card (ι → ZMod L) : ℝ)⁻¹ *
        𝐅[ι → ZMod L, fun _ => β ^ 2 * (Fintype.card (ι → ZMod L) : ℝ)⁻¹]| ≤
          (1 + 4 * β ^ 2) * (M / (c * Real.log ((L / 2 : ℕ) + 1))) ^ (1 / 5 : ℝ) := by
  have hlog : 0 < Real.log ((L / 2 : ℕ) + 1) := Real.log_pos (by
    have : 0 < L / 2 := by omega
    have : (0 : ℝ) < (L / 2 : ℕ) := by exact_mod_cast this
    linarith)
  have hS := mul_log_le_sum_torus hα h0 hc hf
  have hM0 : 0 ≤ M := (h0 0).trans (hM 0)
  have hS0 := (mul_pos hc hlog).trans_le hS
  refine (abs_integral_log_sub_le_of_translation_invariant h0 hM hS0 hw β).trans ?_
  gcongr

/-- **Powers of the Euclidean distance.** On the torus `(ℤ / L) ^ ι` of dimension `d ≥ 1`, let `‖x‖`
be the Euclidean distance of `x` to `0`, and let `0 ≤ α ≤ d`. For the variances
`β² ‖x - y‖ ^ (-α) / S`, where `S` is the sum of `‖x‖ ^ (-α)` over the torus, the mean of the
logarithm of the partition function per spin differs from the one of the Sherrington–Kirkpatrick
model with the same number of spins by at most
`(1 + 4 β²) (d ^ (d / 2) / log (⌊L / 2⌋ + 1)) ^ (1 / 5)`. The bound does not depend on `α`. -/
theorem abs_integral_log_torus_euclidean_sub_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Fintype.card ι) {w : Sym2 (ι → ZMod L) → ℝ}
    (hw : ∀ x y, w s(x, y) = √(∑ i, ((x i - y i).valMinAbs : ℝ) ^ 2) ^ (-α) /
      ∑ x : ι → ZMod L, √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) ^ (-α)) (β : ℝ) :
    |(Fintype.card (ι → ZMod L) : ℝ)⁻¹ * 𝐅[ι → ZMod L, fun e => β ^ 2 * w e] -
      (Fintype.card (ι → ZMod L) : ℝ)⁻¹ *
        𝐅[ι → ZMod L, fun _ => β ^ 2 * (Fintype.card (ι → ZMod L) : ℝ)⁻¹]| ≤
          (1 + 4 * β ^ 2) * ((Fintype.card ι : ℝ) ^ (Fintype.card ι / 2 : ℝ) /
            Real.log ((L / 2 : ℕ) + 1)) ^ (1 / 5 : ℝ) := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) < Fintype.card ι := zero_lt_one.trans_le hd
  -- every nonzero point has a coordinate of absolute value at least `1`
  have hge (x : ι → ZMod L) (hx : x ≠ 0) : 1 ≤ √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    refine Real.one_le_sqrt.2 (le_trans ?_ (Finset.single_le_sum
      (f := fun i => ((x i).valMinAbs : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
    have h : (x i).valMinAbs ≠ 0 := by simpa using hi
    exact_mod_cast (sq_pos_of_ne_zero h : 0 < (x i).valMinAbs ^ 2)
  have hle (x : ι → ZMod L) : √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) ≤
      √(Fintype.card ι) * (Finset.univ.sup fun i => (x i).valMinAbs.natAbs : ℕ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hd0.le, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Finset.le_sup
      (f := fun i => (x i).valMinAbs.natAbs) (Finset.mem_univ i))) 2
  refine (abs_integral_log_torus_sub_le hL hα (M := 1)
    (c := (Fintype.card ι : ℝ) ^ (-(Fintype.card ι / 2) : ℝ))
    (f := fun x => √(∑ i, ((x i).valMinAbs : ℝ) ^ 2) ^ (-α)) (fun x => by positivity)
    (fun x => ?_) (by positivity) (fun x hx => ?_) hw β).trans_eq ?_
  · rcases eq_or_ne x 0 with rfl | hx
    · simpa using Real.zero_rpow_le_one (-α)
    · exact Real.rpow_le_one_of_one_le_of_nonpos (hge x hx) (neg_nonpos.2 hα0)
  · refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hge x hx)) (hle x)
      (neg_nonpos.2 hα0))
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hd0.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd (by linarith))
      (by positivity)
  · rw [Real.rpow_neg hd0.le, one_div, mul_inv, inv_inv, ← div_eq_mul_inv]

/-- **The Parisi formula for spin glasses with long-range interactions.** On the torus
`(ℤ / (n + 1)) ^ ι` of dimension `d ≥ 1`, consider independent centred Gaussian couplings with the
variances `β² f (x - y) / ∑ f`, where `f = f n` satisfies `0 ≤ f ≤ M` and `f x ≥ c |x| ^ (-α)` for
`x ≠ 0`, with `c > 0` and `α ≤ d` that do not depend on `n`. For example, `f x = |x| ^ (-α)` with
`0 ≤ α ≤ d`. For every `β` the mean of the logarithm of the partition function per spin, for the
uniform probability measure on the configurations, converges to the minimum of the Parisi functional
of the Sherrington–Kirkpatrick model at `β`, minus `log 2`. -/
theorem tendsto_integral_log_torus_parisiInfimum {α : ℝ} (hα : α ≤ Fintype.card ι)
    {f : ∀ n : ℕ, (ι → ZMod (n + 1)) → ℝ} (h0 : ∀ n x, 0 ≤ f n x)
    {M : ℝ} (hM : ∀ n x, f n x ≤ M) {c : ℝ} (hc : 0 < c)
    (hf : ∀ n, ∀ x ≠ 0,
      c * ((Finset.univ.sup fun i => (x i).valMinAbs.natAbs : ℕ) : ℝ) ^ (-α) ≤ f n x)
    {w : ∀ n : ℕ, Sym2 (ι → ZMod (n + 1)) → ℝ}
    (hw : ∀ n x y, w n s(x, y) = f n (x - y) / ∑ x, f n x) (β : ℝ) :
    Tendsto (fun n : ℕ => (Fintype.card (ι → ZMod (n + 1)) : ℝ)⁻¹ *
      𝐅[ι → ZMod (n + 1), fun e => β ^ 2 * w n e]) atTop
        (𝓝 (parisiInfimum (fun x => β ^ 2 * x) (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) -
          Real.log 2)) := by
  have hlog : Tendsto (fun n : ℕ => c * Real.log (((n + 1) / 2 : ℕ) + 1)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp ((Nat.tendsto_div_const_atTop two_ne_zero).comp
        (tendsto_add_atTop_nat 1))))).const_mul_atTop hc
  have hS : Tendsto (fun n => ∑ x, f n x) atTop atTop :=
    tendsto_atTop_mono (fun n => mul_log_le_sum_torus hα (h0 n) hc (hf n)) hlog
  have hw' : ∀ᶠ n in atTop, _ := (hS.eventually_gt_atTop 0).mono fun n hn =>
    translation_invariant_variances_properties (h0 n) (hM n) hn (hw n)
  exact tendsto_inv_card_mul_integral_log_parisiInfimum (hw'.mono fun _ h => h.1)
    (hw'.mono fun _ h => h.2.1) (hw'.mono fun _ h => h.2.2.1) (hw'.mono fun _ h => h.2.2.2)
      (hS.const_div_atTop M) β

end SpinGlasses

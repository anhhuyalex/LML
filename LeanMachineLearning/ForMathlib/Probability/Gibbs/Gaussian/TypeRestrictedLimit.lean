/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Subadditive
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax

/-!
# Limits of free energies that are superadditive only on fixed types

The argument of Guerra and Toninelli for the existence of the limit of `N⁻¹ 𝔼 log Z_N` compares the
Gaussian field of a system of size `N + M` with the independent sum of the fields of its two parts.
It needs a bound on the variances.  For several replicas of one system with the same disorder, the
variance of the energy depends on the overlaps between the replicas, and the bound fails.  It
still holds for configurations in which the two parts have the same overlaps.

This file proves the limit in that situation.  Each configuration `a` of the system of size `N` has
a *type* `c N a` in an additive monoid, for example the vector of unnormalized overlaps.  The
comparison is only assumed between configurations whose two parts have the same type per site.
The number of types is `exp (o(N))`, so that one type carries the expected log-partition function
up to `o(N)`, by Gaussian concentration.

## Main declarations

* `ProbabilityTheory.integral_log_sum_exp_fiber_add_le`: superadditivity of the restricted free
  energies.
* `ProbabilityTheory.exists_tendsto_inv_mul_integral_log_sum_exp_of_type`: existence of the limit.

## References

* F. Guerra, F. L. Toninelli, *The infinite volume limit in generalized mean field disordered
  models*, Markov Process. Related Fields 9, 2003.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

variable {A Ω : ℕ → Type*} [∀ N, Fintype (A N)] [∀ N, Nonempty (A N)] [∀ N, MeasurableSpace (Ω N)]
  {μ : ∀ N, Measure (Ω N)} {H : ∀ N, A N → Ω N → ℝ} {b : ∀ N, A N → ℝ} {G : Type*}
  [AddCommMonoid G] {c : ∀ N, A N → G} (e : ∀ N M, A N × A M → A (N + M))

omit [∀ N, Nonempty (A N)] in
/-- **Superadditivity on fixed types.**  Let `H N` be centered Gaussian fields on finite sets `A N`,
with embeddings `e : A N × A M → A (N + M)` along which the biases `b N` and the types `c N` add.
Let `D(p, q)` be the covariance of the independent sum `H_N(p₁) + H_M(p₂)` minus the covariance of
`H_{N+M}(e p)`.  If `D(p, p) ≤ D(p, q)` whenever in both `p` and `q` the two components have the
same type per site, then the expected log-partition function restricted to the type `k` in the
system of size `N`, plus the one restricted to the type `l` in the system of size `M`, is at most
the one restricted to `k + l` in the system of size `N + M`, provided that `k / N = l / M`. -/
theorem integral_log_sum_exp_fiber_add_le [DecidableEq G] (he : ∀ N M, Function.Injective (e N M))
    (hG : ∀ N, 0 < N → HasGaussianLaw (fun ω a => H N a ω) (μ N))
    (h0 : ∀ N, 0 < N → ∀ a, ∫ ω, H N a ω ∂μ N = 0)
    (hb : ∀ N M p, b (N + M) (e N M p) = b N p.1 + b M p.2)
    (hc : ∀ N M p, c (N + M) (e N M p) = c N p.1 + c M p.2)
    (hle : ∀ N M, 0 < N → 0 < M → ∀ p q, M • c N p.1 = N • c M p.2 → M • c N q.1 = N • c M q.2 →
      (∫ ω, H N p.1 ω * H N p.1 ω ∂μ N + ∫ ω, H M p.2 ω * H M p.2 ω ∂μ M -
        ∫ ω, H _ (e N M p) ω * H _ (e N M p) ω ∂μ (N + M)) ≤
      (∫ ω, H N p.1 ω * H N q.1 ω ∂μ N + ∫ ω, H M p.2 ω * H M q.2 ω ∂μ M -
        ∫ ω, H _ (e N M p) ω * H _ (e N M q) ω ∂μ (N + M)))
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {k l : G} (hk : k ∈ Set.range (c N))
    (hl : l ∈ Set.range (c M)) (hkl : M • k = N • l) :
    ∫ ω, Real.log (∑ a : {a // c N a = k}, Real.exp (H N a ω + b N a)) ∂μ N +
        ∫ ω, Real.log (∑ a : {a // c M a = l}, Real.exp (H M a ω + b M a)) ∂μ M ≤
      ∫ ω, Real.log (∑ a : {a // c (N + M) a = k + l},
        Real.exp (H (N + M) a ω + b (N + M) a)) ∂μ (N + M) := by
  obtain ⟨a₁, ha₁⟩ := hk
  obtain ⟨a₂, ha₂⟩ := hl
  have hNM : 0 < N + M := add_pos hN hM
  have : Nonempty {a // c N a = k} := ⟨⟨a₁, ha₁⟩⟩
  have : Nonempty {a // c M a = l} := ⟨⟨a₂, ha₂⟩⟩
  have := (hG _ hNM).isProbabilityMeasure
  let ι : {a // c N a = k} × {a // c M a = l} → {a // c (N + M) a = k + l} := fun p =>
    ⟨e N M (p.1, p.2), by rw [hc, p.1.property, p.2.property]⟩
  have hι : Function.Injective ι := fun p q hpq => by
    have := he N M (congrArg Subtype.val hpq)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))
  have hsplit := integral_log_sum_exp_add_le_of_covariance_sub_le
    (X := fun p : {a // c N a = k} × {a // c M a = l} => H (N + M) (e N M (p.1, p.2)))
    (Y₁ := fun a : {a // c N a = k} => H N a) (Y₂ := fun a : {a // c M a = l} => H M a)
    ((hG _ hNM).reindex _) ((hG N hN).reindex _) ((hG M hM).reindex _) (fun _ => h0 _ hNM _)
    (fun _ => h0 N hN _) (fun _ => h0 M hM _)
    (fun p q => hle N M hN hM (p.1, p.2) (q.1, q.2) (by rw [p.1.property, p.2.property, hkl])
      (by rw [q.1.property, q.2.property, hkl])) (fun a => b N a) fun a => b M a
  refine hsplit.trans ?_
  simpa only [← hb N M (_, _)] using integral_log_sum_exp_comp_le_of_injective (μ := μ (N + M))
    (H := fun ω (a : {a // c (N + M) a = k + l}) => H (N + M) a ω + b (N + M) a)
    (fun a => ((hG _ hNM).eval a.val).integrable.add (integrable_const _)) hι

/-- **Superadditivity along the multiples of a type**: if a family `Q n k`, `k` in a set `S n` of
types, is superadditive whenever `k / n = l / m`, then `j Q n k ≤ Q (j n) (j k)` for `j ≥ 1`. -/
private theorem succ_mul_le_of_superadditive {S : ℕ → Set G} {Q : ℕ → G → ℝ}
    (hQ : ∀ n m, 0 < n → 0 < m → ∀ k ∈ S n, ∀ l ∈ S m, m • k = n • l →
      k + l ∈ S (n + m) ∧ Q n k + Q m l ≤ Q (n + m) (k + l))
    {n : ℕ} (hn : 0 < n) {k : G} (hk : k ∈ S n) (j : ℕ) :
    (j + 1) • k ∈ S ((j + 1) * n) ∧ (j + 1) * Q n k ≤ Q ((j + 1) * n) ((j + 1) • k) := by
  induction j with
  | zero => simp [hk]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := hQ _ n (Nat.mul_pos j.succ_pos hn) hn _ ih.1 k hk
      (by rw [← mul_nsmul', mul_comm])
    rw [Nat.succ_mul (j + 1) n, succ_nsmul k (j + 1)]
    refine ⟨h1, le_trans ?_ h2⟩
    push_cast
    linarith [ih.2]

omit [AddCommMonoid G] in
/-- **One type carries the free energy**: if the variances are at most `N V` and the logarithm of
the number of types is `o(N)`, then for large `N` the restriction to a suitable type lowers the
expected log-partition function by at most `N ε`. -/
private theorem eventually_exists_integral_log_sum_exp_le_fiber_add [DecidableEq G] {V : ℝ}
    (hG : ∀ N, 0 < N → HasGaussianLaw (fun ω a => H N a ω) (μ N))
    (hV : ∀ N, 0 < N → ∀ a, ∫ ω, H N a ω ^ 2 ∂μ N ≤ N * V)
    (hcard : Tendsto (fun N : ℕ => Real.log (Nat.card (Set.range (c N))) / N) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k ∈ Set.range (c n),
      ∫ ω, Real.log (∑ a, Real.exp (H n a ω + b n a)) ∂μ n ≤
        ∫ ω, Real.log (∑ a : {a // c n a = k}, Real.exp (H n a ω + b n a)) ∂μ n + n * ε := by
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ V * t ≤ ε / 2 := by
    obtain ⟨t, ht0, ht⟩ := exists_pos_mul_lt (half_pos hε) |V|
    have hmin : 0 < min 1 t := lt_min one_pos ht0
    exact ⟨min 1 t, hmin, min_le_left _ _, (mul_le_mul (le_abs_self V) (min_le_right _ _)
      hmin.le (abs_nonneg V)).trans ht.le⟩
  filter_upwards [hcard.eventually_le_const (show 0 < t * (ε / 2) by positivity),
    eventually_gt_atTop 0] with n hn hn0
  obtain ⟨⟨k, hk⟩, hFk⟩ := exists_integral_log_sum_exp_le_fiber_add (hG n hn0) (hV n hn0) (b n)
    (Set.rangeFactorization_surjective (f := c n)) ht0 ht1
  refine ⟨k, hk, ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.2 hn0), Nat.card_eq_fintype_card] at hn
  have h1 : Real.log (Fintype.card (Set.range (c n))) / t ≤ n * (ε / 2) := by
    rw [div_le_iff₀ ht0]
    linarith
  have h2 : n * V * t ≤ n * (ε / 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
  have h3 (ω : Ω n) : ∑ a : {a // Set.rangeFactorization (c n) a = ⟨k, hk⟩},
      Real.exp (H n a ω + b n a) = ∑ a : {a // c n a = k}, Real.exp (H n a ω + b n a) :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun a => Subtype.ext_iff) _ _ fun _ => rfl
  simp only [h3] at hFk
  linarith

/-- **The Guerra–Toninelli limit by restriction to types.**  Let `H N` be centered Gaussian fields
on finite sets `A N`, with variances at most `N V` and with embeddings `e : A N × A M → A (N + M)`
along which the biases `b N` and the types `c N` add.  Let `D(p, q)` be the covariance of the
independent sum `H_N(p₁) + H_M(p₂)` minus the covariance of `H_{N+M}(e p)`.  Suppose that

* `D(p, p) ≤ D(p, q)` whenever in both `p` and `q` the two components have the same type per site;
* `D(p, p) - D(p, q) ≤ M K` for all `p` and `q`;
* the logarithm of the number of types is `o(N)`, and `𝔼 log ∑ₐ exp (H_N a + b_N a) ≤ N C`.

Then `N⁻¹ 𝔼 log ∑ₐ exp (H_N a + b_N a)` converges.

The free energy need not be superadditive, because the first condition can fail without the
restriction on the types.  On a fixed type it holds, and by concentration one type carries the
whole free energy up to `o(N)`. -/
theorem exists_tendsto_inv_mul_integral_log_sum_exp_of_type
    (he : ∀ N M, Function.Injective (e N M)) {C K V : ℝ}
    (hG : ∀ N, 0 < N → HasGaussianLaw (fun ω a => H N a ω) (μ N))
    (h0 : ∀ N, 0 < N → ∀ a, ∫ ω, H N a ω ∂μ N = 0)
    (hV : ∀ N, 0 < N → ∀ a, ∫ ω, H N a ω ^ 2 ∂μ N ≤ N * V)
    (hb : ∀ N M p, b (N + M) (e N M p) = b N p.1 + b M p.2)
    (hc : ∀ N M p, c (N + M) (e N M p) = c N p.1 + c M p.2)
    (hcard : Tendsto (fun N : ℕ => Real.log (Nat.card (Set.range (c N))) / N) atTop (𝓝 0))
    (hle : ∀ N M, 0 < N → 0 < M → ∀ p q, M • c N p.1 = N • c M p.2 → M • c N q.1 = N • c M q.2 →
      (∫ ω, H N p.1 ω * H N p.1 ω ∂μ N + ∫ ω, H M p.2 ω * H M p.2 ω ∂μ M -
        ∫ ω, H _ (e N M p) ω * H _ (e N M p) ω ∂μ (N + M)) ≤
      (∫ ω, H N p.1 ω * H N q.1 ω ∂μ N + ∫ ω, H M p.2 ω * H M q.2 ω ∂μ M -
        ∫ ω, H _ (e N M p) ω * H _ (e N M q) ω ∂μ (N + M)))
    (hK : ∀ N M, 0 < N → 0 < M → ∀ p q,
      (∫ ω, H N p.1 ω * H N p.1 ω ∂μ N + ∫ ω, H M p.2 ω * H M p.2 ω ∂μ M -
        ∫ ω, H _ (e N M p) ω * H _ (e N M p) ω ∂μ (N + M)) -
      (∫ ω, H N p.1 ω * H N q.1 ω ∂μ N + ∫ ω, H M p.2 ω * H M q.2 ω ∂μ M -
        ∫ ω, H _ (e N M p) ω * H _ (e N M q) ω ∂μ (N + M)) ≤ M * K)
    (hC : ∀ N, 0 < N → ∫ ω, Real.log (∑ a, Real.exp (H N a ω + b N a)) ∂μ N ≤ N * C) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∫ ω, Real.log (∑ a, Real.exp (H N a ω + b N a)) ∂μ N) atTop (𝓝 L) := by
  classical
  let F : ℕ → ℝ := fun N => ∫ ω, Real.log (∑ a, Real.exp (H N a ω + b N a)) ∂μ N
  let Q : ℕ → G → ℝ := fun N k =>
    ∫ ω, Real.log (∑ a : {a // c N a = k}, Real.exp (H N a ω + b N a)) ∂μ N
  have hint {N : ℕ} (hN : 0 < N) (a : A N) : Integrable (fun ω => H N a ω + b N a) (μ N) :=
    have := (hG N hN).isProbabilityMeasure
    ((hG N hN).eval a).integrable.add (integrable_const _)
  have hQF {N : ℕ} (hN : 0 < N) {k : G} (hk : k ∈ Set.range (c N)) : Q N k ≤ F N := by
    have := (hG N hN).isProbabilityMeasure
    have : Nonempty {a // c N a = k} := let ⟨a, ha⟩ := hk; ⟨⟨a, ha⟩⟩
    exact integral_log_sum_exp_comp_le_of_injective (hint hN) Subtype.val_injective
  have hQmul {n : ℕ} (hn : 0 < n) {k : G} (hk : k ∈ Set.range (c n)) (j : ℕ) :
      (j + 1) • k ∈ Set.range (c ((j + 1) * n)) ∧
        (j + 1) * Q n k ≤ Q ((j + 1) * n) ((j + 1) • k) :=
    succ_mul_le_of_superadditive (S := fun n => Set.range (c n)) (Q := Q)
      (fun _ _ hN hM _ hk _ hl hkl => by
        obtain ⟨⟨a, ha⟩, a', ha'⟩ := And.intro hk hl
        exact ⟨⟨e _ _ (a, a'), by rw [hc, ha, ha']⟩, integral_log_sum_exp_fiber_add_le
          e he hG h0 hb hc hle hN hM ⟨a, ha⟩ ⟨a', ha'⟩ hkl⟩) hn hk j
  have hadd (m r : ℕ) (hm : 0 < m) (hr : 0 < r) : F m + F r ≤ F (m + r) + r * (K / 2) := by
    have hmr : 0 < m + r := add_pos hm hr
    have := (hG _ hmr).isProbabilityMeasure
    have h1 := integral_log_sum_exp_add_sub_le_half_of_covariance
      ((hG _ hmr).reindex (e m r)) (hG m hm) (hG r hr) (fun _ => h0 _ hmr _) (h0 m hm) (h0 r hr)
      (hK m r hm hr) (b m) (b r)
    simp only [← hb] at h1
    linarith [integral_log_sum_exp_comp_le_of_injective (hint hmr) (he m r)]
  have hmul (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 0 < j → j * (F n - n * ε) ≤ F (j * n) := by
    filter_upwards [eventually_exists_integral_log_sum_exp_le_fiber_add (b := b) hG hV hcard hε,
      eventually_gt_atTop 0] with n ⟨k, hk, hQ⟩ hn0 j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨hk', hjk⟩ := hQmul hn0 hk j
    calc ((j + 1 : ℕ) : ℝ) * (F n - n * ε) ≤ (j + 1) * Q n k := by
          push_cast
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hjk.trans (hQF (Nat.mul_pos hj hn0) hk')
  simpa only [div_eq_inv_mul] using exists_tendsto_div_atTop_of_mul_le hmul hadd hC

end ProbabilityTheory

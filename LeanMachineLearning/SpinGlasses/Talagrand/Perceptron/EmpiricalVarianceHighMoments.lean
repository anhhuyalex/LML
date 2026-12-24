/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.EmpiricalVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapHighMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RemovedTermMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.JointReplicaLaw

/-!
# Higher moments of the empirical variance of `u'` (Talagrand Section 2.5, Theorem 2.5.2)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, Theorem 2.5.2,
Eqs. (2.99)--(2.106).

For the `s`-interpolating Hamiltonian (2.76) on `N + 1` spins and `M` constraints at any
`s ∈ [0, 1]`, under assumption (2.7) and small load `α K(D) ≤ 1`, any solution `(q, r)` of (2.68)
satisfies
$$\forall k \ge 0, \quad
  \nu_s\!\left(\left(\frac{1}{N + 1} \sum_{j < M}
    u'(S_{j, s}^1) u'(S_{j, s}^2) - r\right)^{2k}\right)
  \le \left(\frac{\alpha k L}{N + 1}\right)^k$$
(with the `k = 0` power understood as `1`).

The proof writes the average as an integral over the joint law of the disorder and the two replicas,
and applies `MeasureTheory.integral_inv_mul_sum_even_pow_le` to the `M + 1` variables
`u'(S_{j, s}^1) u'(S_{j, s}^2) - r̂`. They are exchangeable
(`integral_interpolating_constraint_swap`), and the cavity bound for one of them against the odd
powers of the normalized partial sums
$$C_S = \frac{1}{M + 1} \sum_{j \in S}
  \left(u'(S_{j, s}^1)\,u'(S_{j, s}^2) - \widehat{r}\right),
  \quad S \subseteq \mathrm{Fin}(M + 1),$$
is `exists_abs_integral_last_constraint_mul_le`. This gives $\nu_s(C_S^{2k}) \le (k L / (M + 1))^k$
for every $S$, and the theorem follows from the identity
$$\alpha^{2k} \left(\frac{k L}{M + 1}\right)^k
  = \left(\frac{\alpha k L}{N + 1}\right)^k, \quad \alpha = \frac{M + 1}{N + 1}.$$

Lemma 2.4.3, `integral_interpolating_deriv_empirical_variance_le`, is the case `k = 1`. The step
(2.86) of its proof in the book, the split of the last constraint, is the case `k = 0` of the
induction step `MeasureTheory.integral_even_pow_le_of_removed_term`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### Notation for the interpolating system with `L` spins and `M` constraints -/

/-- The disorder: the rows `g`, the shared Gaussians `z` and the external field `z'`. -/
local notation "Ω[" M ", " L "]" => ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)

/-- The states: the spins and the auxiliary coordinates. -/
local notation "𝓢[" M ", " L "]" => (Fin L → ℤˣ) × (Fin M → ℝ)

/-- The Gaussian law of the disorder. -/
local notation "ℙ[" M ", " L "]" => Measure.prod (Measure.prod
  (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1)
  (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (Measure.pi fun _ : Fin L => gaussianReal 0 1)

/-- The reference measure of the states. -/
local notation "μ[" M ", " L "]" => Measure.prod (Measure.count : Measure (Fin L → ℤˣ))
  (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- The interpolating field of the constraint `k`. -/
local notation "S[" L ", " s ", " q "](" ω ", " x ", " k ")" =>
  Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, Prod.fst (Prod.fst ω) k i *
    ((Prod.fst x i : ℤ) : ℝ)) +
    Real.sqrt (1 - s) * (Real.sqrt q * Prod.snd (Prod.fst ω) k +
      Real.sqrt (1 - q) * Prod.snd x k)

/-- The interpolating energy. -/
local notation "E[" M ", " L ", " u ", " s ", " q ", " r "](" ω ", " x ")" =>
  (∑ k : Fin M, u S[L, s, q](ω, x, k)) +
    ∑ i : Fin L, ((Prod.fst x i : ℤ) : ℝ) * Real.sqrt (1 - s) * Prod.snd ω i * Real.sqrt r

/-- The interpolating Gibbs law of one replica. -/
local notation "ν[" M ", " L ", " u ", " s ", " q ", " r "](" ω ")" =>
  Measure.tilted μ[M, L] fun x : 𝓢[M, L] => E[M, L, u, s, q, r](ω, x)


/-- The deviation of the constraint `j` for two replicas. -/
local notation "T[" L ", " u ", " s ", " q "](" ω ", " σ ", " j ")" =>
  deriv u S[L, s, q](ω, σ 0, j) * deriv u S[L, s, q](ω, σ 1, j) - perceptronRhat u q

/-- The normalized partial sum of the deviations over the constraints in `J`, for a total number `m`
of constraints. -/
local notation "C[" L ", " u ", " s ", " q ", " m "](" ω ", " σ ", " J ")" =>
  ((m : ℕ) : ℝ)⁻¹ * ∑ j ∈ J, T[L, u, s, q](ω, σ, j)

/-! ### The cavity bound for the odd powers of the partial sums -/

/-- Each constraint-derivative deviation `u'(S₀) u'(S₁) - r̂` has modulus at most `2 |D|²` when
`|u'| ≤ |D|` and `0 ≤ r̂ ≤ |D|²`. -/
private lemma abs_deriv_mul_sub_rhat_le {u : ℝ → ℝ} {D rhat : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ |D|) (hrhat : rhat ∈ Icc (0 : ℝ) (|D| ^ 2)) (x₀ x₁ : ℝ) :
    |deriv u x₀ * deriv u x₁ - rhat| ≤ 2 * |D| ^ 2 := by
  have hprod : |deriv u x₀ * deriv u x₁| ≤ |D| ^ 2 := abs_mul_le_sq_of_abs_le (hD₁ x₀) (hD₁ x₁)
  have hsub := abs_sub (deriv u x₀ * deriv u x₁) rhat
  rw [abs_of_nonneg hrhat.1] at hsub
  linarith [hrhat.2]

/-- Young's inequality for the conjugate exponents `(2 k + 2) / (2 k + 1)` and `2 k + 2`, with the
weight `2 (K + 1)`, for which the first term has the factor `1 / 2`. -/
private lemma mul_rpow_inv_mul_rpow_inv_le {K x y : ℝ} {k : ℕ} (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    K * (x ^ (1 / ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1))) * y ^ (1 / (2 * (k : ℝ) + 2))) ≤
      1 / 2 * x + (K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * y := by
  have hτ : ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)).HolderConjugate (2 * (k : ℝ) + 2) := by
    simpa only [show (2 * (k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 2 by ring] using
      Real.HolderConjugate.succ_div_self (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)
  have h := rpow_inv_mul_rpow_inv_le_div_add_mul hτ (by positivity : 0 < 2 * (K + 1)) hx hy
  rw [show (2 * (k : ℝ) + 2) / ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) = ((2 * k + 1 : ℕ) : ℝ) by
    push_cast; field_simp, Real.rpow_natCast] at h
  refine (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  field_simp

/-- **Cavity bound (2.106), for the last constraint.** The bound of
`exists_abs_integral_last_constraint_mul_le` with the conjugate exponents
`τ₁ = (2 k + 2) / (2 k + 1)` and `τ₂ = 2 k + 2`, and Young's inequality with the weight
`2 (K + 1)`, for the odd powers of a normalized partial sum without the last constraint. -/
private lemma exists_abs_integral_last_mul_partial_sum_pow_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) {s q : ℝ} (r : ℝ), s ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ (k : ℕ) (J : Finset (Fin (M + 1))), Fin.last M ∉ J →
      |∫ ω, ∫ σ : Fin 2 → 𝓢[M + 1, N + 1], T[N + 1, u, s, q](ω, σ, Fin.last M) *
          C[N + 1, u, s, q, M + 1](ω, σ, J) ^ (2 * k + 1)
          ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1]| ≤
        1 / 2 * ∫ ω, ∫ σ : Fin 2 → 𝓢[M + 1, N + 1],
          C[N + 1, u, s, q, M + 1](ω, σ, J) ^ (2 * k + 2)
          ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1] +
        (K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * ∫ ω, ∫ σ : Fin 2 → 𝓢[M + 1, N + 1],
          (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q) ^ (2 * k + 2)
          ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1] := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_integral_last_constraint_mul_le (Fin 2) D
  refine ⟨K, hK0, fun N M s q r hs hq u hd hb k J hJ => ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hu' : Measurable (deriv u) := measurable_deriv u
  have hrhat := rhat_mem_Icc hu.abs_deriv_le_abs q
    (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le_abs q z)
  -- the partial sum is a function of the first `M` constraints
  let J' : Finset (Fin M) := Finset.univ.filter fun j => j.castSucc ∈ J
  have hsum (g : Fin (M + 1) → ℝ) : ∑ j ∈ J', g j.castSucc = ∑ j ∈ J, g j := by
    have h : ∑ j ∈ J, g j = ∑ j, if j ∈ J then g j else 0 := by simp
    rw [h, Fin.sum_univ_castSucc, ite_eq_right hJ, add_zero, Finset.sum_filter]
  let F (ω : Ω[M, N + 1]) (σ : Fin 2 → 𝓢[M, N + 1]) : ℝ :=
    C[N + 1, u, s, q, M + 1](ω, σ, J') ^ (2 * k + 1)
  have hF_m : Measurable (Function.uncurry F) := by
    refine Measurable.pow_const (Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _) _
    exact ((hu'.comp (measurable_interpField_replica_joint (L := N + 1) s q j 0)).mul
      (hu'.comp (measurable_interpField_replica_joint (L := N + 1) s q j 1))).sub_const _
  have hF_b (ω σ) : |F ω σ| ≤ (2 * |D| ^ 2) ^ (2 * k + 1) := by
    refine (abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) ?_ _)
    exact Finset.abs_inv_natCast_mul_sum_le ((card_finset_fin_le _).trans M.le_succ)
      (by positivity) fun j _ => abs_deriv_mul_sub_rhat_le hu.abs_deriv_le_abs hrhat _ _
  have hτ : ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)).HolderConjugate (2 * (k : ℝ) + 2) := by
    simpa only [show (2 * (k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 2 by ring] using
      Real.HolderConjugate.succ_div_self (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)
  have hcav := hK N M hs hq (r := r) hd hb (by decide : (0 : Fin 2) ≠ 1) hF_m hF_b hτ
  have hF (ω : Ω[M + 1, N + 1]) (σ : Fin 2 → 𝓢[M + 1, N + 1]) :
      F ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun l => ((σ l).1, Fin.init (σ l).2)) =
        C[N + 1, u, s, q, M + 1](ω, σ, J) ^ (2 * k + 1) :=
    congrArg (fun x => (((M + 1 : ℕ) : ℝ)⁻¹ * x) ^ (2 * k + 1))
      (hsum fun j => T[N + 1, u, s, q](ω, σ, j))
  have heven : Even (2 * k + 2) := even_two_mul (k + 1)
  have hpow₁ (x : ℝ) : |x ^ (2 * k + 1)| ^ ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) =
      x ^ (2 * k + 2) := by
    rw [abs_pow, ← Real.rpow_natCast _ (2 * k + 1), ← Real.rpow_mul (abs_nonneg _),
      show ((2 * k + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) =
        ((2 * k + 2 : ℕ) : ℝ) by push_cast; field_simp,
      Real.rpow_natCast, heven.pow_abs]
  have hpow₂ (x : ℝ) : |x| ^ (2 * (k : ℝ) + 2) = x ^ (2 * k + 2) := by
    rw [show 2 * (k : ℝ) + 2 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      heven.pow_abs]
  simp only [hF, hpow₁, hpow₂] at hcav
  refine hcav.trans (mul_rpow_inv_mul_rpow_inv_le hK0 ?_ ?_) <;>
    exact integral_nonneg fun _ => integral_nonneg fun _ => heven.pow_nonneg _

/-! ### Theorem 2.5.2 -/

/-- The constants of the induction for Theorem 2.5.2: with `L = 512 (K + 1)² + 128 D⁴ + 64`, the
bounds `((k L) / M) ^ k` satisfy the recursion of `integral_inv_mul_sum_even_pow_le`. -/
private lemma moment_recursion_le {K M N L : ℝ} (D : ℝ) (hK : 0 ≤ K) (hM : 0 < M) (hMN : M ≤ N)
    (k : ℕ) (hL : L = 512 * (K + 1) ^ 2 + 128 * |D| ^ 4 + 64) :
    2 * ((K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * (64 * ((k : ℝ) + 1) / N) ^ (k + 1)) +
        (12 * k + 8) * (2 * |D| ^ 2 * (2 * |D| ^ 2 / M)) * ((k : ℝ) * L / M) ^ k ≤
      (((k + 1 : ℕ) : ℝ) * L / M) ^ (k + 1) := by
  have hN : 0 < N := hM.trans_le hMN
  have hL0 : 0 < L := by rw [hL]; positivity
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [Nat.cast_succ]
  have h1 : 2 * ((K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * (64 * ((k : ℝ) + 1) / N) ^ (k + 1)) ≤
      1 / 2 * (((k : ℝ) + 1) * L / M) ^ (k + 1) := by
    have h (w y : ℝ) : w * w ^ (2 * k + 1) * y ^ (k + 1) = (w ^ 2 * y) ^ (k + 1) := by ring
    calc _ = 2 * (K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * (64 * ((k : ℝ) + 1) / N) ^ (k + 1) := by
          ring
      _ = (256 * (K + 1) ^ 2 * (((k : ℝ) + 1) / N)) ^ (k + 1) :=
          (h _ _).trans (congrArg (· ^ (k + 1)) (by ring))
      _ ≤ (1 / 2 * (((k : ℝ) + 1) * L / M)) ^ (k + 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [show 1 / 2 * (((k : ℝ) + 1) * L / M) = 1 / 2 * L * (((k : ℝ) + 1) / M) by ring]
          refine mul_le_mul ?_ (div_le_div_of_nonneg_left (by positivity) hM hMN) (by positivity)
            (by positivity)
          rw [hL]
          linarith [show 0 ≤ 128 * |D| ^ 4 by positivity]
      _ ≤ 1 / 2 * (((k : ℝ) + 1) * L / M) ^ (k + 1) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero) (by positivity)
  have h2 : (12 * k + 8) * (2 * |D| ^ 2 * (2 * |D| ^ 2 / M)) ≤
      1 / 2 * (((k : ℝ) + 1) * L / M) := by
    rw [show (12 * (k : ℝ) + 8) * (2 * |D| ^ 2 * (2 * |D| ^ 2 / M)) =
        ((48 * k + 32) * |D| ^ 4) / M by ring, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hM.le
    rw [hL]
    linarith [show 0 ≤ (k + 1) * (256 * (K + 1) ^ 2 + 32) + (16 * k + 32) * |D| ^ 4 by positivity]
  have h3 : ((k : ℝ) * L / M) ^ k ≤ (((k : ℝ) + 1) * L / M) ^ k := by
    gcongr
    linarith
  exact (add_le_add h1 (mul_le_mul h2 h3 (by positivity) (by positivity))).trans_eq (by ring)

/-- The joint law of a deviation and a partial sum does not change when two constraints are
exchanged in both. -/
private lemma integral_comp_deviation_partial_sum_swap {M L : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    (s q r : ℝ) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (a b i : Fin M)
    (J : Finset (Fin M)) :
    ∫ ω, ∫ σ : Fin 2 → 𝓢[M, L], f (T[L, u, s, q](ω, σ, Equiv.swap a b i))
        (C[L, u, s, q, M](ω, σ, J.map (Equiv.swap a b).toEmbedding))
        ∂(Measure.pi fun _ : Fin 2 => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] =
      ∫ ω, ∫ σ : Fin 2 → 𝓢[M, L], f (T[L, u, s, q](ω, σ, i)) (C[L, u, s, q, M](ω, σ, J))
        ∂(Measure.pi fun _ : Fin 2 => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] := by
  have hu' : Measurable (deriv u) := measurable_deriv u
  let T (v : Fin 2 → Fin M → ℝ) (j : Fin M) : ℝ :=
    deriv u (v 0 j) * deriv u (v 1 j) - perceptronRhat u q
  have hT (j : Fin M) : Measurable fun v => T v j := by fun_prop
  have h := integral_interpolating_constraint_swap (L := L) hu s q r a b
    (Ψ := fun v => f (T v i) ((M : ℝ)⁻¹ * ∑ j ∈ J, T v j))
    (hf.comp ((hT i).prodMk ((Finset.measurable_sum J fun j _ => hT j).const_mul _)))
  simp only [Finset.sum_map, Equiv.coe_toEmbedding]
  exact h

/-- **Theorem 2.5.2 for the partial sums.** All even moments of the normalized partial sums `C_J` of
the deviations `u'(S_j^1) u'(S_j^2) - r̂` satisfy `ν_s(C_J ^ (2 k)) ≤ (k L / (M + 1)) ^ k`. -/
private lemma exists_integral_partial_sum_pow_le (D : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (N M : ℕ) {s q r : ℝ}, s ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) → ((M + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 →
      (∀ k : ℕ, ∫ ω, ∫ σ : Fin 2 → 𝓢[M + 1, N + 1],
          (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1] ≤
        (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k) →
      ∀ (k : ℕ) (J : Finset (Fin (M + 1))), ∫ ω, ∫ σ : Fin 2 → 𝓢[M + 1, N + 1],
          C[N + 1, u, s, q, M + 1](ω, σ, J) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1] ≤
        ((k : ℝ) * L / ((M + 1 : ℕ) : ℝ)) ^ k := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_integral_last_mul_partial_sum_pow_le D
  refine ⟨512 * (K + 1) ^ 2 + 128 * |D| ^ 4 + 64, by positivity, ?_⟩
  intro N M s q r hs hq u hd hb hMN hR k J
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hu' : Measurable (deriv u) := measurable_deriv u
  have hrhat := rhat_mem_Icc hu.abs_deriv_le_abs q
    (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le_abs q z)
  -- the joint law of the disorder and the two replicas
  obtain ⟨Q, hQ, hQi⟩ := exists_isProbabilityMeasure_forall_integral_integral_pi_tilted_eq
    (ι := Fin 2) (measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu.measurable s q r)
    ℙ[M + 1, N + 1]
    (isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable hu.le s q r)
  have hT_m (j : Fin (M + 1)) : Measurable
      fun p : Ω[M + 1, N + 1] × (Fin 2 → 𝓢[M + 1, N + 1]) => T[N + 1, u, s, q](p.1, p.2, j) :=
    ((hu'.comp (measurable_interpField_replica_joint (L := N + 1) s q j 0)).mul
      (hu'.comp (measurable_interpField_replica_joint (L := N + 1) s q j 1))).sub_const _
  have hT_b (x y : ℝ) := abs_deriv_mul_sub_rhat_le hu.abs_deriv_le_abs hrhat x y
  have hC_m (J : Finset (Fin (M + 1))) : Measurable
      fun p : Ω[M + 1, N + 1] × (Fin 2 → 𝓢[M + 1, N + 1]) =>
        C[N + 1, u, s, q, M + 1](p.1, p.2, J) :=
    (Finset.measurable_sum _ fun j _ => hT_m j).const_mul _
  have hC_b (J : Finset (Fin (M + 1))) (m : ℕ) (ω : Ω[M + 1, N + 1])
      (σ : Fin 2 → 𝓢[M + 1, N + 1]) :
      |C[N + 1, u, s, q, M + 1](ω, σ, J) ^ m| ≤ (2 * |D| ^ 2) ^ m :=
    (abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_inv_natCast_mul_sum_le
      (card_finset_fin_le J) (by positivity) fun j _ => hT_b _ _) _)
  have e (J : Finset (Fin (M + 1))) (m : ℕ) :=
    hQi (G := fun ω σ => C[N + 1, u, s, q, M + 1](ω, σ, J) ^ m) ((hC_m J).pow_const m) (hC_b J m)
  have hTC_m (j : Fin (M + 1)) (J : Finset (Fin (M + 1))) (m : ℕ) : Measurable
      fun p : Ω[M + 1, N + 1] × (Fin 2 → 𝓢[M + 1, N + 1]) =>
        T[N + 1, u, s, q](p.1, p.2, j) * C[N + 1, u, s, q, M + 1](p.1, p.2, J) ^ m :=
    (hT_m j).mul ((hC_m J).pow_const m)
  have hTC_b (j : Fin (M + 1)) (J : Finset (Fin (M + 1))) (m : ℕ) (ω : Ω[M + 1, N + 1])
      (σ : Fin 2 → 𝓢[M + 1, N + 1]) :
      |T[N + 1, u, s, q](ω, σ, j) * C[N + 1, u, s, q, M + 1](ω, σ, J) ^ m| ≤
        2 * |D| ^ 2 * (2 * |D| ^ 2) ^ m :=
    abs_mul_le_mul_of_abs_le (hT_b _ _) (hC_b J m ω σ)
  have eT (j : Fin (M + 1)) (J : Finset (Fin (M + 1))) (m : ℕ) :=
    hQi (G := fun ω σ => T[N + 1, u, s, q](ω, σ, j) * C[N + 1, u, s, q, M + 1](ω, σ, J) ^ m)
      (hTC_m j J m) (hTC_b j J m)
  have hfm (m : ℕ) : Measurable (Function.uncurry fun x y : ℝ => x * y ^ m) := by fun_prop
  rw [e]
  refine integral_inv_mul_sum_even_pow_le (fun j => (hT_m j).aestronglyMeasurable)
    (b := 2 * |D| ^ 2) (by positivity) (fun j => .of_forall fun p => hT_b _ _)
    (n := M + 1) (by simp)
    (A := fun k => (K + 1) * (2 * (K + 1)) ^ (2 * k + 1) *
      (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1))
    (W := fun k => ((k : ℝ) * (512 * (K + 1) ^ 2 + 128 * |D| ^ 4 + 64) / ((M + 1 : ℕ) : ℝ)) ^ k)
    (fun k J i hi j hj => ?_) (fun k J i hi => ?_) (by simp) (fun k => by positivity)
    (fun k => moment_recursion_le D hK0 (by positivity) hMN k rfl) k J
  · -- exchangeability of the constraints in `J`
    have h := integral_comp_deviation_partial_sum_swap (L := N + 1) hu.measurable s q r
      (hfm (2 * k + 1)) i j i J
    rw [Equiv.swap_apply_left, Finset.map_perm fun l hl => ?_] at h
    · rw [← eT, ← eT, h]
    · rcases Equiv.eq_or_eq_of_swap_apply_ne_self hl with rfl | rfl <;> assumption
  · -- the cavity bound for the last constraint gives the one for `i`
    have hlast : Fin.last M ∉ J.map (Equiv.swap i (Fin.last M)).toEmbedding := by
      simpa [Finset.mem_map_equiv] using hi
    have h := hK N M r hs hq hd hb k _ hlast
    have h₁ := integral_comp_deviation_partial_sum_swap (L := N + 1) hu.measurable s q r
      (hfm (2 * k + 1)) i (Fin.last M) i J
    have h₂ := integral_comp_deviation_partial_sum_swap (L := N + 1) hu.measurable s q r
      (f := fun _ y => y ^ (2 * k + 2)) (by fun_prop) i (Fin.last M) i J
    rw [Equiv.swap_apply_left] at h₁
    rw [h₁, h₂] at h
    rw [← eT, ← e]
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact_mod_cast hR (k + 1)

/-- **Talagrand Theorem 2.5.2 (Eq. (2.99)), uniformly along the `s`-interpolating path:**
Given `D ∈ ℝ`, there exist constants `K, L ≥ 0` (chosen before `N, M, s, u, q, r, k`, with
`K = max K_0 1` built from the constant `K_0` of Theorem 2.5.1 so that `α ≤ 1` holds under
`α * K ≤ 1`) such that whenever `u` satisfies (2.7), `(M / (N + 1)) * K ≤ 1`, `(q, r)` solves
(2.68), and `s ∈ [0, 1]`, for every `k : ℕ`:
$$\nu_s\!\left(\left(\frac{1}{N + 1} \sum_{j < M}
    u'(S_{j, s}^1) u'(S_{j, s}^2) - r\right)^{2k}\right)
  \le \left(\frac{\alpha k L}{N + 1}\right)^k, \quad \alpha = \frac{M}{N + 1}$$
(with the `k = 0` power equal to `1`). -/
theorem integral_interpolating_empirical_variance_pow_le (D : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_s := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((N : ℝ) + 1)⁻¹ *
              ∑ j : Fin M, deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j) - r) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤
          ((M : ℝ) / ((N : ℝ) + 1) * (k : ℝ) * L / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K, hK0, h_ov⟩ := integral_interpolating_overlap_pow_le D
  obtain ⟨L, hL0, hL⟩ := exists_integral_partial_sum_pow_le D
  refine ⟨max K 1, L, le_max_of_le_right zero_le_one, hL0, ?_⟩
  intro N M s hs u hd hb hα q r hq hr k
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  rcases M with _ | M
  · -- `M = 0`: the sum is empty and `r = 0`
    have hν (ω : Ω[0, N + 1]) := isProbabilityMeasure_tilted_interpEnergy (L := N + 1)
      hu.measurable hu.le s q r ω
    have hr0 : r = 0 := by simp [hr]
    rcases k with _ | k <;> simp [hr0]
  intro P_g P_z P_z' P_s μ_s S_fn E_s
  have hα0 : 0 ≤ ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) := by positivity
  have hα_le {a : ℝ} (ha : a ≤ max K 1) : ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) * a ≤ 1 :=
    (mul_le_mul_of_nonneg_left ha hα0).trans hα
  have hMN : ((M + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 :=
    (div_le_one (by positivity)).1 ((mul_one _).symm.trans_le (hα_le (le_max_right _ _)))
  have h := hL N M hs (hq ▸ integral_tanh_sq_sqrt_mem_Icc r) hd hb hMN
    (h_ov N (M + 1) hs hd hb (hα_le (le_max_left _ _)) hq hr) k Finset.univ
  -- the quantity in the theorem is `α ^ (2 k)` times the moment of the full normalized sum
  have hscale (a b : Fin (M + 1) → ℝ) :
      (((N : ℝ) + 1)⁻¹ * ∑ j, deriv u (a j) * deriv u (b j) - r) ^ (2 * k) =
        (((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) ^ (2 * k) * (((M + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j, (deriv u (a j) * deriv u (b j) - perceptronRhat u q)) ^ (2 * k) := by
    rw [← mul_pow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hr]
    congr 1
    field_simp
  simp only [hscale, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hα0 _)).trans_eq ?_
  rw [pow_mul, ← mul_pow]
  congr 1
  field_simp

/-- **Talagrand Section 2.4, Lemma 2.4.3 (Eq. (2.85)): empirical variance bound on `u'` along the
`s`-interpolating path.**
Given `D ∈ ℝ`, there exist constants `K(D) ≥ 0` and `L_var ≥ 0` (chosen before `N, M, s, u, q, r`)
such that whenever `u` satisfies (2.7), `α = M / (N + 1)` satisfies `α * K(D) ≤ 1`, `(q, r)` solves
the replica-symmetric system (2.68) for load `α`, and `s ∈ [0, 1]`, the centered empirical average
`f = (N + 1)⁻¹ ∑_{k : Fin M} u'(S_{k,s}^1) u'(S_{k,s}^2) - r` satisfies
`ν_s(f²) ≤ L_var / (N + 1)` for every `N, M : ℕ` (including `M = 0` and `N = 0`).

This is the case `k = 1` of Theorem 2.5.2, whose proof does not use this lemma. -/
theorem integral_interpolating_deriv_empirical_variance_le (D : ℝ) :
    ∃ K L_var : ℝ, 0 ≤ K ∧ 0 ≤ L_var ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_s := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ k : Fin M, u (S_fn ω x k)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let f (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (((N : ℝ) + 1)⁻¹ *
            ∑ k : Fin M, deriv u (S_fn ω (σ 0) k) * deriv u (S_fn ω (σ 1) k)) - r
        ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (f ω σ) ^ 2 ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤
          L_var / ((N : ℝ) + 1) := by
  obtain ⟨K, L, -, hL0, h⟩ := integral_interpolating_empirical_variance_pow_le D
  refine ⟨max K 1, L, le_max_of_le_right zero_le_one, hL0, ?_⟩
  intro N M s hs u hd hb hα q r hq hr
  have hα0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have hα_le {a : ℝ} (ha : a ≤ max K 1) : (M : ℝ) / ((N : ℝ) + 1) * a ≤ 1 :=
    (mul_le_mul_of_nonneg_left ha hα0).trans hα
  refine (h N M hs hd hb (hα_le (le_max_left _ _)) hq hr 1).trans ?_
  rw [pow_one, Nat.cast_one]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hL0 (hα_le (le_max_right _ _)))
    (by positivity)

/-- **Talagrand Theorem 2.5.2 (Eq. (2.99)) for the original perceptron (`s = 1`):**
under (2.7), `(M / (N + 1)) * K ≤ 1`, and `(q, r)` solving (2.68), for every `k : ℕ`:
$$\nu\!\left(\left(\frac{1}{N + 1} \sum_{j < M} u'(S_j^1) u'(S_j^2) - r\right)^{2k}\right)
  \le \left(\frac{\alpha k L}{N + 1}\right)^k.$$ -/
theorem integral_perceptron_empirical_variance_pow_le (D : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let S_perc (g : Fin M → Fin (N + 1) → ℝ) (τ : Fin (N + 1) → ℤˣ) (j : Fin M) : ℝ :=
          (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)
        ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            (((N : ℝ) + 1)⁻¹ *
              ∑ j : Fin M, deriv u (S_perc g (σ 0) j) * deriv u (S_perc g (σ 1) j) - r) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 =>
              (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
                fun τ : Fin (N + 1) → ℤˣ => ∑ j, u (S_perc g τ j))
            ∂P_g ≤
          ((M : ℝ) / ((N : ℝ) + 1) * (k : ℝ) * L / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K, L, hK0, hL0, h_interp⟩ := integral_interpolating_empirical_variance_pow_le D
  refine ⟨K, L, hK0, hL0, ?_⟩
  intro N M u hd hb hα q r hq hr k P_g S_perc
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h := h_interp N M hs1 hd hb hα hq hr k
  dsimp only at h
  refine (integral_interpolating_eq_integral_perceptron (R := Fin 2) u q r fun g τ =>
    (((N : ℝ) + 1)⁻¹ * ∑ j : Fin M, deriv u (S_perc g (τ 0) j) * deriv u (S_perc g (τ 1) j) - r) ^
      (2 * k)).symm.trans_le (le_of_eq_of_le ?_ h)
  simp only [S_perc, Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero]

end SpinGlasses


/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingTaylor
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSFreeEnergyEnvelope

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAverageRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ApproximateRSEquations
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapIncrement

/-!
# The free energy with one potential for each constraint

The mean free energy is the replica-symmetric functional at the mean overlaps, up to `K / √N`, for
every family of constraint potentials. The proof adds the constraints one at a time. The change of
the free energy is known up to `K / √N` from the estimates for one constraint, the overlaps change
by at most `K / N`, and the gradient of the functional at the mean overlaps is at most `K / √N` by
the approximate replica-symmetric equations.

## Main declarations

* `SpinGlasses.IsConstraintPotential.exists_abs_log_gaussian_average_expansion_le`: the expansion of
  the free energy of one constraint in the two variances.
* `SpinGlasses.exists_abs_gradient_functional_le`: the gradient of the functional at the mean
  overlaps.
* `SpinGlasses.exists_abs_free_energy_sub_rsFunctional_le`: the free energy.
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The derivatives of the weight `exp u` of a constraint potential, up to the order four, are at
most a constant times the weight. The constant depends on the bound `D` only. -/
theorem IsConstraintPotential.exists_isLogBoundedDerivSeq (D : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ → ℝ, IsConstraintPotential D u → ∃ f : ℕ → ℝ → ℝ,
      IsLogBoundedDerivSeq 4 f 1 C ∧ (∀ x, f 0 x = Real.exp (u x)) ∧
      (∀ x, f 1 x = deriv u x * Real.exp (u x)) ∧
      ∀ x, f 2 x = (deriv (deriv u) x + deriv u x ^ 2) * Real.exp (u x) := by
  obtain ⟨C, hC1, hC⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le 4 D
  refine ⟨C, hC1, fun u hu => ?_⟩
  obtain ⟨hd, hb⟩ := hC u (fun j hj x => (hu.hasDerivAt_iteratedDeriv hj x).differentiableAt)
    hu.abs_iteratedDeriv_le
  have h12 (x : ℝ) := iteratedDeriv_exp_comp_one_two_div hu.differentiable hu.differentiable_deriv x
  have f0 (x : ℝ) : iteratedDeriv 0 (Real.exp ∘ u) x = Real.exp (u x) := by
    simp only [iteratedDeriv_zero]; rfl
  refine ⟨fun j => iteratedDeriv j (Real.exp ∘ u), ⟨fun j hj x => ?_, fun x => ?_, fun x => ?_,
    fun j hj x => ?_⟩, f0, fun x => (div_eq_iff (Real.exp_pos _).ne').1 (h12 x).1,
    fun x => (div_eq_iff (Real.exp_pos _).ne').1 (h12 x).2⟩
  · simp only [iteratedDeriv_succ]
    exact (hd j hj x).hasDerivAt
  · simp only [f0]
    exact Real.exp_pos _
  · simp only [f0]
    exact Real.exp_le_one_iff.2 (hu.nonpos x)
  · simp only [f0]
    exact hb j hj x

/-- **The free energy of one constraint in the variances `q` and `v`.** It has the gradient
`(½ (r̄ - r), ½ r̄)` with a remainder that is quadratic, uniformly in the potential, and `|r|` and
`|r̄|` are bounded. -/
theorem IsConstraintPotential.exists_abs_log_gaussian_average_expansion_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ → ℝ, IsConstraintPotential D u → ∀ q q' v v' : ℝ, 0 ≤ q → 0 ≤ q' →
      0 ≤ v → 0 ≤ v' →
      |rowFree[u, q', v'] - rowFree[u, q, v] - ((v' - v) / 2 * rowRBar[u, q, v] +
          (q' - q) / 2 * (rowRBar[u, q, v] - rowR[u, q, v]))| ≤
            K * (|q' - q| + |v' - v|) ^ 2 ∧
        |rowR[u, q, v]| ≤ K ∧ |rowRBar[u, q, v]| ≤ K := by
  obtain ⟨C, hC1, hC⟩ := IsConstraintPotential.exists_isLogBoundedDerivSeq D
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨30 * C ^ 4 + C ^ 2 + C, by positivity, fun u hu q q' v v' hq hq' hv hv' => ?_⟩
  obtain ⟨f, hf, f0, f1, f2⟩ := hC u hu
  have key := (abs_integral_log_gaussian_average_sub_sub_le hC1 hf (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) hq hq' hv hv').1
  have hcst {F : ℝ → ℝ} {c : ℝ} (h : ∀ z, |F z| ≤ c) : |∫ z, F z ∂gaussianReal 0 1| ≤ c := by
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := gaussianReal 0 1) (f := F) (C := c) (ae_of_all _ h)
  have r1 := hcst fun z => (abs_pow (gaussianAverageRatio f 1 √v (√q * z)) 2).trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (hf.abs_ratio_le (by norm_num) _ _) 2)
  have r2 := hcst fun z => hf.abs_ratio_le (j := 2) (by norm_num) √v (√q * z)
  simp only [gaussianAverageRatio_def, f0, f1, f2] at key r1 r2
  refine ⟨key.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)), r1.trans ?_, r2.trans ?_⟩
  · linarith only [sq_nonneg C, hC0]
  · linarith only [pow_nonneg hC0 4, hC0]
  · linarith only [pow_nonneg hC0 4, sq_nonneg C]

/-- The first order expansion of the entropy part `q / (2 v) + log v / 2` of the functional. -/
theorem abs_entropy_expansion_le {q q' v v' v₀ Q : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (hv' : v₀ ≤ v')
    (hq : 0 ≤ q) (hQ : q ≤ Q) :
    |q' / (2 * v') + Real.log v' / 2 - (q / (2 * v) + Real.log v / 2) -
        ((v' - v) * (1 / (2 * v) - q / (2 * v ^ 2)) + (q' - q) / (2 * v))| ≤
      (1 / v₀ ^ 2 + Q / v₀ ^ 3) * (|q' - q| + |v' - v|) ^ 2 := by
  have h1 : 0 < v := hv₀.trans_le hv
  have h2 : 0 < v' := hv₀.trans_le hv'
  have i1 : (v * v')⁻¹ ≤ 1 / v₀ ^ 2 := by
    rw [one_div, pow_two]
    exact inv_anti₀ (by positivity) (mul_le_mul hv hv' hv₀.le h1.le)
  have i2 : q * (v ^ 2 * v')⁻¹ ≤ Q / v₀ ^ 3 := by
    rw [div_eq_mul_inv]
    refine mul_le_mul hQ (inv_anti₀ (by positivity) ?_) (by positivity) (hq.trans hQ)
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hv₀.le hv 2) hv' hv₀.le (by positivity)
  have hl : |Real.log v' - Real.log v - (v' - v) / v| ≤ (v * v')⁻¹ * |v' - v| ^ 2 := by
    rw [sq_abs, ← Real.log_div h2.ne' h1.ne', abs_le]
    have l1 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have l2 := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    have e1 : v' / v - 1 = (v' - v) / v := by field_simp
    have e2 : 1 - (v' / v)⁻¹ = (v' - v) / v - (v * v')⁻¹ * (v' - v) ^ 2 := by field_simp; ring
    have h3 : 0 ≤ (v * v')⁻¹ * (v' - v) ^ 2 := by positivity
    constructor <;> linarith only [l1, l2, e1, e2, h3]
  have hs : |q' / v' - q / v - (q' - q) / v + (v' - v) * (q / v ^ 2)| ≤
      (v * v')⁻¹ * (|q' - q| * |v' - v|) + q * (v ^ 2 * v')⁻¹ * |v' - v| ^ 2 := by
    have e : q' / v' - q / v - (q' - q) / v + (v' - v) * (q / v ^ 2) =
        -((v * v')⁻¹ * ((q' - q) * (v' - v))) + q * (v ^ 2 * v')⁻¹ * (v' - v) ^ 2 := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v * v')⁻¹)]
    · rw [sq_abs, abs_of_nonneg (by positivity)]
  have a0 := abs_nonneg (q' - q)
  have b0 := abs_nonneg (v' - v)
  have c1 : 0 ≤ 1 / v₀ ^ 2 := by positivity
  have c2 : 0 ≤ Q / v₀ ^ 3 := div_nonneg (hq.trans hQ) (by positivity)
  have t1 := mul_le_mul_of_nonneg_right i1 (sq_nonneg |v' - v|)
  have t2 := mul_le_mul_of_nonneg_right i1 (mul_nonneg a0 b0)
  have t3 := mul_le_mul_of_nonneg_right i2 (sq_nonneg |v' - v|)
  have e : q' / (2 * v') + Real.log v' / 2 - (q / (2 * v) + Real.log v / 2) -
      ((v' - v) * (1 / (2 * v) - q / (2 * v ^ 2)) + (q' - q) / (2 * v)) =
      ((Real.log v' - Real.log v - (v' - v) / v) +
        (q' / v' - q / v - (q' - q) / v + (v' - v) * (q / v ^ 2))) / 2 := by
    field_simp; ring
  rw [e, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ((add_le_add hl hs).trans ?_)
  nlinarith only [t1, t2, t3, mul_nonneg c1 (mul_nonneg a0 b0), mul_nonneg c2 (mul_nonneg a0 b0),
    mul_nonneg c1 (sq_nonneg |v' - v|), mul_nonneg c2 (sq_nonneg |v' - v|),
    mul_nonneg c1 (sq_nonneg |q' - q|), mul_nonneg c2 (sq_nonneg |q' - q|)]

/-- The algebra behind the bound of the gradient: `X` and `Y` are the averages of `r` and `r̄`, and
`e₁`, `e₂` are the errors in the two replica-symmetric equations. -/
private theorem gradient_eq_of_rs_equations {κ h ρ q X Y e₁ e₂ : ℝ} (hv : ρ - q ≠ 0)
    (h₁ : 2 * κ * ρ - (1 + h ^ 2 * (ρ - q) + (ρ * Y - q * X)) = e₁)
    (h₂ : 2 * κ * q - (h ^ 2 * (ρ - q) + (q * Y + ρ * X - 2 * (q * X))) = e₂) :
    1 / (2 * (ρ - q)) - κ + (Y - X) / 2 = -((e₁ - e₂) / (2 * (ρ - q))) ∧
      1 / (2 * (ρ - q)) - q / (2 * (ρ - q) ^ 2) - κ + h ^ 2 / 2 + Y / 2 =
        -((e₁ - e₂) / (2 * (ρ - q))) - e₂ / (2 * (ρ - q)) + q * (e₁ - e₂) / (2 * (ρ - q) ^ 2) := by
  subst h₁ h₂
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The two components of the gradient are small if the two replica-symmetric equations hold up to
`ε`. -/
private theorem abs_gradient_le_of_rs_equations {κ h ρ q X Y ε c Q : ℝ} (hc : 0 < c)
    (hcv : c ≤ ρ - q) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (E₁ : |2 * κ * ρ - (1 + h ^ 2 * (ρ - q) + (ρ * Y - q * X))| ≤ ε)
    (E₂ : |2 * κ * q - (h ^ 2 * (ρ - q) + (q * Y + ρ * X - 2 * (q * X)))| ≤ ε) :
    |1 / (2 * (ρ - q)) - κ + (Y - X) / 2| ≤ ε / c + ε / (2 * c) + Q * ε / c ^ 2 ∧
      |1 / (2 * (ρ - q)) - q / (2 * (ρ - q) ^ 2) - κ + h ^ 2 / 2 + Y / 2| ≤
        ε / c + ε / (2 * c) + Q * ε / c ^ 2 := by
  have hv : 0 < ρ - q := hc.trans_le hcv
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans E₁
  have hQ0 : 0 ≤ Q := hq.trans hQ
  obtain ⟨g1, g2⟩ := gradient_eq_of_rs_equations hv.ne' rfl rfl
  rw [g1, g2]
  set e₁ := 2 * κ * ρ - (1 + h ^ 2 * (ρ - q) + (ρ * Y - q * X))
  set e₂ := 2 * κ * q - (h ^ 2 * (ρ - q) + (q * Y + ρ * X - 2 * (q * X)))
  have w0 : |e₁ - e₂| ≤ 2 * ε := (abs_sub _ _).trans (by linarith only [E₁, E₂])
  have w1 : |(e₁ - e₂) / (2 * (ρ - q))| ≤ ε / c := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (ρ - q)),
      show ε / c = 2 * ε / (2 * c) by field_simp]
    exact div_le_div₀ (by positivity) w0 (by positivity) (by linarith only [hcv])
  have w2 : |e₂ / (2 * (ρ - q))| ≤ ε / (2 * c) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (ρ - q))]
    exact div_le_div₀ hε0 E₂ (by positivity) (by linarith only [hcv])
  have w3 : |q * (e₁ - e₂) / (2 * (ρ - q) ^ 2)| ≤ Q * ε / c ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hq, abs_of_pos (by positivity : 0 < 2 * (ρ - q) ^ 2),
      show Q * ε / c ^ 2 = Q * (2 * ε) / (2 * c ^ 2) by field_simp]
    exact div_le_div₀ (by positivity) (mul_le_mul hQ w0 (abs_nonneg _) hQ0)
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hcv 2) two_pos.le)
  have p2 : 0 ≤ ε / (2 * c) := by positivity
  have p3 : 0 ≤ Q * ε / c ^ 2 := by positivity
  constructor
  · rw [abs_neg]
    linarith only [w1, p2, p3]
  · rw [abs_le] at w1 w2 w3 ⊢
    constructor <;> linarith only [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2]

/-- The difference of the overlaps is bounded below if the two replica-symmetric equations hold up
to `1 / 4`. -/
private theorem one_div_two_mul_le_sub_of_rs_equations {κ κ₁ h ρ q X Y K' : ℝ} (hv : 0 ≤ ρ - q)
    (hK' : 0 ≤ K') (hκ : κ ≤ κ₁) (hX : |X| ≤ 10 * K') (hY : |Y| ≤ 10 * K')
    (E₁ : |2 * κ * ρ - (1 + h ^ 2 * (ρ - q) + (ρ * Y - q * X))| ≤ 1 / 4)
    (E₂ : |2 * κ * q - (h ^ 2 * (ρ - q) + (q * Y + ρ * X - 2 * (q * X)))| ≤ 1 / 4) :
    1 / (2 * (2 * |κ₁| + 20 * K' + 1)) ≤ ρ - q := by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have e1 := mul_le_mul_of_nonneg_left (by
    linarith only [hX'.1, hX'.2, hY'.1, hY'.2, le_abs_self κ₁, hκ] :
      2 * κ - (Y - X) ≤ 2 * |κ₁| + 20 * K' + 1) hv
  rw [div_le_iff₀ (by positivity)]
  linarith only [e1, (abs_le.1 E₁).1, (abs_le.1 E₂).2]

/-- The normalized sum over at most `10 N` constraints of terms of size `K`. -/
private theorem abs_inv_mul_sum_le {N M : ℕ} (hN : 0 < N) (hM : M ≤ 10 * N) {F : Fin M → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hF : ∀ k, |F k| ≤ K) : |(N : ℝ)⁻¹ * ∑ k, F k| ≤ 10 * K := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN0.le), inv_mul_le_iff₀ hN0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hF k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hK
  rw [mul_comm]
  exact_mod_cast hM

/-- **The gradient of the functional is small at the mean overlaps.** Also, the difference
`𝔼⟨R₁₁⟩ - 𝔼⟨R₁₂⟩` is bounded below by a positive constant. -/
theorem exists_abs_gradient_functional_le (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K v₀ Q : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < v₀ ∧ 0 ≤ Q ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M, κ, h, u] → q = overlap[N, M, κ, h, u] →
      0 ≤ q ∧ ρ ≤ Q ∧ v₀ ≤ ρ - q ∧
        |1 / (2 * (ρ - q)) - κ +
          (N : ℝ)⁻¹ * ∑ k, (rowRBar[u k, q, (ρ - q)] - rowR[u k, q, (ρ - q)]) / 2| ≤
            K / √N ∧
        |1 / (2 * (ρ - q)) - q / (2 * (ρ - q) ^ 2) - κ + h ^ 2 / 2 +
          (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, q, (ρ - q)] / 2| ≤ K / √N := by
  obtain ⟨_, Q, N₁, _, hQ, hN₁, h1⟩ := exists_integral_abs_overlap_sub_mean_le κ₀ h₀ D hκ₀
  obtain ⟨K, N₂, hK, hN₂, h2⟩ := exists_abs_rs_equations_shcherbinaTirozzi_le κ₀ h₀ D hκ₀
  obtain ⟨K', hK', h3⟩ := IsConstraintPotential.exists_abs_log_gaussian_average_expansion_le D
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge ((4 * K) ^ 2)
  let c : ℝ := 1 / (2 * (2 * |κ₁| + 20 * K' + 1))
  have hc : 0 < c := by positivity
  refine ⟨K / c + K / (2 * c) + Q * K / c ^ 2, c, Q, max N₁ (max N₂ N₃), by positivity, hc, hQ,
    hN₁.trans_le (le_max_left _ _), fun N M κ h u hN hκ hκ' hh hM hu ρ q hρ hq => ?_⟩
  obtain ⟨hNa, hNb, hNc⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N := by simpa only [max_le_iff] using hN
  have hNp : 0 < N := hN₁.trans_le hNa
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNp
  obtain ⟨hq0, hqρ, hρQ, -⟩ := h1 N M κ h u hNa hκ hh hM hu ρ q hρ hq
  have hv0 : 0 ≤ ρ - q := sub_nonneg.2 hqρ
  let r (k : Fin M) : ℝ := rowR[u k, q, (ρ - q)]
  let rB (k : Fin M) : ℝ := rowRBar[u k, q, (ρ - q)]
  obtain ⟨E1, E2⟩ := h2 N M κ h u hNb hκ hh hM hu ρ q hρ hq r rB (fun _ => rfl) (fun _ => rfl)
  have hbd (k : Fin M) := (h3 (u k) (hu k) q q (ρ - q) (ρ - q) hq0 hq0 hv0 hv0).2
  set X : ℝ := (N : ℝ)⁻¹ * ∑ k, r k with hX
  set Y : ℝ := (N : ℝ)⁻¹ * ∑ k, rB k with hY
  have s1 : (N : ℝ)⁻¹ * ∑ k, (ρ * rB k - q * r k) = ρ * Y - q * X := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hX, hY]
    ring
  have s2 : (N : ℝ)⁻¹ * ∑ k, (q * rB k + ρ * r k - 2 * (q * r k)) =
      q * Y + ρ * X - 2 * (q * X) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, hX, hY]
    ring
  rw [s1] at E1
  rw [s2] at E2
  have hsN : 0 < √N := Real.sqrt_pos.2 hN0
  have hε4 : K / √N ≤ 1 / 4 := by
    have h4 : 4 * K ≤ √N := Real.le_sqrt_of_sq_le (hN₃.trans (by exact_mod_cast hNc))
    rw [div_le_iff₀ hsN]
    linarith only [h4]
  have hcv : c ≤ ρ - q := one_div_two_mul_le_sub_of_rs_equations hv0 hK' hκ'
    (abs_inv_mul_sum_le hNp hM hK' fun k => (hbd k).1)
    (abs_inv_mul_sum_le hNp hM hK' fun k => (hbd k).2) (E1.trans hε4) (E2.trans hε4)
  obtain ⟨g1, g2⟩ := abs_gradient_le_of_rs_equations hc hcv hq0 (hqρ.trans hρQ) E1 E2
  have m1 : (N : ℝ)⁻¹ * ∑ k, (rB k - r k) / 2 = (Y - X) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hX, hY]
    ring
  have m2 : (N : ℝ)⁻¹ * ∑ k, rB k / 2 = Y / 2 := by
    rw [← Finset.sum_div, hY]
    ring
  have e : (K / c + K / (2 * c) + Q * K / c ^ 2) / √N =
      K / √N / c + K / √N / (2 * c) + Q * (K / √N) / c ^ 2 := by
    field_simp
  rw [m1, m2, e]
  exact ⟨hq0, hρQ, hcv, g1, g2⟩

/-- **The change of the functional between two near points**, when its gradient is at most `ε` at
the first point. -/
private theorem abs_functional_sub_le {N M : ℕ} {κ h c Q K' ε δ : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hK' : 0 ≤ K') (hM : M ≤ 10 * N) {u : Fin M → ℝ → ℝ} {ρ q ρ' q' : ℝ}
    (hexp : ∀ k, |rowFree[u k, q', (ρ' - q')] - rowFree[u k, q, (ρ - q)] -
      ((ρ' - q' - (ρ - q)) / 2 * rowRBar[u k, q, (ρ - q)] +
        (q' - q) / 2 * (rowRBar[u k, q, (ρ - q)] - rowR[u k, q, (ρ - q)]))| ≤
          K' * (|q' - q| + |ρ' - q' - (ρ - q)|) ^ 2)
    (hq : 0 ≤ q) (hQ : q ≤ Q) (hv : c ≤ ρ - q) (hv' : c ≤ ρ' - q')
    (hG₂ : |1 / (2 * (ρ - q)) - κ +
      (N : ℝ)⁻¹ * ∑ k, (rowRBar[u k, q, (ρ - q)] - rowR[u k, q, (ρ - q)]) / 2| ≤ ε)
    (hG₁ : |1 / (2 * (ρ - q)) - q / (2 * (ρ - q) ^ 2) - κ + h ^ 2 / 2 +
      (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, q, (ρ - q)] / 2| ≤ ε)
    (hδ₁ : |q' - q| ≤ δ) (hδ₂ : |ρ' - q' - (ρ - q)| ≤ δ) :
    |rsFunctional[N, κ, h, u, ρ', q'] - rsFunctional[N, κ, h, u, ρ, q]| ≤
      2 * ε * δ + (10 * K' + (1 / c ^ 2 + Q / c ^ 3)) * (2 * δ) ^ 2 := by
  have hQ0 : 0 ≤ Q := hq.trans hQ
  have eρ : ρ' - ρ = (ρ' - q' - (ρ - q)) + (q' - q) := by ring
  set v := ρ - q
  set v' := ρ' - q'
  have hsq : (|q' - q| + |v' - v|) ^ 2 ≤ (2 * δ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hδ₁, hδ₂]) 2
  let A' (k : Fin M) := rowFree[u k, q', v']
  let A (k : Fin M) := rowFree[u k, q, v]
  let r (k : Fin M) := rowR[u k, q, v]
  let rB (k : Fin M) := rowRBar[u k, q, v]
  change ∀ k, |A' k - A k - ((v' - v) / 2 * rB k + (q' - q) / 2 * (rB k - r k))| ≤ _ at hexp
  change |1 / (2 * v) - κ + (N : ℝ)⁻¹ * ∑ k, (rB k - r k) / 2| ≤ ε at hG₂
  change |1 / (2 * v) - q / (2 * v ^ 2) - κ + h ^ 2 / 2 + (N : ℝ)⁻¹ * ∑ k, rB k / 2| ≤ ε at hG₁
  change |(N : ℝ)⁻¹ * ∑ k, A' k + q' / (2 * v') + Real.log v' / 2 - κ * ρ' + h ^ 2 * v' / 2 -
    ((N : ℝ)⁻¹ * ∑ k, A k + q / (2 * v) + Real.log v / 2 - κ * ρ + h ^ 2 * v / 2)| ≤ _
  have hS := abs_inv_mul_sum_le hN hM (by positivity) fun k =>
    (hexp k).trans (mul_le_mul_of_nonneg_left hsq hK')
  have eS : (N : ℝ)⁻¹ * ∑ k, (A' k - A k - ((v' - v) / 2 * rB k + (q' - q) / 2 * (rB k - r k))) =
      (N : ℝ)⁻¹ * ∑ k, A' k - (N : ℝ)⁻¹ * ∑ k, A k - ((v' - v) * ((N : ℝ)⁻¹ * ∑ k, rB k / 2) +
        (q' - q) * ((N : ℝ)⁻¹ * ∑ k, (rB k - r k) / 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [eS] at hS
  have hP₁ : |(v' - v) * (1 / (2 * v) - q / (2 * v ^ 2) - κ + h ^ 2 / 2 +
      (N : ℝ)⁻¹ * ∑ k, rB k / 2)| ≤ δ * ε := by
    rw [abs_mul]
    exact mul_le_mul hδ₂ hG₁ (abs_nonneg _) ((abs_nonneg _).trans hδ₂)
  have hP₂ : |(q' - q) * (1 / (2 * v) - κ + (N : ℝ)⁻¹ * ∑ k, (rB k - r k) / 2)| ≤ δ * ε := by
    rw [abs_mul]
    exact mul_le_mul hδ₁ hG₂ (abs_nonneg _) ((abs_nonneg _).trans hδ₁)
  have hE' := (abs_entropy_expansion_le (q' := q') hc hv hv' hq hQ).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))
  clear_value v v'
  generalize (N : ℝ)⁻¹ * ∑ k, A' k = a' at *
  generalize (N : ℝ)⁻¹ * ∑ k, A k = a at *
  generalize (N : ℝ)⁻¹ * ∑ k, rB k / 2 = b at *
  generalize (N : ℝ)⁻¹ * ∑ k, (rB k - r k) / 2 = b' at *
  have key : a' + q' / (2 * v') + Real.log v' / 2 - κ * ρ' + h ^ 2 * v' / 2 -
      (a + q / (2 * v) + Real.log v / 2 - κ * ρ + h ^ 2 * v / 2) =
      (a' - a - ((v' - v) * b + (q' - q) * b')) +
        (v' - v) * (1 / (2 * v) - q / (2 * v ^ 2) - κ + h ^ 2 / 2 + b) +
        (q' - q) * (1 / (2 * v) - κ + b') +
        (q' / (2 * v') + Real.log v' / 2 - (q / (2 * v) + Real.log v / 2) -
          ((v' - v) * (1 / (2 * v) - q / (2 * v ^ 2)) + (q' - q) / (2 * v))) := by
    linear_combination (-κ) * eρ
  rw [key, abs_le]
  rw [abs_le] at hS hP₁ hP₂ hE'
  constructor <;> linarith only [hS.1, hS.2, hP₁.1, hP₁.2, hP₂.1, hP₂.2, hE'.1, hE'.2]

/-- **The free energy without constraints** is the functional at the mean overlaps. -/
private theorem free_energy_zero_eq {N : ℕ} (hN : 0 < N) {κ h ρ q : ℝ} (hκ : 0 < κ)
    {u : Fin 0 → ℝ → ℝ} (hρ : 2 * κ * ρ = 1 + h ^ 2 * (ρ - q)) (hq : 2 * κ * q = h ^ 2 * (ρ - q)) :
    (N : ℝ)⁻¹ * ∫ d : Dis[N, 0], Real.log (∫ σ, Real.exp
        (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, 0] =
      rsFunctional[N, κ, h, u, ρ, q] + Real.log (2 * π * Real.exp 1) / 2 := by
  have h1 := (integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_zero (N := N) hN hκ h
    (fun _ => 0)).2
  rw [Subsingleton.elim (fun _ : Fin 0 => fun _ : ℝ => (0 : ℝ)) u] at h1
  have hv : ρ - q = 1 / (2 * κ) := by
    field_simp
    linarith only [hρ, hq]
  rw [hv] at hρ hq
  rw [h1, hv, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, one_div, Real.log_inv,
    Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_mul two_ne_zero hκ.ne',
    Real.log_div Real.pi_ne_zero hκ.ne']
  field_simp at hρ hq ⊢
  linarith only [hρ, hq]

/-- Collecting the errors when one constraint is added. -/
private theorem abs_step_le {N K₁ K₂ K₃ K₄ c' F' F a' a r rB x y Φ Φ₀ C m l : ℝ} (hN : 0 < N)
    (hK₂ : 0 ≤ K₂) (hK₄ : 0 ≤ K₄) (hc' : 0 ≤ c') (hN1 : 1 ≤ N)
    (h₁ : |F' - F - a| ≤ K₁ / √N)
    (h₂ : |a' - a - (y / 2 * rB + x / 2 * (rB - r))| ≤ K₄ * (|x| + |y|) ^ 2)
    (h₃ : |r| ≤ K₄) (h₄ : |rB| ≤ K₄) (hx : |x| ≤ 2 * K₂ / N) (hy : |y| ≤ 2 * K₂ / N)
    (hS : |Φ - Φ₀| ≤ 2 * (K₃ / √N) * (2 * K₂ / N) +
      (10 * K₄ + c') * (2 * (2 * K₂ / N)) ^ 2)
    (hI : |N⁻¹ * F - (Φ₀ + C)| ≤ m * (l / (N * √N)))
    (hl : l = K₁ + 16 * K₄ * K₂ ^ 2 + 4 * K₄ * K₂ + 4 * K₃ * K₂ + 16 * (10 * K₄ + c') * K₂ ^ 2) :
    |N⁻¹ * F' - (Φ + N⁻¹ * a' + C)| ≤ (m + 1) * (l / (N * √N)) := by
  have hs : 0 < √N := Real.sqrt_pos.2 hN
  have hs1 : 1 ≤ √N := Real.one_le_sqrt.2 hN1
  have hss : √N * √N = N := Real.mul_self_sqrt hN.le
  set d := 2 * K₂ / N with hd
  have hd0 : 0 ≤ d := by positivity
  have t₁ : |y / 2 * rB| ≤ d / 2 * K₄ := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul (by linarith only [hy]) h₄ (abs_nonneg _) (by positivity)
  have t₂ : |x / 2 * (rB - r)| ≤ d / 2 * (2 * K₄) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul (by linarith only [hx]) ((abs_sub _ _).trans (by linarith only [h₃, h₄]))
      (abs_nonneg _) (by positivity)
  have t₃ : K₄ * (|x| + |y|) ^ 2 ≤ K₄ * (2 * d) ^ 2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hx, hy]) 2) hK₄
  have A : |F' - F - a'| ≤ K₁ / √N + K₄ * (2 * d) ^ 2 + 2 * K₄ * d := by
    have h₂' := abs_le.1 (h₂.trans t₃)
    have t₁' := abs_le.1 t₁
    have t₂' := abs_le.1 t₂
    have h₁' := abs_le.1 h₁
    have p := mul_nonneg hK₄ hd0
    rw [abs_le]
    constructor <;> linarith only [h₂'.1, h₂'.2, t₁'.1, t₁'.2, t₂'.1, t₂'.2, h₁'.1, h₁'.2, p]
  have B : |N⁻¹ * (F' - F - a')| ≤
      N⁻¹ * (K₁ / √N + K₄ * (2 * d) ^ 2 + 2 * K₄ * d) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hN)]
    exact mul_le_mul_of_nonneg_left A (inv_nonneg.2 hN.le)
  have e₂ : N⁻¹ ^ 2 ≤ (N * √N)⁻¹ := by
    rw [inv_pow, pow_two]
    refine inv_anti₀ (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hs1, hss, hs]) hN.le
  have e₃ : N⁻¹ ^ 3 ≤ (N * √N)⁻¹ := (pow_le_pow_of_le_one (inv_nonneg.2 hN.le)
    (inv_le_one_of_one_le₀ hN1) (by norm_num)).trans e₂
  have b₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : 0 ≤ 16 * K₄ * K₂ ^ 2)
  have b₂ := mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ 4 * K₄ * K₂)
  have b₃ := mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ 16 * (10 * K₄ + c') * K₂ ^ 2)
  have E : N⁻¹ * (K₁ / √N + K₄ * (2 * d) ^ 2 + 2 * K₄ * d) +
      (2 * (K₃ / √N) * d + (10 * K₄ + c') * (2 * d) ^ 2) ≤ l / (N * √N) := by
    have e : N⁻¹ * (K₁ / √N + K₄ * (2 * d) ^ 2 + 2 * K₄ * d) +
        (2 * (K₃ / √N) * d + (10 * K₄ + c') * (2 * d) ^ 2) =
        (K₁ + 4 * K₃ * K₂) * (N * √N)⁻¹ + 16 * K₄ * K₂ ^ 2 * N⁻¹ ^ 3 +
          4 * K₄ * K₂ * N⁻¹ ^ 2 + 16 * (10 * K₄ + c') * K₂ ^ 2 * N⁻¹ ^ 2 := by
      rw [hd, mul_inv]
      ring
    rw [e, hl, div_eq_mul_inv]
    linarith only [b₁, b₂, b₃]
  have e : N⁻¹ * F' - (Φ + N⁻¹ * a' + C) =
      N⁻¹ * (F' - F - a') + (N⁻¹ * F - (Φ₀ + C)) - (Φ - Φ₀) := by ring
  rw [e, add_one_mul]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add B hI)) hS).trans ?_)
  linarith only [E]

/-- The changes of the variances `q` and `ρ - q` when a constraint is added. -/
private theorem abs_sub_le_and_abs_sub_sub_le {ρ ρ₀ q q₀ K n : ℝ} (hK : 0 ≤ K) (hn : 0 ≤ n)
    (h₁ : |ρ - ρ₀| ≤ K / n) (h₂ : |q - q₀| ≤ K / n) :
    |q - q₀| ≤ 2 * K / n ∧ |ρ - q - (ρ₀ - q₀)| ≤ 2 * K / n := by
  have e : 2 * K / n = K / n + K / n := by ring
  have h : 0 ≤ K / n := by positivity
  rw [e, show ρ - q - (ρ₀ - q₀) = (ρ - ρ₀) - (q - q₀) by ring]
  exact ⟨h₂.trans (le_add_of_nonneg_left h), (abs_sub _ _).trans (add_le_add h₁ h₂)⟩

/-- The sum of the errors over at most `10 N` constraints. -/
private theorem cast_mul_div_mul_sqrt_le {N M : ℕ} (hN : 0 < N) (hM : M ≤ 10 * N) {L : ℝ}
    (hL : 0 ≤ L) : (M : ℝ) * (L / (N * √N)) ≤ 10 * L / √N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show 10 * L / √N = (10 * N : ℕ) * (L / (N * √N)) by push_cast; field_simp]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)

/-- **The free energy with one potential for each constraint.** For `N ≥ N₀` and `M ≤ 10 N`, and
all families `u` of constraint potentials with the constant `D`, the mean of
`N⁻¹ log ∫ exp (-H)` is, up to `K / √N`, the value of the replica-symmetric functional
`N⁻¹ ∑ k, 𝔼 log 𝔼_ξ exp u_k (√q z + √(ρ - q) ξ) + q / (2 (ρ - q)) + log (ρ - q) / 2 - κ ρ +
h² (ρ - q) / 2 + log (2 π e) / 2` at the mean overlaps `ρ = 𝔼⟨R₁₁⟩` and `q = 𝔼⟨R₁₂⟩`. -/
theorem exists_abs_free_energy_sub_rsFunctional_le (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M, κ, h, u] → q = overlap[N, M, κ, h, u] →
      |(N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
          (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
        (rsFunctional[N, κ, h, u, ρ, q] + Real.log (2 * π * Real.exp 1) / 2)| ≤
          K / √N := by
  obtain ⟨K₁, N₁, hK₁, hN₁, h1⟩ := exists_abs_log_partition_increment_sub_le κ₀ h₀ D hκ₀
  obtain ⟨K₂, N₂, hK₂, hN₂, h2⟩ := exists_abs_overlap_increment_le κ₀ h₀ D hκ₀
  obtain ⟨K₃, c, Q, N₃, hK₃, hc, hQ, hN₃, h3⟩ := exists_abs_gradient_functional_le κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K₄, hK₄, h4⟩ := IsConstraintPotential.exists_abs_log_gaussian_average_expansion_le D
  obtain ⟨_, _, N₅, _, _, hN₅, h5⟩ := exists_integral_abs_overlap_sub_mean_le κ₀ h₀ D hκ₀
  let L : ℝ := K₁ + 16 * K₄ * K₂ ^ 2 + 4 * K₄ * K₂ + 4 * K₃ * K₂ +
    16 * (10 * K₄ + (1 / c ^ 2 + Q / c ^ 3)) * K₂ ^ 2
  have hL : 0 ≤ L := by positivity
  refine ⟨10 * L, max N₁ (max N₂ (max N₃ N₅)), by positivity, hN₁.trans_le (le_max_left _ _),
    fun N M κ h u hN hκ hκ' hh hM hu ρ q hρ hq => ?_⟩
  obtain ⟨hNa, hNb, hNc, hNd⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N ∧ N₅ ≤ N := by
    simpa only [max_le_iff] using hN
  have hNp : 0 < N := hN₁.trans_le hNa
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNp
  have hκ0 := hκ₀.trans_le hκ
  refine le_trans ?_ (cast_mul_div_mul_sqrt_le hNp hM hL)
  induction M generalizing ρ q with
  | zero =>
    obtain ⟨-, -, -, V, hVi, -, hVd⟩ := h5 N 0 κ h u hNd hκ hh hM hu ρ q hρ hq
    have e0 := two_mul_mean_overlap_shcherbinaTirozzi_eq hNp hκ0 hu hρ hq hVi hVd 0
    have e1 := two_mul_mean_overlap_shcherbinaTirozzi_eq hNp hκ0 hu hρ hq hVi hVd 1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, ite_true, one_ne_zero,
      ite_false, zero_add] at e0 e1
    rw [free_energy_zero_eq hNp hκ0 e0 e1, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  | succ M ih =>
    let w (j : Fin M) := u ((Fin.last M).succAbove j)
    have IH := ih w (by omega) (fun j => hu _) _ _ rfl rfl
    set ρ₀ := selfOverlap[N, M, κ, h, w] with hρ₀
    set q₀ := overlap[N, M, κ, h, w] with hq₀
    have I1 := h1 N M κ h u (Fin.last M) hNa hκ hh (by omega) hu ρ₀ q₀ hρ₀ hq₀
    obtain ⟨I2, I3⟩ := h2 N M κ h u (Fin.last M) hNb hκ hh hM hu
    rw [← hρ, ← hρ₀] at I2
    rw [← hq, ← hq₀] at I3
    obtain ⟨p1, p2, p3, p4, p5⟩ := h3 N M κ h w hNc hκ hκ' hh (by omega) (fun j => hu _) ρ₀ q₀ hρ₀
      hq₀
    obtain ⟨p1', p2', p3', -, -⟩ := h3 N (M + 1) κ h u hNc hκ hκ' hh hM hu ρ q hρ hq
    have hv : 0 ≤ ρ - q := hc.le.trans p3'
    have hv₀ : 0 ≤ ρ₀ - q₀ := hc.le.trans p3
    obtain ⟨hδ₁, hδ₂⟩ := abs_sub_le_and_abs_sub_sub_le hK₂ hN0.le I2 I3
    obtain ⟨a₁, a₂, a₃⟩ := h4 (u (Fin.last M)) (hu _) q₀ q (ρ₀ - q₀) (ρ - q) p1 p1' hv₀ hv
    have S := abs_functional_sub_le (κ := κ) (h := h) (u := w) hNp hc hK₄ (by omega)
      (fun k => (h4 (w k) (hu _) q₀ q (ρ₀ - q₀) (ρ - q) p1 p1' hv₀ hv).1) p1
      ((sub_nonneg.1 hv₀).trans p2) p3 p3' p4 p5 hδ₁ hδ₂
    rw [Fin.sum_univ_succAbove _ (Fin.last M)]
    have comb := abs_step_le hN0 hK₂ hK₄ (by positivity : 0 ≤ 1 / c ^ 2 + Q / c ^ 3)
      (by exact_mod_cast hNp) I1 a₁ a₂ a₃ hδ₁ hδ₂ S IH rfl
    push_cast
    refine le_of_eq_of_le (congrArg _ ?_) (comb.trans_eq ?_)
    · ring
    · simp only [L]

end SpinGlasses

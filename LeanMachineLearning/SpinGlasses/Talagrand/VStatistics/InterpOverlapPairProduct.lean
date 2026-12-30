/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTriple
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTripleSum
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingConstraintSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyRS
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpPairTripleKernel
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpDerivativeAverage
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceInequality

/-!
# The derivative term (5.105) of the interpolating pressure at rate `K/N`

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.105) and Exercise 5.5.9. The derivative of the
interpolating pressure is `-(1/2) ν_s((R₁₂ - q)(T - r))`, with the pair product
`T = c³ ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁} w(S¹_{k₁}, S¹_{k₂}) w(S²_{k₁}, S²_{k₃})`. The book bounds
it by `K/√N` through Cauchy-Schwarz. Exercise 5.5.9 asks for `K/N`; the route is:

* by the constraint symmetry of `ν_s`, `ν_s((R₁₂ - q) T)` is `c³ M(M-1)(M-2)` times one triple
  term `x = ν_s((R₁₂ - q) w(S¹_{k₀}, S¹_{k₁}) w(S²_{k₀}, S²_{k₂}))` plus `c³` times the
  `M(M-1)` diagonal terms `k₂ = k₃`;
* (5.77) for the interpolating system with `F = ε¹ε² (R₁₂ - q)` gives
  `|α'³ x - α' r*(γ') ν_s(R₁₂ - q)| ≤ L² α'² D ν_s((R₁₂ - q)²) + Kc/√(N+1) ν_s((R₁₂ - q)²)^{1/2}`
  at the density `α' = (M-3)/(N+1)`, and `ν_s((R₁₂ - q)²) ≤ K/(N+1)` (the extension of (5.83));
* the density shift `|α r*(γ) - α' r*(γ')| ≤ Cρ |α - α'|` and `|c³ M(M-1)(M-2) - α'³| = O(c)`
  cost `O(c)` because `|ν_s((R₁₂ - q) f)| ≤ ‖f‖ ν_s((R₁₂ - q)²)^{1/2}` is itself `O(c^{1/2})`.

## Main declarations

* `SpinGlasses.integral_interp_overlap_mul_pairProduct_eq`: the triple-sum expansion of
  `ν_s((R₁₂ - q) T)` by the constraint symmetry.
* `SpinGlasses.exists_abs_interp_overlap_mul_triple_sub_le`: (5.77) for one triple term.
* `SpinGlasses.exists_abs_integral_interp_overlap_mul_pairProduct_sub_le`: (5.105) at rate `K/N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- The overlap `R₁₂ - q` of two replicas `τ` of `N + 1` spins. -/
local notation "Rq[" N ", " τ ", " q "]" =>
  ((∑ i, (((Prod.fst (τ 0) i : ℤˣ) : ℤ) : ℝ) * (((Prod.fst (τ 1) i : ℤˣ) : ℤ) : ℝ)) /
    ((N : ℝ) + 1) - q)

/-- The V-statistics energy `(1/(N+1)) ∑_{k₁<k₂} u(S_{k₁}, S_{k₂})` of Theorem 5.5.8. -/
local notation "Vc[" N ", " u "]" => pairFieldEnergy (1 / ((N : ℝ) + 1)) u

/-- **The number of ordered triples of distinct constraints**, `(M'+3)(M'+2)(M'+1)`, divided by
`n³`, differs from `(M'/n)³` by at most `52/n` when `M' ≤ 2 n`. -/
theorem abs_one_div_cube_mul_sub_cube_le {n M' : ℝ} (hn : 1 ≤ n) (hM' : 0 ≤ M')
    (hM'n : M' ≤ 2 * n) :
    |(1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1)) - (M' / n) ^ 3| ≤ 52 / n := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hrw : (1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1)) - (M' / n) ^ 3 =
      (6 * M' ^ 2 + 11 * M' + 6) / n ^ 3 := by field_simp; ring
  rw [hrw, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn0]
  linarith [mul_nonneg (mul_nonneg hn0.le (sub_nonneg.2 hM'n)) (by linarith : 0 ≤ 2 * n + M'),
    mul_nonneg hn0.le (sub_nonneg.2 hM'n), mul_nonneg (sq_nonneg n) (sub_nonneg.2 hn),
    mul_nonneg (mul_nonneg hn0.le (sub_nonneg.2 hn)) (by linarith : 0 ≤ n + 1)]

/-- **The `K/N` bound for (5.105), real-number form.** With `n = N + 1`, `M = M' + 3`,
`A = M'/n`, the triple term `x`, the overlap average `e`, the diagonal sum `S` and
`m = ν_s((R₁₂ - q)²) ≤ Kb/n`: from `|x| ≤ D² √m`, `|e| ≤ √m`, `|S| ≤ M² D² √m`, (5.77) in the form
`|A³ x - A r' e| ≤ L² A² D m + Kc/√n √m` and the density shift `|r - A r'| ≤ 3Cρ/n`, the
average `n⁻³ (M(M-1)(M-2) x + S) - r e` of `(R₁₂ - q)(T - r)` is at most a constant over `n`. -/
theorem abs_overlap_pairProduct_le_div_of_bounds {n M' x e S m r r' A D L Kc Kb Cρ : ℝ}
    (hn : 1 ≤ n) (hM' : 0 ≤ M') (hA : A = M' / n) (hα2 : (M' + 3) / n ≤ 2) (hD : 0 ≤ D)
    (hKb : 0 ≤ Kb) (hCρ : 0 ≤ Cρ) (hm0 : 0 ≤ m) (hm : m ≤ Kb / n)
    (hx : |x| ≤ D * D * √m) (he : |e| ≤ √m)
    (hS : |S| ≤ (M' + 3) * (M' + 3) * (D * D * √m))
    (hW : |A ^ 3 * x - A * r' * e| ≤ L ^ 2 * A ^ 2 * D * √m * √m + Kc / √n * √m)
    (hr : |r - A * r'| ≤ Cρ * (3 / n)) (hKc : 0 ≤ Kc) :
    |(1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1) * x + S) - r * e| ≤
      (56 * D ^ 2 * √Kb + 4 * L ^ 2 * D * Kb + Kc * √Kb + 3 * Cρ * √Kb) / n := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hsm : √m ≤ √Kb := Real.sqrt_le_sqrt (hm.trans (div_le_self hKb hn))
  have hsmn : √m ≤ √Kb / √n := by
    rw [← Real.sqrt_div' Kb hn0.le]; exact Real.sqrt_le_sqrt hm
  have hsn : √n * √n = n := Real.mul_self_sqrt hn0.le
  have hM'n : M' ≤ 2 * n := by
    have := (div_le_iff₀ hn0).1 hα2; linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hA2 : A ≤ 2 := by
    rw [hA]; exact (div_le_div_of_nonneg_right (by linarith) hn0.le).trans hα2
  -- the triple term of (5.77)
  have hW' : |A ^ 3 * x - A * r' * e| ≤ 4 * L ^ 2 * D * Kb / n + Kc * √Kb / n := by
    refine hW.trans (add_le_add ?_ ?_)
    · rw [mul_assoc _ √m, Real.mul_self_sqrt hm0]
      have h4 : A ^ 2 ≤ 4 := (pow_le_pow_left₀ hA0 hA2 2).trans_eq (by norm_num)
      calc L ^ 2 * A ^ 2 * D * m ≤ L ^ 2 * 4 * D * (Kb / n) := by gcongr
        _ = 4 * L ^ 2 * D * Kb / n := by ring
    · calc Kc / √n * √m ≤ Kc / √n * (√Kb / √n) := by gcongr
        _ = Kc * √Kb / (√n * √n) := by field_simp
        _ = Kc * √Kb / n := by rw [hsn]
  have hcoef := hA ▸ abs_one_div_cube_mul_sub_cube_le hn hM' hM'n
  have hT1 : |((1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1)) - A ^ 3) * x| ≤
      52 * D ^ 2 * √Kb / n := by
    rw [abs_mul]
    calc _ ≤ 52 / n * (D * D * √Kb) :=
          mul_le_mul hcoef (hx.trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hT3 : |(A * r' - r) * e| ≤ 3 * Cρ * √Kb / n := by
    rw [abs_mul, abs_sub_comm]
    calc _ ≤ Cρ * (3 / n) * √Kb := mul_le_mul hr (he.trans hsm) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hT4 : |(1 / n) ^ 3 * S| ≤ 4 * D ^ 2 * √Kb / n := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hB2 : (M' + 3) * (M' + 3) ≤ 4 * n ^ 2 :=
      (mul_self_le_mul_self (by linarith) ((div_le_iff₀ hn0).1 hα2)).trans_eq (by ring)
    calc (1 / n) ^ 3 * |S| ≤ (1 / n) ^ 3 * (4 * n ^ 2 * (D * D * √Kb)) := by
          gcongr
          exact hS.trans (mul_le_mul hB2 (by gcongr) (by positivity) (by positivity))
      _ = _ := by field_simp
  have hsplit : (1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1) * x + S) - r * e =
      ((1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1)) - A ^ 3) * x +
        (A ^ 3 * x - A * r' * e) + (A * r' - r) * e + (1 / n) ^ 3 * S := by ring
  rw [hsplit]
  calc _ ≤ |((1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1)) - A ^ 3) * x| +
        |A ^ 3 * x - A * r' * e| + |(A * r' - r) * e| + |(1 / n) ^ 3 * S| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 52 * D ^ 2 * √Kb / n + (4 * L ^ 2 * D * Kb / n + Kc * √Kb / n) +
        3 * Cρ * √Kb / n + 4 * D ^ 2 * √Kb / n := by gcongr
    _ = _ := by ring

/-- **Linearity.** The average `ν_s((R₁₂ - q) T)` of the overlap times the pair product is `c³`
times the triple sum of the averages of its terms. -/
theorem integral_interp_overlap_mul_pairProduct_eq_sum {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w)) {D : ℝ}
    (hwD : ∀ x y, |w x y| ≤ D) (q r s : ℝ) :
    𝔼ᵢ⟨Rq[N, τ, q] * interpPairProduct N M w q s ω τ⟩[N, M, ω, τ; V, q, r, s] =
      (1 / ((N : ℝ) + 1)) ^ 3 * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
        𝔼ᵢ⟨Rq[N, τ, q] *
          (w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
            w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) c))⟩[N, M, ω, τ;
            V, q, r, s] := by
  have hS (l : Fin 2) (k : Fin M) := measurable_interpField_replica (R := Fin 2) N M q s l k
  refine (integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun τ =>
    ?_))).trans (integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase
    (μ := interpBase N M) (R := Fin 2) (E := fun ω x => interpEnergy N M V q r s ω x)
    (measurable_interpEnergy_uncurry N M hV q r s) (P := interpDisorderLaw N M)
    (f := fun a b c ω τ =>
      Rq[N, τ, q] *
        (w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
          w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) c)))
    (fun a b c => (measurable_interp_overlap_sub N M q).mul
      ((hw.comp ((hS 0 a).prodMk (hS 0 b))).mul (hw.comp ((hS 1 a).prodMk (hS 1 c)))))
    (C := (1 + |q|) * (D * D)) (fun a b c ω τ => abs_mul_le_mul_of_abs_le
      (abs_interp_overlap_sub_le q τ) (abs_mul_le_mul_of_abs_le (hwD _ _) (hwD _ _)))
    ((1 / ((N : ℝ) + 1)) ^ 3))
  have h : interpPairProduct N M w q s ω τ = (1 / ((N : ℝ) + 1)) ^ 3 *
      ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
        w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
          w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) c) := rfl
  rw [h, mul_left_comm]
  simp only [Finset.mul_sum]

/-- **The triple-sum expansion of `ν_s((R₁₂ - q) T)` (constraint symmetry).** Let `V` be
measurable and invariant under every permutation of the constraints, and `w` measurable and
bounded. For distinct constraints `k₀, k₁, k₂`, the average `ν_s((R₁₂ - q) T)` of the overlap
times the pair product is `c³` times `M(M-1)(M-2)` copies of the triple term at `(k₀, k₁, k₂)`
plus the `M(M-1)` diagonal terms `k₂ = k₃`. Proof: linearity
(`integral_interp_overlap_mul_pairProduct_eq_sum`), the constraint symmetry
`integral_integral_pi_interp_tilted_comp_constraintPerm` for a permutation carrying `(k₀, k₁, k₂)`
to any triple of distinct constraints (`exists_perm_triple`), and the counting of
`Finset.abs_sum_sum_erase_sum_erase_sub_le`. -/
theorem integral_interp_overlap_mul_pairProduct_eq {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) (hVpm : ∀ (π : Equiv.Perm (Fin M)) (S : Fin M → ℝ), V (S ∘ π) = V S)
    {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w)) {D : ℝ} (hwD : ∀ x y, |w x y| ≤ D)
    (q r s : ℝ) {k₀ k₁ k₂ : Fin M} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) :
    𝔼ᵢ⟨Rq[N, τ, q] *
        interpPairProduct N M w q s ω τ⟩[N, M, ω, τ; V, q, r, s] =
      (1 / ((N : ℝ) + 1)) ^ 3 * (((M * (M - 1) * (M - 2) : ℕ) : ℝ) *
        𝔼ᵢ⟨Rq[N, τ, q] *
          (w (interpField N M q s ω (τ 0) k₀) (interpField N M q s ω (τ 0) k₁) *
            w (interpField N M q s ω (τ 1) k₀) (interpField N M q s ω (τ 1) k₂))⟩[N, M, ω, τ;
            V, q, r, s] +
        ∑ a, ∑ b ∈ univ.erase a,
          𝔼ᵢ⟨Rq[N, τ, q] *
            (w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
              w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) b))⟩[N, M, ω, τ;
            V, q, r, s]) := by
  rw [integral_interp_overlap_mul_pairProduct_eq_sum hV hw hwD]
  congr 1
  -- every triple of distinct constraints gives the same term
  have hG : Measurable fun x : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
      ((∑ i, (((x 0).1 i : ℤ) : ℝ) * (((x 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        (w ((x 0).2 k₀) ((x 0).2 k₁) * w ((x 1).2 k₀) ((x 1).2 k₂)) := by
    refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · exact Measurable.comp (g := fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
        (∑ i, (((σ 0 i : ℤ) : ℝ)) * (((σ 1 i : ℤ) : ℝ))) / ((N : ℝ) + 1) - q)
        (f := fun x : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) => fun l => (x l).1)
        (measurable_of_finite _) (measurable_pi_iff.2 fun l =>
          measurable_fst.comp (measurable_pi_apply l))
    · exact hw.comp (f := fun x : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
        ((x 0).2 k₀, (x 0).2 k₁)) (by fun_prop)
    · exact hw.comp (f := fun x : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
        ((x 1).2 k₀, (x 1).2 k₂)) (by fun_prop)
  have habs := Finset.abs_sum_sum_erase_sum_erase_sub_le (univ : Finset (Fin M))
    (fun a b c => 𝔼ᵢ⟨Rq[N, τ, q] *
      (w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
        w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) c))⟩[N, M, ω, τ;
        V, q, r, s])
    (𝔼ᵢ⟨Rq[N, τ, q] *
      (w (interpField N M q s ω (τ 0) k₀) (interpField N M q s ω (τ 0) k₁) *
        w (interpField N M q s ω (τ 1) k₀) (interpField N M q s ω (τ 1) k₂))⟩[N, M, ω, τ;
        V, q, r, s]) 0 fun a _ b hb c hc => by
      have hab : a ≠ b := (ne_of_mem_erase hb).symm
      have hcb : c ≠ b := ne_of_mem_erase hc
      have hca : c ≠ a := ne_of_mem_erase (mem_of_mem_erase hc)
      obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_triple h01 h02 h12 hab hca.symm hcb.symm
      have hW := integral_integral_pi_interp_tilted_comp_constraintPerm (R := Fin 2) (N := N)
        hV π (hVpm π) q r s hG
      dsimp only at hW
      rw [hπ0, hπ1, hπ2] at hW
      simp only [hW, sub_self, abs_zero, le_refl]
  rw [mul_zero, card_univ, Fintype.card_fin] at habs
  linarith [abs_nonpos_iff.1 habs]

/-- **The centring `r` splits off.** `ν_s((R₁₂ - q)(T - r)) = ν_s((R₁₂ - q) T) - r ν_s(R₁₂ - q)`. -/
theorem integral_interp_overlap_mul_pairProduct_sub_eq {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w)) {D : ℝ}
    (hwD : ∀ x y, |w x y| ≤ D) (q r r' s : ℝ) :
    𝔼ᵢ⟨Rq[N, τ, q] * (interpPairProduct N M w q s ω τ - r')⟩[N, M, ω, τ; V, q, r, s] =
      𝔼ᵢ⟨Rq[N, τ, q] * interpPairProduct N M w q s ω τ⟩[N, M, ω, τ; V, q, r, s] -
        r' * 𝔼ᵢ⟨Rq[N, τ, q]⟩[N, M, ω, τ; V, q, r, s] := by
  have hsub := integral_integral_pi_tilted_sub (μ := interpBase N M) (R := Fin 2)
    (E := fun ω x => interpEnergy N M V q r s ω x) (measurable_interpEnergy_uncurry N M hV q r s)
    (P := interpDisorderLaw N M) (F := fun ω τ => Rq[N, τ, q] * interpPairProduct N M w q s ω τ)
    (G := fun _ τ => r' * Rq[N, τ, q])
    ((measurable_interp_overlap_sub N M q).mul (measurable_interpPairProduct_uncurry hw N M q s))
    (measurable_const.mul (measurable_interp_overlap_sub N M q))
    (fun ω τ => abs_mul_le_mul_of_abs_le (abs_interp_overlap_sub_le q τ)
      (abs_interpPairProduct_le hwD _ _ q s ω τ))
    (fun ω τ => abs_mul_le_mul_of_abs_le le_rfl (abs_interp_overlap_sub_le q τ))
  simp only [integral_const_mul] at hsub
  rw [← hsub]
  simp only [mul_sub, mul_comm r']

/-- **(5.105) for at most two constraints.** If `M ≤ 2`, then `|T - r| ≤ 2 α³ D² ≤ 16 D² / (N + 1)`,
and Cauchy-Schwarz with `ν_s((R₁₂ - q)²) ≤ K / (N + 1)` gives the bound `16 D² √K / (N + 1)`. -/
theorem abs_integral_interp_overlap_mul_pairProduct_sub_le_of_le_two {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {N M : ℕ} (hM : M ≤ 2) {α q r s : ℝ}
    (hα : α = M / ((N : ℝ) + 1)) {γ : ℝ → ℝ}
    (hγ : ∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y)
    (hr : r = α * rStar[q, γ]) {K : ℝ} (hK : 0 ≤ K)
    (hm : 𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M, ω, τ; Vc[N, u], q, r, s] ≤ K / ((N : ℝ) + 1)) :
    |𝔼ᵢ⟨Rq[N, τ, q] * (interpPairProduct N M w q s ω τ - r)⟩[N, M, ω, τ; Vc[N, u], q, r, s]| ≤
      16 * D ^ 2 * √K / ((N : ℝ) + 1) := by
  have hn : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hn0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαc : α ≤ 2 / ((N : ℝ) + 1) := by
    rw [hα]; exact div_le_div_of_nonneg_right (by exact_mod_cast hM) hn0.le
  have hα3 : α ^ 3 ≤ 8 / ((N : ℝ) + 1) := by
    calc α ^ 3 ≤ (2 / ((N : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ hα0 hαc 3
      _ = 8 / ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) ^ 2 := by ring
      _ ≤ 8 / ((N : ℝ) + 1) := mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by positivity) (by rwa [div_le_one hn0]))
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hα0 (rStar_nonneg _ _)
  have hrle : r ≤ α ^ 3 * D ^ 2 := hr ▸ mul_rStar_le hu hα0 hγ
  have hT (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M) :
      |interpPairProduct N M w q s ω τ - r| ≤ 2 * (α ^ 3 * D ^ 2) := by
    have h1 := abs_interpPairProduct_le hu.abs_partial_le N M q s ω τ
    rw [← hα] at h1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hr0]
    linarith
  refine (abs_integral_interp_overlap_mul_le (N := N) (M := M)
    (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable q r s
    (f := fun ω τ => interpPairProduct N M w q s ω τ - r) (by positivity) hT hm).trans ?_
  calc 2 * (α ^ 3 * D ^ 2) * √(K / ((N : ℝ) + 1)) ≤ 2 * (8 / ((N : ℝ) + 1) * D ^ 2) * √K :=
        mul_le_mul (by gcongr) (Real.sqrt_le_sqrt (div_le_self hK hn)) (by positivity)
          (by positivity)
    _ = 16 * D ^ 2 * √K / ((N : ℝ) + 1) := by ring

/-- **(5.77) for the interpolating system with `F = ε¹ ε² (R₁₂ - q)`.** The signs `ε¹ ε²` of the
last spins square to one, so (5.77) compares the triple term of `ν_s((R₁₂ - q) T)` with
`r* ν_s(R₁₂ - q)` at the density `β = (M - 3) / (N + 1)`. -/
theorem exists_abs_interp_overlap_mul_triple_sub_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M}, k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ →
      ∀ {β : ℝ}, β = ((M : ℝ) - 3) / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → ∀ {q r s : ℝ}, q ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) β u γ y) →
      |β ^ 3 * 𝔼ᵢ⟨Rq[N, τ, q] *
          (w (interpField N M q s ω (τ 0) k₀) (interpField N M q s ω (τ 0) k₁) *
            w (interpField N M q s ω (τ 1) k₀) (interpField N M q s ω (τ 1) k₂))⟩[N, M, ω, τ;
            Vc[N, u], q, r, s] -
        β * rStar[q, γ] * 𝔼ᵢ⟨Rq[N, τ, q]⟩[N, M, ω, τ; Vc[N, u], q, r, s]| ≤
        L ^ 2 * β ^ 2 * D * √(𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M, ω, τ; Vc[N, u], q, r, s]) *
          √(𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M, ω, τ; Vc[N, u], q, r, s]) +
        Kc / √((N : ℝ) + 1) * √(𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M, ω, τ; Vc[N, u], q, r, s]) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_abs_sub_interpPairTripleKernel_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm 2
  refine ⟨Kc, hKc, fun {N M k₀ k₁ k₂} h01 h02 h12 β hβ hc hD1 q r s hq hs γ hγ => ?_⟩
  have hε (u : ℤˣ) := Int.cast_units_sq (R := ℝ) u
  have hε1 (u v : ℤˣ) (R W : ℝ) : ((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * R *
      (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * W) = R * W := by
    linear_combination (R * W * ((v : ℤ) : ℝ) ^ 2) * hε u + (R * W) * hε v
  have hε2 (u v : ℤˣ) (R : ℝ) : ((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) *
      (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * R) = R := by
    linear_combination (R * ((v : ℤ) : ℝ) ^ 2) * hε u + R * hε v
  have hε3 (u v : ℤˣ) (R : ℝ) : (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * R) ^ 2 = R ^ 2 := by
    linear_combination (R ^ 2 * ((v : ℤ) : ℝ) ^ 2) * hε u + R ^ 2 * hε v
  have h := H' (ι := Fin 2) (by simp) (a := 0) (b := 1) h01 h02 h12 (by decide) hβ hc hD1 (r := r)
    hq hs hγ (fun σ => ((σ 0 (Fin.last N) : ℤ) : ℝ) * ((σ 1 (Fin.last N) : ℤ) : ℝ) *
      ((∑ i, ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q))
  beta_reduce at h
  simpa only [hε1, hε2, hε3] using h

/-- The terms of `ν_s((R₁₂ - q) T)` with two equal constraints: their sum is at most
`M² D² ν_s((R₁₂ - q)²)^{1/2}`, by Cauchy-Schwarz for each term. -/
theorem abs_sum_sum_erase_interp_overlap_mul_le {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {w : ℝ → ℝ → ℝ} {D : ℝ} (hwD : ∀ x y, |w x y| ≤ D) (q r s : ℝ) :
    |∑ a, ∑ b ∈ univ.erase a, 𝔼ᵢ⟨Rq[N, τ, q] *
        (w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
          w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) b))⟩[N, M, ω, τ;
          V, q, r, s]| ≤
      (M : ℝ) * M * (D * D * √(𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M, ω, τ; V, q, r, s])) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hwD 0 0)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ =>
      abs_integral_interp_overlap_mul_le hV q r s (mul_nonneg hD hD)
        (fun _ _ => abs_mul_le_mul_of_abs_le (hwD _ _) (hwD _ _)) le_rfl).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset a univ) fun _ _ _ => by positivity))).trans ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- **(5.105) at rate `K/N` (Exercise 5.5.9).** There is a universal `c₀ ≥ 4` such that for every
symmetric `PairPotentialTwo` there is `K ≥ 0` with
`|ν_s((R₁₂ - q)(T - r))| ≤ K/(N+1)` for every `s ∈ [0, 1]` and every solution `(q, r, γ)` of
(5.46), (5.81), (5.82) at `α = M/(N+1)` with `c₀ α D ≤ 1`, `D ≥ 1`. The book's (5.105) is the
weaker `K/√N`.

Hypotheses, against the book: exactly those of Theorem 5.5.8 (`D ≥ 1`, `αD` small, the fixed
point); `M` is arbitrary.

Proof: for `M ≤ 2`, `abs_integral_interp_overlap_mul_pairProduct_sub_le_of_le_two` with the
extension of (5.83) (`exists_integral_interpAvg_overlap_sq_le`). For `M = M' + 3`: the expansion
`integral_interp_overlap_mul_pairProduct_eq`, (5.77) for the interpolating system with
`F = ε¹ε²(R₁₂ - q)` (`exists_abs_interp_overlap_mul_triple_sub_le`) at the density `M'/(N+1)`
and the fixed point `γ'` of `exists_fixedPoint_near_three_removed`, the Cauchy-Schwarz bounds of
the triple term, of `ν_s(R₁₂ - q)` and of the diagonal terms, and
`abs_overlap_pairProduct_le_div_of_bounds`. -/
theorem exists_abs_integral_interp_overlap_mul_pairProduct_sub_le :
    ∃ c₀ : ℝ, 4 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {N M : ℕ} {α q r : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      |𝔼ᵢ⟨Rq[N, τ, q] *
        (interpPairProduct N M w q s ω τ - r)⟩[N, M, ω, τ; Vc[N, u], q, r, s]| ≤
        K / ((N : ℝ) + 1) := by
  obtain ⟨cB, -, HB⟩ := exists_integral_interpAvg_overlap_sq_le
  obtain ⟨c2, L2, -, -, H2⟩ := exists_abs_interp_overlap_mul_triple_sub_le
  obtain ⟨cp, hcp4, Hp⟩ := exists_fixedPoint_near_three_removed
  refine ⟨max (max cB c2) cp, hcp4.trans (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨Kb, hKb, HB'⟩ := HB hu hsymm
  obtain ⟨Kc, hKc, H2'⟩ := H2 hu hsymm
  obtain ⟨Cρ, hCρ, Hp'⟩ := Hp hP
  refine ⟨56 * D ^ 2 * √Kb + 4 * L2 ^ 2 * D * Kb + Kc * √Kb + 3 * Cρ * √Kb, by positivity, ?_⟩
  intro N M α q r hαM hc hD1 γ hγ hr hq s hs
  have hα0 : 0 ≤ α := by rw [hαM]; positivity
  have hle {c : ℝ} (h : c ≤ max (max cB c2) cp) : c * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h (mul_nonneg hα0 hD)).trans hc
  have hm := HB' hαM (hle ((le_max_left _ _).trans (le_max_left _ _))) hD1 hγ hr hq hs
  rcases le_or_gt M 2 with hM2 | hM3
  · refine (abs_integral_interp_overlap_mul_pairProduct_sub_le_of_le_two hP hM2 hαM hγ hr hKb
      hm).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact sub_nonneg.1 (by ring_nf; positivity)
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 3 := ⟨M - 3, by omega⟩
  have hM' : ((M' + 3 : ℕ) : ℝ) = (M' : ℝ) + 3 := by push_cast; rfl
  obtain ⟨k₀, k₁, k₂, h01, h02, h12⟩ := Fintype.two_lt_card_iff.1
    (by simp : 2 < Fintype.card (Fin (M' + 3)))
  have hVm := (hP.toField (M := M' + 3) (1 / ((N : ℝ) + 1))).measurable
  -- the fixed point at the density of the deleted system
  have hαK : α - (M' : ℝ) / ((N : ℝ) + 1) = 3 / ((N : ℝ) + 1) := by rw [hαM, hM']; ring
  obtain ⟨-, γ', hγ', hdiff⟩ := Hp' hα0 (by rw [hαK, abs_of_nonneg (by positivity)])
    (hαM ▸ hle (le_max_right _ _)) hD1 hγ
  -- the expansion in triples and the Cauchy-Schwarz bounds of its terms
  have he := abs_integral_interp_overlap_mul_le (N := N) hVm q r s (f := fun _ _ => 1)
    zero_le_one (fun _ _ => abs_one.le) le_rfl
  have hS := abs_sum_sum_erase_interp_overlap_mul_le (N := N) hVm hP.abs_partial_le q r s
  simp only [mul_one, one_mul, hM'] at he hS
  rw [integral_interp_overlap_mul_pairProduct_sub_eq hVm hP.measurable_partial hP.abs_partial_le,
    integral_interp_overlap_mul_pairProduct_eq hVm (fun π S => pairFieldEnergy_comp_perm _ u π S)
      hP.measurable_partial hP.abs_partial_le q r s h01 h02 h12,
    show (((M' + 3) * (M' + 3 - 1) * (M' + 3 - 2) : ℕ) : ℝ) =
      ((M' : ℝ) + 3) * ((M' : ℝ) + 2) * ((M' : ℝ) + 1) by simp [Nat.add_sub_assoc]]
  exact abs_overlap_pairProduct_le_div_of_bounds (le_add_of_nonneg_left (Nat.cast_nonneg N))
    (Nat.cast_nonneg M') rfl (by
      rw [← hM', ← hαM]
      exact le_two_of_mul_mul_le_one ((by linarith : (2 : ℝ) ≤ cp).trans
        (le_max_right _ _)) hα0 hD1 hc) hD hKb hCρ
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) hm
    (abs_integral_interp_overlap_mul_le hVm q r s (mul_nonneg hD hD)
      (fun _ _ => abs_mul_le_mul_of_abs_le (hP.abs_partial_le _ _) (hP.abs_partial_le _ _)) le_rfl)
    he hS (H2' h01 h02 h12 (by rw [hM', add_sub_cancel_right])
      (by rw [← hαM]; exact hle ((le_max_right _ _).trans (le_max_left _ _))) hD1
      (hq ▸ integral_tanh_sq_sqrt_mem_Icc r) hs hγ') (hr ▸ hdiff) hKc

end SpinGlasses

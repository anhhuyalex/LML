/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTriple
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTripleSum
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingConstraintSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyRS
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpPairTripleKernel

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

/-- The overlap of two replicas of `N + 1` spins has modulus at most `1`. -/
theorem abs_interpOverlap_le_one {N : ℕ} {X : Type*} (τ : Fin 2 → (Fin (N + 1) → ℤˣ) × X) :
    |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)| ≤ 1 := by
  simpa [dotProduct, div_eq_inv_mul] using abs_card_inv_mul_dotProduct_le_one
    (fun i => (((τ 0).1 i : ℤ) : ℝ)) (fun i => (((τ 1).1 i : ℤ) : ℝ))
    (fun i => abs_units_cast_le_one _) (fun i => abs_units_cast_le_one _)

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
  have hsn0 : 0 < √n := Real.sqrt_pos.2 hn0
  have hM'n : M' ≤ 2 * n := by
    have := (div_le_iff₀ hn0).1 hα2; linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hA2 : A ≤ 2 := by
    rw [hA]; exact (div_le_div_of_nonneg_right (by linarith) hn0.le).trans hα2
  -- the triple term of (5.77)
  have hW' : |A ^ 3 * x - A * r' * e| ≤ 4 * L ^ 2 * D * Kb / n + Kc * √Kb / n := by
    refine hW.trans (add_le_add ?_ ?_)
    · rw [mul_assoc _ √m, Real.mul_self_sqrt hm0]
      have h4 : A ^ 2 ≤ 4 := by nlinarith
      calc L ^ 2 * A ^ 2 * D * m ≤ L ^ 2 * 4 * D * (Kb / n) := by gcongr
        _ = 4 * L ^ 2 * D * Kb / n := by ring
    · calc Kc / √n * √m ≤ Kc / √n * (√Kb / √n) := by gcongr
        _ = Kc * √Kb / (√n * √n) := by field_simp
        _ = Kc * √Kb / n := by rw [hsn]
  -- the counting coefficient
  have hcoef : |(1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1)) - A ^ 3| ≤ 52 / n := by
    have hrw : (1 / n) ^ 3 * ((M' + 3) * (M' + 2) * (M' + 1)) - A ^ 3 =
        (6 * M' ^ 2 + 11 * M' + 6) / n ^ 3 := by rw [hA]; field_simp; ring
    rw [hrw, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn0]
    nlinarith [mul_nonneg hM' hn0.le, mul_nonneg (sub_nonneg.2 hM'n) hn0.le,
      mul_nonneg (sub_nonneg.2 hM'n) (sub_nonneg.2 hM'n), pow_pos hn0 2, pow_pos hn0 3]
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
    have hB2 : (M' + 3) * (M' + 3) ≤ 4 * n ^ 2 := by
      have := (div_le_iff₀ hn0).1 hα2; nlinarith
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

/-- **The triple-sum expansion of `ν_s((R₁₂ - q) T)` (constraint symmetry).** Let `V` be
measurable and invariant under every permutation of the constraints, and `w` measurable and
bounded. For distinct constraints `k₀, k₁, k₂`, the average `ν_s((R₁₂ - q) T)` of the overlap
times the pair product is `c³` times `M(M-1)(M-2)` copies of the triple term at `(k₀, k₁, k₂)`
plus the `M(M-1)` diagonal terms `k₂ = k₃`. Proof: linearity
(`integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase`), the constraint symmetry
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
  have hD : 0 ≤ D := (abs_nonneg _).trans (hwD 0 0)
  have hS (l : Fin 2) (k : Fin M) := measurable_interpField_replica (R := Fin 2) N M q s l k
  have hR : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      (∑ i, ((((p.2 0).1 i : ℤ) : ℝ)) * ((((p.2 1).1 i : ℤ) : ℝ))) / ((N : ℝ) + 1) - q :=
    Measurable.comp (g := fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
      (∑ i, (((σ 0 i : ℤ) : ℝ)) * (((σ 1 i : ℤ) : ℝ))) / ((N : ℝ) + 1) - q)
      (f := fun p : InterpDisorder N M × (Fin 2 → InterpState N M) => fun l => (p.2 l).1)
      (measurable_of_finite _)
      (measurable_pi_iff.2 fun l => measurable_fst.comp ((measurable_pi_apply l).comp
        measurable_snd))
  have hRb (τ : Fin 2 → InterpState N M) :
      |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q| ≤ 1 + |q| :=
    (abs_sub _ _).trans (add_le_add (abs_interpOverlap_le_one τ) le_rfl)
  -- linearity
  have hlin := integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase
    (μ := interpBase N M) (R := Fin 2) (E := fun ω x => interpEnergy N M V q r s ω x)
    (measurable_interpEnergy_uncurry N M hV q r s) (P := interpDisorderLaw N M)
    (f := fun a b c ω τ =>
      Rq[N, τ, q] *
        (w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
          w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) c)))
    (fun a b c => hR.mul ((hw.comp ((hS 0 a).prodMk (hS 0 b))).mul
      (hw.comp ((hS 1 a).prodMk (hS 1 c)))))
    (C := (1 + |q|) * (D * D)) (fun a b c ω τ => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hRb τ) (mul_le_mul (hwD _ _) (hwD _ _) (abs_nonneg _) hD)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity))
    ((1 / ((N : ℝ) + 1)) ^ 3)
  have hT (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M) :
      Rq[N, τ, q] *
          interpPairProduct N M w q s ω τ =
        (1 / ((N : ℝ) + 1)) ^ 3 * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
          Rq[N, τ, q] *
            (w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
              w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) c)) := by
    have h : interpPairProduct N M w q s ω τ = (1 / ((N : ℝ) + 1)) ^ 3 *
        ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
          w (interpField N M q s ω (τ 0) a) (interpField N M q s ω (τ 0) b) *
            w (interpField N M q s ω (τ 1) a) (interpField N M q s ω (τ 1) c) := rfl
    rw [h, mul_left_comm]
    simp only [Finset.mul_sum]
  refine ((integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun τ =>
    hT ω τ))).trans hlin).trans ?_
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

/-- **(5.105) at rate `K/N` (Exercise 5.5.9).** There is a universal `c₀ ≥ 4` such that for every
symmetric `PairPotentialTwo` there is `K ≥ 0` with
`|ν_s((R₁₂ - q)(T - r))| ≤ K/(N+1)` for every `s ∈ [0, 1]` and every solution `(q, r, γ)` of
(5.46), (5.81), (5.82) at `α = M/(N+1)` with `c₀ α D ≤ 1`, `D ≥ 1`. The book's (5.105) is the
weaker `K/√N`.

Hypotheses, against the book: exactly those of Theorem 5.5.8 (`D ≥ 1`, `αD` small, the fixed
point); `M` is arbitrary.

Proof: for `M ≤ 2`, `|T - r| ≤ 2α³D² ≤ 16D²/(N+1)` and Cauchy-Schwarz
(`abs_integral_interp_overlap_mul_le`) with the extension of (5.83)
(`exists_integral_interpAvg_overlap_sq_le`). For `M = M' + 3`: the expansion
`integral_interp_overlap_mul_pairProduct_eq`, (5.77) for the interpolating system
(`exists_abs_sub_interpPairTripleKernel_le`) with `F = ε¹ε²(R₁₂ - q)` at the density `M'/(N+1)`
and the fixed point `γ'` of `exists_fixedPoint_near`, the Cauchy-Schwarz bounds of the triple
term, of `ν_s(R₁₂ - q)` and of the diagonal terms, and
`abs_overlap_pairProduct_le_div_of_bounds`. -/
theorem exists_abs_integral_interp_overlap_mul_pairProduct_sub_le :
    ∃ c₀ : ℝ, 4 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {N M : ℕ} {α q r : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      |𝔼ᵢ⟨Rq[N, τ, q] *
        (interpPairProduct N M w q s ω τ - r)⟩[N, M, ω, τ; Vc[N, u], q, r, s]| ≤
        K / ((N : ℝ) + 1) := by
  obtain ⟨cB, -, HB⟩ := exists_integral_interpAvg_overlap_sq_le
  obtain ⟨c2, L2, -, -, H2⟩ := exists_abs_sub_interpPairTripleKernel_le
  obtain ⟨cp, hcp0, Hp⟩ := exists_fixedPoint_near
  refine ⟨max (max cB c2) (max cp 4), (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨Kb, hKb, HB'⟩ := HB hu hsymm
  obtain ⟨Kc, hKc, H2'⟩ := H2 hu hsymm 2
  obtain ⟨Cρ, hCρ, Hp'⟩ := Hp hP
  refine ⟨56 * D ^ 2 * √Kb + 4 * L2 ^ 2 * D * Kb + Kc * √Kb + 3 * Cρ * √Kb, by positivity, ?_⟩
  intro N M α q r hαM hc hD1 γ hγm hγ hr hq s hs
  have hα0 : 0 ≤ α := by rw [hαM]; positivity
  have hαD0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hle {c : ℝ} (h : c ≤ max (max cB c2) (max cp 4)) : c * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h hαD0).trans hc
  have hcB := hle ((le_max_left _ _).trans (le_max_left _ _))
  have hc2 := hle ((le_max_right _ _).trans (le_max_left _ _))
  have hcp := hle ((le_max_left _ _).trans (le_max_right _ _))
  have hα2 : α ≤ 2 := le_two_of_mul_mul_le_one
    ((by norm_num : (2 : ℝ) ≤ 4).trans ((le_max_right _ _).trans (le_max_right _ _))) hα0 hD1 hc
  have hn : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hn0 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hα0 (rStar_nonneg _ _)
  have hqI : q ∈ Set.Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have hm := HB' hαM hcB hD1 hγm hγ hr hq hs
  have hm0 : 0 ≤ 𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M, ω, τ; Vc[N, u], q, r, s] :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hsm : √(𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M, ω, τ; Vc[N, u], q, r, s]) ≤ √Kb :=
    Real.sqrt_le_sqrt (hm.trans (div_le_self hKb hn))
  by_cases hM3 : 3 ≤ M
  swap
  · -- at most two constraints: the crude bound
    have hM2 : (M : ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
    have hαc : α ≤ 2 / ((N : ℝ) + 1) := by
      rw [hαM]; exact div_le_div_of_nonneg_right hM2 hn0.le
    have hα3 : α ^ 3 ≤ 8 / ((N : ℝ) + 1) := by
      calc α ^ 3 ≤ (2 / ((N : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ hα0 hαc 3
        _ = 8 / ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) ^ 2 := by ring
        _ ≤ 8 / ((N : ℝ) + 1) * 1 := by
            gcongr; exact pow_le_one₀ (by positivity) (by rw [div_le_one hn0]; exact hn)
        _ = _ := mul_one _
    have hrle : r ≤ α ^ 3 * D ^ 2 := hr ▸ mul_rStar_le hP hα0 hγm hγ
    have hT (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M) :
        |interpPairProduct N M w q s ω τ - r| ≤ 2 * (α ^ 3 * D ^ 2) := by
      have h1 := abs_interpPairProduct_le hP.abs_partial_le N M q s ω τ
      rw [← hαM] at h1
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hr0]
      linarith
    have h := abs_integral_interp_overlap_mul_le (N := N) (M := M) hV.measurable q r s
      (f := fun ω τ => interpPairProduct N M w q s ω τ - r) (by positivity) hT hm
    refine h.trans ?_
    calc 2 * (α ^ 3 * D ^ 2) * √(Kb / ((N : ℝ) + 1)) ≤ 2 * (8 / ((N : ℝ) + 1) * D ^ 2) * √Kb :=
          mul_le_mul (by gcongr) (Real.sqrt_le_sqrt (div_le_self hKb hn)) (by positivity)
            (by positivity)
      _ = 16 * D ^ 2 * √Kb / ((N : ℝ) + 1) := by ring
      _ ≤ _ := by gcongr; nlinarith [Real.sqrt_nonneg Kb, sq_nonneg D, sq_nonneg L2,
          mul_nonneg (mul_nonneg (sq_nonneg L2) hD) hKb, mul_nonneg hKc (Real.sqrt_nonneg Kb),
          mul_nonneg hCρ (Real.sqrt_nonneg Kb), mul_nonneg (sq_nonneg D) (Real.sqrt_nonneg Kb)]
  -- at least three constraints
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 3 := ⟨M - 3, by omega⟩
  obtain ⟨k0, hk0⟩ : ∃ k : Fin (M' + 3), k.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k : Fin (M' + 3), k.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : Fin (M' + 3), k.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have h01 : k0 ≠ k1 := Fin.ne_of_val_ne (by omega)
  have h02 : k0 ≠ k2 := Fin.ne_of_val_ne (by omega)
  have h12 : k1 ≠ k2 := Fin.ne_of_val_ne (by omega)
  have hw := hP.measurable_partial
  have hwD := hP.abs_partial_le
  -- Cauchy-Schwarz bounds by `ν_s((R₁₂ - q)²)^{1/2}`
  have hCS {f : InterpDisorder N (M' + 3) → (Fin 2 → InterpState N (M' + 3)) → ℝ}
      (hf : ∀ ω τ, |f ω τ| ≤ D * D) :=
    abs_integral_interp_overlap_mul_le (N := N) (M := M' + 3) hV.measurable q r s
      (mul_nonneg hD hD) hf le_rfl
  have hww (a b c d : ℝ) : |w a b * w c d| ≤ D * D := by
    rw [abs_mul]; exact mul_le_mul (hwD _ _) (hwD _ _) (abs_nonneg _) hD
  have hx := hCS (f := fun ω τ =>
    w (interpField N (M' + 3) q s ω (τ 0) k0) (interpField N (M' + 3) q s ω (τ 0) k1) *
      w (interpField N (M' + 3) q s ω (τ 1) k0) (interpField N (M' + 3) q s ω (τ 1) k2))
    fun _ _ => hww _ _ _ _
  have he := abs_integral_interp_overlap_mul_le (N := N) (M := M' + 3) hV.measurable q r s
    (f := fun _ _ => 1) zero_le_one (fun _ _ => by rw [abs_one]) le_rfl
  simp only [mul_one, one_mul] at he
  have hS : |∑ a, ∑ b ∈ univ.erase a,
      𝔼ᵢ⟨Rq[N, τ, q] *
        (w (interpField N (M' + 3) q s ω (τ 0) a) (interpField N (M' + 3) q s ω (τ 0) b) *
        w (interpField N (M' + 3) q s ω (τ 1) a) (interpField N (M' + 3) q s ω (τ 1) b))⟩[N,
          M' + 3, ω, τ; Vc[N, u], q, r, s]| ≤
      ((M' : ℝ) + 3) * ((M' : ℝ) + 3) *
        (D * D * √(𝔼ᵢ⟨Rq[N, τ, q] ^ 2⟩[N, M' + 3, ω, τ; Vc[N, u], q, r, s])) := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun a _ =>
      le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun b _ =>
        hCS fun _ _ => hww _ _ _ _) (sum_le_sum_of_subset_of_nonneg (erase_subset a univ)
          fun _ _ _ => by positivity))) ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_ofNat]
    exact le_of_eq (by ring)
  -- the density shift
  have hα' : (M' : ℝ) / ((N : ℝ) + 1) ≤ α := by
    rw [hαM]; gcongr; linarith
  have hcp' : cp * ((M' : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα' hD) hcp0.le).trans hcp
  obtain ⟨γ', hγ'm, hγ', hdiff⟩ := Hp' (β := (M' : ℝ) / ((N : ℝ) + 1)) hα0 (by positivity)
    hcp hcp' hγm hγ
  have hdens : |r - (M' : ℝ) / ((N : ℝ) + 1) * rStar[q, γ']| ≤ Cρ * (3 / ((N : ℝ) + 1)) := by
    have h3 : α - (M' : ℝ) / ((N : ℝ) + 1) = 3 / ((N : ℝ) + 1) := by
      rw [hαM]; push_cast; field_simp; ring
    rw [hr]
    exact hdiff.trans_eq (by rw [h3, abs_of_pos (by positivity)])
  -- (5.77) for `F = ε¹ε²(R₁₂ - q)`
  have hε (u : ℤˣ) := units_cast_sq (R := ℝ) u
  have hε1 (u v : ℤˣ) (R W : ℝ) : ((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * R *
      (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * W) = R * W := by
    linear_combination (R * W * ((v : ℤ) : ℝ) ^ 2) * hε u + (R * W) * hε v
  have hε2 (u v : ℤˣ) (R : ℝ) : ((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) *
      (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * R) = R := by
    linear_combination (R * ((v : ℤ) : ℝ) ^ 2) * hε u + R * hε v
  have hε3 (u v : ℤˣ) (R : ℝ) : (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) * R) ^ 2 = R ^ 2 := by
    linear_combination (R ^ 2 * ((v : ℤ) : ℝ) ^ 2) * hε u + R ^ 2 * hε v
  have hW2 := H2' (ι := Fin 2) (by simp) (k₀ := k0) (k₁ := k1) (k₂ := k2) (a := 0) (b := 1)
    h01 h02 h12 (by decide) (α := (M' : ℝ) / ((N : ℝ) + 1)) (by push_cast; ring)
    (by rw [← hαM]; exact hc2) hD1 (r := r) hqI hs hγ'm hγ'
    (fun σ => ((σ 0 (Fin.last N) : ℤ) : ℝ) * ((σ 1 (Fin.last N) : ℤ) : ℝ) *
      ((∑ i, ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q))
  beta_reduce at hW2
  simp only [hε1, hε2, hε3] at hW2
  -- the triple-sum expansion and the overlap term
  have hexp := integral_interp_overlap_mul_pairProduct_eq (N := N) hV.measurable
    (fun π S => pairFieldEnergy_comp_perm _ u π S) hw hwD q r s h01 h02 h12
  have hRm : Measurable fun p : InterpDisorder N (M' + 3) × (Fin 2 → InterpState N (M' + 3)) =>
      (∑ i, ((((p.2 0).1 i : ℤ) : ℝ)) * ((((p.2 1).1 i : ℤ) : ℝ))) / ((N : ℝ) + 1) - q :=
    Measurable.comp (g := fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
      (∑ i, (((σ 0 i : ℤ) : ℝ)) * (((σ 1 i : ℤ) : ℝ))) / ((N : ℝ) + 1) - q)
      (f := fun p : InterpDisorder N (M' + 3) × (Fin 2 → InterpState N (M' + 3)) =>
        fun l => (p.2 l).1)
      (measurable_of_finite _)
      (measurable_pi_iff.2 fun l => measurable_fst.comp ((measurable_pi_apply l).comp
        measurable_snd))
  have hRb (τ : Fin 2 → InterpState N (M' + 3)) : |Rq[N, τ, q]| ≤ 1 + |q| :=
    (abs_sub _ _).trans (add_le_add (abs_interpOverlap_le_one τ) le_rfl)
  have hsub := integral_integral_pi_tilted_sub (μ := interpBase N (M' + 3)) (R := Fin 2)
    (E := fun ω x => interpEnergy N (M' + 3) (Vc[N, u]) q r s ω x)
    (measurable_interpEnergy_uncurry N (M' + 3) hV.measurable q r s)
    (P := interpDisorderLaw N (M' + 3))
    (F := fun ω τ => Rq[N, τ, q] * interpPairProduct N (M' + 3) w q s ω τ)
    (G := fun ω τ => r * Rq[N, τ, q])
    (hRm.mul (measurable_interpPairProduct_uncurry hw N (M' + 3) q s))
    (measurable_const.mul hRm)
    (MF := (1 + |q|) * ((((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1)) ^ 3 * D ^ 2))
    (MG := |r| * (1 + |q|))
    (fun ω τ => by
      rw [abs_mul]
      exact mul_le_mul (hRb τ) (abs_interpPairProduct_le hwD _ _ q s ω τ) (abs_nonneg _)
        (by positivity))
    (fun ω τ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRb τ) (abs_nonneg _))
  have hZ : 𝔼ᵢ⟨Rq[N, τ, q] * (interpPairProduct N (M' + 3) w q s ω τ - r)⟩[N, M' + 3, ω, τ;
      Vc[N, u], q, r, s] =
      𝔼ᵢ⟨Rq[N, τ, q] * interpPairProduct N (M' + 3) w q s ω τ⟩[N, M' + 3, ω, τ; Vc[N, u], q, r, s] -
        r * 𝔼ᵢ⟨Rq[N, τ, q]⟩[N, M' + 3, ω, τ; Vc[N, u], q, r, s] := by
    refine (integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun τ =>
      ?_))).trans (hsub.trans ?_)
    · ring
    · simp only [integral_const_mul]
  rw [hZ, hexp]
  have hcast : (((M' + 3) * (M' + 3 - 1) * (M' + 3 - 2) : ℕ) : ℝ) =
      ((M' : ℝ) + 3) * ((M' : ℝ) + 2) * ((M' : ℝ) + 1) := by
    rw [show M' + 3 - 1 = M' + 2 by omega, show M' + 3 - 2 = M' + 1 by omega]
    push_cast
    ring
  rw [hcast]
  have hα2' : ((M' : ℝ) + 3) / ((N : ℝ) + 1) ≤ 2 := by
    rw [hαM] at hα2; push_cast at hα2; exact hα2
  exact abs_overlap_pairProduct_le_div_of_bounds hn (Nat.cast_nonneg M') rfl hα2' hD hKb hCρ hm0 hm
    hx he hS hW2 hdens hKc

end SpinGlasses

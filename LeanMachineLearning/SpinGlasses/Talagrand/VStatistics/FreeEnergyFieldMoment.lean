/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyIncrement
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport

/-!
# The second moment of the auxiliary V-statistics field

* `SpinGlasses.isProbabilityMeasure_pi_tilted_pairFieldEnergy`: the Gibbs laws of the auxiliary
  system are probability measures;
* `SpinGlasses.integral_integral_sq_empiricalField_le`: the empirical field has squared error at
  most `8 c D` around a fixed point of the field operator;
* `SpinGlasses.integral_integral_sq_empiricalField_sub_fieldFixedPoint_le`: Talagrand (5.98),
  the case `c = 1 / (N + 1)` with the selected fixed point.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped SpinGlasses.StdGaussianNotation

namespace SpinGlasses

/-- The Gibbs laws of the auxiliary system are probability measures: for a jointly measurable
bounded `u`, the energy `pairFieldEnergy c u` of `θ_k = √q z_k + √(1-q) ξ_k` is bounded. -/
theorem isProbabilityMeasure_pi_tilted_pairFieldEnergy {u : ℝ → ℝ → ℝ} {D : ℝ} {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D) (c q : ℝ) (z : Fin m → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin m => γ).tilted
      fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k) :=
  isProbabilityMeasure_tilted_of_ae_le
    ((measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)).aemeasurable
    (ae_of_all _ fun ξ => (le_abs_self _).trans (by
      simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
        abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin m)) _))

/-- The auxiliary empirical field has squared error at most `8 c D` around any measurable
fixed point of the field operator. The argument applies to a general nonnegative interaction
scale `c` and allows zero constraints. -/
theorem integral_integral_sq_empiricalField_le {M : ℕ} {c D : ℝ} {u : ℝ → ℝ → ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (hsymm : ∀ x y, u x y = u y x) (hc : 0 ≤ c) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * (c * M * D) ≤ 1)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hfix : ∀ y, ψ y = tiltedFieldOperator γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * M) u ψ y) (y : ℝ) :
    let P := Measure.pi fun _ : Fin M => γ
    let θ (z ξ : Fin M → ℝ) (k : Fin M) := √q * z k + √(1 - q) * ξ k
    (∫ z, ∫ ξ, (c * ∑ k, u (θ z ξ k) y - ψ y) ^ 2
      ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P) ≤ 8 * (c * D) := by
  intro P θ
  let w := c * M * D
  let d := c * D
  let T (z ξ : ℝ) := √q * z + √(1 - q) * ξ
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hd : 0 ≤ d := mul_nonneg hc hD
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hψb (x : ℝ) : |ψ x| ≤ w := by
    nth_rw 1 [hfix x]
    exact abs_tiltedFieldOperator_le (by positivity) hu ψ x
  have hsum {n : ℕ} (s : Fin n → ℝ) (x : ℝ) : |c * ∑ k, u (s k) x| ≤ c * n * D := by
    simpa using abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun k _ => hu (s k) x
  by_cases hw0 : w = 0
  · have hzero (z ξ : Fin M → ℝ) : c * ∑ k, u (θ z ξ k) y - ψ y = 0 := by
      apply abs_eq_zero.mp
      have h := (abs_sub _ _).trans (add_le_add (hsum (θ z ξ) y) (hψb y))
      change |_| ≤ w + w at h
      rw [hw0, add_zero] at h
      exact le_antisymm h (abs_nonneg _)
    simp only [hzero, zero_pow (by decide : 2 ≠ 0), integral_zero]
    positivity
  cases M with
  | zero => exfalso; exact hw0 (by simp [w])
  | succ m =>
    let P₀ := Measure.pi fun _ : Fin m => γ
    let e := MeasurableEquiv.finSuccProd ℝ m
    have hmp : MeasurePreserving e P (P₀.prod γ) := measurePreserving_finSuccProd γ m
    let θ₀ (z ξ : Fin m → ℝ) (i : Fin m) := T (z i) (ξ i)
    let F (x : ℝ) (z ξ : Fin m → ℝ) := c * ∑ k, u (θ₀ z ξ k) x - ψ x
    let E₀ (z ξ : Fin m → ℝ) := pairFieldEnergy c u (θ₀ z ξ)
    let W (p t : (Fin m → ℝ) × ℝ) :=
      c * ∑ k, u (θ₀ p.1 t.1 k) (T p.2 t.2)
    let E (p t : (Fin m → ℝ) × ℝ) := E₀ p.1 t.1 + W p t
    let A (x : ℝ) (p t : (Fin m → ℝ) × ℝ) := F x p.1 t.1 + c * u (T p.2 t.2) x
    let a (x : ℝ) := ∫ p, ∫ t, (A x p t) ^ 2 ∂(P₀.prod γ).tilted (E p) ∂P₀.prod γ
    let G (x : ℝ) (z ξ : ℝ) := c * (m + 1 : ℕ) * u (T z ξ) x - ψ x
    have hPfst : Measurable
        (fun p : ((Fin m → ℝ) × ℝ) × ((Fin m → ℝ) × ℝ) => (p.1.1, p.2.1)) :=
      measurable_fst.fst.prodMk measurable_snd.fst
    have hPsnd : Measurable
        (fun p : ((Fin m → ℝ) × ℝ) × ((Fin m → ℝ) × ℝ) => (p.1.2, p.2.2)) :=
      measurable_fst.snd.prodMk measurable_snd.snd
    have hT : Measurable (fun p : ℝ × ℝ => T p.1 p.2) := by dsimp [T]; fun_prop
    have hθ₀ (i : Fin m) :
        Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => θ₀ p.1 p.2 i) :=
      hT.comp (f := fun p : (Fin m → ℝ) × (Fin m → ℝ) => (p.1 i, p.2 i))
        (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    have he₀ : Measurable (Function.uncurry E₀) :=
      (measurable_pairFieldSum hum c univ measurable_pi_apply).comp (measurable_pi_iff.mpr hθ₀)
    have hW : Measurable (Function.uncurry W) := by
      refine (Finset.measurable_sum univ ?_).const_mul c
      intro i _
      exact hum.comp (((hθ₀ i).comp
        hPfst).prodMk
        (hT.comp hPsnd))
    have hFm (x : ℝ) : Measurable (Function.uncurry (F x)) := by
      refine ((Finset.measurable_sum univ fun i _ => ?_).const_mul c).sub_const (ψ x)
      exact hum.comp ((hθ₀ i).prodMk measurable_const)
    have hGm (x : ℝ) : Measurable (Function.uncurry (G x)) :=
      (((hum.comp (hT.prodMk measurable_const))).const_mul _).sub_const _
    have hAm (x : ℝ) : Measurable (Function.uncurry (A x)) :=
      ((hFm x).comp hPfst).add
        ((hum.comp ((hT.comp hPsnd).prodMk
          measurable_const)).const_mul c)
    have hm : c * (m : ℝ) * D ≤ w := by
      dsimp [w]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ m) hc) hD
    have hFb (x z ξ) : |F x z ξ| ≤ 2 * w :=
      (abs_sub _ _).trans ((add_le_add ((hsum _ _).trans hm) (hψb x)).trans_eq (by ring))
    have hWb (p t) : |W p t| ≤ w := (hsum _ _).trans hm
    have hGb (x z ξ) : |G x z ξ| ≤ 2 * w := by
      have h : |(c * (m + 1 : ℕ)) * u (T z ξ) x| ≤ w := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ c * (m + 1 : ℕ) by positivity)]
        exact mul_le_mul_of_nonneg_left (hu _ _) (by positivity)
      exact (abs_sub _ _).trans ((add_le_add h (hψb x)).trans_eq (by ring))
    have hE₀b (z ξ) : E₀ z ξ ≤ |c| / 2 * (m : ℝ) ^ 2 * D := by
      apply (le_abs_self _).trans
      simpa only [E₀, pairFieldEnergy_def, card_univ, Fintype.card_fin] using
        abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin m)) (θ₀ z ξ)
    have hEm₀ := he₀.comp hPfst
    have hEm := hEm₀.add hW
    change Measurable (Function.uncurry E) at hEm
    have hEsplit (z ξ : Fin (m + 1) → ℝ) : pairFieldEnergy c u (θ z ξ) = E (e z) (e ξ) := by
      rw [pairFieldEnergy_eq_init_add c hsymm]
      simp [θ, E, E₀, W, e, θ₀, T, Fin.init_def]
    have hAsplit (x : ℝ) (z ξ : Fin (m + 1) → ℝ) :
        c * ∑ k, u (θ z ξ k) x - ψ x = A x (e z) (e ξ) := by
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [A, F, e, θ₀, T, θ, MeasurableEquiv.finSuccProd_apply]
      exact add_sub_right_comm _ _ _
    have hAsplit' (x : ℝ) (z ξ : Fin (m + 1) → ℝ) :
        c * ∑ k ∈ univ.erase (Fin.last m), u (θ z ξ k) x - ψ x = F x (e z).1 (e ξ).1 := by
      simp only [sum_erase_eq_sub (mem_univ (Fin.last m)), Fin.sum_univ_castSucc,
        add_sub_cancel_right]
      simp [F, e, θ₀, T, θ]
    have hAeq (x : ℝ) :
        (∫ z, ∫ ξ, (c * ∑ k, u (θ z ξ k) x - ψ x) ^ 2
          ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P) = a x := by
      simp_rw [hAsplit, hEsplit]
      exact integral_integral_tilted_comp_of_map_eq hmp.measurable hmp.measurable hmp.map_eq
        hmp.map_eq (h := fun p t => (A x p t) ^ 2) («γ» := E) ((hAm x).pow_const 2) hEm
    have hAS (x p t) : |A x p t| ≤ 2 * w := by
      obtain ⟨z, rfl⟩ := e.surjective p
      obtain ⟨ξ, rfl⟩ := e.surjective t
      rw [← hAsplit]
      exact (abs_sub _ _).trans ((add_le_add (hsum _ _) (hψb x)).trans_eq (by ring))
    let B (z ξ : ℝ) := ψ (T z ξ)
    have hBm : Measurable (Function.uncurry B) := hψ.comp hT
    have hGzero (x : ℝ) : ∫ z, ∫ ξ, G x z ξ ∂(gaussianReal 0 1).tilted (B z) ∂γ = 0 := by
      have hx := integral_integral_sub_tiltedFieldOperator_eq_zero (μ := γ) (ν := γ) hT hψ
        (fun t => (le_abs_self _).trans (hψb t)) (c * (m + 1 : ℕ)) x (fun t => hu t x)
        (hum.comp (measurable_id.prodMk measurable_const))
      rw [← hfix x] at hx
      exact hx
    have hcav' (x : ℝ) :
        a x ≤ (∫ p, ∫ t, G x p.2 t.2 * F x p.1 t.1
          ∂(P₀.prod γ).tilted (E p) ∂P₀.prod γ) + 2 * w * d := by
      have hcav := sq_empiricalField_le_auxiliary_cavity_term (M := m + 1)
        hum hu hc q x (hψb x) (Fin.last m)
      dsimp only at hcav
      rw [← hAeq]
      refine hcav.trans_eq ?_
      congr 1
      change (∫ z, ∫ ξ, (c * (m + 1 : ℕ) * u (θ z ξ (Fin.last m)) x - ψ x) *
        (c * ∑ k ∈ univ.erase (Fin.last m), u (θ z ξ k) x - ψ x)
        ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P) = _
      have hfresh (z ξ : Fin (m + 1) → ℝ) :
          c * (m + 1 : ℕ) * u (θ z ξ (Fin.last m)) x - ψ x = G x (e z).2 (e ξ).2 := by
        simp [G, e, T, θ]
      simp_rw [hAsplit', hEsplit, hfresh]
      -- elaborated before it is unified with the goal, which is much cheaper
      have hGF := ((hGm x).comp hPsnd).mul ((hFm x).comp hPfst)
      exact integral_integral_tilted_comp_of_map_eq hmp.measurable hmp.measurable hmp.map_eq
        hmp.map_eq (h := fun p t => G x p.2 t.2 * F x p.1 t.1) («γ» := E) hGF hEm
    have hdiff (x : ℝ) (p t : (Fin m → ℝ) × ℝ) : |F x p.1 t.1 - A x p t| ≤ d := by
      change |F x p.1 t.1 - (F x p.1 t.1 + c * u (T p.2 t.2) x)| ≤ d
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hu _ _) hc
    rw [hAeq]
    exact integral_integral_tilted_sq_le_of_centered_prod (μ := P₀) (P := P₀) (ρ := γ) (ν := γ)
      he₀ hW hBm hFm hAm hGm (lt_of_le_of_ne hw (Ne.symm hw0)) hd hsmall hE₀b
      hWb (fun z ξ => hψb (T z ξ)) hFb hAS hGb hdiff hGzero T (fun _ _ _ _ => rfl) y hcav'

/-- **Talagrand (5.98).** The selected field has squared error at most `8 D/(N+1)`
in the auxiliary Gibbs law, uniformly in the evaluation point and in the mixing parameter. -/
theorem integral_integral_sq_empiricalField_sub_fieldFixedPoint_le {N M : ℕ} {D : ℝ}
    {u : ℝ → ℝ → ℝ} (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * ((M : ℝ) / ((N : ℝ) + 1)) * D ≤ 1) (y : ℝ) :
    let c := 1 / ((N : ℝ) + 1)
    let P := Measure.pi fun _ : Fin M => γ
    let θ (z ξ : Fin M → ℝ) (k : Fin M) := √q * z k + √(1 - q) * ξ k
    (∫ z, ∫ ξ, (c * ∑ k, u (θ z ξ k) y - fieldFixedPoint u (c * M) q y) ^ 2
      ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P) ≤ 8 * (c * D) := by
  intro c P θ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmass : c * (M : ℝ) = M / ((N : ℝ) + 1) := by simp [c, div_eq_mul_inv, mul_comm]
  have hsmall' : 4 * Real.exp 4 * (c * M) * D ≤ 1 := by rwa [hmass]
  obtain ⟨hψ, -, hfix⟩ := fieldFixedPoint_spec hu
    (fun x => hum.comp (measurable_id.prodMk measurable_const)) huc (by positivity) hsmall' q
  apply integral_integral_sq_empiricalField_le hum hu hsymm hc q _ hψ hfix y
  rwa [← mul_assoc]

end SpinGlasses

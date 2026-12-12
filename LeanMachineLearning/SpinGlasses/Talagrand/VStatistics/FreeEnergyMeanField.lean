/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFieldSecondOrder

/-!
# The exact mean field of the auxiliary V-statistics system (Exercise 5.5.9)

Talagrand, *Spin Glasses* Vol. I, Section 5.5. The repository's `N + 1` is the book's `N` and
`c = 1 / (N + 1)`; the statements below hold for any interaction scale `c ≥ 0`.

For `m` constraints, `θ_k = √q z_k + √(1-q) ξ_k` and the Gibbs average `⟨·⟩_m` of
`c ∑_{k<l} u(θ_k, θ_l)` over `ξ`, the **exact mean field** is
`meanField[c, u, q, m] y = E⟨c ∑_k u(θ_k, y)⟩_m`. It differs from the fixed point
`γ_{cm, q}` of Lemma 5.4.2 by `O(c)`, not only `O(√c)`:

* `SpinGlasses.integral_integral_sq_sub_meanField_le`: the empirical field fluctuates around the
  mean field with second moment at most `8 c D` (from (5.98): a variance is at most any second
  moment);
* `SpinGlasses.abs_meanField_succ_sub_tiltedFieldOperator_le`: one cavity step,
  `|g_{m+1} - U_{c(m+1)}(g_m)| ≤ 6 c D` (second-order cavity expansion,
  `abs_integral_integral_integral_tilted_prod_sub_le`);
* `SpinGlasses.abs_meanField_sub_fieldFixedPoint_le`: `|g_m - γ_{cm, q}| ≤ 14 c D` for every
  `m` with `4 e⁴ c m D ≤ 1` (contraction of `U` and Lipschitz dependence of its fixed point on
  the density).

These are the first-moment estimates behind the rate `K/N` in (5.100) and (5.91)
(Exercise 5.5.9).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

namespace FreeEnergyNotation

/-- The exact mean field `g_m(y) = E⟨c ∑_k u(θ_k, y)⟩_m` of the auxiliary system with `m`
constraints, `θ_k = √q z_k + √(1-q) ξ_k`, as a function of `y`. -/
scoped macro "meanField[" c:term ", " u:term ", " q:term ", " m:term "]" : term =>
  `(fun y : ℝ => 𝔼ξ⟨$c * ∑ k, $u (√$q * z k + √(1 - $q) * ξ k) y⟩[z, ξ : Fin $m;
    pairFieldEnergy $c $u, $q])

end FreeEnergyNotation

variable {u : ℝ → ℝ → ℝ} {D c : ℝ}

/-- The Gibbs laws of the auxiliary system are probability measures. -/
theorem isProbabilityMeasure_pi_tilted_pairFieldEnergy {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D) (c q : ℝ) (z : Fin m → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin m => γ).tilted
      fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k) :=
  isProbabilityMeasure_tilted_of_ae_le
    ((measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)).aemeasurable
    (ae_of_all _ fun ξ => (le_abs_self _).trans (by
      simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
        abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin m)) _))

/-- The Gibbs average of the empirical field `c ∑_k u(θ_k, y)` at a point `y` is jointly
measurable in the disorder and `y`. -/
theorem measurable_integral_pi_tilted_empiricalField {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (c q : ℝ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => ∫ ξ, c * ∑ k, u (√q * p.1 k + √(1 - q) * ξ k) p.2
      ∂((Measure.pi fun _ : Fin m => γ).tilted
        fun ξ => pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * ξ k) := by
  have he : Measurable fun p : ((Fin m → ℝ) × ℝ) × (Fin m → ℝ) =>
      pairFieldEnergy c u fun k => √q * p.1.1 k + √(1 - q) * p.2 k :=
    (measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)
  have hY : Measurable fun p : ((Fin m → ℝ) × ℝ) × (Fin m → ℝ) =>
      c * ∑ k, u (√q * p.1.1 k + √(1 - q) * p.2 k) p.1.2 :=
    (Finset.measurable_sum univ fun k _ => hum.comp
      (Measurable.prodMk (by fun_prop) (by fun_prop))).const_mul c
  exact measurable_integral_tilted_dep (μ := Measure.pi fun _ : Fin m => γ)
    (e := fun (p : (Fin m → ℝ) × ℝ) (ξ : Fin m → ℝ) =>
      pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * ξ k)
    (Y := fun (p : (Fin m → ℝ) × ℝ) (ξ : Fin m → ℝ) =>
      c * ∑ k, u (√q * p.1 k + √(1 - q) * ξ k) p.2) he hY

/-- The mean field is measurable and bounded by `c m D`. -/
theorem measurable_meanField_and_abs_le {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (hc : 0 ≤ c) (q : ℝ) :
    Measurable meanField[c, u, q, m] ∧ ∀ y, |meanField[c, u, q, m] y| ≤ c * m * D := by
  refine ⟨(measurable_integral_pi_tilted_empiricalField hum c q).stronglyMeasurable
    |>.integral_prod_left'.measurable, fun y => ?_⟩
  refine abs_integral_le_of_forall_abs_le _ fun z => ?_
  have := isProbabilityMeasure_pi_tilted_pairFieldEnergy (m := m) hum hu c q z
  refine abs_integral_le_of_forall_abs_le _ fun ξ => ?_
  simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc (univ : Finset (Fin m)) _
      fun k _ => hu _ y

/-- **Fluctuation of the empirical field around the mean field.** Under `4 e⁴ c m D ≤ 1`, the
empirical field `c ∑_k u(θ_k, x)` has Gibbs second moment at most `8 c D` around the exact mean
field `g_m(x)`, at every point `x`. Proof: a variance is at most the second moment around the
fixed point `γ_{cm, q}`, which is (5.98). -/
theorem integral_integral_sq_sub_meanField_le {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x)
    (hc : 0 ≤ c) (q : ℝ) (hsmall : 4 * Real.exp 4 * (c * m * D) ≤ 1) (x : ℝ) :
    𝔼ξ⟨(c * ∑ k, u (√q * z k + √(1 - q) * ξ k) x - meanField[c, u, q, m] x) ^ 2⟩[z, ξ : Fin m;
      pairFieldEnergy c u, q] ≤ 8 * (c * D) := by
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hψ, -, hfix⟩ := fieldFixedPoint_spec hu hum' huc (by positivity)
    (by rwa [← mul_assoc] at hsmall) q (α := c * m)
  have h98 := integral_integral_sq_empiricalField_le hum hu hsymm hc q hsmall hψ hfix x
  have hE : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * p.2 k :=
    (measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)
  let κ : Kernel (Fin m → ℝ) (Fin m → ℝ) :=
    ⟨fun z => (Measure.pi fun _ : Fin m => γ).tilted
      fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k,
      Measure.measurable_tilted _ hE⟩
  have : IsMarkovKernel κ := ⟨fun z => isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu c q z⟩
  refine (integral_integral_sq_sub_le_of_integral_integral_eq (κ := κ)
    (X := fun z ξ => c * ∑ k, u (√q * z k + √(1 - q) * ξ k) x) ?_ (C := c * m * D) ?_ rfl
    (fieldFixedPoint u (c * m) q x)).trans h98
  · exact (Finset.measurable_sum univ fun k _ => hum.comp
      (Measurable.prodMk (by fun_prop) measurable_const)).const_mul c
  · intro z ξ
    simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc (univ : Finset (Fin m)) _
      fun k _ => hu _ x

/-- **One cavity step for the mean field.** Under `4 e⁴ c (m+1) D ≤ 1`, the mean field with
`m + 1` constraints is the field operator `U_{c(m+1)}` of (5.46) applied to the mean field with
`m` constraints, up to `6 c D`. Proof: by exchangeability `g_{m+1}(y) = c(m+1) E⟨u(θ_{m+1}, y)⟩`;
splitting off the last constraint, its Gibbs law is the old Gibbs law times the fresh coordinate,
tilted by the fresh field `c ∑_{k ≤ m} u(θ_k, θ_{m+1})`, whose mean is `g_m(θ_{m+1})`; the
second-order cavity estimate `abs_integral_integral_integral_tilted_prod_sub_le` with the
fluctuation bound `integral_integral_sq_sub_meanField_le` gives the error. -/
theorem abs_meanField_succ_sub_tiltedFieldOperator_le {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x) (hc : 0 ≤ c) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * (c * (m + 1 : ℕ) * D) ≤ 1) (y : ℝ) :
    |meanField[c, u, q, m + 1] y - tiltedFieldOperator γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * (m + 1 : ℕ)) u
      meanField[c, u, q, m] y| ≤ 6 * (c * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  let T (z ξ : ℝ) := √q * z + √(1 - q) * ξ
  have hT : Measurable fun p : ℝ × ℝ => T p.1 p.2 := by fun_prop
  let P := Measure.pi fun _ : Fin (m + 1) => γ
  let P₀ := Measure.pi fun _ : Fin m => γ
  let θ (z ξ : Fin (m + 1) → ℝ) (k : Fin (m + 1)) := √q * z k + √(1 - q) * ξ k
  let θ₀ (z ξ : Fin m → ℝ) (i : Fin m) := T (z i) (ξ i)
  let E₀ (z ξ : Fin m → ℝ) := pairFieldEnergy c u (θ₀ z ξ)
  let F (ω a : Fin m → ℝ) (z ξ : ℝ) := c * ∑ i, u (θ₀ ω a i) (T z ξ)
  let E (p t : (Fin m → ℝ) × ℝ) := E₀ p.1 t.1 + F p.1 t.1 p.2 t.2
  have hm1 : c * m * D ≤ c * (m + 1 : ℕ) * D := by gcongr; exact_mod_cast Nat.le_succ m
  have h4 : (1 : ℝ) ≤ 4 * Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hmD : c * (m + 1 : ℕ) * D ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) h4).trans hsmall
  -- measurability
  have hθ₀ (i : Fin m) : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => θ₀ p.1 p.2 i :=
    hT.comp (f := fun p : (Fin m → ℝ) × (Fin m → ℝ) => (p.1 i, p.2 i))
      ((measurable_pi_apply i).comp measurable_fst |>.prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hE₀ : Measurable (Function.uncurry E₀) :=
    (measurable_pairFieldSum hum c univ measurable_pi_apply).comp (measurable_pi_iff.mpr hθ₀)
  have hF : Measurable fun p : (((Fin m → ℝ) × (Fin m → ℝ)) × ℝ) × ℝ =>
      F p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    refine (Finset.measurable_sum univ fun i _ => ?_).const_mul c
    exact hum.comp (((hθ₀ i).comp measurable_fst.fst).prodMk
      (hT.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hFb (ω a : Fin m → ℝ) (z ξ : ℝ) : |F ω a z ξ| ≤ 1 := by
    have h : |F ω a z ξ| ≤ c * m * D := by
      have := Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun i _ =>
        hu (θ₀ ω a i) (T z ξ)
      rwa [card_univ, Fintype.card_fin] at this
    exact h.trans (hm1.trans hmD)
  have hE₀b (z ξ : Fin m → ℝ) : E₀ z ξ ≤ |c| / 2 * (m : ℝ) ^ 2 * D :=
    (le_abs_self _).trans (by simpa only [E₀, pairFieldEnergy_def, card_univ,
      Fintype.card_fin] using abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin m)) (θ₀ z ξ))
  -- the old Gibbs laws as a kernel
  let κ : Kernel (Fin m → ℝ) (Fin m → ℝ) := ⟨fun z => P₀.tilted (E₀ z), P₀.measurable_tilted hE₀⟩
  have : IsMarkovKernel κ := ⟨fun z => isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu c q z⟩
  -- (a) exchangeability of the constraints
  have hexch : meanField[c, u, q, m + 1] y = c * (m + 1 : ℕ) *
      ∫ z, ∫ ξ, u (θ z ξ (Fin.last m)) y
        ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P := by
    have h := integral_integral_pi_tilted_sum_eq_card_mul γ γ
      (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by fun_prop)
      (V := pairFieldEnergy c u) (measurable_pairFieldSum hum c univ measurable_pi_apply)
      (K := univ) (mem_univ (Fin.last m)) (fun π _ s => pairFieldEnergy_comp_perm c u π s)
      (f := (u · y)) (hum.comp (measurable_id.prodMk measurable_const)) (fun t => hu t y)
    simp only [card_univ, Fintype.card_fin] at h
    change ∫ z, ∫ ξ, c * ∑ k, u (θ z ξ k) y
      ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P = _
    simp_rw [integral_const_mul]
    rw [h, mul_assoc]
  -- (b) splitting off the last constraint
  let e := MeasurableEquiv.finSuccProd ℝ m
  have hmp : MeasurePreserving e P (P₀.prod γ) := measurePreserving_finSuccProd γ m
  have hEsplit (z ξ : Fin (m + 1) → ℝ) : pairFieldEnergy c u (θ z ξ) = E (e z) (e ξ) := by
    rw [pairFieldEnergy_eq_init_add c hsymm]
    simp [θ, E, E₀, F, e, θ₀, T, Fin.init_def]
  have hlast (z ξ : Fin (m + 1) → ℝ) : u (θ z ξ (Fin.last m)) y = u (T (e z).2 (e ξ).2) y := by
    simp [θ, e, T]
  have hEm : Measurable (Function.uncurry E) :=
    (hE₀.comp (measurable_fst.fst.prodMk measurable_snd.fst)).add (hF.comp
      ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_fst.snd |>.prodMk
        measurable_snd.snd))
  have hsplit : ∫ z, ∫ ξ, u (θ z ξ (Fin.last m)) y
        ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P =
      ∫ p, ∫ t, u (T p.2 t.2) y ∂((P₀.prod γ).tilted (E p)) ∂(P₀.prod γ) := by
    simp_rw [hlast, hEsplit]
    exact integral_integral_tilted_comp_of_map_eq hmp.measurable hmp.measurable hmp.map_eq
      hmp.map_eq (h := fun p t => u (T p.2 t.2) y) («γ» := E)
      (hum.comp ((hT.comp (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
        measurable_const)) hEm
  -- (c), (d) the joint law of the old configuration and the fresh coordinate
  have htilt (p : (Fin m → ℝ) × ℝ) : (P₀.prod γ).tilted (E p) =
      ((κ p.1).prod γ).tilted fun x => F p.1 x.1 p.2 x.2 := by
    have h1 : (κ p.1).prod γ = (P₀.prod γ).tilted fun x => E₀ p.1 x.1 := by
      have := Measure.tilted_prod_tilted (μ := P₀) (ν := γ) (f := E₀ p.1) (g := fun _ => 0)
      rw [show κ p.1 = P₀.tilted (E₀ p.1) from rfl]
      simpa only [tilted_const, add_zero] using this
    have hi : Integrable (fun x : (Fin m → ℝ) × ℝ => Real.exp (E₀ p.1 x.1)) (P₀.prod γ) :=
      integrable_exp_of_ae_le ((hE₀.comp (measurable_const.prodMk measurable_id)).comp
        measurable_fst).aemeasurable (ae_of_all _ fun x => hE₀b _ _)
    rw [h1, tilted_tilted hi]
    rfl
  have hprod : ∫ p, ∫ t, u (T p.2 t.2) y ∂((P₀.prod γ).tilted (E p)) ∂(P₀.prod γ) =
      ∫ ω, ∫ z, ∫ x, u (T z x.2) y ∂(((κ ω).prod γ).tilted fun x => F ω x.1 z x.2) ∂γ ∂P₀ := by
    rw [integral_prod]
    · simp_rw [htilt]
    · refine Integrable.of_bound (measurable_integral_tilted_dep hEm
        (hum.comp ((hT.comp (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
          measurable_const))).aestronglyMeasurable D (ae_of_all _ fun p => ?_)
      have : IsProbabilityMeasure ((P₀.prod γ).tilted (E p)) :=
        isProbabilityMeasure_tilted_of_ae_le
          (hEm.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (ae_of_all _ fun t => add_le_add (hE₀b _ _) (le_of_abs_le (hFb _ _ _ _)))
      exact abs_integral_le_of_forall_abs_le _ fun t => hu _ y
  -- (e) the second-order cavity estimate
  have hcav := abs_integral_integral_integral_tilted_prod_sub_le (κ := κ) (P := P₀) (ρ := γ)
    (ν := γ) (F := F) hF hFb (G := fun z ξ => meanField[c, u, q, m] (T z ξ))
    (fun z ξ => rfl) (S := 8 * (c * D)) (fun z ξ =>
      integral_integral_sq_sub_meanField_le hum hu huc hsymm hc q
        (by nlinarith [Real.exp_pos 4]) (T z ξ))
    (f := fun z ξ => u (T z ξ) y) (hum.comp (hT.prodMk measurable_const)) (fun z ξ => hu _ y)
  -- (f) assembly
  rw [hexch, hsplit, hprod, tiltedFieldOperator_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hcav (by positivity)).trans ?_
  have : c * (m + 1 : ℕ) * (3 * Real.exp (4 * 1) * D * (8 * (c * D))) =
      6 * (c * D) * (4 * Real.exp 4 * (c * (m + 1 : ℕ) * D)) := by ring_nf
  rw [this]
  exact mul_le_of_le_one_right (by positivity) hsmall

/-- **The mean field is `O(c)`-close to the fixed point of (5.46).** If `4 e⁴ c M D ≤ 1`, then for
every `m ≤ M` the exact mean field `g_m(y) = E⟨c ∑_k u(θ_k, y)⟩_m` satisfies
`|g_m(y) - γ_{cm, q}(y)| ≤ 14 c D`. Proof by induction on `m`: `g_0 = 0 = γ_{0, q}`; a cavity step
(`abs_meanField_succ_sub_tiltedFieldOperator_le`) costs `6 c D`, the operator `U_{c(m+1)}`
halves distances (`abs_tiltedFieldOperator_sub_le_half`) and the fixed point moves by `2 c D`
when the density moves by `c` (`abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density`):
`e_{m+1} ≤ 6 c D + (e_m + 2 c D) / 2`. -/
theorem abs_meanField_sub_fieldFixedPoint_le {M : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x)
    (hc : 0 ≤ c) (q : ℝ) (hsmall : 4 * Real.exp 4 * (c * M * D) ≤ 1) :
    ∀ m ≤ M, ∀ y, |meanField[c, u, q, m] y - fieldFixedPoint u (c * m) q y| ≤ 14 * (c * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have h4 : (1 : ℝ) ≤ 4 * Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsm (m : ℕ) (hm : m ≤ M) : 4 * Real.exp 4 * (c * m) * D ≤ 1 := by
    rw [mul_assoc]
    refine le_trans ?_ hsmall
    gcongr
  intro m
  induction m with
  | zero =>
    intro _ y
    obtain ⟨-, -, hfix⟩ := fieldFixedPoint_spec hu hum' huc (by simp) (by simp) q
      (α := c * (0 : ℕ))
    rw [hfix y, tiltedFieldOperator_def]
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty,
      integral_zero, sub_self, abs_zero]
    positivity
  | succ m ih =>
    intro hm y
    have hmM : m ≤ M := (Nat.le_succ m).trans hm
    obtain ⟨hγ₀m, hγ₀1, hγ₀⟩ := fieldFixedPoint_spec hu hum' huc (by positivity) (hsm m hmM) q
    obtain ⟨hγ₁m, hγ₁1, hγ₁⟩ := fieldFixedPoint_spec hu hum' huc (by positivity) (hsm _ hm) q
    obtain ⟨hgm, hgb⟩ := measurable_meanField_and_abs_le (m := m) hum hu hc q
    have hg1 (t : ℝ) : |meanField[c, u, q, m] t| ≤ 1 :=
      (hgb t).trans ((le_mul_of_one_le_left (by positivity) h4).trans
        (by rw [← mul_assoc]; exact hsm m hmM))
    have hcav := abs_meanField_succ_sub_tiltedFieldOperator_le hum hu huc hsymm hc q
      (by rw [← mul_assoc]; exact hsm _ hm) y
    have hdist (t : ℝ) : |meanField[c, u, q, m] t - fieldFixedPoint u (c * (m + 1 : ℕ)) q t| ≤
        16 * (c * D) := by
      have hmove := abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density (μ := γ)
        (ν := γ) hθ hu hum' (by positivity) (hsm m hmM) hγ₀m hγ₁m hγ₀1 hγ₁1 hγ₀ hγ₁ t
      have hstep : |c * ((m + 1 : ℕ) : ℝ) - c * m| = c := by
        push_cast; rw [mul_add, mul_one, add_sub_cancel_left, abs_of_nonneg hc]
      rw [hstep] at hmove
      calc _ ≤ |meanField[c, u, q, m] t - fieldFixedPoint u (c * m) q t| +
            |fieldFixedPoint u (c * m) q t - fieldFixedPoint u (c * (m + 1 : ℕ)) q t| :=
            abs_sub_le _ _ _
        _ ≤ 14 * (c * D) + 2 * (c * D) := add_le_add (ih hmM t) hmove
        _ = 16 * (c * D) := by ring
    have hhalf := abs_tiltedFieldOperator_sub_le_half (μ := γ) (ν := γ) hθ hu hum'
      (by positivity) (hsm _ hm) hgm hγ₁m hg1 hγ₁1 hdist y
    rw [← hγ₁ y] at hhalf
    calc _ ≤ |meanField[c, u, q, m + 1] y - tiltedFieldOperator γ γ
            (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * (m + 1 : ℕ)) u
            meanField[c, u, q, m] y| + |tiltedFieldOperator γ γ
            (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * (m + 1 : ℕ)) u
            meanField[c, u, q, m] y - fieldFixedPoint u (c * (m + 1 : ℕ)) q y| := abs_sub_le _ _ _
      _ ≤ 6 * (c * D) + 16 * (c * D) / 2 := add_le_add hcav hhalf
      _ = 14 * (c * D) := by ring

end SpinGlasses

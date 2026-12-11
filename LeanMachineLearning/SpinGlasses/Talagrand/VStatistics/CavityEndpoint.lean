/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityFieldObservable
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosBracket
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound

/-!
# The first interpolation of Theorem 5.4.3: from the smart path to the decoupled endpoint

Talagrand, Section 5.4, (5.54)--(5.57). For the energy `V_K` of the active constraints `K`, a
constraint `k₀ ∈ K` and the field observable `Φ(Y) = (α u(Y_{k₀}, y) - γ(y)) A_*(Y)` of
`CavityFieldObservable`, the function `ψ(s) = ν_{t,s}(Φ)` of the angle `s` of the second
interpolation (5.31) with `J = {k₀}` starts at the smart-path average `E⟨Φ⟩_{t,~}` and ends at the
decoupled endpoint, where the field of `k₀` is `√q z_{k₀} + √(1 - q) ξ̂_{k₀}`. The bound (5.37) for
field observables, Lemma 5.3.3 and the integral of `|sin s cos s|` over `[0, π/2]` bound the
difference.

* `SpinGlasses.integral_integral_pi_tilted_cavityFieldEnergy_zero_eq`: (5.34) for an observable of
  the disorder and the smart-path states;
* `SpinGlasses.integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul_smartPath`: Lemma 5.3.3 for
  any field energy, for such observables;
* `SpinGlasses.exists_abs_sub_cavity_endpoint_le`: the bound of the difference (5.54)--(5.57).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

variable {N M : ℕ}

/-- **(5.34) for observables of the disorder and the states.** At `s = 0` the new coordinates do
not enter the energy, so an observable `F(ω, σ)` of the disorder and the smart-path states of the
replicas has the same average under the interpolating system as under the smart-path Gibbs law. -/
theorem integral_integral_pi_tilted_cavityFieldEnergy_zero_eq {R : Type*} [Fintype R]
    (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q : ℝ)
    {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    (F : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ) :
    ∫ p, ∫ σ : R → SmartPathState N M × (Fin M → ℝ), F p.1 (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q 0 p.1 p.2))
      ∂(P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
    ∫ ω, ∫ a, F ω a ∂(Measure.pi fun _ : R =>
      (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂P := by
  simp only [integral_pi_tilted_cavityFieldEnergy_zero (R := R) V J t q _ _ (F _)]
  exact integral_prod_fun_fst_of_isProbabilityMeasure P
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (fun ω => ∫ a, F ω a ∂(Measure.pi fun _ : R =>
      (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)))

/-- **Lemma 5.3.3 for a general field energy and an observable of the disorder and the states.**
If `V` changes by at most `δ` when the fields of the removed constraints change, then for a bounded
nonnegative observable `F(ω, σ)` of the disorder and the smart-path states of `n` replicas the
average under the interpolating system at every angle `s` is at most `exp (2 n δ)` times its
smart-path average. -/
theorem integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul_smartPath {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) {J : Finset (Fin M)}
    {δ : ℝ} (hV : ∀ S S' : Fin M → ℝ, (∀ k ∉ J, S k = S' k) → |V S - V S'| ≤ δ) (t q s : ℝ)
    {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    {F : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ}
    (hF : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => F p.1 p.2)
    {K : ℝ} (hF0 : ∀ ω a, 0 ≤ F ω a) (hFb : ∀ ω a, F ω a ≤ K) :
    ∫ p, ∫ σ : R → SmartPathState N M × (Fin M → ℝ), F p.1 (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
      ∂(P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤
    Real.exp (2 * Fintype.card R * δ) * ∫ ω, ∫ a, F ω a ∂(Measure.pi fun _ : R =>
      (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂P := by
  rw [← integral_integral_pi_tilted_cavityFieldEnergy_zero_eq V J t q (P := P) F]
  exact integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul hVm hB hV t q s
    (P := P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (G := fun p σ => F p.1 (fun r => (σ r).1))
    (hF.comp (f := fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => (p.1.1, fun r => (p.2 r).1)) (by fun_prop))
    (fun _ _ => hF0 _ _) (fun _ _ => hFb _ _)


/-- **(5.54)--(5.57), the first interpolation in the proof of Theorem 5.4.3.** With `J = {k₀}` and
`Φ(σ, Y) = (α u(Y_{k₀}, y) - γ(y)) A_*(Y)`, `A_*(Y) = c ∑_{k ∈ K \ {k₀}} u(Y_k, y) - γ(y)`, the
function `ψ(s) = ν_{t,s}(Φ)` of the angle `s` starts at the smart-path average
`ψ(0) = E⟨(α u(S_{k₀}, y) - γ(y)) A_*(y)⟩_{t,~}` (5.34) and, by (5.37) with `n = 1`, `p₁ = p₂ = 2`
and Lemma 5.3.3 (`δ = 2 α D`), satisfies
`|ψ'(s)| ≤ L α D |sin s cos s| (E⟨A_*²⟩^{1/2} E⟨(R₁₂ - q)²⟩^{1/2} + c (2 α D))`, all averages in
`ν_{t,~}`. Integrating over `[0, π/2]` bounds `|ψ(0) - ψ(π/2)|`, where `ψ(π/2)` is the decoupled
endpoint, in which the field of `k₀` is `θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}`. The constant `C` is
universal. Book hypotheses used: the standard Gaussian coordinates of the row `k₀` and `αD ≤ 1`
(`E⟨|A_*|⟩ ≤ 2 α D` replaces the book's first-moment term); the symmetry of `u` is not needed. -/
theorem exists_abs_sub_cavity_endpoint_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      ∀ {K : Finset (Fin M)} {k₀ : Fin M}, k₀ ∈ K → ∀ {Pold : Measure (Fin M → Fin N → ℝ)}
      [IsProbabilityMeasure Pold],
      (∀ i, IsStdGaussianCoord Pold (fun g => g k₀ i)
        (fun g τ => update g k₀ (update (g k₀) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0)
      {c α : ℝ}, c = 1 / ((N : ℝ) + 1) → α = c * K.card → α * D ≤ 1 →
      ∀ {γ : ℝ → ℝ}, (∀ y, |γ y| ≤ α * D) → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ y : ℝ,
      |(∫ ω, ∫ x, (α * u (smartPathField t ω x k₀) y - γ y) *
          (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y - γ y)
          ∂((smartPathBase N M).tilted (smartPathFieldEnergy
            (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) t ω))
          ∂(smartPathDisorder Pold v)) -
        ∫ p, ∫ a, (α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          (c * ∑ k ∈ K.erase k₀, u (smartPathField t p.1 a.1 k) y - γ y)
          ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy
              (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂))
              {k₀} t q (Real.pi / 2) p.1 p.2))
          ∂(Measure.prod (smartPathDisorder Pold v) (Measure.pi fun _ : Fin M => gaussianReal 0 1))|
        ≤ C * (α * D) *
          (√(∫ ω, ∫ x, (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y - γ y) ^ 2
              ∂((smartPathBase N M).tilted (smartPathFieldEnergy
                (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) t ω))
              ∂(smartPathDisorder Pold v)) *
            √(∫ ω, ∫ τ : Fin 2 → SmartPathState N M,
              (((∑ i, (((τ 0).1.1 i : ℤ) : ℝ) * (((τ 1).1.1 i : ℤ) : ℝ)) +
                (((τ 0).1.2 : ℤ) : ℝ) * (((τ 1).1.2 : ℤ) : ℝ)) / (N + 1) - q) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy
                (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) t ω))
              ∂(smartPathDisorder Pold v)) +
            c * (2 * (α * D))) := by
  refine ⟨24 * Real.exp 6, by positivity, ?_⟩
  intro N M u w w₁ D hu K k₀ hk₀ Pold _ hstd hint v c α hc hα hαD γ hγb t q ht hq y
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hV := hu.toFieldOn (M := M) c K
  have hVm : Measurable (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁,
      u (S k₁) (S k₂)) := hV.measurable
  have hUm : Measurable (uncurry u) :=
    (continuous_iff_continuousAt.2 fun p => (hu.hasFDerivAt p.1 p.2).continuousAt).measurable
  -- the observable
  obtain ⟨Φ', Φ'', C₁, C₁', C₁'', hΦ, hΦf, hΦ'f, hΦ''f⟩ :=
    exists_replicaFieldObservable_mul_sum_pair (X := Unit → PerceptronSpin N) hu () K k₀ α c
      (γ y) (γ y) y
  have hfb : ∀ (_ : Unit → PerceptronSpin N) (Y : Unit → Fin M → ℝ),
      |c * ∑ k ∈ K.erase k₀, u (Y () k) y - γ y| ≤ 2 * (α * D) := by
    intro _ Y
    have h1 : |c * ∑ k ∈ K.erase k₀, u (Y () k) y| ≤ α * D := by
      rw [abs_mul, abs_of_pos hc0, hα, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hc0.le
      refine (Finset.sum_le_card_nsmul _ _ D fun k _ => hu.abs_le _ _).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_erase_le)) hD
    exact (abs_sub _ _).trans (by linarith [hγb y])
  have hfm : Measurable (uncurry fun (_ : Unit → PerceptronSpin N) (Y : Unit → Fin M → ℝ) =>
      c * ∑ k ∈ K.erase k₀, u (Y () k) y - γ y) := by
    refine (Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) c).sub measurable_const
    exact hUm.comp (f := fun p : (Unit → PerceptronSpin N) × (Unit → Fin M → ℝ) => (p.2 () k, y))
      (((measurable_pi_apply k).comp ((measurable_pi_apply ()).comp measurable_snd)).prodMk
        measurable_const)
  have hAe : |α| * D + |γ y| ≤ 2 * (α * D) := by
    rw [abs_of_nonneg hα0]; linarith [hγb y]
  have hPold : ∀ k ∈ ({k₀} : Finset (Fin M)), ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)) := fun k hk i => by
    rw [Finset.mem_singleton.1 hk]; exact hstd i
  have h537 := fun s => abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_field_le
    (R := Unit) hV ({k₀} : Finset (Fin M)) ht hq v hPold hint
    (f := fun (_ : Unit → PerceptronSpin N) (Y : Unit → Fin M → ℝ) =>
      c * ∑ k ∈ K.erase k₀, u (Y () k) y - γ y) hfm hfb hΦ (by positivity) hΦf
    (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact hΦ'f)
    (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact hΦ''f) Real.HolderConjugate.two_two s
  have hB : ∀ S : Fin M → ℝ, c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂) ≤
      |c| * (K.card : ℝ) ^ 2 * D / 2 := fun S => hV.le S
  -- the energy changes by at most `2 α D` when the field of `k₀` changes
  have hδ : ∀ S S' : Fin M → ℝ, (∀ k ∉ ({k₀} : Finset (Fin M)), S k = S' k) →
      |(c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) -
        (c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S' k₁) (S' k₂))| ≤ 2 * (α * D) := by
    intro S S' hSS
    have hsub (T : Fin M → ℝ) :
        |c / 2 * (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (T k₁) (T k₂)) -
          c / 2 * (∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (T k₁) (T k₂))| ≤
        α * D := by
      refine (abs_pairFieldSum_sub_of_subset (c := c) hu.abs_le (Finset.erase_subset k₀ K)
        T).trans_eq ?_
      rw [Finset.sdiff_erase_self hk₀, Finset.card_singleton, abs_of_pos hc0, hα]
      push_cast
      ring
    have hE : (∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) =
        ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S' k₁) (S' k₂) := by
      refine Finset.sum_congr rfl fun k₁ h₁ => Finset.sum_congr rfl fun k₂ h₂ => ?_
      rw [hSS k₁ (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase h₁)),
        hSS k₂ (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h₂)))]
    have h1 := hsub S
    have h2 := hsub S'
    rw [hE] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hfield : ∀ (s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : Unit → SmartPathState N M × (Fin M → ℝ)),
      c * ∑ x ∈ K.erase k₀, u (cavityFieldVec {k₀} t q s p.1 p.2 (σ ()) x) y - γ y =
        c * ∑ x ∈ K.erase k₀, u (smartPathField t p.1 (σ ()).1 x) y - γ y := by
    intro s p σ
    rw [Finset.sum_congr rfl fun x hx => by
      rw [cavityFieldVec_of_notMem (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase hx))]]
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, Fintype.card_unit,
    Finset.card_singleton, Nat.cast_one] at h537
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => ∫ p, ∫ σ : Unit → SmartPathState N M × (Fin M → ℝ),
      (α * u (cavityFieldVec {k₀} t q s p.1 p.2 (σ ()) k₀) y - γ y) *
        (c * ∑ x ∈ K.erase k₀, u (cavityFieldVec {k₀} t q s p.1 p.2 (σ ()) x) y - γ y)
      ∂(Measure.pi fun _ : Unit => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (cavityFieldEnergy
          (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) {k₀} t q s
          p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  rw [← hψ] at h537
  have hder : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s => by
    rw [hψ]
    exact (hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_field_eq (R := Unit) hV
      ({k₀} : Finset (Fin M)) ht hq v hPold hint hΦ s).differentiableAt.hasDerivAt
  simp only [hfield] at h537
  have hfb0 : ∀ S : Fin M → ℝ, |c * ∑ k ∈ K.erase k₀, u (S k) y - γ y| ≤ 2 * (α * D) :=
    fun S => hfb (fun _ => default) (fun _ => S)
  have hsm : ∀ k : Fin M, Measurable fun p : SmartPathDisorder N M × (Unit → SmartPathState N M) =>
      smartPathField t p.1 (p.2 ()) k := fun k =>
    (measurable_smartPathField t k).comp (measurable_fst.prodMk
      ((measurable_pi_apply ()).comp measurable_snd))
  -- comparison of the first moment
  have hF1m : Measurable fun p : SmartPathDisorder N M × (Unit → SmartPathState N M) =>
      (c * ∑ x ∈ K.erase k₀, u (smartPathField t p.1 (p.2 ()) x) y - γ y) ^ 2 := by
    refine (((Finset.measurable_sum _ fun x _ => ?_).const_mul c).sub measurable_const).pow_const 2
    exact hUm.comp (f := fun p : SmartPathDisorder N M × (Unit → SmartPathState N M) =>
      (smartPathField t p.1 (p.2 ()) x, y)) ((hsm x).prodMk measurable_const)
  have c1 := fun s => integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul_smartPath
    (R := Unit) hVm hB hδ t q s (P := smartPathDisorder Pold v)
    (F := fun ω a => (c * ∑ x ∈ K.erase k₀, u (smartPathField t ω (a ()) x) y - γ y) ^ 2) hF1m
    (K := (2 * (α * D)) ^ 2) (fun _ _ => sq_nonneg _)
    (fun ω a => by
      have h := abs_le.1 (hfb0 (smartPathField t ω (a ())))
      exact sq_le_sq' h.1 h.2)
  have c2 := fun s => integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul_smartPath
    (R := Fin 2) hVm hB hδ t q s (P := smartPathDisorder Pold v)
    (F := fun ω a => (((∑ i, (((a 0).1.1 i : ℤ) : ℝ) * (((a 1).1.1 i : ℤ) : ℝ)) +
      (((a 0).1.2 : ℤ) : ℝ) * (((a 1).1.2 : ℤ) : ℝ)) / (N + 1) - q) ^ 2)
    (by fun_prop) (K := 2 ^ 2) (fun _ _ => sq_nonneg _)
    (fun ω a => by
      have h := abs_le.1 (abs_perceptron_overlap_sub_le_two hq (a 0).1 (a 1).1)
      exact sq_le_sq' h.1 h.2)
  have hκ : ∀ (s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)), IsProbabilityMeasure
      (Measure.pi fun _ : Unit => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (cavityFieldEnergy
          (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) {k₀} t q s
          p.1 p.2)) := fun s p => by
    have := isProbabilityMeasure_tilted_cavityFieldEnergy hVm hB ({k₀} : Finset (Fin M)) t q s p
    infer_instance
  have c3 := fun s => abs_integral_integral_le_of_forall_abs_le
    ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (fun p : SmartPathDisorder N M × (Fin M → ℝ) => Measure.pi fun _ : Unit =>
      ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy
          (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) {k₀} t q s
          p.1 p.2))
    (fun (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : Unit → SmartPathState N M × (Fin M → ℝ)) =>
      |c * ∑ x ∈ K.erase k₀, u (smartPathField t p.1 (σ ()).1 x) y - γ y|)
    (M := 2 * (α * D)) (fun p σ => by
      rw [abs_abs]; exact hfb0 _)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = ∫ ω, ∫ x, (c * ∑ k ∈ K.erase k₀,
      u (smartPathField t ω x k) y - γ y) ^ 2
      ∂((smartPathBase N M).tilted (smartPathFieldEnergy
        (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) t ω))
      ∂(smartPathDisorder Pold v) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ∫ ω, ∫ τ : Fin 2 → SmartPathState N M,
      (((∑ i, (((τ 0).1.1 i : ℤ) : ℝ) * (((τ 1).1.1 i : ℤ) : ℝ)) +
        (((τ 0).1.2 : ℤ) : ℝ) * (((τ 1).1.2 : ℤ) : ℝ)) / (N + 1) - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy
        (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) t ω))
      ∂(smartPathDisorder Pold v) := ⟨_, rfl⟩
  have ha₀0 : 0 ≤ a₀ := by
    rw [ha₀]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hr0 : 0 ≤ r := by
    rw [hr]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hu1 : (∫ ω, ∫ a : Unit → SmartPathState N M, (c * ∑ x ∈ K.erase k₀,
      u (smartPathField t ω (a ()) x) y - γ y) ^ 2
      ∂(Measure.pi fun _ : Unit => (smartPathBase N M).tilted (smartPathFieldEnergy
        (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) t ω))
      ∂(smartPathDisorder Pold v)) = a₀ := by
    rw [ha₀]
    exact integral_congr_ae (ae_of_all _ fun ω => integral_pi_unique _
      (fun x : SmartPathState N M =>
        (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y - γ y) ^ 2))
  have e1 : Real.exp (2 * ((Fintype.card Unit : ℕ) : ℝ) * (2 * (α * D))) =
      Real.exp (4 * (α * D)) := by
    rw [Fintype.card_unit]; congr 1; push_cast; ring
  have e2 : Real.exp (2 * ((Fintype.card (Fin 2) : ℕ) : ℝ) * (2 * (α * D))) =
      Real.exp (8 * (α * D)) := by
    rw [Fintype.card_fin]; congr 1; push_cast; ring
  have c1' := fun s => ((c1 s).trans_eq (by rw [e1, hu1]) :
    _ ≤ Real.exp (4 * (α * D)) * a₀)
  have c2' := fun s => ((c2 s).trans_eq (by rw [e2, hr]) :
    _ ≤ Real.exp (8 * (α * D)) * r)
  have c3' := fun s => (le_abs_self _).trans (c3 s)
  rw [← hc] at h537
  have hmain := Real.abs_sub_le_of_abs_deriv_le_bracket hder (fun s _ => h537 s) (by positivity) hAe
    (by rw [abs_of_pos hc0, ← hα]; nlinarith only [hαD, hp0]) (fun s _ => c1' s) (fun s _ => c2' s)
    (fun s _ => c3' s) hp0 (by linarith)
    hc0.le ha₀0 hr0
  have hψ0 : ψ 0 = ∫ ω, ∫ x, (α * u (smartPathField t ω x k₀) y - γ y) *
          (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y - γ y)
          ∂((smartPathBase N M).tilted (smartPathFieldEnergy
            (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) t ω))
          ∂(smartPathDisorder Pold v) := by
    rw [hψ]
    simp only [cavityFieldVec_zero]
    refine (integral_integral_pi_tilted_cavityFieldEnergy_zero_eq (R := Unit) _ {k₀} t q
      (P := smartPathDisorder Pold v) (fun ω a => (α * u (smartPathField t ω (a ()) k₀) y - γ y) *
        (c * ∑ x ∈ K.erase k₀, u (smartPathField t ω (a ()) x) y - γ y))).trans ?_
    exact integral_congr_ae (ae_of_all _ fun ω => integral_pi_unique _
      (fun x : SmartPathState N M => (α * u (smartPathField t ω x k₀) y - γ y) *
        (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y - γ y)))
  have hk0 : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      cavityFieldVec {k₀} t q (Real.pi / 2) p.1 p.2 a k₀ = √q * p.2 k₀ + √(1 - q) * a.2 k₀ := by
    intro p a
    simp [cavityFieldVec_def]
  have hψπ : ψ (Real.pi / 2) = ∫ p, ∫ a, (α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          (c * ∑ k ∈ K.erase k₀, u (smartPathField t p.1 a.1 k) y - γ y)
          ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy
              (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂))
              {k₀} t q (Real.pi / 2) p.1 p.2))
          ∂(Measure.prod (smartPathDisorder Pold v) (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      := by
    rw [hψ]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    refine (integral_pi_unique _ (fun a : SmartPathState N M × (Fin M → ℝ) =>
      (α * u (cavityFieldVec {k₀} t q (Real.pi / 2) p.1 p.2 a k₀) y - γ y) *
        (c * ∑ x ∈ K.erase k₀, u (cavityFieldVec {k₀} t q (Real.pi / 2) p.1 p.2 a x) y -
          γ y))).trans ?_
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    beta_reduce
    rw [hk0 p a, Finset.sum_congr rfl fun x hx => by
      rw [cavityFieldVec_of_notMem (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase hx))]]
  rw [← ha₀, ← hr, ← hψ0, ← hψπ, abs_sub_comm]
  exact hmain.trans_eq (by ring)

end SpinGlasses

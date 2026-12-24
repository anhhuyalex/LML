/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityFieldObservable
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosBracket
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound

/-!
# The first interpolation of Theorem 5.4.3: from the smart path to the decoupled endpoint

Talagrand, Section 5.4, (5.54)--(5.57). For the energy `V_K` of the active constraints `K`, a
constraint `k₀ ∈ K` and the field observable `Φ(Y) = (α u(Y_{k₀}, y) - γ(y)) A_*(Y)` of
`CavityFieldObservable`, the function `ψ(s) = ν_{t,s}(Φ)` of the angle `s` of the second
interpolation (5.31) with `J = {k₀}` starts at the smart-path average `E⟨Φ⟩_{t,~}` and ends at the
decoupled endpoint, where the field of `k₀` is `√q z_{k₀} + √(1 - q) ξ̂_{k₀}`. The bound (5.37) for
field observables, Lemma 5.3.3 and the integral of `|sin s cos s|` over `[0, π/2]` bound the
difference.

The system is the extended deleted system of the interpolating cavity: a finite nonzero spin law
`ρ` and a background angle `φ` (any real number): the fields off the removed constraint have the
angle `φ`, `Y_k = cos φ S_k + sin φ θ_k`, and the angle `s` of the removed constraint runs from
`φ` (an equivalent representative `≥ π/2 - 2π`) to `π/2`. For `φ = 0` and `ρ` the counting measure
these are the smart-path fields of Section 5.3 (`cavityFieldVec_eq_bg`).

* `SpinGlasses.integral_integral_pi_tilted_cavityFieldEnergy_zero_eq`: (5.34) for an observable of
  the disorder and the smart-path states;
* `SpinGlasses.cavityFieldVecBg_of_cos_sin_eq`, `SpinGlasses.cavityFieldEnergyBg_of_cos_sin_eq`,
  `SpinGlasses.cavityFieldEnergyBg_self`: the fields and the energy depend on the angle only
  through its cosine and sine, and at `ψ = φ` the set `J` is irrelevant;
* `SpinGlasses.exists_abs_sub_cavity_endpoint_le`: the bound of the difference (5.54)--(5.57),
  with a background angle and a spin law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

open scoped SpinGlasses.FieldEnergyNotation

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



/-- The fields of the interpolating cavity depend on the angle of the removed constraints only
through its cosine and its sine (they are `2π`-periodic in the angle). -/
theorem cavityFieldVecBg_of_cos_sin_eq {s ψ : ℝ} (hc : Real.cos s = Real.cos ψ)
    (hs : Real.sin s = Real.sin ψ) (J : Finset (Fin M)) (t q φ : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) :
    cavityFieldVecBg J t q φ s ω z x k = cavityFieldVecBg J t q φ ψ ω z x k := by
  simp only [cavityFieldVecBg_def]
  split_ifs
  · rw [hc, hs]
  · rfl

/-- The energy of the interpolating cavity depends on the angle of the removed constraints only
through its cosine and its sine. -/
theorem cavityFieldEnergyBg_of_cos_sin_eq {s ψ : ℝ} (hc : Real.cos s = Real.cos ψ)
    (hs : Real.sin s = Real.sin ψ) (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q φ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) :
    cavityFieldEnergyBg V J t q φ s ω z = cavityFieldEnergyBg V J t q φ ψ ω z := by
  funext x
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def,
    funext (cavityFieldVecBg_of_cos_sin_eq hc hs J t q φ ω z x)]

/-- At the angle `ψ = φ` the removed set is irrelevant for the energy as well: this is the
energy of the interpolating system itself. -/
theorem cavityFieldEnergyBg_self (V : (Fin M → ℝ) → ℝ) (J J' : Finset (Fin M)) (t q φ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) :
    cavityFieldEnergyBg V J t q φ φ ω z = cavityFieldEnergyBg V J' t q φ φ ω z := by
  funext x
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, cavityFieldVecBg_self J J']

/-- **(5.54)--(5.57), the first interpolation in the proof of Theorem 5.4.3, for the extended
deleted system.** With `J = {k₀}`, a finite nonzero spin law `ρ`, a background angle `φ` and
`Φ(σ, Y) = (α u(Y_{k₀}, y) - γ(y)) A_*(Y)`, `A_*(Y) = c ∑_{k ∈ K \ {k₀}} u(Y_k, y) - γ(y)`, the
function `ψ(s) = ν_{t,s}(Φ)` of the angle `s` of the removed constraint starts at the average of
the interpolating system `ψ(φ)` (the fields `Y_k = cos φ S_k + sin φ θ_k`, `J` irrelevant) and, by
(5.37) with `n = 1`, `p₁ = p₂ = 2` and Lemma 5.3.3 (`δ = 2 α D`), satisfies
`|ψ'(s)| ≤ L α D |sin s cos s| (ν(A_*²)^{1/2} ν(R₁₂ - q)²^{1/2} + c (2 α D))`, all averages in
the interpolating system. Integrating over `[a, π/2]`, with `a ≡ φ (mod 2π)`, bounds
`|ψ(φ) - ψ(π/2)|`, where `ψ(π/2)` is the decoupled endpoint, in which the field of `k₀` is
`θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}`. The constant `C` is universal: it does not depend on `φ`,
`ρ`, `t`, `q`. Book hypotheses used: the standard Gaussian coordinates of the row `k₀` and
`αD ≤ 1` (`E⟨|A_*|⟩ ≤ 2 α D` replaces the book's first-moment term); the symmetry of `u` is not
needed. The overlap `R₁₂` is that of all `N + 1` spins of two extended replicas. -/
theorem exists_abs_sub_cavity_endpoint_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      ∀ {K : Finset (Fin M)} {k₀ : Fin M}, k₀ ∈ K → ∀ {Pold : Measure (Fin M → Fin N → ℝ)}
      [IsProbabilityMeasure Pold],
      (∀ i, IsStdGaussianCoord Pold (fun g => g k₀ i)
        (fun g τ => update g k₀ (update (g k₀) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0)
      {c α : ℝ}, c = 1 / ((N : ℝ) + 1) → α = c * K.card → α * D ≤ 1 →
      ∀ {γ : ℝ → ℝ}, (∀ y, |γ y| ≤ α * D) → ∀ {ρ : Measure (PerceptronSpin N)}
      [IsFiniteMeasure ρ] [NeZero ρ] {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ φ y : ℝ,
      |𝔼Bg⟨(α * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼Bg⟨(α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], {k₀}, t, q, φ, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]|
        ≤ C * (α * D) *
          (√(𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
              VK[c, u, K], ∅, t, q, φ, φ,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
            √(𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], ∅, t, q, φ, φ,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
            c * (2 * (α * D))) := by
  refine ⟨48 * Real.pi * Real.exp 6, by positivity, ?_⟩
  intro N M u w w₁ D hu K k₀ hk₀ Pold _ hstd hint v c α hc hα hαD γ hγb ρ _ _ t q ht hq φ y
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero
  have hV := hu.toFieldOn (M := M) c K
  have hVm : Measurable (VK[c, u, K] : (Fin M → ℝ) → ℝ) := hV.measurable
  have hUm : Measurable (uncurry u) := hu.measurable_uncurry
  -- the observable
  obtain ⟨Φ', Φ'', C₁, C₁', C₁'', hΦ, hΦf, hΦ'f, hΦ''f⟩ :=
    exists_replicaFieldObservable_mul_sum_pair (X := Unit → PerceptronSpin N) hu () K k₀ α c
      (γ y) (γ y) y
  have hKe : c * (K.erase k₀).card ≤ α :=
    hα ▸ mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_erase_le)) hc0.le
  have hfb : ∀ (_ : Unit → PerceptronSpin N) (Y : Unit → Fin M → ℝ),
      |c * ∑ k ∈ K.erase k₀, u (Y () k) y - γ y| ≤ 2 * (α * D) := fun _ Y =>
    abs_empiricalField_le hu.abs_le hc0.le hKe hγb (Y ()) y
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
  have h537 := fun s => abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le
    (R := Unit) (ρ := ρ) hV ({k₀} : Finset (Fin M)) ht hq φ v hPold (fun k _ i => hint k i)
    (f := fun (_ : Unit → PerceptronSpin N) (Y : Unit → Fin M → ℝ) =>
      c * ∑ k ∈ K.erase k₀, u (Y () k) y - γ y) hfm hfb hΦ (by positivity) hΦf
    (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact hΦ'f)
    (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact hΦ''f) Real.HolderConjugate.two_two s
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤
      |c| * (K.card : ℝ) ^ 2 * D / 2 := fun S => hV.le S
  -- the energy changes by at most `2 α D` when the field of `k₀` changes
  have hδ : ∀ S S' : Fin M → ℝ, (∀ k ∉ ({k₀} : Finset (Fin M)), S k = S' k) →
      |(VK[c, u, K] : (Fin M → ℝ) → ℝ) S - (VK[c, u, K] : (Fin M → ℝ) → ℝ) S'| ≤
        2 * (α * D) := by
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
  -- off the removed constraint the fields do not depend on the angle or on `J`
  have hfield : ∀ (s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : Unit → SmartPathState N M × (Fin M → ℝ)),
      c * ∑ x ∈ K.erase k₀, u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 (σ ()) x) y - γ y =
        c * ∑ x ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ ()) x) y - γ y := by
    intro s p σ
    have hx : ∀ x ∈ K.erase k₀, u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 (σ ()) x) y =
        u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ ()) x) y := fun x hx => by
      rw [cavityFieldVecBg_of_notMem (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase hx)),
        cavityFieldVecBg_of_notMem (Finset.notMem_empty x)]
    rw [Finset.sum_congr rfl hx]
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, Fintype.card_unit,
    Finset.card_singleton, Nat.cast_one] at h537
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => ∫ p, ∫ σ : Unit → SmartPathState N M × (Fin M → ℝ),
      (α * u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 (σ ()) k₀) y - γ y) *
        (c * ∑ x ∈ K.erase k₀, u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 (σ ()) x) y - γ y)
      ∂(Measure.pi fun _ : Unit => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (cavityFieldEnergyBg
          (VK[c, u, K]) {k₀} t q φ s p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  rw [← hψ] at h537
  have hder : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s => by
    rw [hψ]
    exact (hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq (R := Unit)
      (ρ := ρ) hV ({k₀} : Finset (Fin M)) ht hq φ v hPold (fun k _ i => hint k i) hΦ
      s).differentiableAt.hasDerivAt
  simp only [hfield] at h537
  have hfb0 : ∀ S : Fin M → ℝ, |c * ∑ k ∈ K.erase k₀, u (S k) y - γ y| ≤ 2 * (α * D) :=
    fun S => hfb (fun _ => default) (fun _ => S)
  -- comparison of the moments with the system at the background angle
  have hAm := measurable_empiricalField (N := N) hUm c γ y (K.erase k₀) ∅ t q φ φ
  have hF1m : Measurable fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (Unit → SmartPathState N M × (Fin M → ℝ)) =>
      (c * ∑ x ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ z.1.1 z.1.2 (z.2 ()) x) y - γ y) ^ 2 :=
    (hAm.pow_const 2).comp (f := fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (Unit → SmartPathState N M × (Fin M → ℝ)) => (z.1, z.2 ()))
      (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))
  have hF2m : Measurable fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (Fin 2 → SmartPathState N M × (Fin M → ℝ)) =>
      (Rov[N, (fun r => (z.2 r).1.1), q]) ^ 2 :=
    (measurable_of_finite fun τ : Fin 2 → PerceptronSpin N => (Rov[N, τ, q]) ^ 2).comp
      (f := fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (Fin 2 → SmartPathState N M × (Fin M → ℝ)) => fun r => (z.2 r).1.1)
      (measurable_pi_iff.2 fun r => (measurable_fst.comp measurable_fst).comp
        ((measurable_pi_apply r).comp measurable_snd))
  have c1 := fun s => integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul
    (R := Unit) (ρ := ρ) hVm hVm hB (J := {k₀}) hδ t q φ φ s
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (G := fun p σ => (c * ∑ x ∈ K.erase k₀,
      u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ ()) x) y - γ y) ^ 2) hF1m
    (K := (2 * (α * D)) ^ 2) (fun _ _ => sq_nonneg _)
    (fun p σ => by
      have h := abs_le.1 (hfb0 (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ ())))
      exact sq_le_sq' h.1 h.2)
  have c2 := fun s => integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul
    (R := Fin 2) (ρ := ρ) hVm hVm hB (J := {k₀}) hδ t q φ φ s
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (G := fun (_ : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : Fin 2 → SmartPathState N M × (Fin M → ℝ)) => Rov[N, (fun r => (σ r).1.1), q] ^ 2)
    hF2m (K := 2 ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ σ => by
      have h := abs_le.1 (abs_perceptron_overlap_sub_le_two hq (σ 0).1.1 (σ 1).1.1)
      exact sq_le_sq' h.1 h.2)
  have hκ : ∀ (s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)), IsProbabilityMeasure
      (Measure.pi fun _ : Unit => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (cavityFieldEnergyBg
          (VK[c, u, K]) {k₀} t q φ s p.1 p.2)) := fun s p => by
    have := isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := ρ) hVm hB
      ({k₀} : Finset (Fin M)) t q φ s p
    infer_instance
  have c3 := fun s => abs_integral_integral_le_of_forall_abs_le
    ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (fun p : SmartPathDisorder N M × (Fin M → ℝ) => Measure.pi fun _ : Unit =>
      ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[c, u, K]) {k₀} t q φ s p.1 p.2))
    (fun (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : Unit → SmartPathState N M × (Fin M → ℝ)) =>
      |c * ∑ x ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ ()) x) y - γ y|)
    (M := 2 * (α * D)) (fun p σ => by
      rw [abs_abs]; exact hfb0 _)
  simp only [cavityFieldEnergyBg_self (VK[c, u, K]) {k₀} ∅ t q φ] at c1 c2
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = 𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y,
      cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, VK[c, u, K], ∅, t, q, φ, φ,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℝ, m₂ = 𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      VK[c, u, K], ∅, t, q, φ, φ,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hm₂0 : 0 ≤ m₂ := by
    rw [hm₂]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hu1 : (∫ p, ∫ σ : Unit → SmartPathState N M × (Fin M → ℝ), (c * ∑ x ∈ K.erase k₀,
      u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ ()) x) y - γ y) ^ 2
      ∂(Measure.pi fun _ : Unit => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) = m₁ := by
    rw [hm₁]
    exact integral_congr_ae (ae_of_all _ fun p => integral_pi_unique _
      (fun a : SmartPathState N M × (Fin M → ℝ) =>
        (c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k) y - γ y) ^ 2))
  have e1 : Real.exp (2 * ((Fintype.card Unit : ℕ) : ℝ) * (2 * (α * D))) =
      Real.exp (4 * (α * D)) := by
    rw [Fintype.card_unit]; congr 1; push_cast; ring
  have e2 : Real.exp (2 * ((Fintype.card (Fin 2) : ℕ) : ℝ) * (2 * (α * D))) =
      Real.exp (8 * (α * D)) := by
    rw [Fintype.card_fin]; congr 1; push_cast; ring
  have c1' := fun s => (c1 s).trans (le_of_eq (congrArg₂ (· * ·) e1 hu1))
  have c2' := fun s => (c2 s).trans (le_of_eq (congrArg₂ (· * ·) e2 hm₂.symm))
  have c3' := fun s => (le_abs_self _).trans (c3 s)
  rw [← hc] at h537
  obtain ⟨s₀, hs₀, hs₀', hcos, hsin⟩ := Real.exists_angle_le_pi_div_two_of_cos_sin_eq φ
  have hmain := Real.norm_sub_le_of_norm_deriv_le_bracket hs₀ hs₀' hder (fun s _ => h537 s)
    (by positivity) hAe
    (by rw [abs_of_pos hc0, ← hα]; nlinarith only [hαD, hp0]) (fun s _ => c1' s) (fun s _ => c2' s)
    (fun s _ => c3' s) hp0 (by linarith) hc0.le hm₁0 hm₂0
  have hψ0 : ψ s₀ = 𝔼Bg⟨(α * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
    rw [hψ]
    simp only [cavityFieldVecBg_of_cos_sin_eq hcos hsin,
      cavityFieldEnergyBg_of_cos_sin_eq hcos hsin]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    refine (integral_pi_unique _ (fun a : SmartPathState N M × (Fin M → ℝ) =>
      (α * u (cavityFieldVecBg {k₀} t q φ φ p.1 p.2 a k₀) y - γ y) *
        (c * ∑ x ∈ K.erase k₀, u (cavityFieldVecBg {k₀} t q φ φ p.1 p.2 a x) y - γ y))).trans ?_
    simp only [cavityFieldVecBg_self {k₀} ∅ t q φ, cavityFieldEnergyBg_self (VK[c, u, K]) {k₀} ∅
      t q φ]
  have hk0 : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      cavityFieldVecBg {k₀} t q φ (Real.pi / 2) p.1 p.2 a k₀ =
        √q * p.2 k₀ + √(1 - q) * a.2 k₀ := fun p a =>
    cavityFieldVecBg_pi_div_two (Finset.mem_singleton_self k₀) t q φ p.1 p.2 a
  have hψπ : ψ (Real.pi / 2) =
      𝔼Bg⟨(α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], {k₀}, t, q, φ, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
    rw [hψ]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    refine (integral_pi_unique _ (fun a : SmartPathState N M × (Fin M → ℝ) =>
      (α * u (cavityFieldVecBg {k₀} t q φ (Real.pi / 2) p.1 p.2 a k₀) y - γ y) *
        (c * ∑ x ∈ K.erase k₀, u (cavityFieldVecBg {k₀} t q φ (Real.pi / 2) p.1 p.2 a x) y -
          γ y))).trans ?_
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    beta_reduce
    rw [hk0 p a, Finset.sum_congr rfl fun x hx => by
      rw [cavityFieldVecBg_of_notMem (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase hx)),
        ← cavityFieldVecBg_of_notMem (J := ∅) (Finset.notMem_empty x) t q φ φ]]
  rw [← hm₁, ← hm₂, ← hψ0, ← hψπ, abs_sub_comm]
  exact hmain.trans_eq (by ring)

end SpinGlasses

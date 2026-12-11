/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaSumBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedFreshCoordinate
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityIBP
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationBasic
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry

/-!
# The second moment of the energy speed in Proposition 5.5.1

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.1, (5.75) and (5.65).
At `s = 0` the interpolating cavity system has the energy `𝓔(0)` of `interpFieldEnergy`: the
smart-path energy of the deleted system plus `∑_{j ∈ J} γ(θ_j)`, `θ_j = √q z_j + √(1 - q) ξ̂_j`
the fresh fields of the removed constraints. The energy speed `V₁ - V₀` of one replica is
`∑_{j ∈ J} A(θ_j) + C` (`interpFieldEnergy_sub_zero`), and its second moment is bounded here.

* `SpinGlasses.sq_sum_interpFieldEnergy_sub_le`: the algebra `(a + b)² ≤ 2 a² + 2 b²` and
  `(∑ a_i)² ≤ m ∑ a_i²` for the energy speed of `n` replicas;
* `SpinGlasses.exists_sq_aemp_observable`: `A(y)²` is a bounded measurable observable;
* `SpinGlasses.integrable_and_integral_integral_tilted_interp_zero_le`: one removed field
  `θ_j` of the replica has second moment at most `e^{2αD}` times the smart-path bound `Sb` of (5.65)
  (the `γ`-tilt of the other fresh fields integrates out, the tilt of `θ_j` has density at most
  `e^{2αD}`, and the bound `Sb` holds for each value of `θ_j`);
* `SpinGlasses.integral_integral_pi_tilted_interp_zero_speed_sq_le`: the second moment of the energy
  speed `G = ∑_ℓ (V₁ - V₀)(S̃^ℓ)` under `ν_{t,0}` is at most
  `2 (n |J|)² e^{2αD} Sb + 2 (n (c / 2) |J|² D)²` (5.75).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-! ### The algebra of the energy speed -/

section Algebra

variable {M : ℕ} {R : Type*} [Fintype R] {u : ℝ → ℝ → ℝ} {c D : ℝ} {γ : ℝ → ℝ}
  {J : Finset (Fin M)}

/-- **The algebra of the energy speed, (5.75).** For symmetric `u`, `|u| ≤ D` and `c ≥ 0`, the
square of the total energy speed `G = ∑_ℓ (V₁ - V₀)(Y^ℓ)` over `n = |R|` replicas of field vectors
is at most `2 (n |J|) ∑_{ℓ, j ∈ J} A(Y^ℓ_j)² + 2 (n (c / 2) |J|² D)²`, with
`A(y) = c ∑_{k ∈ Jᶜ} u(Y_k, y) - γ(y)`. It combines `interpFieldEnergy_sub_zero`,
`(a + b)² ≤ 2 a² + 2 b²` and the Cauchy--Schwarz bound `(∑ a_i)² ≤ m ∑ a_i²`. -/
theorem sq_sum_interpFieldEnergy_sub_le (hu : ∀ x y, |u x y| ≤ D)
    (hsymm : ∀ x y, u x y = u y x) (hc : 0 ≤ c) (Y : R → Fin M → ℝ) :
    (∑ r, (interpFieldEnergy c u γ J 1 (Y r) - interpFieldEnergy c u γ J 0 (Y r))) ^ 2 ≤
      2 * ((Fintype.card R : ℝ) * J.card) * ∑ r, ∑ j ∈ J, (Aemp[c, u, γ, Jᶜ, Y r j, Y r]) ^ 2 +
        2 * ((Fintype.card R : ℝ) * (c / 2 * J.card ^ 2 * D)) ^ 2 := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  simp only [interpFieldEnergy_sub_zero hsymm, one_mul]
  rw [Finset.sum_add_distrib]
  generalize hx : ∑ r, ∑ j ∈ J, Aemp[c, u, γ, Jᶜ, Y r j, Y r] = x
  generalize hy : ∑ r : R, c / 2 * ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, u (Y r j₁) (Y r j₂) = y
  have h1 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hx2 : x ^ 2 ≤ (Fintype.card R : ℝ) * J.card *
      ∑ r, ∑ j ∈ J, (Aemp[c, u, γ, Jᶜ, Y r j, Y r]) ^ 2 := by
    rw [← hx]
    refine (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset R))).trans ?_
    rw [Finset.card_univ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    exact sq_sum_le_card_mul_sum_sq (s := J)
      (f := fun j => Aemp[c, u, γ, Jᶜ, Y r j, Y r])
  have hC : ∀ r, |c / 2 * ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, u (Y r j₁) (Y r j₂)| ≤
      c / 2 * J.card ^ 2 * D := fun r => by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    calc ∑ j₁ ∈ J, |∑ j₂ ∈ J.erase j₁, u (Y r j₁) (Y r j₂)|
        ≤ ∑ j₁ ∈ J, ((J.card : ℝ) * D) := Finset.sum_le_sum fun j₁ _ => by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j₂ ∈ J.erase j₁, |u (Y r j₁) (Y r j₂)|
              ≤ ∑ j₂ ∈ J.erase j₁, D := Finset.sum_le_sum fun j₂ _ => hu _ _
            _ = ((J.erase j₁).card : ℝ) * D := by simp
            _ ≤ (J.card : ℝ) * D :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hD
      _ = (J.card : ℝ) ^ 2 * D := by simp; ring
  have hy1 : |y| ≤ (Fintype.card R : ℝ) * (c / 2 * J.card ^ 2 * D) := by
    rw [← hy]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => hC r).trans_eq ?_)
    simp
  have hy2 : y ^ 2 ≤ ((Fintype.card R : ℝ) * (c / 2 * J.card ^ 2 * D)) ^ 2 :=
    sq_le_sq' (abs_le.1 hy1).1 (abs_le.1 hy1).2
  nlinarith

end Algebra

/-! ### One removed field -/

section OneCoordinate

variable {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} {J : Finset (Fin M)} {c α : ℝ} {γ : ℝ → ℝ}

/-- At the angle `π / 2` the removed fields of the cavity are the fresh coordinates
`θ_j = √q z_j + √(1 - q) ξ̂_j` and the others are the smart-path fields: the empirical field
`A(θ_j)` of the removed constraint `j` is written with the smart-path fields. -/
theorem aemp_cavityFieldVec_pi_div_two (t q : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) {j : Fin M} (hj : j ∈ J) :
    Aemp[c, u, γ, Jᶜ, cavityFieldVec J t q (Real.pi / 2) ω z x j,
        fun k => cavityFieldVec J t q (Real.pi / 2) ω z x k] =
      c * ∑ k ∈ Jᶜ, u (smartPathField t ω x.1 k) (√q * z j + √(1 - q) * x.2 j) -
        γ (√q * z j + √(1 - q) * x.2 j) := by
  have hY0 : cavityFieldVec J t q (Real.pi / 2) ω z x j = √q * z j + √(1 - q) * x.2 j := by
    rw [cavityFieldVec_def]; simp [hj]
  rw [hY0]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by
    simp only [cavityFieldVec_of_notMem (Finset.mem_compl.1 hk)]

/-- The cavity Gibbs average of a jointly measurable observable is measurable in the quenched
variables `p = (ω, z)`. -/
theorem measurable_integral_tilted_cavityFieldEnergy {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) (J : Finset (Fin M)) (t q s : ℝ)
    {Y : SmartPathDisorder N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ}
    (hY : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => Y r.1 r.2) :
    Measurable fun p : SmartPathDisorder N M × (Fin M → ℝ) => ∫ x, Y p x
      ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) := by
  have hE : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => cavityFieldEnergy V J t q s r.1.1 r.1.2 r.2 :=
    measurable_cavityFieldEnergy hV J t q s
  exact measurable_integral_tilted_dep (Ω := SmartPathDisorder N M × (Fin M → ℝ))
    (α := SmartPathState N M × (Fin M → ℝ)) (μ := (smartPathBase N M).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (e := fun p x => cavityFieldEnergy V J t q s p.1 p.2 x) (Y := Y) hE hY

/-- **The squared empirical field as an observable.** `g(ω, a, y) = A(y)²` for
`A(y) = c ∑_{k ∈ K} u(S_k, y) - γ(y)`, `S` the smart-path fields of `(ω, a)`, is measurable,
nonnegative and bounded by `(2 α D)²` when `|u| ≤ D`, `|γ| ≤ α D` and `α = c |K|`. -/
theorem exists_sq_aemp_observable (hu : PairPotential u w w₁ D) (hc : 0 ≤ c) {K : Finset (Fin M)}
    (hα : α = c * K.card) (hγm : Measurable γ) (hγb : ∀ y, |γ y| ≤ α * D) (t : ℝ) :
    ∃ g : SmartPathDisorder N M → SmartPathState N M → ℝ → ℝ,
      (∀ ω a y, g ω a y = (c * ∑ k ∈ K, u (smartPathField t ω a k) y - γ y) ^ 2) ∧
      Measurable (fun p : (SmartPathDisorder N M × SmartPathState N M) × ℝ => g p.1.1 p.1.2 p.2) ∧
      (∀ ω a y, 0 ≤ g ω a y) ∧ ∀ ω a y, g ω a y ≤ (2 * (α * D)) ^ 2 := by
  have hD : 0 ≤ D := hu.D_nonneg
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  refine ⟨fun ω a y => (c * ∑ k ∈ K, u (smartPathField t ω a k) y - γ y) ^ 2,
    fun _ _ _ => rfl, ?_, fun ω a y => sq_nonneg _, fun ω a y => ?_⟩
  · refine (((Finset.measurable_sum _ fun k _ => ?_).const_mul c).sub
      (hγm.comp measurable_snd)).pow_const 2
    exact hum.comp (((measurable_smartPathField t k).comp measurable_fst).prodMk measurable_snd)
  · have h1 : |c * ∑ k ∈ K, u (smartPathField t ω a k) y| ≤ α * D := by
      rw [abs_mul, abs_of_nonneg hc, hα, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hc
      refine (Finset.sum_le_card_nsmul _ _ D fun k _ => hu.abs_le _ _).trans ?_
      rw [nsmul_eq_mul]
    have h2 : |c * ∑ k ∈ K, u (smartPathField t ω a k) y - γ y| ≤ 2 * (α * D) :=
      (abs_sub _ _).trans (by linarith [hγb y])
    have h := abs_le.1 h2
    exact sq_le_sq' h.1 h.2

/-- **The cavity Gibbs law of the energy `𝓔(0)` is a probability measure.** -/
theorem isProbabilityMeasure_tilted_cavityFieldEnergy_interp_zero (hu : PairPotential u w w₁ D)
    (hγm : Measurable γ) {B : ℝ} (hγb : ∀ y, |γ y| ≤ B) (t q : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    IsProbabilityMeasure
      (((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2)) :=
  isProbabilityMeasure_tilted_cavityFieldEnergy
    (measurable_interpFieldEnergy hu.measurable_uncurry hγm 0)
    (B := |c| / 2 * (M : ℝ) ^ 2 * D + J.card * B) (fun S =>
      (le_abs_self _).trans (abs_interpFieldEnergy_le hu.abs_le hγb ⟨le_rfl, zero_le_one⟩ S))
    J t q _ p

/-- **One removed field has a bounded second moment** (the model part of (5.75), (5.65)). Let `g`
be a bounded nonnegative observable `g(ω, a, y)` of the smart-path state `a` and of the fresh
coordinate `y = θ_j = √q z_j + √(1 - q) ξ̂_j` of a removed constraint `j ∈ J` (in the application
`g = A(y)²`). If its smart-path Gibbs average `E⟨g(·, ·, y)⟩_{t,~}` of the deleted energy `V_K` is
at most `Sb` for every `y`, then its average under `ν_{t,0}` (the energy `𝓔(0)`, in which `θ_j` is
tilted by `e^{γ(θ_j)}`, `|γ| ≤ B`) is at most `exp (2 B) Sb`. The average is also integrable
in `p`. -/
theorem integrable_and_integral_integral_tilted_interp_zero_le (hu : PairPotential u w w₁ D)
    (hγm : Measurable γ) {B : ℝ} (hγb : ∀ y, |γ y| ≤ B) {q : ℝ} (t : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    {g : SmartPathDisorder N M → SmartPathState N M → ℝ → ℝ}
    (hgm : Measurable fun p : (SmartPathDisorder N M × SmartPathState N M) × ℝ =>
      g p.1.1 p.1.2 p.2) {C : ℝ} (hg0 : ∀ ω a y, 0 ≤ g ω a y) (hgC : ∀ ω a y, g ω a y ≤ C) {Sb : ℝ}
    (hS : ∀ y, ∫ ω, ∫ a, g ω a y ∂((smartPathBase N M).tilted
        (smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω)) ∂(smartPathDisorder Pold v) ≤ Sb)
    {j : Fin M} (hj : j ∈ J) :
    Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      ∫ x : SmartPathState N M × (Fin M → ℝ), g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
      ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2)))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ∧
    ∫ p, ∫ x : SmartPathState N M × (Fin M → ℝ), g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
      ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤
    Real.exp (2 * B) * Sb := by
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have hV := hu.toFieldOn (M := M) c Jᶜ
  have hV0m : Measurable (interpFieldEnergy c u γ J 0) := measurable_interpFieldEnergy hum hγm 0
  have hprobp := isProbabilityMeasure_tilted_cavityFieldEnergy_interp_zero (N := N) (c := c)
    (J := J) hu hγm hγb t q
  have hYm : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => g r.1.1 r.2.1 (√q * r.1.2 j + √(1 - q) * r.2.2 j) :=
    hgm.comp (f := fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) =>
      ((r.1.1, r.2.1), √q * r.1.2 j + √(1 - q) * r.2.2 j))
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        (by fun_prop))
  have hmeas : Measurable fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      ∫ x, g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
      ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2)) :=
    measurable_integral_tilted_cavityFieldEnergy hV0m J t q _ hYm
  have hint : Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      ∫ x, g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
      ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2)))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    refine Integrable.of_bound (C := C) hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have := hprobp p
    simpa using norm_integral_le_of_norm_le_const (μ := ((smartPathBase N M).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2))
      (f := fun x => g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)) (C := C)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hg0 _ _ _)]; exact hgC _ _ _)
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have hE : ∀ (ω : SmartPathDisorder N M) (z : Fin M → ℝ),
      cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) ω z =
        fun x => smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω x.1 +
          ∑ i ∈ J, γ (√q * z i + √(1 - q) * x.2 i) := fun ω z =>
    funext (cavityFieldEnergy_interpFieldEnergy_zero t q ω z)
  simp only [hE]
  have hVm : Measurable (fun S : Fin M → ℝ =>
      c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ Jᶜ.erase k₁, u (S k₁) (S k₂)) := hV.measurable
  have hVle : ∀ S : Fin M → ℝ, c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ Jᶜ.erase k₁, u (S k₁) (S k₂) ≤
      |c| * ((Jᶜ).card : ℝ) ^ 2 * D / 2 := fun S => hV.le S
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  exact integral_integral_integral_prod_pi_tilted_comp_le (P := smartPathDisorder Pold v)
    (μα := smartPathBase N M)
    (E := fun ω a => smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω a)
    (measurable_smartPathFieldEnergy hVm t)
    (fun ω => isProbabilityMeasure_tilted_smartPathFieldEnergy hVm hVle ω t)
    (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) hθ hγm hγb hj hgm hg0 hgC hS

end OneCoordinate

/-! ### The second moment of the energy speed -/

/-- **The second moment of the energy speed at `s = 0`: the model part of (5.75)--(5.76).**
Let `Sb` bound `y ↦ E⟨A(y)²⟩_{t,~}` (the book's `sup_y`, (5.65)). Then
`ν_0(G²) ≤ 2 (n|J|)² e^{2αD} Sb + 2 (n (c/2) |J|² D)²` with `G = ∑_ℓ (V₁ - V₀)(S̃^ℓ)`.
Proof: `G = ∑_{ℓ, j} A(θ_j^ℓ) + ∑_ℓ C^ℓ` by `interpFieldEnergy_sub_zero`
(`sq_sum_interpFieldEnergy_sub_le`); each replica is one tilted law, and the removed field `θ_j` of
the replica has a second moment at most `e^{2αD} Sb`
(`integrable_and_integral_integral_tilted_interp_zero_le`: the `γ`-tilt of the other fresh
coordinates integrates out, the tilt of `θ_j` has density at most `e^{2αD}`, and `θ_j` is then
integrated against the bound `Sb` which holds for each value of `θ_j`). The `C` part is bounded by
`|c|/2 |J|² D` pointwise. -/
theorem integral_integral_pi_tilted_interp_zero_speed_sq_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {N M : ℕ} {R : Type*}
    [Fintype R] {J K : Finset (Fin M)} (hK : K = Jᶜ) {c α : ℝ} (hc : 0 ≤ c)
    (hα : α = c * K.card) {γ : ℝ → ℝ} (hγm : Measurable γ)
    (hγb : ∀ y, |γ y| ≤ α * D) {q : ℝ} (t : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold] {Sb : ℝ}
    (hSb : ∀ y, 𝔼⟨Aemp[c, u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K], t,
        smartPathDisorder Pold v] ≤ Sb) :
    𝔼ν⟨(∑ r, (interpFieldEnergy c u γ J 1 (fun k => cavityFieldVec J t q (Real.pi / 2) p.1 p.2
          (σ r) k) -
        interpFieldEnergy c u γ J 0 (fun k => cavityFieldVec J t q (Real.pi / 2) p.1 p.2
          (σ r) k))) ^ 2⟩[p, σ; R, interpFieldEnergy c u γ J 0, J, t, q, Real.pi / 2,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤
      2 * ((Fintype.card R : ℝ) * J.card) ^ 2 * Real.exp (2 * (α * D)) * Sb +
        2 * ((Fintype.card R : ℝ) * (c / 2 * J.card ^ 2 * D)) ^ 2 := by
  subst hK
  have hD : 0 ≤ D := hu.D_nonneg
  obtain ⟨g, hg, hgm, hg0, hgC⟩ := exists_sq_aemp_observable (N := N) hu hc hα hγm hγb t
  have hS : ∀ y, ∫ ω, ∫ a, g ω a y ∂((smartPathBase N M).tilted
      (smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω)) ∂(smartPathDisorder Pold v) ≤ Sb :=
    fun y => by simpa only [hg] using hSb y
  have hprobp := isProbabilityMeasure_tilted_cavityFieldEnergy_interp_zero (N := N) (c := c)
    (J := J) hu hγm hγb t q
  obtain ⟨hFint, hFle⟩ : (∀ j ∈ J, Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
        ∫ x : SmartPathState N M × (Fin M → ℝ), g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
        ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2)))
        ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ∧
      ∀ j ∈ J, ∫ p, ∫ x : SmartPathState N M × (Fin M → ℝ),
          g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
        ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤
        Real.exp (2 * (α * D)) * Sb :=
    ⟨fun j hj => (integrable_and_integral_integral_tilted_interp_zero_le hu hγm hγb t v hgm hg0
      hgC hS hj).1, fun j hj => (integrable_and_integral_integral_tilted_interp_zero_le hu hγm hγb
      t v hgm hg0 hgC hS hj).2⟩
  have hpt : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : R → SmartPathState N M × (Fin M → ℝ)),
      (∑ r, (interpFieldEnergy c u γ J 1 (fun k => cavityFieldVec J t q (Real.pi / 2) p.1 p.2
          (σ r) k) -
        interpFieldEnergy c u γ J 0 (fun k => cavityFieldVec J t q (Real.pi / 2) p.1 p.2
          (σ r) k))) ^ 2 ≤
      2 * ((Fintype.card R : ℝ) * J.card) * ∑ r, ∑ j ∈ J,
        g p.1 (σ r).1 (√q * p.2 j + √(1 - q) * (σ r).2 j) +
        2 * ((Fintype.card R : ℝ) * (c / 2 * J.card ^ 2 * D)) ^ 2 := fun p σ => by
    have h := sq_sum_interpFieldEnergy_sub_le hu.abs_le hsymm hc (γ := γ) (J := J)
      (fun r k => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r) k)
    have heq : ∑ r, ∑ j ∈ J, (Aemp[c, u, γ, Jᶜ,
        cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r) j,
        fun k => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r) k]) ^ 2 =
        ∑ r, ∑ j ∈ J, g p.1 (σ r).1 (√q * p.2 j + √(1 - q) * (σ r).2 j) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j hj => by
        rw [aemp_cavityFieldVec_pi_div_two t q p.1 p.2 (σ r) hj, hg]
    rw [heq] at h
    exact h
  have hm : ∀ (j : Fin M) (p : SmartPathDisorder N M × (Fin M → ℝ)),
      Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
        g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j) := fun j p =>
    hgm.comp (f := fun x : SmartPathState N M × (Fin M → ℝ) =>
      ((p.1, x.1), √q * p.2 j + √(1 - q) * x.2 j))
      ((measurable_const.prodMk (measurable_fst)).prodMk (by fun_prop))
  have h := integral_integral_pi_le_mul_sum_add (R := R) (J := J) (P :=
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (μ := fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) p.1 p.2))
    (h := fun j p x => g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)) hm
    (fun j p x => hg0 _ _ _) (fun j p x => hgC _ _ _) (fun p σ => sq_nonneg _)
    (a := 2 * ((Fintype.card R : ℝ) * J.card)) (by positivity) hpt hFint hFle
  refine h.trans (le_of_eq ?_)
  ring

/-! ### The second moment of the energy speed with a background angle -/

section Background

variable {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} {J : Finset (Fin M)} {c α : ℝ} {γ : ℝ → ℝ}

/-- **The empirical field of a removed constraint, with background angle (glued copies).** On
glued copies of `(z, ξ̂)` the empirical field `A(Y_j)` of a removed constraint `j ∈ J` at the angle
`π / 2` is `c ∑_{k ∈ Jᶜ} u(Y_k, θ''_j) - γ(θ''_j)`, `Y_k` the fields at the background angle of the
first copy and `θ''_j = √q z''_j + √(1 - q) ξ̂''_j` the fresh field of the second. -/
theorem aemp_cavityFieldVecBg_glue (t q φ : ℝ) (ω : SmartPathDisorder N M) (z z'' : Fin M → ℝ)
    (a : SmartPathState N M) (ξ ξ'' : Fin M → ℝ) {j : Fin M} (hj : j ∈ J) :
    Aemp[c, u, γ, Jᶜ, cavityFieldVecBg J t q φ (Real.pi / 2) ω
        (fun i => if i ∈ J then z'' i else z i) (a, fun i => if i ∈ J then ξ'' i else ξ i) j,
      fun k => cavityFieldVecBg J t q φ (Real.pi / 2) ω (fun i => if i ∈ J then z'' i else z i)
        (a, fun i => if i ∈ J then ξ'' i else ξ i) k] =
      c * ∑ k ∈ Jᶜ, u (cavityFieldVecBg ∅ t q φ φ ω z (a, ξ) k) (√q * z'' j + √(1 - q) * ξ'' j) -
        γ (√q * z'' j + √(1 - q) * ξ'' j) := by
  rw [cavityFieldVecBg_glue_of_mem hj]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by
    simp only [cavityFieldVecBg_glue_of_notMem (Finset.mem_compl.1 hk)]

/-- **The squared empirical field as an observable of the extended state.**
`g(p, x, y) = A(y)²` for `A(y) = c ∑_{k ∈ K} u(Y_k, y) - γ(y)`, `Y` the fields
`cavityFieldVecBg ∅ t q φ φ` of the quenched variable `p = (ω, z)` and the extended state
`x = (a, ξ̂)`, is measurable, nonnegative and bounded by `(2 α D)²` when `|u| ≤ D`, `|γ| ≤ α D` and
`α = c |K|`. -/
theorem exists_sq_aempBg_observable (hu : PairPotential u w w₁ D) (hc : 0 ≤ c)
    {K : Finset (Fin M)} (hα : α = c * K.card) (hγm : Measurable γ) (hγb : ∀ y, |γ y| ≤ α * D)
    (t q φ : ℝ) :
    ∃ g : SmartPathDisorder N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ → ℝ,
      (∀ p x y, g p x y =
        (c * ∑ k ∈ K, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 x k) y - γ y) ^ 2) ∧
      Measurable (fun r : ((SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ))) × ℝ => g r.1.1 r.1.2 r.2) ∧
      (∀ p x y, 0 ≤ g p x y) ∧ ∀ p x y, g p x y ≤ (2 * (α * D)) ^ 2 := by
  have hD : 0 ≤ D := hu.D_nonneg
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  refine ⟨fun p x y => (c * ∑ k ∈ K, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 x k) y - γ y) ^ 2,
    fun _ _ _ => rfl, ?_, fun p x y => sq_nonneg _, fun p x y => ?_⟩
  · have hY : Measurable fun r : ((SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ))) × ℝ =>
        cavityFieldVecBg ∅ t q φ φ r.1.1.1 r.1.1.2 r.1.2 :=
      measurable_cavityFieldVecBg_comp ∅ t q φ φ (by fun_prop) (by fun_prop) (by fun_prop)
    refine (((Finset.measurable_sum _ fun k _ => ?_).const_mul c).sub
      (hγm.comp measurable_snd)).pow_const 2
    exact hum.comp (((measurable_pi_apply k).comp hY).prodMk measurable_snd)
  · have h1 : |c * ∑ k ∈ K, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 x k) y| ≤ α * D := by
      rw [abs_mul, abs_of_nonneg hc, hα, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hc
      refine (Finset.sum_le_card_nsmul _ _ D fun k _ => hu.abs_le _ _).trans ?_
      rw [nsmul_eq_mul]
    have h2 : |c * ∑ k ∈ K, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 x k) y - γ y| ≤ 2 * (α * D) :=
      (abs_sub _ _).trans (by linarith [hγb y])
    have h := abs_le.1 h2
    exact sq_le_sq' h.1 h.2

/-- **The doubled Gibbs law is a probability measure.** The energy of the deleted system at the
background angle `φ` on the extended state, plus the tilt `∑_{j ∈ J} γ(θ''_j)` of the second copy,
is a bounded-above measurable energy on a nonzero finite base law. -/
theorem isProbabilityMeasure_tilted_cavityFieldEnergyBg_add_tilt {V : (Fin M → ℝ) → ℝ}
    (hVm : Measurable V) {B₀ : ℝ} (hB₀ : ∀ S, V S ≤ B₀) {γ : ℝ → ℝ} (hγm : Measurable γ)
    {B : ℝ} (hγb : ∀ y, |γ y| ≤ B) (J : Finset (Fin M)) (t q φ : ℝ)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    (p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) :
    IsProbabilityMeasure ((((smartBase[ρ, M]).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
        cavityFieldEnergyBg V ∅ t q φ φ p.1.1 p.1.2 x.1 +
          ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i)) := by
  have h2 : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
      fun b : Fin M → ℝ => ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * b i)) :=
    isProbabilityMeasure_tilted_of_ae_le (C := J.card * B)
      (Finset.measurable_sum _ fun i _ => hγm.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun b => (Finset.sum_le_card_nsmul _ _ B fun i _ =>
        (le_abs_self _).trans (hγb _)).trans (by simp))
  have h1 := isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := ρ) hVm hB₀ ∅ t q φ φ p.1
  rw [← Measure.tilted_prod_tilted (f := fun a : SmartPathState N M × (Fin M → ℝ) =>
    cavityFieldEnergyBg V ∅ t q φ φ p.1.1 p.1.2 a)
    (g := fun b : Fin M → ℝ => ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * b i))]
  infer_instance

/-- **One removed field has a bounded second moment, with background angle** (the model part of
(5.75), (5.65)).  The quenched variable is `p = (ω, z)`, the state is the extended state
`x = (a, ξ̂)` and the removed block is a second glued copy `(z'', ξ̂'')`.  Let `g(p, x, y)` be a
bounded nonnegative observable of the fresh coordinate `y = θ''_j = √q z''_j + √(1 - q) ξ̂''_j` of a
removed constraint `j ∈ J`.  If its average under the extended Gibbs law of the deleted energy `VK`
(angle `φ` off `J`) is at most `Sb` for every `y`, then its average under the doubled Gibbs law
(in which the block `θ''_J` is tilted by `e^{∑ γ(θ''_j)}`, `|γ| ≤ B`) is at most `exp (2 B) Sb`. -/
theorem integrable_and_integral_integral_tilted_interp_zero_leBg (hu : PairPotential u w w₁ D)
    (hγm : Measurable γ) {B : ℝ} (hγb : ∀ y, |γ y| ≤ B) {q : ℝ} (t φ : ℝ)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    {g : SmartPathDisorder N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ → ℝ}
    (hgm : Measurable fun r : ((SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ))) × ℝ => g r.1.1 r.1.2 r.2) {C : ℝ}
    (hg0 : ∀ p x y, 0 ≤ g p x y) (hgC : ∀ p x y, g p x y ≤ C) {Sb : ℝ}
    (hS : ∀ y, ∫ p, ∫ x, g p x y ∂(((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1 p.2))
        ∂(P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤ Sb)
    {j : Fin M} (hj : j ∈ J) :
    Integrable (fun p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ) =>
      ∫ x : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ),
        g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
      ∂((((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
          cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
            ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i)))
      ((P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ∧
    ∫ p, ∫ x : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ),
        g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
      ∂((((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
          cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
            ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i))
      ∂((P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤ Real.exp (2 * B) * Sb := by
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have hVm : Measurable (VK[c, u, Jᶜ] : (Fin M → ℝ) → ℝ) :=
    (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
      hum.comp ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂))).const_mul _
  have hVb : ∀ S : Fin M → ℝ, VK[c, u, Jᶜ] S ≤ |c| / 2 * (Jᶜ.card : ℝ) ^ 2 * D := fun S =>
    (le_abs_self _).trans (abs_pairFieldSum_le hu.abs_le Jᶜ S)
  have hprob := fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := ρ) hVm hVb ∅ t q φ φ p
  have hE : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) =>
      cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ r.1.1 r.1.2 r.2 :=
    measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hmodel := integral_integral_integral_prod_pi_tilted_comp_le (P := P.prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (μα := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1 p.2 x) hE hprob
    (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) hθ hγm hγb hj hgm hg0 hgC hS
  have hYm : Measurable fun r : ((SmartPathDisorder N M × (Fin M → ℝ)) ×
      (Fin M → ℝ)) × ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) =>
      g r.1.1 r.2.1 (√q * r.1.2 j + √(1 - q) * r.2.2 j) :=
    hgm.comp (f := fun r : ((SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) ×
        ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) =>
      ((r.1.1, r.2.1), √q * r.1.2 j + √(1 - q) * r.2.2 j))
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        (by fun_prop))
  have hE₂ : Measurable fun r : ((SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) ×
      ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) =>
      cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ r.1.1.1 r.1.1.2 r.2.1 +
        ∑ i ∈ J, γ (√q * r.1.2 i + √(1 - q) * r.2.2 i) := by
    refine Measurable.add (hE.comp (f := fun r : ((SmartPathDisorder N M × (Fin M → ℝ)) ×
        (Fin M → ℝ)) × ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) =>
        (r.1.1, r.2.1)) (by fun_prop)) (Finset.measurable_sum _ fun i _ => ?_)
    exact hγm.comp (by fun_prop)
  have hmeas := measurable_integral_tilted_dep (Ω := (SmartPathDisorder N M × (Fin M → ℝ)) ×
    (Fin M → ℝ)) (α := (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ))
    (μ := ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (e := fun p x => cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
      ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i))
    (Y := fun p x => g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)) hE₂ hYm
  have hbound : ∀ p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ),
      ‖∫ x : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ),
        g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
      ∂((((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
          cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
            ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i))‖ ≤ C := fun p => by
    have := isProbabilityMeasure_tilted_cavityFieldEnergyBg_add_tilt (ρ := ρ) hVm hVb hγm hγb J
      t q φ p
    simpa using norm_integral_le_of_norm_le_const (C := C)
      (μ := (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
          cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
            ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i))
      (f := fun x => g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j))
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg0 _ _ _)]; exact hgC _ _ _)
  have hint := Integrable.of_bound (C := C) (μ := (P.prod (Measure.pi fun _ : Fin M =>
    gaussianReal 0 1)).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    hmeas.aestronglyMeasurable (ae_of_all _ hbound)
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  exact hmodel

/-- **The second moment of the energy speed at `s = 0`, with background angle: the model part of
(5.75)--(5.76).**  Let `Sb` bound `y ↦ E⟨A(y)²⟩` for the *extended deleted system* (the energy
`VK[c, u, K]` on the extended state at the background angle `φ`, the book's (5.65) for the
interpolating deleted system).  Then `ν_0(G²) ≤ 2 (n|J|)² e^{2αD} Sb + 2 (n (c/2) |J|² D)²` for
`G = ∑_ℓ (V₁ - V₀)(Y^ℓ)`.  The proof is `integral_integral_pi_tilted_interp_zero_speed_sq_le` after
the gluing `integral_integral_pi_tilted_comp_glue`: the quenched variable is `(ω, z)`, the state is
`(a, ξ̂)` and the removed block `(z'', ξ̂'')` is the fresh pair. -/
theorem integral_integral_pi_tilted_interp_zero_speed_sq_leBg
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {R : Type*} [Fintype R]
    {K : Finset (Fin M)} (hK : K = Jᶜ) (hc : 0 ≤ c) (hα : α = c * K.card) (hγm : Measurable γ)
    (hγb : ∀ y, |γ y| ≤ α * D) {q : ℝ} (t φ : ℝ) {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] [NeZero ρ] {P : Measure (SmartPathDisorder N M)}
    [IsProbabilityMeasure P] {Sb : ℝ}
    (hSb : ∀ y, ∫ p, ∫ x, (c * ∑ k ∈ K, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 x k) y - γ y) ^ 2
      ∂(((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ p.1 p.2))
      ∂(P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤ Sb) :
    𝔼νBg⟨(∑ r, (interpFieldEnergy c u γ J 1 (fun k => cavityFieldVecBg J t q φ (Real.pi / 2)
          p.1 p.2 (σ r) k) -
        interpFieldEnergy c u γ J 0 (fun k => cavityFieldVecBg J t q φ (Real.pi / 2)
          p.1 p.2 (σ r) k))) ^ 2⟩[p, σ; ρ, R, interpFieldEnergy c u γ J 0, J, t, q, φ,
        Real.pi / 2, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤
      2 * ((Fintype.card R : ℝ) * J.card) ^ 2 * Real.exp (2 * (α * D)) * Sb +
        2 * ((Fintype.card R : ℝ) * (c / 2 * J.card ^ 2 * D)) ^ 2 := by
  subst hK
  have hD : 0 ≤ D := hu.D_nonneg
  obtain ⟨g, hg, hgm, hg0, hgC⟩ := exists_sq_aempBg_observable (N := N) hu hc hα hγm hγb t q φ
  have hS : ∀ y, ∫ p, ∫ x, g p x y ∂(((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1 p.2))
        ∂(P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤ Sb :=
    fun y => by simpa only [hg] using hSb y
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have hVm : Measurable (VK[c, u, Jᶜ] : (Fin M → ℝ) → ℝ) :=
    (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
      hum.comp ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂))).const_mul _
  have hint0 : Measurable (interpFieldEnergy c u γ J 0) := measurable_interpFieldEnergy hum hγm 0
  have hEm := measurable_cavityFieldEnergyBg (N := N) hint0 J t q φ (Real.pi / 2)
  have hYm : ∀ r : R, Measurable fun x : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) =>
      cavityFieldVecBg J t q φ (Real.pi / 2) x.1.1 x.1.2 (x.2 r) :=
    fun r => measurable_cavityFieldVecBg_comp J t q φ (Real.pi / 2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hH : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) =>
      (∑ r', (interpFieldEnergy c u γ J 1 (fun k => cavityFieldVecBg J t q φ (Real.pi / 2)
          r.1.1 r.1.2 (r.2 r') k) -
        interpFieldEnergy c u γ J 0 (fun k => cavityFieldVecBg J t q φ (Real.pi / 2)
          r.1.1 r.1.2 (r.2 r') k))) ^ 2 := by
    refine (Finset.measurable_sum _ fun r' _ => ?_).pow_const 2
    exact ((measurable_interpFieldEnergy hum hγm 1).comp (hYm r')).sub
      (hint0.comp (hYm r'))
  have hmeasE₂ : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      ∑ j ∈ J, γ (√q * p.1 j + √(1 - q) * p.2 j) :=
    Finset.measurable_sum _ fun j _ => hγm.comp (by fun_prop)
  refine (integral_integral_pi_tilted_comp_glue J (E₁ := fun p x =>
    cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1 p.2 x)
    (E₂ := fun z'' ξ'' => ∑ j ∈ J, γ (√q * z'' j + √(1 - q) * ξ'' j))
    (fun ω z z'' a ξ ξ'' => cavityFieldEnergyBg_interpFieldEnergy_zero_glue t q φ ω z z'' a ξ ξ'')
    hEm (H := fun p σ => (∑ r, (interpFieldEnergy c u γ J 1 (fun k =>
          cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r) k) -
        interpFieldEnergy c u γ J 0 (fun k => cavityFieldVecBg J t q φ (Real.pi / 2)
          p.1 p.2 (σ r) k))) ^ 2) hH).le.trans ?_
  have hVb : ∀ S : Fin M → ℝ, VK[c, u, Jᶜ] S ≤ |c| / 2 * (Jᶜ.card : ℝ) ^ 2 * D := fun S =>
    (le_abs_self _).trans (abs_pairFieldSum_le hu.abs_le Jᶜ S)
  have hprobp := fun p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ) =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg_add_tilt (ρ := ρ) hVm hVb hγm hγb J t q φ p
  obtain ⟨hFint, hFle⟩ : (∀ j ∈ J, Integrable
      (fun p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ) =>
        ∫ x : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ),
          g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
        ∂((((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
            cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
              ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i)))
        ((P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ∧
      ∀ j ∈ J, ∫ p, ∫ x : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ),
          g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)
        ∂((((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
            cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
              ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i))
        ∂((P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤ Real.exp (2 * (α * D)) * Sb :=
    ⟨fun j hj => (integrable_and_integral_integral_tilted_interp_zero_leBg hu hγm hγb t φ hgm
      hg0 hgC hS hj).1, fun j hj => (integrable_and_integral_integral_tilted_interp_zero_leBg hu
      hγm hγb t φ hgm hg0 hgC hS hj).2⟩
  have hpt : ∀ (p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ))
      (σ : R → (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)),
      (∑ r, (interpFieldEnergy c u γ J 1 (fun k => cavityFieldVecBg J t q φ (Real.pi / 2) p.1.1
          (fun i => if i ∈ J then p.2 i else p.1.2 i)
          ((σ r).1.1, fun i => if i ∈ J then (σ r).2 i else (σ r).1.2 i) k) -
        interpFieldEnergy c u γ J 0 (fun k => cavityFieldVecBg J t q φ (Real.pi / 2) p.1.1
          (fun i => if i ∈ J then p.2 i else p.1.2 i)
          ((σ r).1.1, fun i => if i ∈ J then (σ r).2 i else (σ r).1.2 i) k))) ^ 2 ≤
      2 * ((Fintype.card R : ℝ) * J.card) * ∑ r, ∑ j ∈ J,
        g p.1 (σ r).1 (√q * p.2 j + √(1 - q) * (σ r).2 j) +
        2 * ((Fintype.card R : ℝ) * (c / 2 * J.card ^ 2 * D)) ^ 2 := fun p σ => by
    have h := sq_sum_interpFieldEnergy_sub_le hu.abs_le hsymm hc (γ := γ) (J := J)
      (fun r k => cavityFieldVecBg J t q φ (Real.pi / 2) p.1.1
        (fun i => if i ∈ J then p.2 i else p.1.2 i)
        ((σ r).1.1, fun i => if i ∈ J then (σ r).2 i else (σ r).1.2 i) k)
    have heq : ∑ r, ∑ j ∈ J, (Aemp[c, u, γ, Jᶜ,
        cavityFieldVecBg J t q φ (Real.pi / 2) p.1.1 (fun i => if i ∈ J then p.2 i else p.1.2 i)
          ((σ r).1.1, fun i => if i ∈ J then (σ r).2 i else (σ r).1.2 i) j,
        fun k => cavityFieldVecBg J t q φ (Real.pi / 2) p.1.1
          (fun i => if i ∈ J then p.2 i else p.1.2 i)
          ((σ r).1.1, fun i => if i ∈ J then (σ r).2 i else (σ r).1.2 i) k]) ^ 2 =
        ∑ r, ∑ j ∈ J, g p.1 (σ r).1 (√q * p.2 j + √(1 - q) * (σ r).2 j) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j hj => by
        rw [aemp_cavityFieldVecBg_glue t q φ p.1.1 p.1.2 p.2 (σ r).1.1 (σ r).1.2 (σ r).2 hj, hg]
    rw [heq] at h
    exact h
  have hm : ∀ (j : Fin M) (p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)),
      Measurable fun x : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ) =>
        g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j) := fun j p =>
    hgm.comp (f := fun x : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ) =>
      ((p.1, x.1), √q * p.2 j + √(1 - q) * x.2 j))
      ((measurable_const.prodMk measurable_fst).prodMk (by fun_prop))
  have h := integral_integral_pi_le_mul_sum_add (R := R) (J := J) (P :=
      (P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (μ := fun p : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ) =>
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
          cavityFieldEnergyBg (VK[c, u, Jᶜ]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
            ∑ i ∈ J, γ (√q * p.2 i + √(1 - q) * x.2 i))
    (h := fun j p x => g p.1 x.1 (√q * p.2 j + √(1 - q) * x.2 j)) hm
    (fun j p x => hg0 _ _ _) (fun j p x => hgC _ _ _) (fun p σ => sq_nonneg _)
    (a := 2 * ((Fintype.card R : ℝ) * J.card)) (by positivity) hpt hFint hFle
  refine h.trans (le_of_eq ?_)
  ring

end Background

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# Symmetry between the active constraints in the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, the beginning of the proof of Theorem 5.4.3,
(5.51)--(5.53). For the set `K` of active constraints, the empirical field is
`A(y) = N⁻¹ ∑_{k ∈ K} u(S_k, y) - γ(y)` (5.51). The constraints in `K` are exchangeable, so
`E⟨A(y)²⟩ = E⟨(α u(S_{k₀}, y) - γ(y)) A(y)⟩` for each `k₀ ∈ K`; removing the constraint `k₀` from
`A` costs at most `N⁻¹ D` (5.52), which gives (5.53).

* `SpinGlasses.PairPotential.measurable_uncurry`: the two-body potential is measurable;
* `SpinGlasses.measurable_empiricalField`, `SpinGlasses.abs_empiricalField_le`: `A(y)` is
  measurable and `|A(y)| ≤ 2 α D`;
* `SpinGlasses.integral_integral_tilted_sq_le`: a bounded observable has second moment `≤ C²`;
* `SpinGlasses.integral_integral_tilted_sq_sum_eq`: the symmetry step, in a general form;
* `SpinGlasses.sq_empiricalField_le_cavity_term`: (5.53).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

/-! ### Notation (file-local)

`VK[c, u, K]` is the two-body field energy on the active constraints `K` (the book's `H_{N,M-3}`);
`Aemp[c, u, γ, J, y, S]` is `A(y) = N⁻¹ ∑_{k ∈ J} u(S_k, y) - γ(y)` of (5.51);
`𝔼⟨F⟩[ω, x; V, t, P]` is `E⟨F⟩` for the smart-path Gibbs law of the field energy `V`, where the
identifiers `ω, x` name the disorder and the state in the observable `F` (the book's `E⟨·⟩_{t,~}`
for `V = VK[c, u, K]`). -/

local notation "VK[" c ", " u ", " K "]" =>
  fun S : Fin _ → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ Finset.erase K k₁, u (S k₁) (S k₂)

local notation "Aemp[" c ", " u ", " γ ", " J ", " y ", " S "]" =>
  c * ∑ k ∈ J, u (S k) y - γ y

local macro "𝔼⟨" F:term "⟩[" ω:ident ", " x:ident "; " V:term ", " t:term ", " P:term "]" : term =>
  `(∫ $ω:ident, ∫ $x:ident, $F ∂((smartPathBase _ _).tilted (smartPathFieldEnergy $V $t $ω)) ∂$P)

section Model

variable {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- The two-body potential of a `PairPotential` is measurable (it is differentiable). -/
theorem PairPotential.measurable_uncurry (hu : PairPotential u w w₁ D) :
    Measurable (uncurry u) :=
  (continuous_iff_continuousAt.2 fun p => (hu.hasFDerivAt p.1 p.2).continuousAt).measurable

/-! ### Elementary bounds -/

/-- `|A(y)| ≤ 2 α D` for the empirical field `A` of (5.51), summed over any finite set `J` of
constraints with `c |J| ≤ α`, when `|u| ≤ D` and `|γ| ≤ α D`. -/
theorem abs_empiricalField_le {ι : Type*} (hu : ∀ x y, |u x y| ≤ D) {c α : ℝ} (hc : 0 ≤ c)
    {J : Finset ι} (hα : c * J.card ≤ α) {γ : ℝ → ℝ} (hγb : ∀ y, |γ y| ≤ α * D) (S : ι → ℝ)
    (y : ℝ) : |Aemp[c, u, γ, J, y, S]| ≤ 2 * (α * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have h1 : |c * ∑ k ∈ J, u (S k) y| ≤ α * D := by
    rw [abs_mul, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ D fun k _ => hu _ _)) hc).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hα hD
  exact (abs_sub _ _).trans (by linarith [hγb y])

/-- The empirical field `A(y)` of (5.51) is jointly measurable in the disorder and the state. -/
theorem measurable_empiricalField (hu : Measurable (uncurry u)) (c : ℝ) (γ : ℝ → ℝ) (y t : ℝ)
    (J : Finset (Fin M)) : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      Aemp[c, u, γ, J, y, smartPathField t p.1 p.2] :=
  ((Finset.measurable_sum J fun k _ => hu.comp ((measurable_smartPathField t k).prodMk
    measurable_const)).const_mul c).sub_const (γ y)

/-- A bounded observable has second moment at most the square of its bound, for any energy
bounded above (so that every Gibbs law is a probability measure) and any probability disorder. -/
theorem integral_integral_tilted_sq_le {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    {F : SmartPathDisorder N M → SmartPathState N M → ℝ} {C : ℝ} (hC : ∀ ω x, |F ω x| ≤ C)
    (t : ℝ) : 0 ≤ 𝔼⟨F ω x ^ 2⟩[ω, x; V, t, P] ∧ 𝔼⟨F ω x ^ 2⟩[ω, x; V, t, P] ≤ C ^ 2 := by
  have := fun ω => isProbabilityMeasure_tilted_smartPathFieldEnergy
    (μ := smartPathBase N M) hVm hB ω t
  exact integral_integral_sq_le_of_abs_le hC

/-! ### (a) Symmetry between the active constraints, (5.53) -/

/-- **The symmetry step of (5.53), general form.** For a field energy `V` invariant under the
permutations of the field vector that stabilize `K`, an exchangeable law of the old rows and any
bounded measurable `f`,
`E⟨(c ∑_{k∈K} f(S_k) - g)²⟩ = E⟨(c |K| f(S_{k₀}) - g)(c ∑_{k∈K} f(S_k) - g)⟩` for every `k₀ ∈ K`. -/
theorem integral_integral_tilted_sq_sum_eq {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) {K : Finset (Fin M)}
    (hV : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → ∀ S, V (S ∘ π) = V S)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hPold : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
      Pold.map (fun g l => g (π l)) = Pold)
    (v : ℝ≥0) {f : ℝ → ℝ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ z, |f z| ≤ C) (c g : ℝ)
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) (t : ℝ) :
    𝔼⟨(c * ∑ k ∈ K, f (smartPathField t ω x k) - g) ^ 2⟩[ω, x; V, t, smartPathDisorder Pold v] =
      𝔼⟨(c * K.card * f (smartPathField t ω x k₀) - g) *
        (c * ∑ k ∈ K, f (smartPathField t ω x k) - g)⟩[ω, x; V, t, smartPathDisorder Pold v] := by
  have hP : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hprob : ∀ ω, IsProbabilityMeasure
      ((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) := fun ω =>
    isProbabilityMeasure_tilted_smartPathFieldEnergy hVm hB ω t
  have hEm := measurable_smartPathFieldEnergy (N := N) hVm t
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Fin M → SmartPathDisorder N M → SmartPathState N M → ℝ,
      ∀ k ω x, Ψ k ω x = (c * K.card * f (smartPathField t ω x k) - g) *
        (c * ∑ j ∈ K, f (smartPathField t ω x j) - g) := ⟨_, fun _ _ _ => rfl⟩
  have hfS (k : Fin M) : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      f (smartPathField t p.1 p.2 k) := hfm.comp (measurable_smartPathField t k)
  have hmeas (k : Fin M) : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      Ψ k p.1 p.2 := by
    simp only [hΨ]
    exact (((hfS k).const_mul _).sub_const g).mul
      (((Finset.measurable_sum K fun j _ => hfS j).const_mul c).sub_const g)
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, ∀ k ω x, |Ψ k ω x| ≤ Mb := by
    refine ⟨(|c| * K.card * C + |g|) * (|c| * K.card * C + |g|), fun k ω x => ?_⟩
    rw [hΨ, abs_mul]
    have hC : 0 ≤ C := (abs_nonneg _).trans (hfb 0)
    have h1 : |c * K.card * f (smartPathField t ω x k) - g| ≤ |c| * K.card * C + |g| := by
      have h := abs_sub (c * K.card * f (smartPathField t ω x k)) g
      have h' : |c * K.card * f (smartPathField t ω x k)| ≤ |c| * K.card * C := by
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hfb _) (by positivity)
      linarith
    have h2 : |c * ∑ j ∈ K, f (smartPathField t ω x j) - g| ≤ |c| * K.card * C + |g| := by
      have h := abs_sub (c * ∑ j ∈ K, f (smartPathField t ω x j)) g
      have h' : |c * ∑ j ∈ K, f (smartPathField t ω x j)| ≤ |c| * K.card * C := by
        rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg c)
        exact (Finset.sum_le_card_nsmul _ _ C fun j _ => hfb _).trans_eq (nsmul_eq_mul _ _)
      linarith
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hsl (k : Fin M) (ω : SmartPathDisorder N M) : Measurable (Ψ k ω) :=
    (hmeas k).comp (f := fun x => (ω, x)) (measurable_const.prodMk measurable_id)
  have hin (k : Fin M) (ω : SmartPathDisorder N M) :
      Integrable (Ψ k ω) ((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) := by
    have := hprob ω
    exact integrable_of_measurable_bound (hsl k ω) (hMb k ω)
  have hout (k : Fin M) : Integrable (fun ω => ∫ x, Ψ k ω x
      ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω))) (smartPathDisorder Pold v) :=
    integrable_integral_tilted_of_abs_le hEm (hmeas k) hprob (hMb k)
  have hsym : ∀ k ∈ K, ∫ ω, ∫ x, Ψ k₀ ω x
      ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂(smartPathDisorder Pold v) =
      ∫ ω, ∫ x, Ψ k ω x
      ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂(smartPathDisorder Pold v) := by
    intro k hk
    have hπ : ∀ j ∈ K, Equiv.swap k₀ k j ∈ K := fun j hj => by
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    refine integral_integral_tilted_comp_equiv (E := fun ω x => smartPathFieldEnergy V t ω x)
      (smartPathDisorderPerm (Equiv.swap k₀ k)) (smartPathStatePerm (Equiv.swap k₀ k))
      (measurePreserving_smartPathDisorderPerm v _ (hPold _ hπ))
      (measurePreserving_smartPathStatePerm _)
      (fun ω x => smartPathFieldEnergy_perm _ (fun S => hV _ hπ S) t ω x) (fun ω x => ?_)
    rw [hΨ, hΨ]
    simp only [smartPathField_perm, Equiv.swap_apply_left]
    rw [Finset.sum_equiv (Equiv.swap k₀ k) (t := K)
      (g := fun j => f (smartPathField t ω x j)) (fun j => ⟨hπ j, fun h => by
        simpa using hπ _ h⟩) fun j _ => rfl]
  have hsum : ∀ ω x, ∑ k ∈ K, Ψ k ω x =
      K.card * (c * ∑ j ∈ K, f (smartPathField t ω x j) - g) ^ 2 := by
    intro ω x
    simp only [hΨ]
    rw [← Finset.sum_mul]
    have : ∑ k ∈ K, (c * K.card * f (smartPathField t ω x k) - g) =
        K.card * (c * ∑ j ∈ K, f (smartPathField t ω x j) - g) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [this]; ring
  have hKpos : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨k₀, hk₀⟩).ne'
  have hR : 𝔼⟨(c * K.card * f (smartPathField t ω x k₀) - g) *
        (c * ∑ k ∈ K, f (smartPathField t ω x k) - g)⟩[ω, x; V, t, smartPathDisorder Pold v] =
      ∫ ω, ∫ x, Ψ k₀ ω x
        ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂(smartPathDisorder Pold v) := by
    simp only [hΨ]
  rw [hR]
  refine mul_left_cancel₀ hKpos ?_
  calc (K.card : ℝ) * 𝔼⟨(c * ∑ k ∈ K, f (smartPathField t ω x k) - g) ^ 2⟩[ω, x; V, t,
          smartPathDisorder Pold v]
      = ∫ ω, ∫ x, ∑ k ∈ K, Ψ k ω x
          ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω))
          ∂(smartPathDisorder Pold v) := by
        simp only [hsum, integral_const_mul]
    _ = ∑ k ∈ K, ∫ ω, ∫ x, Ψ k ω x
          ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂(smartPathDisorder Pold v) :=
        integral_integral_finset_sum_dep (smartPathDisorder Pold v)
          (fun ω => (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) K Ψ
          (fun k _ => hin k) (fun k _ => hout k)
    _ = ∑ k ∈ K, ∫ ω, ∫ x, Ψ k₀ ω x
          ∂((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂(smartPathDisorder Pold v) :=
        Finset.sum_congr rfl fun k hk => (hsym k hk).symm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **(5.53).** `E⟨A(y)²⟩_{t,~} ≤ E⟨(α u(S_{k₀}, y) - γ(y)) A_*(y)⟩_{t,~} + 2 αD · cD`, where `A_*`
omits the constraint `k₀` (so `|A - A_*| ≤ cD`, (5.52)). Book hypotheses used: exchangeable rows
and `|u| ≤ D`; the symmetry of `u` is not needed here. -/
theorem sq_empiricalField_le_cavity_term (hu : PairPotential u w w₁ D) {K : Finset (Fin M)}
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsProbabilityMeasure Pold]
    (hPold : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
      Pold.map (fun g l => g (π l)) = Pold)
    (v : ℝ≥0) {c α : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (hα : α = c * K.card) {γ : ℝ → ℝ}
    (hγb : ∀ y, |γ y| ≤ α * D) (t y : ℝ) :
    𝔼⟨Aemp[c, u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K], t,
        smartPathDisorder Pold v] ≤
      𝔼⟨(α * u (smartPathField t ω x k₀) y - γ y) *
        Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x]⟩[ω, x; VK[c, u, K], t,
          smartPathDisorder Pold v] + 2 * (α * D) * (c * D) := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hD := hu.D_nonneg
  have hP : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hV := hu.toFieldOn (M := M) c K
  have hVm : Measurable (VK[c, u, K] : (Fin M → ℝ) → ℝ) := hV.measurable
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ |c| * (K.card : ℝ) ^ 2 * D / 2 :=
    fun S => hV.le S
  have hfm : Measurable fun z => u z y :=
    hu.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  have ha := integral_integral_tilted_sq_sum_eq hVm hB
    (fun π hπ S => pairFieldSum_comp_perm c u π hπ S) hPold v hfm (fun z => hu.abs_le z y) c (γ y)
    hk₀ t
  rw [← hα] at ha
  refine ha.trans_le ?_
  have hprob : ∀ ω, IsProbabilityMeasure
      ((smartPathBase N M).tilted (smartPathFieldEnergy (VK[c, u, K]) t ω)) := fun ω =>
    isProbabilityMeasure_tilted_smartPathFieldEnergy hVm hB ω t
  have hEm := measurable_smartPathFieldEnergy (N := N) hVm t
  have hS (k : Fin M) : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      u (smartPathField t p.1 p.2 k) y := hfm.comp (measurable_smartPathField t k)
  have hA (J : Finset (Fin M)) := measurable_empiricalField (N := N) hu.measurable_uncurry c γ y t J
  have hF0 : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      α * u (smartPathField t p.1 p.2 k₀) y - γ y := ((hS k₀).const_mul α).sub_const (γ y)
  have hF0b : ∀ (ω : SmartPathDisorder N M) (x : SmartPathState N M),
      |α * u (smartPathField t ω x k₀) y - γ y| ≤ 2 * (α * D) := fun ω x => by
    refine (abs_sub _ _).trans ?_
    have : |α * u (smartPathField t ω x k₀) y| ≤ α * D := by
      rw [abs_mul, abs_of_nonneg hα0]
      exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) hα0
    linarith [hγb y]
  have hAb (J : Finset (Fin M)) (hJ : c * J.card ≤ α) (ω : SmartPathDisorder N M)
      (x : SmartPathState N M) :
      |Aemp[c, u, γ, J, y, smartPathField t ω x]| ≤ 2 * (α * D) :=
    abs_empiricalField_le hu.abs_le hc0 hJ hγb _ y
  have hKle : c * K.card ≤ α := hα.ge
  have hKe : c * (K.erase k₀).card ≤ α :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_erase_le)) hc0).trans hKle
  have hbd : ∀ (ω : SmartPathDisorder N M) (x : SmartPathState N M),
      0 ≤ 2 * (α * D) * (2 * (α * D)) := fun _ _ => by positivity
  refine integral_integral_tilted_le_add hEm hprob ((hF0.mul (hA K))) (hF0.mul (hA _))
    (MF := 2 * (α * D) * (2 * (α * D))) (MG := 2 * (α * D) * (2 * (α * D)))
    (fun ω x => ?_) (fun ω x => ?_) (fun ω x => ?_)
  · rw [abs_mul]
    exact mul_le_mul (hF0b ω x) (hAb K hKle ω x) (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul (hF0b ω x) (hAb _ hKe ω x) (abs_nonneg _) (by positivity)
  · have hsplit : Aemp[c, u, γ, K, y, smartPathField t ω x] =
        Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x] +
          c * u (smartPathField t ω x k₀) y := by
      rw [← Finset.add_sum_erase K _ hk₀]; ring
    have hrem : |(α * u (smartPathField t ω x k₀) y - γ y) *
        (c * u (smartPathField t ω x k₀) y)| ≤ 2 * (α * D) * (c * D) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul (hF0b ω x) (mul_le_mul_of_nonneg_left (hu.abs_le _ _) hc0)
        (by positivity) (by positivity)
    rw [hsplit, mul_add]
    linarith [le_abs_self ((α * u (smartPathField t ω x k₀) y - γ y) *
        (c * u (smartPathField t ω x k₀) y))]

end Model

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffStein
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBridge

/-!
# Gaussian integration by parts along a covariance-preserving path

Along a smart path, a Gaussian variable of the disorder is exchanged for a Gaussian variable of the
replicas, and the variance of the field of one replica stays the same. The two integrations by parts
then have the same diagonal terms with opposite signs, and only the interaction of two different
replicas remains.

## Main statements

* `ProbabilityTheory.IsStdGaussianCoord.integrable_and_integral_replicaDiff_coord_sub_coord`: the
  integration by parts for a coordinate of the disorder and a coordinate of the base law together;
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_replicaDiff_tilted_update_of_mul_self_eq_one`:
  the integration by parts for the coordinate of the disorder alone;
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_replicaDiff_of_mul_self_eq`: the integration
  by parts for an energy that is linear in the coordinate, with a slope of constant square.
-/

public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {Ω α R K : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [LinearOrder R]
  [DecidableEq K] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω}
  [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}

/-- **Gaussian integration by parts for a linear energy.** Let the energy have the derivative
`β X a` along the standard Gaussian coordinate `c` of the disorder, where `X a ^ 2 = C₀` does not
depend on `a`. Then `𝔼[c replicaDiff F X] = 2 β 𝔼[replicaPairAverage F (X ⊗ X)]`. -/
theorem IsStdGaussianCoord.integral_mul_replicaDiff_of_mul_self_eq
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hEb : ∀ ω, ∃ B, ∀ a, E ω a ≤ B) {X : α → ℝ} (hX : Measurable X) {C₀ : ℝ}
    (hXC : ∀ a, X a * X a = C₀) {β : ℝ}
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (β * X a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    ∫ ω, c ω * replicaDiff (μ.tilted (E ω)) F X ∂P =
      2 * β * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (fun a b => X a * X b) ∂P := by
  have hXb a : |X a| ≤ √C₀ := Real.abs_le_sqrt (by rw [sq, hXC])
  have hν ω : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb ω
    exact isProbabilityMeasure_tilted_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ hB)
  have h := hP.integral_mul_replicaDiff_tilted (μ := μ) hc hupd hE (E' := fun _ a => β * X a)
    ((hX.comp measurable_snd).const_mul β) hEb (D := |β| * √C₀)
    (fun _ a => abs_mul_le_mul_of_abs_le le_rfl (hXb a)) hEd hF hFb (h := fun _ => X)
    (h' := fun _ _ => 0) (hX.comp measurable_snd) measurable_const (H' := 0) (fun _ => hXb)
    (fun _ _ => abs_zero.le) fun _ a r => hasDerivAt_const r _
  have h0 ω : replicaDiff (μ.tilted (E ω)) F (fun _ => 0) = 0 := replicaDiff_zero _ F
  simpa only [h0, zero_add, replicaDiffWith_replicaDiff_eq_two_mul_replicaPairAverage _ F hF hFb X
    hX hXb C₀ β hXC, integral_const_mul] using h

/-- **Gaussian integration by parts in a coordinate of the disorder, with a slope of square one.**
The energy is `e ω a + V (Y ω a)`, and the field `Y` moves in its coordinate `k` only, with slope
`ρ ε a` along the standard Gaussian coordinate `c` of the disorder, where `ε a ^ 2 = 1`. Then
`𝔼[c replicaDiff F (ε ∂_kV(Y))] = ρ (𝔼[replicaDiff F (∂_k²V(Y) + ∂_kV(Y)²)] +
2 𝔼[replicaPairAverage F (ε ∂_kV(Y) ⊗ ε ∂_kV(Y))])`. -/
theorem IsStdGaussianCoord.integral_mul_replicaDiff_tilted_update_of_mul_self_eq_one
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {V V' V'' : (K → ℝ) → ℝ} {k : K}
    (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' (update S k r)) (V'' (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable V') (hV''m : Measurable V'') {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' S| ≤ D) (hD₂ : ∀ S, |V'' S| ≤ D₂)
    {e : Ω → α → ℝ} {Y : Ω → α → K → ℝ} (he : Measurable fun p : Ω × α => e p.1 p.2)
    (hY : Measurable fun p : Ω × α => Y p.1 p.2) (heb : ∀ ω, ∃ B', ∀ a, e ω a ≤ B')
    (he_upd : ∀ ω τ a, e (upd ω τ) a = e ω a) {ε : α → ℝ} (hε : Measurable ε)
    (hε1 : ∀ a, ε a * ε a = 1) {ρ : ℝ}
    (hY_upd : ∀ ω a, ∃ A, ∀ τ, Y (upd ω τ) a = update (Y ω a) k (A + ρ * ε a * τ))
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    ∫ ω, c ω * replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
        (fun a => ε a * V' (Y ω a)) ∂P =
      ρ * (∫ ω, replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
          (fun a => V'' (Y ω a) + V' (Y ω a) * V' (Y ω a)) ∂P +
        2 * ∫ ω, replicaPairAverage (μ.tilted fun a => e ω a + V (Y ω a)) F
          (fun a b => ε a * V' (Y ω a) * (ε b * V' (Y ω b))) ∂P) := by
  have hεb a : |ε a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (hε1 a).le
  have hE : Measurable fun p : Ω × α => e p.1 p.2 + V (Y p.1 p.2) := he.add (hVm.comp hY)
  have hYω ω : Measurable (Y ω) := hY.comp measurable_prodMk_left
  have hν ω : IsProbabilityMeasure (μ.tilted fun a => e ω a + V (Y ω a)) := by
    obtain ⟨B', hB'⟩ := heb ω
    exact isProbabilityMeasure_tilted_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun a => add_le_add (hB' a) (hB _))
  have hX : Measurable fun p : Ω × α => ε p.2 * V' (Y p.1 p.2) :=
    (hε.comp measurable_snd).mul (hV'm.comp hY)
  have hXb ω a : |ε a * V' (Y ω a)| ≤ 1 * D := abs_mul_le_mul_of_abs_le (hεb a) (hD _)
  have hVb ω a : |V' (Y ω a) * V' (Y ω a)| ≤ D * D := abs_mul_le_mul_of_abs_le (hD _) (hD _)
  have h := hP.integral_mul_replicaDiff_tilted_update (μ := μ) hc hupd hV hV' hVm hV'm hV''m hB hD
    hD₂ he hY heb he_upd (hε.const_mul ρ) hε (Bb := |ρ| * 1) (BX := 1)
    (fun a => abs_mul_le_mul_of_abs_le le_rfl (hεb a)) hεb hY_upd hF hFb
  have hbr ω := replicaDiffWith_replicaDiff_eq (μ.tilted fun a => e ω a + V (Y ω a)) F hF hFb
    (fun a => ε a * V' (Y ω a)) (hε.mul (hV'm.comp (hYω ω))) (hXb ω) ρ
  have hadd ω := replicaDiff_add (μ.tilted fun a => e ω a + V (Y ω a)) F hF.aestronglyMeasurable hFb
    (h₁ := fun a => V'' (Y ω a)) (h₂ := fun a => V' (Y ω a) * V' (Y ω a))
    (integrable_of_measurable_bound (hV''m.comp (hYω ω)) fun a => hD₂ _)
    (integrable_of_measurable_bound ((hV'm.comp (hYω ω)).mul (hV'm.comp (hYω ω))) (hVb ω))
  have hdiag := integrable_replicaDiff_tilted_of_bound (μ := μ) (P := P)
    (E := fun ω a => e ω a + V (Y ω a)) hE
    (h := fun ω a => V'' (Y ω a) + V' (Y ω a) * V' (Y ω a))
    ((hV''m.comp hY).add ((hV'm.comp hY).mul (hV'm.comp hY)))
    (fun ω a => (abs_add_le _ _).trans (add_le_add (hD₂ (Y ω a)) (hVb ω a))) hF hFb
  have hpair := integrable_replicaPairAverage_tilted_of_bound (μ := μ) (P := P)
    (E := fun ω a => e ω a + V (Y ω a)) hE
    (U := fun ω a b => ε a * V' (Y ω a) * (ε b * V' (Y ω b)))
    ((hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hX.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    (fun ω a b => abs_mul_le_mul_of_abs_le (hXb ω a) (hXb ω b)) hF hFb
  rw [h, ← integral_const_mul 2, ← integral_add hdiag (hpair.const_mul 2), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hsq a (x : ℝ) : ε a * x * (ε a * x) = x * x := by linear_combination x * x * hε1 a
  have hsq' a : ε a * (ρ * ε a) = ρ := by linear_combination ρ * hε1 a
  simp only [hsq', mul_assoc ρ, hbr, hsq, hadd]
  simp only [replicaDiff_const_mul]
  ring

/-- **Gaussian integration by parts in a coordinate of the disorder and a coordinate of the base
law.** The energy is `e ω a + V (Y ω a)`. The field `Y` moves in its coordinate `k` only, with slope
`ρ ε a` along the standard Gaussian coordinate `c` of the disorder, where `ε a ^ 2 = 1`, and with
slope `ρ'` along the standard Gaussian coordinate `d` of the base law. The observable `F` does not
depend on `d`. If `w ρ = w' ρ' = κ`, then the diagonal terms of the two integrations by parts
cancel, and
`𝔼[replicaDiff F ((w c ε - w' d) ∂_kV(Y))] =
2 κ 𝔼[replicaPairAverage F (ε ∂_kV(Y) ⊗ ε ∂_kV(Y))]`. -/
theorem IsStdGaussianCoord.integrable_and_integral_replicaDiff_coord_sub_coord
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {d : α → ℝ} {updb : α → ℝ → α} (hμ : IsStdGaussianCoord μ d updb) (hd : Integrable d μ)
    (hupdb : ∀ a, updb a (d a) = a) {V V' V'' : (K → ℝ) → ℝ} {k : K}
    (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' (update S k r)) (V'' (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable V') (hV''m : Measurable V'') {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' S| ≤ D) (hD₂ : ∀ S, |V'' S| ≤ D₂)
    {e : Ω → α → ℝ} {Y : Ω → α → K → ℝ} (he : Measurable fun p : Ω × α => e p.1 p.2)
    (hY : Measurable fun p : Ω × α => Y p.1 p.2) (heb : ∀ ω, ∃ B', ∀ a, e ω a ≤ B')
    (he_upd : ∀ ω τ a, e (upd ω τ) a = e ω a) (he_updb : ∀ ω a τ, e ω (updb a τ) = e ω a)
    {ε : α → ℝ} (hε : Measurable ε) (hε1 : ∀ a, ε a * ε a = 1) {ρ ρ' w w' κ : ℝ}
    (hw : w * ρ = κ) (hw' : w' * ρ' = κ)
    (hY_upd : ∀ ω a, ∃ A, ∀ τ, Y (upd ω τ) a = update (Y ω a) k (A + ρ * ε a * τ))
    (hY_updb : ∀ ω a, ∃ A, ∀ τ, Y ω (updb a τ) = update (Y ω a) k (A + ρ' * τ))
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hFupd : ∀ σ r τ, F (update σ r (updb (σ r) τ)) = F σ) :
    Integrable (fun ω => replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
      fun a => (w * (c ω * ε a) - w' * d a) * V' (Y ω a)) P ∧
    ∫ ω, replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
        (fun a => (w * (c ω * ε a) - w' * d a) * V' (Y ω a)) ∂P =
      2 * κ * ∫ ω, replicaPairAverage (μ.tilted fun a => e ω a + V (Y ω a)) F
        (fun a b => ε a * V' (Y ω a) * (ε b * V' (Y ω b))) ∂P := by
  have hεb a : |ε a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (hε1 a).le
  have hE : Measurable fun p : Ω × α => e p.1 p.2 + V (Y p.1 p.2) := he.add (hVm.comp hY)
  have hYω ω : Measurable (Y ω) := hY.comp measurable_prodMk_left
  have hXω ω : Measurable fun a => ε a * V' (Y ω a) := hε.mul (hV'm.comp (hYω ω))
  have hXb ω a : |ε a * V' (Y ω a)| ≤ 1 * D := abs_mul_le_mul_of_abs_le (hεb a) (hD _)
  have hpt ω : replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
      (fun a => (w * (c ω * ε a) - w' * d a) * V' (Y ω a)) =
      w * (c ω * replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F fun a => ε a * V' (Y ω a)) -
        κ * replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
          (fun a => V'' (Y ω a) + V' (Y ω a) * V' (Y ω a)) := by
    obtain ⟨B', hB'⟩ := heb ω
    have hEω : Measurable fun a => e ω a + V (Y ω a) := hE.comp measurable_prodMk_left
    have hEB : ∀ᵐ a ∂μ, e ω a + V (Y ω a) ≤ B' + B := ae_of_all _ fun a => add_le_add (hB' a) (hB _)
    have := isProbabilityMeasure_tilted_of_ae_le hEω.aemeasurable hEB
    have h := hμ.replicaDiff_tilted_mul_update (e := e ω) (Y := Y ω) (X := fun _ => 1) hd hupdb hV
      hV' hVm hV'm hV''m hB hD hD₂ (he.comp measurable_prodMk_left) (hYω ω) hB' (he_updb ω)
      (b := fun _ => ρ') measurable_const measurable_const (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ => rfl) (hY_updb ω) hF hFb hFupd
    simp only [one_mul, replicaDiff_const_mul] at h
    rw [← hw', ← mul_assoc, mul_assoc w' ρ', ← h, sub_eq_add_neg, ← neg_mul,
      ← replicaDiff_const_mul, ← replicaDiff_const_mul, ← replicaDiff_add _ F
        hF.aestronglyMeasurable hFb ((integrable_of_measurable_bound (hXω ω) (hXb ω)).const_mul _)
        (((integrable_tilted_of_ae_le hEω.aemeasurable hEB hd).mul_bdd (g := fun a => V' (Y ω a))
          (hV'm.comp (hYω ω)).aestronglyMeasurable (ae_of_all _ fun a => hD _)).const_mul _)]
    exact congrArg _ (funext fun a => by ring)
  have hdiag := integrable_replicaDiff_tilted_of_bound (μ := μ) (P := P)
    (E := fun ω a => e ω a + V (Y ω a)) hE
    (h := fun ω a => V'' (Y ω a) + V' (Y ω a) * V' (Y ω a))
    ((hV''m.comp hY).add ((hV'm.comp hY).mul (hV'm.comp hY)))
    (fun ω a => (abs_add_le _ _).trans (add_le_add (hD₂ (Y ω a))
      (abs_mul_le_mul_of_abs_le (hD _) (hD _)))) hF hFb
  have hcX : Integrable (fun ω => c ω * replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
      fun a => ε a * V' (Y ω a)) P :=
    hc.mul_bdd (integrable_replicaDiff_tilted_of_bound (E := fun ω a => e ω a + V (Y ω a)) hE
      (h := fun ω a => ε a * V' (Y ω a)) ((hε.comp measurable_snd).mul (hV'm.comp hY)) hXb hF
      hFb).aestronglyMeasurable (ae_of_all _ fun ω => by
        obtain ⟨B', hB'⟩ := heb ω
        have : IsProbabilityMeasure (μ.tilted fun a => e ω a + V (Y ω a)) :=
          isProbabilityMeasure_tilted_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
            (ae_of_all _ fun a => add_le_add (hB' a) (hB _))
        exact abs_replicaDiff_le _ F hF hFb _ (hXω ω) (hXb ω))
  simp only [hpt]
  refine ⟨(hcX.const_mul w).sub (hdiag.const_mul κ), ?_⟩
  rw [integral_sub (hcX.const_mul w) (hdiag.const_mul κ), integral_const_mul, integral_const_mul,
    hP.integral_mul_replicaDiff_tilted_update_of_mul_self_eq_one hc hupd hV hV' hVm hV'm hV''m hB hD
      hD₂ he hY heb he_upd hε hε1 hY_upd hF hFb, ← hw]
  ring

end ProbabilityTheory

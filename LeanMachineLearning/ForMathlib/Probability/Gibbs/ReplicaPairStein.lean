/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffStein
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBridge
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas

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
  by parts for an energy that is linear in the coordinate, with a slope of constant square;
* `ProbabilityTheory.IsStdGaussianCoord.integrable_and_integral_pi_tilted_coord_sub_coord`: the
  integration by parts in both coordinates for the field of one replica, with an observable that may
  depend on the rest of the disorder.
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
    have hadd := replicaDiff_add _ F hF.aestronglyMeasurable hFb
      ((integrable_of_measurable_bound (hXω ω) (hXb ω)).const_mul (w * c ω))
      (((integrable_tilted_of_ae_le hEω.aemeasurable hEB hd).mul_bdd (g := fun a => V' (Y ω a))
        (hV'm.comp (hYω ω)).aestronglyMeasurable (ae_of_all _ fun a => hD _)).const_mul (-w'))
    simp only [replicaDiff_const_mul, h] at hadd
    refine (congrArg _ (funext fun a => ?_)).trans (hadd.trans ?_)
    · ring
    · linear_combination -replicaDiff _ F (fun a => V'' (Y ω a) + V' (Y ω a) * V' (Y ω a)) * hw'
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
  subst hw
  rw [integral_sub (hcX.const_mul w) (hdiag.const_mul _), integral_const_mul, integral_const_mul,
    hP.integral_mul_replicaDiff_tilted_update_of_mul_self_eq_one hc hupd hV hV' hVm hV'm hV''m hB hD
      hD₂ he hY heb he_upd hε hε1 hY_upd hF hFb]
  ring

end ProbabilityTheory

/-! ### One replica -/

namespace ProbabilityTheory

/-- The covariance of `F X(σ_i)` with the sum of `ρ X` over the replicas, plus the average of
`ρ F W(σ_i)`. The replica `i` contributes the square of `X`. -/
private theorem integral_pi_add_replicaDiff_eq {α J : Type*} [MeasurableSpace α] [Fintype J]
    [DecidableEq J] (ν : Measure α) [IsProbabilityMeasure ν] {F : (J → α) → ℝ} (hF : Measurable F)
    {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) {X W : α → ℝ} (hX : Measurable X) (hW : Measurable W)
    {A A' : ℝ} (hXb : ∀ a, |X a| ≤ A) (hWb : ∀ a, |W a| ≤ A') (ρ : ℝ) (i : J) :
    (∫ σ, F σ * (ρ * W (σ i)) ∂(Measure.pi fun _ : J => ν)) +
        replicaDiff ν (fun σ : J → α => F σ * X (σ i)) (fun a => ρ * X a) =
      ρ * ((∫ σ, F σ * (W (σ i) + X (σ i) * X (σ i)) ∂(Measure.pi fun _ : J => ν)) +
        ((∑ j ∈ Finset.univ.erase i, ∫ σ, F σ * (X (σ i) * X (σ j)) ∂(Measure.pi fun _ => ν)) -
          Fintype.card J * ∫ σ : Option J → α, F (fun j => σ (some j)) *
            (X (σ (some i)) * X (σ none)) ∂(Measure.pi fun _ => ν))) := by
  have hm (j : J) : Measurable fun σ : J → α => F σ * (X (σ i) * X (σ j)) := by fun_prop
  have hlift (j : J) : ∫ σ : Option J → α, F (fun l => σ (some l)) *
      (X (σ (some i)) * X (σ (some j))) ∂(Measure.pi fun _ => ν) =
      ∫ σ, F σ * (X (σ i) * X (σ j)) ∂(Measure.pi fun _ : J => ν) :=
    integral_pi_comp_injective ν (Option.some_injective J)
      (fun σ : J → α => F σ * (X (σ i) * X (σ j))) (hm j).aestronglyMeasurable
  have hadd := integral_add (μ := Measure.pi fun _ : J => ν) (f := fun σ => F σ * W (σ i))
    (g := fun σ => F σ * (X (σ i) * X (σ i)))
    (integrable_of_measurable_bound (by fun_prop) fun σ =>
      abs_mul_le_mul_of_abs_le (hFb σ) (hWb _))
    (integrable_of_measurable_bound (hm i) fun σ =>
      abs_mul_le_mul_of_abs_le (hFb σ) (abs_mul_le_mul_of_abs_le (hXb _) (hXb _)))
  simp only [← mul_add] at hadd
  rw [replicaDiff_const_mul, replicaDiff_eq, hadd,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [mul_assoc, hlift, mul_left_comm _ ρ, integral_const_mul]
  ring

section OneReplica

variable {Ω α J K : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype J] [DecidableEq J]
  [DecidableEq K] {μ : Measure α} [IsFiniteMeasure μ] {P : Measure Ω}
  [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω} {d : α → ℝ} {updb : α → ℝ → α}
  {V V' V'' : (K → ℝ) → ℝ} {k : K}
  (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' (update S k r)) r)
  (hV' : ∀ S r, HasDerivAt (fun r => V' (update S k r)) (V'' (update S k r)) r)
  (hVm : Measurable V) (hV'm : Measurable V') (hV''m : Measurable V'') {B D D₂ : ℝ}
  (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' S| ≤ D) (hD₂ : ∀ S, |V'' S| ≤ D₂)
  {e : Ω → α → ℝ} {Y : Ω → α → K → ℝ} (he : Measurable (uncurry e))
  (hY : Measurable (uncurry Y)) (heb : ∀ ω, ∃ B', ∀ a, e ω a ≤ B') {ε : α → ℝ}
  (hε : Measurable ε) (hε1 : ∀ a, ε a * ε a = 1) {F : Ω → (J → α) → ℝ}
  (hF : Measurable (uncurry F)) {C : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C) (i : J)

/-- The Gibbs measure with the energy `e ω + V (Y ω)`. -/
local notation "ν[" ω "]" => Measure.tilted μ fun a => e ω a + V (Y ω a)

include hV hV' hVm hV'm hV''m hB hD hD₂ he hY heb hF hFb in
/-- The integration by parts in a coordinate of the base law, for one replica. -/
private theorem IsStdGaussianCoord.integral_pi_tilted_base_coord_mul
    (hμ : IsStdGaussianCoord μ d updb) (hd : Integrable d μ) (hupdb : ∀ a, updb a (d a) = a)
    (he_updb : ∀ ω a τ, e ω (updb a τ) = e ω a) {ρ : ℝ}
    (hY_updb : ∀ ω a, ∃ A, ∀ τ, Y ω (updb a τ) = update (Y ω a) k (A + ρ * τ))
    (hF_updb : ∀ ω σ τ, F ω (update σ i (updb (σ i) τ)) = F ω σ) (ω : Ω) :
    ∫ σ, F ω σ * (d (σ i) * V' (Y ω (σ i))) ∂(Measure.pi fun _ : J => ν[ω]) =
      ρ * ∫ σ, F ω σ * (V'' (Y ω (σ i)) + V' (Y ω (σ i)) * V' (Y ω (σ i)))
        ∂(Measure.pi fun _ : J => ν[ω]) := by
  obtain ⟨B', hB'⟩ := heb ω
  have hYω : Measurable (Y ω) := hY.of_uncurry_left
  have hYi : Measurable fun σ : J → α => Y ω (σ i) := hYω.comp (measurable_pi_apply i)
  have hline {W W' : (K → ℝ) → ℝ}
      (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (a : α) :
      HasDerivAt (fun τ => W (Y ω (updb a τ))) (ρ * W' (Y ω a)) (d a) := by
    obtain ⟨A, hA⟩ := hY_updb ω a
    have h := hasDerivAt_comp_update_const_add_mul hW (Y ω a) A ρ (d a)
    simp only [← hA, hupdb] at h
    exact h
  have h := hμ.integral_pi_tilted_mul_eq hd hupdb (E := fun a => e ω a + V (Y ω a))
    (E' := fun a => ρ * V' (Y ω a)) (he.of_uncurry_left.add (hVm.comp hYω))
    ((hV'm.comp hYω).const_mul ρ) (fun a => add_le_add (hB' a) (hB _))
    (fun a => abs_mul_le_mul_of_abs_le le_rfl (hD _))
    (fun a => by simpa only [he_updb] using (hline hV a).const_add (e ω a)) i
    (Φ := fun σ => F ω σ * V' (Y ω (σ i))) (Φ' := fun σ => F ω σ * (ρ * V'' (Y ω (σ i))))
    (hF.of_uncurry_left.mul (hV'm.comp hYi))
    (hF.of_uncurry_left.mul ((hV''m.comp hYi).const_mul ρ))
    (fun σ => abs_mul_le_mul_of_abs_le (hFb ω σ) (hD _))
    (fun σ => abs_mul_le_mul_of_abs_le (hFb ω σ) (abs_mul_le_mul_of_abs_le le_rfl (hD₂ _)))
    fun σ => by simpa only [hF_updb, update_self] using (hline hV' (σ i)).const_mul (F ω σ)
  rw [← integral_const_mul]
  simp only [mul_left_comm (F ω _)]
  exact h.trans (integral_congr_ae (ae_of_all _ fun σ => by ring))

include hV hV' hVm hV'm hV''m hB hD hD₂ he hY heb hε hε1 hF hFb in
/-- The two terms of the time derivative of the field of one replica, at a fixed disorder: the
coordinate of the base law is integrated by parts. -/
private theorem IsStdGaussianCoord.integral_pi_tilted_coord_sub_coord
    (hμ : IsStdGaussianCoord μ d updb) (hd : Integrable d μ) (hupdb : ∀ a, updb a (d a) = a)
    (he_updb : ∀ ω a τ, e ω (updb a τ) = e ω a) {ρ : ℝ}
    (hY_updb : ∀ ω a, ∃ A, ∀ τ, Y ω (updb a τ) = update (Y ω a) k (A + ρ * τ))
    (hF_updb : ∀ ω σ τ, F ω (update σ i (updb (σ i) τ)) = F ω σ) (w w' x : ℝ) (ω : Ω) :
    ∫ σ, F ω σ * ((w * (x * ε (σ i)) - w' * d (σ i)) * V' (Y ω (σ i)))
        ∂(Measure.pi fun _ : J => ν[ω]) =
      w * (x * ∫ σ, F ω σ * (ε (σ i) * V' (Y ω (σ i))) ∂(Measure.pi fun _ : J => ν[ω])) -
        w' * ρ * ∫ σ, F ω σ * (V'' (Y ω (σ i)) + V' (Y ω (σ i)) * V' (Y ω (σ i)))
          ∂(Measure.pi fun _ : J => ν[ω]) := by
  obtain ⟨B', hB'⟩ := heb ω
  have hYω : Measurable (Y ω) := hY.of_uncurry_left
  have hFω : Measurable (F ω) := hF.of_uncurry_left
  have hE : AEMeasurable (fun a => e ω a + V (Y ω a)) μ :=
    (he.of_uncurry_left.add (hVm.comp hYω)).aemeasurable
  have hEB : ∀ᵐ a ∂μ, e ω a + V (Y ω a) ≤ B' + B := ae_of_all _ fun a => add_le_add (hB' a) (hB _)
  have h1 : Integrable (fun σ => F ω σ * (ε (σ i) * V' (Y ω (σ i))))
      (Measure.pi fun _ : J => ν[ω]) :=
    integrable_of_measurable_bound (hFω.mul ((hε.mul (hV'm.comp hYω)).comp (measurable_pi_apply i)))
      fun σ => abs_mul_le_mul_of_abs_le (hFb ω σ)
        (abs_mul_le_mul_of_abs_le (abs_le_one_iff_mul_self_le_one.2 (hε1 (σ i)).le) (hD _))
  have h2 : Integrable (fun σ => F ω σ * (d (σ i) * V' (Y ω (σ i))))
      (Measure.pi fun _ : J => ν[ω]) :=
    (integrable_comp_eval (μ := fun _ : J => ν[ω]) (i := i) ((integrable_tilted_of_ae_le hE hEB
      hd).mul_bdd (hV'm.comp hYω).aestronglyMeasurable (ae_of_all _ fun a => hD _))).bdd_mul
      hFω.aestronglyMeasurable (ae_of_all _ (hFb ω))
  calc _ = ∫ σ, (w * x * (F ω σ * (ε (σ i) * V' (Y ω (σ i)))) -
          w' * (F ω σ * (d (σ i) * V' (Y ω (σ i))))) ∂(Measure.pi fun _ : J => ν[ω]) :=
        integral_congr_ae (ae_of_all _ fun σ => by ring)
    _ = w * x * ∫ σ, F ω σ * (ε (σ i) * V' (Y ω (σ i))) ∂(Measure.pi fun _ : J => ν[ω]) -
          w' * ∫ σ, F ω σ * (d (σ i) * V' (Y ω (σ i))) ∂(Measure.pi fun _ : J => ν[ω]) := by
        rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
    _ = _ := by
        rw [hμ.integral_pi_tilted_base_coord_mul hV hV' hVm hV'm hV''m hB hD hD₂ he hY heb hF hFb i
          hd hupdb he_updb hY_updb hF_updb ω]
        ring

include hV hV' hVm hV'm hV''m hB hD hD₂ he hY heb hε hε1 hF hFb in
/-- The integration by parts in a coordinate of the disorder, for one replica. -/
private theorem IsStdGaussianCoord.integral_mul_integral_pi_tilted_of_mul_self_eq_one [NeZero μ]
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    (he_upd : ∀ ω τ a, e (upd ω τ) a = e ω a) {ρ : ℝ}
    (hY_upd : ∀ ω a, ∃ A, ∀ τ, Y (upd ω τ) a = update (Y ω a) k (A + ρ * ε a * τ))
    (hF_upd : ∀ ω τ, F (upd ω τ) = F ω) :
    ∫ ω, c ω * ∫ σ, F ω σ * (ε (σ i) * V' (Y ω (σ i))) ∂(Measure.pi fun _ : J => ν[ω]) ∂P =
      ρ * ∫ ω, ((∫ σ, F ω σ * (V'' (Y ω (σ i)) + V' (Y ω (σ i)) * V' (Y ω (σ i)))
          ∂(Measure.pi fun _ : J => ν[ω])) +
        ((∑ j ∈ Finset.univ.erase i, ∫ σ, F ω σ * (ε (σ i) * V' (Y ω (σ i)) *
            (ε (σ j) * V' (Y ω (σ j)))) ∂(Measure.pi fun _ : J => ν[ω])) -
          Fintype.card J * ∫ σ : Option J → α, F ω (fun j => σ (some j)) *
            (ε (σ (some i)) * V' (Y ω (σ (some i))) * (ε (σ none) * V' (Y ω (σ none))))
            ∂(Measure.pi fun _ => ν[ω]))) ∂P := by
  have hE : Measurable (uncurry fun ω a => e ω a + V (Y ω a)) := he.add (hVm.comp hY)
  have hεb a : |ε a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (hε1 a).le
  have hX : Measurable (uncurry fun ω a => ε a * V' (Y ω a)) :=
    (hε.comp measurable_snd).mul (hV'm.comp hY)
  have hXb ω a : |ε a * V' (Y ω a)| ≤ 1 * D := abs_mul_le_mul_of_abs_le (hεb a) (hD _)
  have hi : Measurable fun p : Ω × (J → α) => (p.1, p.2 i) := by fun_prop
  have hline {W W' : (K → ℝ) → ℝ}
      (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (ω : Ω) (a : α)
      (r : ℝ) : HasDerivAt (fun τ => W (Y (upd ω τ) a)) (ρ * ε a * W' (Y (upd ω r) a)) r := by
    obtain ⟨A, hA⟩ := hY_upd ω a
    simp only [hA]
    exact hasDerivAt_comp_update_const_add_mul hW _ _ _ r
  rw [hP.integral_mul_integral_pi_tilted hc hupd hE (E' := fun ω a => ρ * (ε a * V' (Y ω a)))
    (hX.const_mul ρ) (fun ω => ?_) (fun ω a => abs_mul_le_mul_of_abs_le le_rfl (hXb ω a))
    (fun ω a r => ?_) (G := fun ω σ => F ω σ * (ε (σ i) * V' (Y ω (σ i))))
    (G' := fun ω σ => F ω σ * (ρ * V'' (Y ω (σ i)))) (hF.mul (hX.comp hi))
    (hF.mul (((hV''m.comp hY).comp hi).const_mul ρ))
    (fun ω σ => abs_mul_le_mul_of_abs_le (hFb ω σ) (hXb ω _))
    (fun ω σ => abs_mul_le_mul_of_abs_le (hFb ω σ) (abs_mul_le_mul_of_abs_le le_rfl (hD₂ _)))
    (fun ω σ r => ?_), ← integral_const_mul]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    obtain ⟨B', hB'⟩ := heb ω
    have : IsProbabilityMeasure ν[ω] := isProbabilityMeasure_tilted_of_ae_le
      hE.of_uncurry_left.aemeasurable (ae_of_all _ fun a => add_le_add (hB' a) (hB _))
    have hXω : Measurable fun a => ε a * V' (Y ω a) := hX.of_uncurry_left
    have hFω : Measurable (F ω) := hF.of_uncurry_left
    have hsq a : ε a * V' (Y ω a) * (ε a * V' (Y ω a)) = V' (Y ω a) * V' (Y ω a) := by
      linear_combination V' (Y ω a) * V' (Y ω a) * hε1 a
    beta_reduce
    rw [integral_pi_cov_sum_eq_sum_sub_fresh ν[ω] (fun σ => F ω σ * (ε (σ i) * V' (Y ω (σ i))))
      (hFω.mul (hXω.comp (measurable_pi_apply i))).aestronglyMeasurable
      (fun σ => abs_mul_le_mul_of_abs_le (hFb ω σ) (hXb ω (σ i))) _
      ((integrable_of_measurable_bound hXω (hXb ω)).const_mul ρ),
      integral_pi_add_replicaDiff_eq ν[ω] hFω (hFb ω) (W := fun a => V'' (Y ω a)) hXω
        (hV''m.comp hY.of_uncurry_left) (hXb ω) (fun a => hD₂ _) ρ i]
    simp only [hsq]
  · obtain ⟨B', hB'⟩ := heb ω
    exact ⟨B' + B, fun r a => add_le_add ((he_upd ω r a).trans_le (hB' a)) (hB _)⟩
  · simpa only [he_upd, mul_assoc] using (hline hV ω a r).const_add (e ω a)
  · simp only [hF_upd]
    refine (((hline hV' ω (σ i) r).const_mul (ε (σ i))).const_mul (F ω σ)).congr_deriv ?_
    linear_combination F ω σ * ρ * V'' (Y (upd ω r) (σ i)) * hε1 (σ i)

include hV hV' hVm hV'm hV''m hB hD hD₂ he hY heb hε hε1 hF hFb in
/-- **Gaussian integration by parts for the time derivative of the field of one replica.** The
energy is `e ω a + V (Y ω a)`. The field `Y` moves in its coordinate `k` only, with slope `ρ ε a`
along the standard Gaussian coordinate `c` of the disorder, where `ε a ^ 2 = 1`, and with slope `ρ'`
along the standard Gaussian coordinate `d` of the base law. The observable `F` of the disorder and
of the replicas depends neither on `c` nor on the coordinate `d` of the replica `i`. If
`w ρ = w' ρ' = κ`, then the terms of the replica `i` with itself cancel. With
`X = ε ∂_kV(Y)`,
`𝔼⟨F (w c ε(σ_i) - w' d(σ_i)) ∂_kV(Y(σ_i))⟩ =
κ (∑ j ≠ i, 𝔼⟨F X(σ_i) X(σ_j)⟩ - |J| 𝔼⟨F X(σ_i) X(σ_*)⟩)`, where `σ_*` is a fresh replica. -/
theorem IsStdGaussianCoord.integrable_and_integral_pi_tilted_coord_sub_coord [NeZero μ]
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    (hμ : IsStdGaussianCoord μ d updb) (hd : Integrable d μ) (hupdb : ∀ a, updb a (d a) = a)
    (he_upd : ∀ ω τ a, e (upd ω τ) a = e ω a) (he_updb : ∀ ω a τ, e ω (updb a τ) = e ω a)
    {ρ ρ' w w' κ : ℝ} (hw : w * ρ = κ) (hw' : w' * ρ' = κ)
    (hY_upd : ∀ ω a, ∃ A, ∀ τ, Y (upd ω τ) a = update (Y ω a) k (A + ρ * ε a * τ))
    (hY_updb : ∀ ω a, ∃ A, ∀ τ, Y ω (updb a τ) = update (Y ω a) k (A + ρ' * τ))
    (hF_upd : ∀ ω τ, F (upd ω τ) = F ω)
    (hF_updb : ∀ ω σ τ, F ω (update σ i (updb (σ i) τ)) = F ω σ) :
    Integrable (fun ω => ∫ σ, F ω σ * ((w * (c ω * ε (σ i)) - w' * d (σ i)) * V' (Y ω (σ i)))
      ∂(Measure.pi fun _ : J => ν[ω])) P ∧
    ∫ ω, ∫ σ, F ω σ * ((w * (c ω * ε (σ i)) - w' * d (σ i)) * V' (Y ω (σ i)))
        ∂(Measure.pi fun _ : J => ν[ω]) ∂P =
      κ * ((∑ j ∈ Finset.univ.erase i, ∫ ω, ∫ σ, F ω σ * (ε (σ i) * V' (Y ω (σ i)) *
            (ε (σ j) * V' (Y ω (σ j)))) ∂(Measure.pi fun _ : J => ν[ω]) ∂P) -
          Fintype.card J * ∫ ω, ∫ σ : Option J → α, F ω (fun j => σ (some j)) *
            (ε (σ (some i)) * V' (Y ω (σ (some i))) * (ε (σ none) * V' (Y ω (σ none))))
            ∂(Measure.pi fun _ => ν[ω]) ∂P) := by
  subst hw
  have hE : Measurable (uncurry fun ω a => e ω a + V (Y ω a)) := he.add (hVm.comp hY)
  have hXb ω a : |ε a * V' (Y ω a)| ≤ 1 * D :=
    abs_mul_le_mul_of_abs_le (abs_le_one_iff_mul_self_le_one.2 (hε1 a).le) (hD _)
  have hXj {J' : Type _} (j : J') : Measurable fun p : Ω × (J' → α) =>
      ε (p.2 j) * V' (Y p.1 (p.2 j)) := ((hε.comp measurable_snd).mul (hV'm.comp hY)).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hYi : Measurable fun p : Ω × (J → α) => Y p.1 (p.2 i) :=
    hY.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let E ω a := e ω a + V (Y ω a)
  -- the averages on the right-hand side are bounded functions of the disorder
  have hG := integrable_integral_pi_tilted (P := P) (μ := μ) (E := E) hE
    (G := fun ω σ => F ω σ * (ε (σ i) * V' (Y ω (σ i)))) (hF.mul (hXj i))
    fun ω σ => abs_mul_le_mul_of_abs_le (hFb ω σ) (hXb ω _)
  have hS := integrable_integral_pi_tilted (P := P) (μ := μ) (E := E) hE
    (G := fun ω σ => F ω σ * (V'' (Y ω (σ i)) + V' (Y ω (σ i)) * V' (Y ω (σ i))))
    (hF.mul ((hV''m.comp hYi).add ((hV'm.comp hYi).mul (hV'm.comp hYi))))
    fun ω σ => abs_mul_le_mul_of_abs_le (hFb ω σ) ((abs_add_le _ _).trans
      (add_le_add (hD₂ _) (abs_mul_le_mul_of_abs_le (hD _) (hD _))))
  have hT j := integrable_integral_pi_tilted (P := P) (μ := μ) (E := E) hE
    (G := fun ω σ => F ω σ * (ε (σ i) * V' (Y ω (σ i)) * (ε (σ j) * V' (Y ω (σ j)))))
    (hF.mul ((hXj i).mul (hXj j)))
    fun ω σ => abs_mul_le_mul_of_abs_le (hFb ω σ)
      (abs_mul_le_mul_of_abs_le (hXb ω (σ i)) (hXb ω (σ j)))
  have hN := integrable_integral_pi_tilted (P := P) (μ := μ) (E := E) hE
    (G := fun ω (σ : Option J → α) => F ω (fun j => σ (some j)) *
      (ε (σ (some i)) * V' (Y ω (σ (some i))) * (ε (σ none) * V' (Y ω (σ none)))))
    ((hF.comp (by fun_prop : Measurable fun p : Ω × (Option J → α) =>
      (p.1, fun j => p.2 (some j)))).mul ((hXj _).mul (hXj _)))
    fun ω σ => abs_mul_le_mul_of_abs_le (hFb ω _) (abs_mul_le_mul_of_abs_le (hXb ω _) (hXb ω _))
  have hcG : Integrable (fun ω => c ω * ∫ σ, F ω σ * (ε (σ i) * V' (Y ω (σ i)))
      ∂(Measure.pi fun _ : J => ν[ω])) P := by
    refine hc.mul_bdd (c := |C * (1 * D)|) hG.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    obtain ⟨B', hB'⟩ := heb ω
    have : IsProbabilityMeasure ν[ω] := isProbabilityMeasure_tilted_of_ae_le
      hE.of_uncurry_left.aemeasurable (ae_of_all _ fun a => add_le_add (hB' a) (hB _))
    exact abs_integral_le_of_forall_abs_le _ fun σ =>
      (abs_mul_le_mul_of_abs_le (hFb ω σ) (hXb ω _)).trans (le_abs_self _)
  simp only [hμ.integral_pi_tilted_coord_sub_coord hV hV' hVm hV'm hV''m hB hD hD₂ he hY heb hε hε1
    hF hFb i hd hupdb he_updb hY_updb hF_updb, hw']
  refine ⟨(hcG.const_mul w).sub (hS.const_mul _), ?_⟩
  have hTs := integrable_finsetSum (Finset.univ.erase i) fun j _ => hT j
  have hR := (integral_add hS (hTs.sub (hN.const_mul (Fintype.card J : ℝ)))).trans
    (congrArg _ (integral_sub hTs (hN.const_mul _)))
  rw [integral_finsetSum _ fun j _ => hT j, integral_const_mul] at hR
  rw [integral_sub (hcG.const_mul w) (hS.const_mul _), integral_const_mul, integral_const_mul,
    hP.integral_mul_integral_pi_tilted_of_mul_self_eq_one hV hV' hVm hV'm hV''m hB hD hD₂ he hY heb
      hε hε1 hF hFb i hc hupd he_upd hY_upd hF_upd]
  linear_combination w * ρ * hR

end OneReplica
end ProbabilityTheory

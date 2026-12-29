/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedSecondOrder
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Replica averages in a weak random field

Let `Y` be a bounded random field on a space `S`, with mean zero and the covariance `κ`, and let `G`
be a probability measure on `S`. For replicas from the measure `G` with the additional energy `ε Y`,
the mean of `Φ Y(σ^{r₀})` is, up to `O(ε²)`, equal to `ε` times the average of
`Φ (∑ᵣ κ(σ^{r₀}, σʳ) - n κ(σ^{r₀}, σ^{n+1}))`, where `σ^{n+1}` is one more replica.

For a Gaussian field this is the formula of integration by parts, and it is exact if the replicas on
the right-hand side are taken for the energy `ε Y`. Here only the first two moments of the field are
used. So the expansion applies to a single term of a Hamiltonian with many weak independent terms.

## Main results

* `ProbabilityTheory.abs_integral_integral_pi_tilted_mul_sub_le`: the expansion, with an explicit
  error.
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {S Ω R : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [Fintype R]
  {G : Measure S} [IsProbabilityMeasure G] {P : Measure Ω} [IsProbabilityMeasure P]
  {Φ : (R → S) → ℝ}

omit [MeasurableSpace S] in
/-- A bound for the integrand with one more replica. -/
private theorem abs_mul_sum_sub_mul_le {y : S → ℝ} {B : ℝ} (hB : ∀ s, |y s| ≤ B)
    (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) (σ : R → S) (s : S) :
    |Φ σ * (∑ r, y (σ r₀) * y (σ r) - Fintype.card R * (y (σ r₀) * y s))| ≤
      ∑ _r : R, B * B + Fintype.card R * (B * B) := by
  have hp (s t : S) : |y s * y t| ≤ B * B := (abs_mul _ _).trans_le
    (mul_le_mul (hB s) (hB t) (abs_nonneg _) ((abs_nonneg _).trans (hB s)))
  refine (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (hΦ1 _)).trans
    ((abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun r _ => hp _ _)) ?_)))
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hp _ _) (Nat.cast_nonneg _)

/-- For the energy `ε ∑ᵣ y(σʳ)` of the replicas, the covariance of `Φ y(σ^{r₀})` and the energy is
an average with one more replica. -/
private theorem integral_mul_sum_sub_integral_mul_integral_eq {y : S → ℝ} (hy : Measurable y)
    {B : ℝ} (hB : ∀ s, |y s| ≤ B) (hΦ : Measurable Φ) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) (ε : ℝ) :
    ∫ σ, Φ σ * y (σ r₀) * ∑ r, ε * y (σ r) ∂(Measure.pi fun _ : R => G) -
        (∫ σ, Φ σ * y (σ r₀) ∂(Measure.pi fun _ : R => G)) *
          ∫ σ, ∑ r, ε * y (σ r) ∂(Measure.pi fun _ : R => G) =
      ε * ∫ τ, Φ (fun r => τ (some r)) * (∑ r, y (τ (some r₀)) * y (τ (some r)) -
        Fintype.card R * (y (τ (some r₀)) * y (τ none))) ∂(Measure.pi fun _ : Option R => G) := by
  have hi (f : (R → S) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ σ, |f σ| ≤ C) :
      Integrable f (Measure.pi fun _ : R => G) :=
    .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have h1 := hi (fun σ => Φ σ * y (σ r₀)) (by fun_prop) (1 * B) fun σ => (abs_mul _ _).trans_le
    (mul_le_mul (hΦ1 σ) (hB _) (abs_nonneg _) zero_le_one)
  have hyi : Integrable y G := .of_bound hy.aestronglyMeasurable B (ae_of_all _ hB)
  have h2 (r : R) : Integrable (fun σ => Φ σ * y (σ r₀) * y (σ r)) (Measure.pi fun _ : R => G) :=
    h1.mul_bdd (c := B) (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun σ => hB _)
  have e1 : ∫ σ, ∑ r, ε * y (σ r) ∂(Measure.pi fun _ : R => G) =
      ε * (Fintype.card R * ∫ s, y s ∂G) := by
    rw [integral_finsetSum _ fun r _ => (integrable_comp_eval (μ := fun _ : R => G) (i := r)
      hyi).const_mul ε]
    simp only [integral_const_mul, integral_comp_eval (μ := fun _ : R => G)
      hy.aestronglyMeasurable, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hY : Integrable (fun p : (R → S) × S => Φ p.1 * (∑ r, y (p.1 r₀) * y (p.1 r) -
      Fintype.card R * (y (p.1 r₀) * y p.2))) ((Measure.pi fun _ : R => G).prod G) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable _
      (ae_of_all _ fun p => abs_mul_sum_sub_mul_le hB hΦ1 r₀ p.1 p.2)
  have e2 := integral_pi_option_of_integrable G (fun σ a => Φ σ * (∑ r, y (σ r₀) * y (σ r) -
    Fintype.card R * (y (σ r₀) * y a))) hY
  have e3 (σ : R → S) : ∫ a, Φ σ * (∑ r, y (σ r₀) * y (σ r) -
      Fintype.card R * (y (σ r₀) * y a)) ∂G = ∑ r, Φ σ * y (σ r₀) * y (σ r) -
        Φ σ * y (σ r₀) * (Fintype.card R * ∫ s, y s ∂G) := by
    rw [integral_const_mul, integral_sub (integrable_const _) ((hyi.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  have e4 (σ : R → S) : Φ σ * y (σ r₀) * ∑ r, ε * y (σ r) =
      ε * ∑ r, Φ σ * y (σ r₀) * y (σ r) := by
    simp only [Finset.mul_sum, mul_left_comm ε]
  simp only [e3] at e2
  simp only [e1, e2, e4]
  rw [integral_sub (integrable_finsetSum _ fun r _ => h2 r) (h1.mul_const _), integral_mul_const,
    integral_const_mul]
  ring

/-- **The expansion for a fixed value of the field:** the replica average for the energy `ε y`, up
to the second order in `ε`. -/
private theorem abs_integral_pi_tilted_mul_sub_sub_le {y : S → ℝ} (hy : Measurable y) {B : ℝ}
    (hB : ∀ s, |y s| ≤ B) (hΦ : Measurable Φ) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) (ε : ℝ) :
    |∫ σ, Φ σ * y (σ r₀) ∂(Measure.pi fun _ : R => G.tilted fun s => ε * y s) -
        ∫ σ, Φ σ * y (σ r₀) ∂(Measure.pi fun _ : R => G) -
      ε * ∫ τ, Φ (fun r => τ (some r)) * (∑ r, y (τ (some r₀)) * y (τ (some r)) -
        Fintype.card R * (y (τ (some r₀)) * y (τ none))) ∂(Measure.pi fun _ : Option R => G)| ≤
      3 * Real.exp (2 * (Fintype.card R * (|ε| * B))) * B * (Fintype.card R * (|ε| * B)) ^ 2 := by
  obtain ⟨σ₀⟩ := (Measure.pi fun _ : R => G).nonempty_of_neZero
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (σ₀ r₀))
  have hA (σ : R → S) : |∑ r, ε * y (σ r)| ≤ Fintype.card R * (|ε| * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB (σ r)) (abs_nonneg ε))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAm : Measurable fun σ : R → S => ∑ r, ε * y (σ r) := by fun_prop
  have h := abs_integral_tilted_sub_sub_covariance_le (μ := Measure.pi fun _ : R => G)
    (hΦ.mul (hy.comp (measurable_pi_apply r₀))).aestronglyMeasurable
    (ae_of_all _ fun σ => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hΦ1 σ)).trans (hB _)))
    hAm.aemeasurable (ae_of_all _ hA)
  rw [← integral_mul_sum_sub_integral_mul_integral_eq hy hB hΦ hΦ1 r₀ ε, Measure.pi_tilted]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (le_abs_self _).trans (abs_integral_le_of_forall_abs_le _ fun σ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA σ) 2)

/-- The mean over the field of the average with one more replica: the products of the values of the
field are replaced by the covariance. -/
private theorem integral_integral_mul_sum_sub_mul_eq {Y : S → Ω → ℝ} (hY : Measurable (uncurry Y))
    {B : ℝ} (hB : ∀ s ω, |Y s ω| ≤ B) {κ : S → S → ℝ} (hκ : ∀ s t, ∫ ω, Y s ω * Y t ω ∂P = κ s t)
    (hΦ : Measurable Φ) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) :
    Integrable (fun ω => ∫ τ, Φ (fun r => τ (some r)) * (∑ r, Y (τ (some r₀)) ω * Y (τ (some r)) ω -
        Fintype.card R * (Y (τ (some r₀)) ω * Y (τ none) ω))
          ∂(Measure.pi fun _ : Option R => G)) P ∧
      ∫ ω, ∫ τ, Φ (fun r => τ (some r)) * (∑ r, Y (τ (some r₀)) ω * Y (τ (some r)) ω -
        Fintype.card R * (Y (τ (some r₀)) ω * Y (τ none) ω))
          ∂(Measure.pi fun _ : Option R => G) ∂P =
      ∫ τ, Φ (fun r => τ (some r)) * (∑ r, κ (τ (some r₀)) (τ (some r)) -
        Fintype.card R * κ (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G) := by
  have h (o : Option R) : Measurable fun p : Ω × (Option R → S) => Y (p.2 o) p.1 :=
    hY.comp (by fun_prop : Measurable fun p : Ω × (Option R → S) => (p.2 o, p.1))
  have hJm : Measurable (uncurry fun (ω : Ω) (τ : Option R → S) => Φ (fun r => τ (some r)) *
      (∑ r, Y (τ (some r₀)) ω * Y (τ (some r)) ω -
        Fintype.card R * (Y (τ (some r₀)) ω * Y (τ none) ω))) :=
    (hΦ.comp (by fun_prop : Measurable fun p : Ω × (Option R → S) => fun r => p.2 (some r))).mul
      ((Finset.measurable_fun_sum _ fun r _ => (h _).mul (h _)).sub (((h _).mul (h _)).const_mul _))
  have hJi := Integrable.of_bound (μ := P.prod (Measure.pi fun _ : Option R => G))
    hJm.aestronglyMeasurable _ (ae_of_all _ fun p =>
      abs_mul_sum_sub_mul_le (fun s => hB s p.1) hΦ1 r₀
      (fun r => p.2 (some r)) (p.2 none))
  have hYω (s : S) : Measurable (Y s) := hY.comp measurable_prodMk_left
  have hYi (s t : S) : Integrable (fun ω => Y s ω * Y t ω) P :=
    .of_bound ((hYω s).mul (hYω t)).aestronglyMeasurable (B * B) (ae_of_all _ fun ω =>
      (abs_mul _ _).trans_le (mul_le_mul (hB s ω) (hB t ω) (abs_nonneg _)
        ((abs_nonneg _).trans (hB s ω))))
  refine ⟨hJi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hJi]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [integral_const_mul, integral_sub (integrable_finsetSum _ fun r _ => hYi _ _)
    ((hYi _ _).const_mul _), integral_finsetSum _ fun r _ => hYi _ _, integral_const_mul]
  simp only [hκ]

/-- **The replica average of a weak term of the energy.** Let `Y` be a bounded random field on `S`
with mean zero and the covariance `κ`, let `G` be a probability measure on `S`, and let `|Φ| ≤ 1`.
Consider `n = |R|` replicas for the measure `G` with the additional energy `ε Y`. The mean of `Φ
Y(σ^{r₀})` over the field and the replicas is `ε` times the average of `Φ (∑ᵣ κ(σ^{r₀}, σʳ) - n
κ(σ^{r₀}, σ^{n+1}))` for `n + 1` replicas from `G`, up to `O(ε²)`. This is the first-order term of
Gaussian integration by parts, but the field need not be Gaussian. -/
theorem abs_integral_integral_pi_tilted_mul_sub_le {Y : S → Ω → ℝ} (hY : Measurable (uncurry Y))
    {B : ℝ} (hB : ∀ s ω, |Y s ω| ≤ B) (hY0 : ∀ s, ∫ ω, Y s ω ∂P = 0) {κ : S → S → ℝ}
    (hκ : ∀ s t, ∫ ω, Y s ω * Y t ω ∂P = κ s t) (hΦ : Measurable Φ) (hΦ1 : ∀ σ, |Φ σ| ≤ 1)
    (r₀ : R) (ε : ℝ) :
    |∫ ω, ∫ σ, Φ σ * Y (σ r₀) ω ∂(Measure.pi fun _ : R => G.tilted fun s => ε * Y s ω) ∂P -
      ε * ∫ τ, Φ (fun r => τ (some r)) * (∑ r, κ (τ (some r₀)) (τ (some r)) -
        Fintype.card R * κ (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G)| ≤
      3 * Real.exp (2 * (Fintype.card R * (|ε| * B))) * B * (Fintype.card R * (|ε| * B)) ^ 2 := by
  have hYs (ω : Ω) : Measurable fun s => Y s ω := hY.comp measurable_prodMk_right
  have hF (ω : Ω) (σ : R → S) : |Φ σ * Y (σ r₀) ω| ≤ B := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_left (abs_nonneg _) (hΦ1 σ)).trans (hB _ _))
  have hFm : Measurable (uncurry fun (ω : Ω) (σ : R → S) => Φ σ * Y (σ r₀) ω) :=
    (hΦ.comp measurable_snd).mul (hY.comp (by fun_prop :
      Measurable fun p : Ω × (R → S) => (p.2 r₀, p.1)))
  have hFi : Integrable (uncurry fun (ω : Ω) (σ : R → S) => Φ σ * Y (σ r₀) ω)
      (P.prod (Measure.pi fun _ : R => G)) :=
    .of_bound hFm.aestronglyMeasurable B (ae_of_all _ fun p => hF _ _)
  have hF0 : ∫ ω, ∫ σ, Φ σ * Y (σ r₀) ω ∂(Measure.pi fun _ : R => G) ∂P = 0 := by
    rw [integral_integral_swap hFi]
    simp only [integral_const_mul, hY0, mul_zero, integral_zero]
  have hF1 : Integrable (fun ω => ∫ σ, Φ σ * Y (σ r₀) ω ∂(Measure.pi fun _ : R => G)) P :=
    hFi.integral_prod_left
  have hTi : Integrable (fun ω => ∫ σ, Φ σ * Y (σ r₀) ω
      ∂(Measure.pi fun _ : R => G.tilted fun s => ε * Y s ω)) P := by
    refine .of_bound (measurable_integral_pi_tilted (E := fun ω s => ε * Y s ω)
      ((hY.comp measurable_swap).const_mul ε) hFm).aestronglyMeasurable B (ae_of_all _ fun ω => ?_)
    have := isProbabilityMeasure_tilted (integrable_exp_of_ae_le (μ := G) (C := |ε| * B)
      ((hYs ω).const_mul ε).aemeasurable (ae_of_all _ fun s => (le_abs_self _).trans
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB s ω) (abs_nonneg ε)))))
    exact abs_integral_le_of_forall_abs_le _ (hF ω)
  obtain ⟨hJi, hJ⟩ := integral_integral_mul_sum_sub_mul_eq (G := G) hY hB hκ hΦ hΦ1 r₀
  have h := abs_integral_le_of_forall_abs_le P fun ω =>
    abs_integral_pi_tilted_mul_sub_sub_le (G := G) (hYs ω) (fun s => hB s ω) hΦ hΦ1 r₀ ε
  have hd : Integrable (fun ω => ∫ σ, Φ σ * Y (σ r₀) ω
        ∂(Measure.pi fun _ : R => G.tilted fun s => ε * Y s ω) -
      ∫ σ, Φ σ * Y (σ r₀) ω ∂(Measure.pi fun _ : R => G)) P := hTi.sub hF1
  rwa [integral_sub hd (hJi.const_mul ε), integral_sub hTi hF1, hF0, sub_zero, integral_const_mul,
    hJ] at h

end ProbabilityTheory

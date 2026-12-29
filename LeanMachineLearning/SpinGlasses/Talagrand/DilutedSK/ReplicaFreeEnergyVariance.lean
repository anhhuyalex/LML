/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaFreeEnergyFluctuation
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GibbsMeanFluctuation
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PiGeneratingFunction
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaOverlapFluctuation
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSiteExponentialMoment
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The fluctuation (4.138) of the free energy of the diluted model

This file proves Talagrand's estimate (6.187)-(6.193) in the proof of Lemma 6.7.7: with
`φ(x) = N⁻¹ log ⟨exp (x N R)⟩` the free energy of the overlap `R` of `n` replicas, the disorder
fluctuation `E (φ(x) - E φ(x))²` is at most `K / N`
(`exists_integral_sq_sub_integral_replicaFreeEnergy_le`), under exactly the book's assumptions
(6.173) (Lipschitz terms) and (6.178) (`E θ(0)² < ∞`).

The proof is the Efron-Stein inequality over the independent clauses
(`integral_sq_sub_integral_le_sum_integral_update`); the effect of replacing the clause `I` by
the empty clause is bounded by the second moment of its energy (`sq_replicaFreeEnergy_update_sub_le`
and `integral_sq_replicaFreeEnergy_update_sub_le`), which is averaged over the random clause with
the compound Poisson identity (`lintegral_lintegral_sq_sum_range_poisson_infinitePi_le`), controlled
by the one-site second moments (`exists_integral_sq_replica_tilted_le`), whose exponential moment
in the number of terms through a site is bounded by the Poisson generating function
(`integrable_and_integral_exp_mul_sum_count_le`); finally the number of clauses
`binom(N, p) ≤ N γ₀ / p` gives the factor `N⁻¹`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function

universe u1 u2 u3 v

namespace SpinGlasses

variable {ι : Type u1} {κ : Type u2} {T : Type v} [Fintype ι] [LinearOrder ι] [Fintype κ]

open scoped NNReal

/-- The free energy of the replica Gibbs measure is a measurable function of the disorder. -/
theorem measurable_replicaFreeEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} [MeasurableSpace T]
    (hθm : Measurable (Function.uncurry θ)) (w : ℝ≥0) {f : κ → ℝ → ℝ}
    (hfm : ∀ l, Measurable (f l)) (x : ℝ) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      replicaFreeEnergy p θ w f ω x := by
  exact (measurable_cgf_tilted_disorder (measurable_replicaEnergy_uncurry hθm)
    (by fun_prop) x).const_mul _

/-- The free energy of the replica Gibbs measure is bounded by `x D ^ n` for `x ≥ 0`. -/
theorem abs_replicaFreeEnergy_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} (hθ0 : ∀ t s, θ t s ≤ 0)
    (w : ℝ≥0) {f : κ → ℝ → ℝ} {D : ℝ} (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) {x : ℝ}
    (hx : 0 ≤ x) (hθm : ∀ t, Measurable (θ t)) :
    |replicaFreeEnergy p θ w f ω x| ≤ x * D ^ Fintype.card κ := by
  have hXb (σ : ι → κ → ℝ) : |∑ i, ∏ l, f l (σ i l)| ≤ Fintype.card ι * D ^ Fintype.card κ :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => univ.abs_prod_le_pow_card fun l _ => hb l _
  have hp : IsProbabilityMeasure ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
      gaussianReal 0 w).tilted (replicaEnergy p θ ω)) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_replicaEnergy hθm ω).aemeasurable
      (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
  have h := abs_cgf_le_mul_of_abs_le (X := fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l))
    (Measurable.aemeasurable (by fun_prop)) (ae_of_all _ hXb) (μ := (Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted (replicaEnergy p θ ω)) x
  have hDn := pow_card_nonneg_of_abs_le hb
  rw [abs_of_nonneg hx] at h
  rw [replicaFreeEnergy, abs_mul, abs_inv, Nat.abs_cast]
  calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * (x * (Fintype.card ι * D ^ Fintype.card κ)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι * (x * D ^ Fintype.card κ) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) inv_mul_le_one

/-- **Effect of one clause on the free energy (Talagrand (6.189)-(6.192)).** Let the clause `I` be
replaced, in a disorder `ω`, by a random `Po(lam) ⊗ ν^{⊗ℕ}` clause `c` instead of the empty clause
`c₀`. Under (6.173) and `E θ(0)² < ∞` (6.178), the mean over `c` of the squared change of the free
energy at `x ≥ 0` is at most `2 N⁻² (lam + lam²) (4 n² E θ(0)² + 2 A² n p (S_x + S_0))`, where
`S_x` (`S_0`) is the sum over the `p` sites of `I` and the replicas of the second moments of the
spins under the Gibbs measure of `ω[I := c₀]` tilted by `x N R` (without the tilt). -/
theorem integral_sq_replicaFreeEnergy_update_sub_le {p : ℕ}
    [DecidableEq {I : Finset ι // I.card = p}] [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} {f : κ → ℝ → ℝ} {D : ℝ}
    (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (lam : ℝ≥0) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
    (I : {I : Finset ι // I.card = p}) (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) {x : ℝ} (hx : 0 ≤ x)
    (hG : ∀ s l, MemLp (fun σ : ι → κ → ℝ => σ s l) 2 ((Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted fun σ =>
        replicaEnergy p θ (Function.update ω I c₀) σ + x * ∑ i, ∏ m, f m (σ i m)))
    (hG0 : ∀ s l, MemLp (fun σ : ι → κ → ℝ => σ s l) 2 ((Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (replicaEnergy p θ (Function.update ω I c₀))))
    {Sx S0 : ℝ}
    (hSx : ∑ l, ∑ j : Fin p, ∫ σ, σ (I.val.orderEmbOfFin I.property j) l ^ 2
        ∂(Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted (fun σ =>
        replicaEnergy p θ (Function.update ω I c₀) σ + x * ∑ i, ∏ m, f m (σ i m)) ≤ Sx)
    (hS0 : ∑ l, ∑ j : Fin p, ∫ σ, σ (I.val.orderEmbOfFin I.property j) l ^ 2
        ∂(Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (replicaEnergy p θ (Function.update ω I c₀)) ≤ S0) :
    ∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2
      ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ≤
      2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
        ((2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
            2 * (A : ℝ) ^ 2 * Fintype.card κ * p * Sx) +
          (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
            2 * (A : ℝ) ^ 2 * Fintype.card κ * p * S0))) := by
  have hθm' (t) : Measurable (θ t) := hθm.of_uncurry_left
  have hgm := measurable_replicaEnergy (κ := κ) hθm' (Function.update ω I c₀)
  have := isProbabilityMeasure_tilted_of_ae_le (μ := Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w) hgm.aemeasurable
    (ae_of_all _ (replicaEnergy_nonpos hθ0 (Function.update ω I c₀)))
  have := isProbabilityMeasure_tilted_of_ae_le (μ := Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w)
    (hgm.add (g := fun σ => x * ∑ i, ∏ m, f m (σ i m)) (by fun_prop)).aemeasurable
    (ae_of_all _ (sum_dilutedEnergy_add_mul_sum_prod_le hθ0 _ _ hb hx))
  obtain ⟨hix, hbx⟩ := integrable_and_integral_integral_sq_clauseEnergy_le hθm hA ν hM hG I lam hSx
  obtain ⟨hi0, hb0⟩ := integrable_and_integral_integral_sq_clauseEnergy_le hθm hA ν hM hG0 I lam hS0
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hix.add hi0).const_mul _)
    (ae_of_all _ fun c => sq_replicaFreeEnergy_update_sub_le hθm' hθ0 w f hfm hb ω I c c₀ hc₀ x
      (memLp_clauseEnergy hA hG0 I c) (memLp_clauseEnergy hA hG I c))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((integral_add hix hi0).trans_le (add_le_add hbx hb0))
    (by positivity)).trans_eq (by ring)

omit [Fintype κ] in
/-- Replacing the clause `I` by a clause with no terms does not increase the number of terms through
any site. -/
theorem sum_update_count_le {p : ℕ} [DecidableEq {I : Finset ι // I.card = p}]
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (I : {I : Finset ι // I.card = p})
    (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) (s : ι) :
    ∑ J with s ∈ J.val, ((Function.update ω I c₀ J).1 : ℝ) ≤ ∑ J with s ∈ J.val, ((ω J).1 : ℝ) := by
  refine Finset.sum_le_sum fun J _ => ?_
  by_cases h : J = I
  · subst h; simp [hc₀]
  · simp [Function.update_of_ne h]

/-- **Second moments of the spins of a clause after removing the clause.** If the second moment of
every spin under the Gibbs measure of a disorder `ω'` tilted by `x N R` is at most
`K₀ exp (K₀ (A r_s + x D ^ n))`, then for `ω' = ω[I := c₀]` (`c₀` without terms) and `0 ≤ x ≤ lam₀`
the sum over the sites of `I` and the replicas of these second moments is at most
`n K₀ exp (K₀ lam₀ D ^ n) ∑_{j} exp (K₀ A r_{I j} (ω))`. -/
theorem sum_integral_sq_update_le {p : ℕ} [DecidableEq {I : Finset ι // I.card = p}]
    {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0} {f : κ → ℝ → ℝ} {D A K₀ lam₀ : ℝ} (hA0 : 0 ≤ A)
    (hK0 : 0 ≤ K₀) (hDn : 0 ≤ D ^ Fintype.card κ)
    (hK : ∀ (ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) {x : ℝ}, 0 ≤ x → ∀ (s : ι) (l : κ),
      ∫ σ, σ s l ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (fun σ => replicaEnergy p θ ω' σ + x * ∑ i, ∏ m, f m (σ i m)) ≤
        K₀ * exp (K₀ * (A * (∑ I with s ∈ I.val, ((ω' I).1 : ℝ)) + x * D ^ Fintype.card κ)))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (I : {I : Finset ι // I.card = p})
    (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ lam₀) :
    ∑ l, ∑ j : Fin p, ∫ σ, σ (I.val.orderEmbOfFin I.property j) l ^ 2 ∂(Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted (fun σ =>
        replicaEnergy p θ (Function.update ω I c₀) σ + x * ∑ i, ∏ m, f m (σ i m)) ≤
      Fintype.card κ * K₀ * exp (K₀ * (lam₀ * D ^ Fintype.card κ)) *
        ∑ j : Fin p, exp (K₀ * (A * ∑ J with I.val.orderEmbOfFin I.property j ∈ J.val,
            ((ω J).1 : ℝ))) := by
  rw [mul_sum]
  calc _ ≤ ∑ _l : κ, ∑ j : Fin p, K₀ * exp (K₀ * (lam₀ * D ^ Fintype.card κ)) *
        exp (K₀ * (A * ∑ J with I.val.orderEmbOfFin I.property j ∈ J.val, ((ω J).1 : ℝ))) := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
        refine (hK _ hx _ l).trans ?_
        rw [mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK0
        have h1 := sum_update_count_le ω I c₀ hc₀ (I.val.orderEmbOfFin I.property j)
        have h2 : x * D ^ Fintype.card κ ≤ lam₀ * D ^ Fintype.card κ :=
          mul_le_mul_of_nonneg_right hxl hDn
        nlinarith [mul_le_mul_of_nonneg_left h1 hA0]
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **Exponential moment of the number of terms through a site.** In the diluted model each clause
`I` carries `Po(lam)` terms (and independent marks of law `ν`). If `lam binom(N - 1, p - 1) ≤ γ₀`
and `c ≥ 0`, then `E exp (c r_s) ≤ exp (γ₀ (e^c - 1))` for the number `r_s` of terms through the
site `s` (Talagrand, proof of Lemma 6.7.3). -/
theorem integrable_and_integral_exp_mul_sum_count_le {β : Type*} [MeasurableSpace β] (p : ℕ)
    (ν : Measure β)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) {γ₀ : ℝ}
    (hlam : (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀) {c : ℝ} (hc : 0 ≤ c)
    (s : ι) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × β =>
        exp (c * ∑ I with s ∈ I.val, ((ω I).1 : ℝ)))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => (poissonMeasure lam).prod ν) ∧
    ∫ ω : {I : Finset ι // I.card = p} → ℕ × β, exp (c * ∑ I with s ∈ I.val, ((ω I).1 : ℝ))
      ∂(Measure.pi fun _ : {I : Finset ι // I.card = p} => (poissonMeasure lam).prod ν) ≤
      exp (γ₀ * (exp c - 1)) := by
  have h := integrable_and_integral_pow_sum_pi_poissonMeasure_prod ν lam
    ({I : {I : Finset ι // I.card = p} | s ∈ I.val} : Finset _) (exp c)
  have hrw : ∀ ω : {I : Finset ι // I.card = p} → ℕ × β,
      exp (c * ∑ I with s ∈ I.val, ((ω I).1 : ℝ)) =
        exp c ^ ∑ I ∈ ({I : {I : Finset ι // I.card = p} | s ∈ I.val} : Finset _), (ω I).1 := by
    intro ω
    rw [← Real.exp_natCast_mul]
    push_cast
    rw [mul_comm]
  simp_rw [hrw]
  refine ⟨h.1, h.2.le.trans ?_⟩
  refine exp_le_exp.2 ?_
  have hcard : ((({I : {I : Finset ι // I.card = p} | s ∈ I.val} : Finset _).card : ℕ) : ℝ) ≤
      ((Fintype.card ι - 1).choose (p - 1) : ℝ) := by
    have := card_filter_subset_clause_le p ({s} : Finset ι)
    simp only [card_singleton, singleton_subset_iff] at this
    exact_mod_cast this
  have h1 : 0 ≤ exp c - 1 := by linarith [Real.add_one_le_exp c]
  calc (lam : ℝ) * (({I : {I : Finset ι // I.card = p} | s ∈ I.val} : Finset _).card : ℝ) *
        (exp c - 1) ≤ (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) * (exp c - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard lam.coe_nonneg) h1
    _ ≤ γ₀ * (exp c - 1) := mul_le_mul_of_nonneg_right hlam h1

/-- **The Poisson mean of the effect of one clause on the free energy.** Under (6.173), (6.178) and
the one-site moment bound `hK`, averaging `integral_sq_replicaFreeEnergy_update_sub_le` over the
other clauses (whose number of terms through a site has exponential moment
`exp (γ₀ (e^c - 1))`) gives, for `0 ≤ x ≤ lam₀`, `E (φ_{ω[I := c]} (x) - φ_{ω[I := c₀]} (x))² ≤
N⁻² (lam + lam²) Q` with
`Q = 4 (2 n² E θ(0)² + 2 A² n² p² K₀ exp (K₀ lam₀ D^n) exp (γ₀ (e^{K₀ A} - 1)))`. -/
theorem integral_integral_sq_replicaFreeEnergy_update_sub_le {p : ℕ}
    [DecidableEq {I : Finset ι // I.card = p}] [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} {f : κ → ℝ → ℝ} {D : ℝ}
    (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (lam : ℝ≥0) {γ₀ : ℝ}
    (hlam : (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀) {K₀ lam₀ : ℝ}
    (hK0 : 0 ≤ K₀)
    (hK : ∀ (ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) {x : ℝ}, 0 ≤ x → ∀ (s : ι) (l : κ),
      MemLp (fun σ : ι → κ → ℝ => σ s l) 2 ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        gaussianReal 0 w).tilted fun σ => replicaEnergy p θ ω' σ + x * ∑ i, ∏ m, f m (σ i m)) ∧
      ∫ σ, σ s l ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (fun σ => replicaEnergy p θ ω' σ + x * ∑ i, ∏ m, f m (σ i m)) ≤
        K₀ * exp (K₀ * (A * (∑ I with s ∈ I.val, ((ω' I).1 : ℝ)) + x * D ^ Fintype.card κ)))
    (I : {I : Finset ι // I.card = p}) (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) {x : ℝ} (hx : 0 ≤ x)
    (hxl : x ≤ lam₀) :
    ∫ ω, ∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2
      ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
      ∂dilutedDisorder ι p ν lam ≤
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
        (4 * (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
          2 * (A : ℝ) ^ 2 * Fintype.card κ * p * (Fintype.card κ * K₀ *
            exp (K₀ * (lam₀ * D ^ Fintype.card κ)) * p *
            exp (γ₀ * (exp (K₀ * A) - 1)))))) := by
  have hDn : 0 ≤ D ^ Fintype.card κ := pow_card_nonneg_of_abs_le hb
  set P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) := dilutedDisorder ι p ν lam
  set M₂ : ℝ := ∫ t, θ t 0 ^ 2 ∂ν
  set E₀ : ℝ := exp (K₀ * (lam₀ * D ^ Fintype.card κ))
  set u : Fin p → ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun j ω =>
    exp (K₀ * (A * ∑ J with I.val.orderEmbOfFin I.property j ∈ J.val, ((ω J).1 : ℝ))) with hu
  have hui (j) : Integrable (u j) P ∧ ∫ ω, u j ω ∂P ≤ exp (γ₀ * (exp (K₀ * A) - 1)) := by
    have h := integrable_and_integral_exp_mul_sum_count_le p (Measure.infinitePi fun _ : ℕ => ν)
      lam hlam (mul_nonneg hK0 A.coe_nonneg) (I.val.orderEmbOfFin I.property j)
    simp only [mul_assoc] at h
    exact h
  have hsum : ∫ ω, ∑ j, u j ω ∂P ≤ p * exp (γ₀ * (exp (K₀ * A) - 1)) := by
    rw [integral_finsetSum _ fun j _ => (hui j).1]
    exact (sum_le_sum fun j _ => (hui j).2).trans_eq (by simp)
  have hint := integrable_finsetSum univ fun j _ => (hui j).1
  have h0 (ω') (σ : ι → κ → ℝ) : replicaEnergy p θ ω' σ + 0 * ∑ i, ∏ m, f m (σ i m) =
    replicaEnergy p θ ω' σ := by simp
  have hle {y : ℝ} (hy : 0 ≤ y) (hyl : y ≤ lam₀) (ω) := sum_integral_sq_update_le (w := w) (θ := θ)
    (f := f) A.coe_nonneg hK0 hDn (fun ω' x' hx' s l => (hK ω' hx' s l).2) ω I c₀ hc₀ hy hyl
  calc _ ≤ ∫ ω, 2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
          (2 * (2 * (Fintype.card κ : ℝ) ^ 2 * M₂ + 2 * (A : ℝ) ^ 2 * Fintype.card κ * p *
            (Fintype.card κ * K₀ * E₀ * ∑ j, u j ω)))) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun c => sq_nonneg _)
          (((((integrable_const _).add ((hint.const_mul _).const_mul _)).const_mul _).const_mul
            _).const_mul _) (ae_of_all _ fun ω => ?_)
        refine (integral_sq_replicaFreeEnergy_update_sub_le hθm hA hθ0 ν hM hfm hb lam ω I c₀ hc₀
          hx (fun s l => (hK _ hx s l).1) (fun s l => ?_) (hle hx hxl ω)
          (S0 := Fintype.card κ * K₀ * E₀ * ∑ j, u j ω) ?_).trans_eq (by ring)
        · simpa only [h0] using (hK (Function.update ω I c₀) le_rfl s l).1
        · simpa only [h0] using hle le_rfl (hx.trans hxl) ω
    _ = 2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
          (2 * (2 * (Fintype.card κ : ℝ) ^ 2 * M₂ + 2 * (A : ℝ) ^ 2 * Fintype.card κ * p *
            (Fintype.card κ * K₀ * E₀ * ∫ ω, ∑ j, u j ω ∂P)))) := by
        simp only [integral_const_mul]
        rw [integral_add (integrable_const _) ((hint.const_mul _).const_mul _)]
        simp [integral_const_mul]
    _ ≤ 2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
          (2 * (2 * (Fintype.card κ : ℝ) ^ 2 * M₂ + 2 * (A : ℝ) ^ 2 * Fintype.card κ * p *
            (Fintype.card κ * K₀ * E₀ * (p * exp (γ₀ * (exp (K₀ * A) - 1))))))) := by gcongr
    _ = _ := by ring

/-- **The number of clauses at a bounded rate per site.** If `lam binom(N - 1, p - 1) ≤ γ₀` with
`p ≥ 1` and `N ≥ 1`, then `binom(N, p) (lam + lam²) ≤ N γ₀ (1 + γ₀) / p`. -/
theorem choose_mul_add_sq_le {N p : ℕ} (hN : 0 < N) (hp : 1 ≤ p) {lam γ₀ : ℝ} (hlam0 : 0 ≤ lam)
    (hγ₀ : 0 ≤ γ₀) (hlam : lam * ((N - 1).choose (p - 1) : ℝ) ≤ γ₀) :
    (N.choose p : ℝ) * (lam + lam ^ 2) ≤ N * (γ₀ * (1 + γ₀)) / p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hN
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 hp
  rcases lt_or_ge n q with hnq | hqn
  · rw [Nat.choose_eq_zero_of_lt (by lia)]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hlam
  have hid : ((n + 1 : ℕ) : ℝ) * (n.choose q : ℝ) = ((n + 1).choose (q + 1) : ℝ) * (q + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n q
  have hle : lam ≤ γ₀ := (le_mul_of_one_le_right hlam0
    (by exact_mod_cast Nat.choose_pos hqn)).trans hlam
  rw [le_div_iff₀ (by positivity)]
  calc _ = ((n + 1 : ℕ) : ℝ) * (lam * (n.choose q : ℝ) * (1 + lam)) := by
        linear_combination (-(lam + lam ^ 2)) * hid
    _ ≤ _ := by gcongr

/-- **The fluctuation (4.138) of the free energy of the diluted model.** Under (6.173) (the terms
`θ t` are `A`-Lipschitz for the `ℓ¹` distance), `θ ≤ 0`, `E θ(0)² < ∞` (6.178), and with
`lam binom(N - 1, p - 1) ≤ γ₀`, there is `K`, not depending on the number `N` of sites, such that
for `0 ≤ x ≤ lam₀`, `E (φ(x) - E φ(x))² ≤ K / N`, where `φ(x) = N⁻¹ log ⟨exp (x N R)⟩` is the free
energy of the overlap `N R = ∑_i ∏_l f_l (σ_i^l)` of `n` replicas (Talagrand (6.187)-(6.193):
Efron-Stein over the clauses, and the effect of a clause bounded through the one-site moments). -/
theorem exists_integral_sq_sub_integral_replicaFreeEnergy_le {p : ℕ} (hp : 1 ≤ p)
    [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) {f : κ → ℝ → ℝ} {D : ℝ}
    (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|) {lam₀ γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      ∀ x ∈ Set.Icc 0 lam₀,
      ∫ ω, (replicaFreeEnergy p θ w f ω x - ∫ ω', replicaFreeEnergy p θ w f ω' x
          ∂dilutedDisorder ι p ν lam) ^ 2
        ∂dilutedDisorder ι p ν lam ≤
        K / Fintype.card ι := by
  obtain ⟨K₀, hK0, hK⟩ := exists_integral_sq_replica_tilted_le.{u1, u2, v} hw A
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hθm' (t) : Measurable (θ t) := hθm.of_uncurry_left
  set Q : ℝ := 4 * (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
    2 * (A : ℝ) ^ 2 * Fintype.card κ * p * (Fintype.card κ * K₀ *
      exp (K₀ * (lam₀ * D ^ Fintype.card κ)) * p * exp (γ₀ * (exp (K₀ * A) - 1)))) with hQ
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ ∫ t, θ t 0 ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    positivity
  refine ⟨γ₀ * (1 + γ₀) / p * Q, by positivity, fun ι _ _ hN lam hlam x hx => ?_⟩
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  refine (integral_sq_sub_integral_le_sum_integral_update
    (μ := fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    (Φ := fun ω => replicaFreeEnergy p θ w f ω x) (measurable_replicaFreeEnergy hθm w hfm x)
    (fun ω => abs_replicaFreeEnergy_le hθ0 w hfm hb ω hx.1 hθm') fun _ => (0, fun _ => t₀)).trans ?_
  refine (Finset.sum_le_sum fun I _ => integral_integral_sq_replicaFreeEnergy_update_sub_le hθm hA
    hθ0 ν hM hfm hb lam hlam hK0 (fun ω' x' hx' s l => hK ι κ T p hA hθ0 ω' f hb hL hx' s l) I _ rfl
    hx.1 hx.2).trans ?_
  calc _ = ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
        (((Fintype.card ι).choose p : ℝ) * ((lam : ℝ) + (lam : ℝ) ^ 2)) * Q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, nsmul_eq_mul, hQ]
        ring
    _ ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (Fintype.card ι * (γ₀ * (1 + γ₀)) / p) * Q := by
        gcongr
        exact choose_mul_add_sq_le hN hp lam.coe_nonneg hγ₀ hlam
    _ = _ := by field_simp

end SpinGlasses

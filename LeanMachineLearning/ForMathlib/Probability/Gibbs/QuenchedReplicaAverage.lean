/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.UniformlyBounded
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplicaVariational
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Quenched replica averages of integrable observables

Let `P` be the law of a disorder `ω`, let `μ` be a nonzero finite base law and let `E ω` be a
jointly measurable energy. The quenched average `𝔼 ⟨X⟩` of an observable `X (ω, σ)` of the disorder
and of `|ι|` replicas is one integral over `P ⊗ μ^ι`, with the density
`exp (∑ i, E ω (σ i) - |ι| log Z ω)`, where `Z ω = ∫ exp (E ω ·) dμ`. The calculus of quenched
averages is then the calculus of this density: differentiation in a parameter is differentiation
under one integral, and Gaussian integration by parts is Stein's identity in one coordinate of the
disorder.

The energy only needs an upper bound `E ω a ≤ A`. The factor `K ω` with `exp A ≤ K ω * Z ω` then
bounds the density of one replica, and an observable is admissible if it is integrable with the
weight `K ω ^ |ι|`. An energy with `|E| ≤ A` has the constant factor
`K = exp (2 A) / μ univ` (`MeasureTheory.exp_le_exp_div_mul_integral_exp`), and then the weight can
be left out. An energy which is unbounded from below, such as a Lipschitz function of a Gaussian
field, has a factor that grows exponentially in the field.

## Main statements

* `MeasureTheory.integrable_and_integral_integral_pi_tilted_eq`: the density formula;
* `MeasureTheory.integral_integral_pi_tilted_finset_sum_mul`: `𝔼 [⟨·⟩ h]` commutes with finite sums;
* `MeasureTheory.hasDerivAt_exp_sum_sub_card_mul_log_mul`: the derivative of the density times an
  observable and a function of `log Z`, for fixed replicas;
* `MeasureTheory.hasDerivAt_integral_integral_pi_tilted_of_integrable_envelope`: the derivative of
  `𝔼 ⟨Ψ⟩` in a parameter of the energy and of the observable;
* `MeasureTheory.abs_integral_integral_pi_tilted_le_of_abs_le_mul_comp`: a bound for the average of
  an observable that is dominated by a function of labels of the replicas;
* `ProbabilityTheory.IsStdGaussianCoord.integral_integral_pi_tilted_mul_comp_log`: Gaussian
  integration by parts in a coordinate of the disorder for `𝔼 [⟨Ψ⟩ g (log Z)]`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace MeasureTheory

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι]
  {P : Measure Ω} {μ : Measure α}

/-- The normalized Gibbs density of `|ι|` replicas is the exponential of the total energy minus
`|ι|` times the log partition function of one replica. -/
theorem exp_sum_div_integral_pi_exp_sum [SigmaFinite μ] {E : α → ℝ}
    (hZ : 0 < ∫ a, Real.exp (E a) ∂μ) (σ : ι → α) :
    Real.exp (∑ i, E (σ i)) / ∫ σ : ι → α, Real.exp (∑ i, E (σ i)) ∂(Measure.pi fun _ => μ) =
      Real.exp (∑ i, E (σ i) - Fintype.card ι * Real.log (∫ a, Real.exp (E a) ∂μ)) := by
  rw [integral_pi_exp_sum, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hZ]

/-- The partition function is positive if a multiple of it is at least a Boltzmann factor. -/
theorem integral_exp_pos_of_exp_le_mul {E : α → ℝ} {A K : ℝ}
    (hK : Real.exp A ≤ K * ∫ a, Real.exp (E a) ∂μ) : 0 < ∫ a, Real.exp (E a) ∂μ :=
  (integral_nonneg fun _ => (Real.exp_pos _).le).lt_of_ne' fun h => by
    rw [h, mul_zero] at hK
    exact hK.not_gt (Real.exp_pos A)

/-- For an energy with `E ≤ A` and `exp A ≤ K ∫ exp E`, the density of `|ι|` replicas is at most
`K ^ |ι|`. -/
theorem exp_sum_sub_card_mul_log_le {E : α → ℝ} {A K : ℝ} (hA : ∀ a, E a ≤ A)
    (hK : Real.exp A ≤ K * ∫ a, Real.exp (E a) ∂μ) (σ : ι → α) :
    Real.exp (∑ i, E (σ i) - Fintype.card ι * Real.log (∫ a, Real.exp (E a) ∂μ)) ≤
      K ^ Fintype.card ι := by
  have hZ := integral_exp_pos_of_exp_le_mul hK
  have h : ∑ i, E (σ i) - Fintype.card ι * Real.log (∫ a, Real.exp (E a) ∂μ) =
      ∑ i, (E (σ i) - Real.log (∫ a, Real.exp (E a) ∂μ)) := by simp
  rw [h, Real.exp_sum]
  refine (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_).trans_eq
    (Finset.prod_const K)
  rw [Real.exp_sub, Real.exp_log hZ, div_le_iff₀ hZ]
  exact (Real.exp_le_exp.2 (hA _)).trans hK

variable [IsFiniteMeasure μ]

/-- The factor `K` between a Boltzmann factor and the partition function is bounded from below. -/
theorem one_le_measureReal_mul_of_exp_le_mul {E : α → ℝ} {A K : ℝ} (hA : ∀ a, E a ≤ A)
    (hK : Real.exp A ≤ K * ∫ a, Real.exp (E a) ∂μ) : 0 < K ∧ 1 ≤ μ.real Set.univ * K := by
  have hZ := integral_exp_pos_of_exp_le_mul hK
  have hK0 : 0 < K := pos_of_mul_pos_left ((Real.exp_pos A).trans_le hK) hZ.le
  refine ⟨hK0, le_of_mul_le_mul_right ?_ (Real.exp_pos A)⟩
  have h : ∫ a, Real.exp (E a) ∂μ ≤ μ.real Set.univ * Real.exp A := by
    simpa only [integral_const, smul_eq_mul] using integral_mono_of_nonneg
      (ae_of_all _ fun a => (Real.exp_pos _).le) (integrable_const (Real.exp A))
      (ae_of_all μ fun a => Real.exp_le_exp.2 (hA a))
  linarith [mul_le_mul_of_nonneg_left h hK0.le]

/-- The weight `K ω ^ N` dominates every measurable factor bounded by `C K ω ^ n` with `n ≤ N`. -/
private theorem integrable_smul_of_abs_le_pow {β V : Type*} [MeasurableSpace β]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Ω → α → ℝ} {A : ℝ} (hA : ∀ ω a, E ω a ≤ A)
    {K : Ω → ℝ} (hKm : Measurable K) (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ)
    {ν : Measure β} {N : ℕ} {X : Ω × β → V}
    (hX : Integrable (fun p => K p.1 ^ N • X p) (P.prod ν)) {g : Ω × β → ℝ} (hg : Measurable g)
    {C : ℝ} {n : ℕ} (hn : n ≤ N) (hgC : ∀ p, |g p| ≤ C * K p.1 ^ n) :
    Integrable (fun p => g p • X p) (P.prod ν) := by
  have h ω := one_le_measureReal_mul_of_exp_le_mul (hA ω) (hK ω)
  refine hX.smul_of_abs_le_mul (C := C * μ.real Set.univ ^ (N - n)) (fun p => pow_pos (h p.1).1 _)
    ((hKm.comp measurable_fst).pow_const N).aestronglyMeasurable hg.aestronglyMeasurable
    fun p => (hgC p).trans ?_
  have hC : 0 ≤ C * K p.1 ^ n := (abs_nonneg _).trans (hgC p)
  calc C * K p.1 ^ n ≤ C * K p.1 ^ n * (μ.real Set.univ * K p.1) ^ (N - n) :=
        le_mul_of_one_le_right hC (one_le_pow₀ (h p.1).2)
    _ = _ := by
        rw [mul_pow, ← Nat.add_sub_of_le hn, pow_add, Nat.add_sub_cancel_left]
        ring

/-- **The density formula for a quenched replica average.** Let the energy be jointly measurable
with `E ≤ A`, let `exp A ≤ K ω ∫ exp (E ω ·) dμ`, and let `K ω ^ N • X` be integrable for
`P ⊗ μ^ι`, where `|ι| ≤ N`. Then the density `exp (∑ i, E ω (σ i) - |ι| log ∫ exp (E ω ·) dμ)` times
`X` is integrable, and its integral is the quenched average `∫ ω, ⟨X (ω, ·)⟩ ∂P`. -/
theorem integrable_and_integral_integral_pi_tilted_eq [SFinite P] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {A : ℝ} (hA : ∀ ω a, E ω a ≤ A)
    {K : Ω → ℝ} (hKm : Measurable K) (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ)
    {N : ℕ} (hN : Fintype.card ι ≤ N) {X : Ω × (ι → α) → V}
    (hX : Integrable (fun p => K p.1 ^ N • X p) (P.prod (Measure.pi fun _ => μ))) :
    Integrable (fun p : Ω × (ι → α) => Real.exp (∑ i, E p.1 (p.2 i) -
      Fintype.card ι * Real.log (∫ a, Real.exp (E p.1 a) ∂μ)) • X p)
      (P.prod (Measure.pi fun _ => μ)) ∧
    ∫ ω, ∫ σ, X (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P =
      ∫ p : Ω × (ι → α), Real.exp (∑ i, E p.1 (p.2 i) -
        Fintype.card ι * Real.log (∫ a, Real.exp (E p.1 a) ∂μ)) • X p
        ∂(P.prod (Measure.pi fun _ => μ)) := by
  have hJ : Measurable fun p : Ω × (ι → α) => ∑ i, E p.1 (p.2 i) :=
    Finset.measurable_sum _ fun i _ => hE.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hL : Measurable fun ω => Real.log (∫ a, Real.exp (E ω a) ∂μ) :=
    (hE.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log
  have h := integrable_smul_of_abs_le_pow hA hKm hK hX (C := 1)
    (g := fun p => Real.exp (∑ i, E p.1 (p.2 i) -
      Fintype.card ι * Real.log (∫ a, Real.exp (E p.1 a) ∂μ)))
    (hJ.sub ((hL.comp measurable_fst).const_mul (Fintype.card ι : ℝ))).exp hN fun p => by
      rw [one_mul, abs_of_pos (Real.exp_pos _)]
      exact exp_sum_sub_card_mul_log_le (hA p.1) (hK p.1) p.2
  refine ⟨h, ?_⟩
  have hW (p : Ω × (ι → α)) :=
    exp_sum_div_integral_pi_exp_sum (integral_exp_pos_of_exp_le_mul (hK p.1)) p.2
  have h' := integral_integral_tilted_eq_integral_prod_smul (P := P)
    (μ := Measure.pi fun _ : ι => μ) (E := fun ω (σ : ι → α) => ∑ i, E ω (σ i))
    (Y := fun ω σ => X (ω, σ)) (by simpa only [hW] using h)
  simp only [hW] at h'
  exact (integral_congr_ae (ae_of_all _ fun ω => by simp only [pi_tilted_eq_tilted_pi])).trans h'

/-- The Gibbs average of an observable that is integrable with the weight `K ω ^ N` is integrable
for the disorder. -/
theorem integrable_integral_pi_tilted_of_integrable_pow_smul [SFinite P] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {A : ℝ} (hA : ∀ ω a, E ω a ≤ A)
    {K : Ω → ℝ} (hKm : Measurable K) (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ)
    {N : ℕ} (hN : Fintype.card ι ≤ N) {X : Ω × (ι → α) → V}
    (hX : Integrable (fun p => K p.1 ^ N • X p) (P.prod (Measure.pi fun _ => μ))) :
    Integrable (fun ω => ∫ σ, X (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P := by
  have h := (integrable_and_integral_integral_pi_tilted_eq hE hA hKm hK hN hX).1.integral_prod_left
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [pi_tilted_eq_tilted_pi, integral_tilted,
    exp_sum_div_integral_pi_exp_sum (integral_exp_pos_of_exp_le_mul (hK ω))]

/-- The quenched average `𝔼 [⟨X⟩ h]`, with a bounded function `h` of the disorder, commutes with
finite sums of observables that are integrable with the weight `K ω ^ N`. -/
theorem integral_integral_pi_tilted_finset_sum_mul [SFinite P] {κ : Type*} (s : Finset κ)
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2) {A : ℝ}
    (hA : ∀ ω a, E ω a ≤ A) {K : Ω → ℝ} (hKm : Measurable K)
    (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ) {N : ℕ} (hN : Fintype.card ι ≤ N)
    {X : κ → Ω × (ι → α) → ℝ}
    (hX : ∀ k ∈ s, Integrable (fun p => K p.1 ^ N * X k p) (P.prod (Measure.pi fun _ => μ)))
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) :
    ∫ ω, (∫ σ, ∑ k ∈ s, X k (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P =
      ∑ k ∈ s, ∫ ω, (∫ σ, X k (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P := by
  have hXh k (hk : k ∈ s) : Integrable (fun p : Ω × (ι → α) => K p.1 ^ N • (X k p * h p.1))
      (P.prod (Measure.pi fun _ => μ)) :=
    ((hX k hk).mul_bdd (g := fun p => h p.1) (hh.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hC p.1)).congr (ae_of_all _ fun p => mul_assoc _ _ _)
  have h1 k (hk : k ∈ s) := integrable_and_integral_integral_pi_tilted_eq hE hA hKm hK hN (hXh k hk)
  have h2 := integrable_and_integral_integral_pi_tilted_eq hE hA hKm hK hN
    (X := fun p => ∑ k ∈ s, X k p * h p.1)
    (by simpa only [Finset.smul_sum] using integrable_finsetSum s hXh)
  simp only [← integral_mul_const, Finset.sum_mul]
  rw [h2.2, Finset.sum_congr rfl fun k hk => (h1 k hk).2,
    ← integral_finsetSum s fun k hk => (h1 k hk).1]
  simp only [Finset.smul_sum]

/-- The quenched average `𝔼 [⟨X⟩ h]`, with a bounded function `h` of the disorder, is additive in
observables that are integrable with the weight `K ω ^ N`. -/
theorem integral_integral_pi_tilted_add_mul [SFinite P] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {A : ℝ} (hA : ∀ ω a, E ω a ≤ A)
    {K : Ω → ℝ} (hKm : Measurable K) (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ)
    {N : ℕ} (hN : Fintype.card ι ≤ N) {X Y : Ω × (ι → α) → ℝ}
    (hX : Integrable (fun p => K p.1 ^ N * X p) (P.prod (Measure.pi fun _ => μ)))
    (hY : Integrable (fun p => K p.1 ^ N * Y p) (P.prod (Measure.pi fun _ => μ)))
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) :
    ∫ ω, (∫ σ, (X (ω, σ) + Y (ω, σ)) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P =
      ∫ ω, (∫ σ, X (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P +
        ∫ ω, (∫ σ, Y (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P := by
  simpa using integral_integral_pi_tilted_finset_sum_mul Finset.univ hE hA hKm hK hN
    (X := fun b : Bool => bif b then X else Y) (by rintro (_ | _) -; exacts [hY, hX]) hh hC

/-- **Derivative of a weighted replica density at fixed replicas.** Let the energies `e r` be
bounded from above and have the derivative `e' r`, with an integrable envelope, near `t`. Then the
density of the replicas `σ` times `ψ r * g (log Z r)` has at `t` the derivative
`density * ((ψ' + ψ ∑ i, e' (σ i)) g (log Z) + ψ ⟨e'⟩ (g' - |ι| g) (log Z))`. -/
theorem hasDerivAt_exp_sum_sub_card_mul_log_mul [NeZero μ] {e e' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (he : ∀ r ∈ s, Measurable (e r)) {A : ℝ} (hA : ∀ r ∈ s, ∀ a, e r a ≤ A)
    {b : α → ℝ} (hb : Integrable b μ)
    (he'b : ∀ r ∈ s, ∀ a, |e' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => e q a) (e' r a) r)
    {ψ : ℝ → ℝ} {ψ' : ℝ} (hψ : HasDerivAt ψ ψ' t) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' (Real.log (∫ a, Real.exp (e t a) ∂μ))) (σ : ι → α) :
    HasDerivAt (fun r => Real.exp (∑ i, e r (σ i) -
        Fintype.card ι * Real.log (∫ a, Real.exp (e r a) ∂μ)) *
        (ψ r * g (Real.log (∫ a, Real.exp (e r a) ∂μ))))
      (Real.exp (∑ i, e t (σ i) - Fintype.card ι * Real.log (∫ a, Real.exp (e t a) ∂μ)) *
        ((ψ' + ψ t * ∑ i, e' t (σ i)) * g (Real.log (∫ a, Real.exp (e t a) ∂μ)) +
          ψ t * (∫ a, e' t a ∂μ.tilted (e t)) *
            (g' - Fintype.card ι * g (Real.log (∫ a, Real.exp (e t a) ∂μ))))) t := by
  have ht := mem_of_mem_nhds hs
  have hL : HasDerivAt (fun r => Real.log (∫ a, Real.exp (e r a) ∂μ))
      (∫ a, e' t a ∂μ.tilted (e t)) t :=
    hasDerivAt_log_integral_exp_of_dominated hs
      (eventually_of_mem hs fun r hr => (he r hr).exp.aestronglyMeasurable)
      (integrable_exp_of_ae_le (he t ht).aemeasurable (ae_of_all _ (hA t ht)))
      (hb.mul_const (Real.exp A))
      (ae_of_all _ fun a r hr => abs_mul_exp_le (he'b r hr a) (hA r hr a))
      (ae_of_all _ hd)
  have hS : HasDerivAt (fun r => ∑ i, e r (σ i)) (∑ i, e' t (σ i)) t :=
    HasDerivAt.fun_sum fun i _ => hd (σ i) t ht
  exact ((hS.sub (hL.const_mul (Fintype.card ι : ℝ))).exp.mul
    (hψ.mul (hg.comp t hL))).congr_deriv (by
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]; ring)

/-- For almost every disorder, a replica average times the Gibbs average of a one-replica observable
is one average with a fresh replica `none`. -/
theorem ae_integral_pi_tilted_mul_integral_tilted {E : Ω → α → ℝ}
    {Ψ : Ω → (ι → α) → ℝ}
    (hΨ : AEStronglyMeasurable (fun p : Ω × (ι → α) => Ψ p.1 p.2) (P.prod (Measure.pi fun _ => μ)))
    {e : Ω → α → ℝ} (he : ∀ ω, Measurable (e ω)) :
    ∀ᵐ ω ∂P, (∫ σ, Ψ ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) *
        ∫ a, e ω a ∂μ.tilted (E ω) =
      ∫ σ : Option ι → α, Ψ ω (fun i => σ (some i)) * e ω (σ none)
        ∂(Measure.pi fun _ : Option ι => μ.tilted (E ω)) := by
  filter_upwards [hΨ.prodMk_left] with ω hω
  refine (integral_pi_fresh_replica_mul _ (Option.some_injective ι)
    (fun i => Option.some_ne_none i) _ _ ?_ (he ω).aestronglyMeasurable).symm
  rw [pi_tilted_eq_tilted_pi]
  exact hω.mono_ac (tilted_absolutelyContinuous _ _)

/-- A Gibbs average is at most `K` times the integral for the base law, if `E ≤ A` and
`exp A ≤ K ∫ exp E`. -/
theorem abs_integral_tilted_le_mul_integral_of_exp_le_mul {E : α → ℝ} {A K : ℝ}
    (hA : ∀ a, E a ≤ A) (hK : Real.exp A ≤ K * ∫ a, Real.exp (E a) ∂μ) {Y b : α → ℝ}
    (hb : Integrable b μ) (hY : ∀ a, |Y a| ≤ b a) :
    |∫ a, Y a ∂μ.tilted E| ≤ K * ∫ a, b a ∂μ := by
  have hZ := integral_exp_pos_of_exp_le_mul hK
  have hK0 := (one_le_measureReal_mul_of_exp_le_mul hA hK).1
  rw [integral_tilted, ← integral_const_mul]
  refine (Real.norm_eq_abs _).symm.trans_le
    (norm_integral_le_of_norm_le (hb.const_mul K) (ae_of_all _ fun a => ?_))
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hZ.le), Real.norm_eq_abs]
  exact mul_le_mul ((div_le_iff₀ hZ).2 ((Real.exp_le_exp.2 (hA a)).trans hK)) (hY a)
    (abs_nonneg _) hK0.le

omit [IsFiniteMeasure μ] in
/-- **An observable of finitely many replicas seen through a label.** Let `μ` be a probability
measure, `E ≤ A` and `exp A ≤ K ∫ exp E`. An integrable function `f` of the labels `π (σ (e r))` of
the distinct replicas `e r` stays integrable for the Gibbs law of `|ι|` replicas, and its absolute
first moment grows by at most the factor `K ^ |ι|`. -/
theorem integrable_comp_and_integral_pi_tilted_comp_le {β R : Type*} [MeasurableSpace β]
    [Fintype R] [IsProbabilityMeasure μ] {E : α → ℝ} (hE : Measurable E)
    {A K : ℝ} (hA : ∀ a, E a ≤ A) (hK : Real.exp A ≤ K * ∫ a, Real.exp (E a) ∂μ)
    {π : α → β} (hπ : Measurable π) {e : R → ι} (he : Function.Injective e) {f : (R → β) → ℝ}
    (hf : Integrable f (Measure.pi fun _ => μ.map π)) :
    Integrable (fun σ : ι → α => |f fun r => π (σ (e r))|) (Measure.pi fun _ => μ.tilted E) ∧
      ∫ σ : ι → α, |f fun r => π (σ (e r))| ∂(Measure.pi fun _ => μ.tilted E) ≤
        K ^ Fintype.card ι * ∫ b, |f b| ∂(Measure.pi fun _ => μ.map π) := by
  have := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable (μ := μ)).2 ‹_›
  have hp : MeasurePreserving (fun (σ : ι → α) r => π (σ (e r))) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ.map π) :=
    (measurePreserving_pi _ _ fun _ => hπ.measurePreserving μ).comp
      (measurePreserving_pi_comp_injective μ he)
  have hi := hp.integrable_comp_of_integrable hf.abs
  have hS (σ : ι → α) : ∑ i, E (σ i) ≤ Fintype.card ι * A :=
    (Finset.sum_le_sum fun i _ => hA (σ i)).trans_eq (by simp)
  simp only [pi_tilted_eq_tilted_pi]
  refine ⟨integrable_tilted_of_ae_le (Finset.measurable_sum _ fun i _ =>
    hE.comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ hS) hi, ?_⟩
  refine ((le_abs_self _).trans (abs_integral_tilted_le_mul_integral_of_exp_le_mul hS
    (K := K ^ Fintype.card ι) ?_ hi fun σ => (abs_abs _).le)).trans_eq ?_
  · rw [integral_pi_exp_sum, ← mul_pow, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos A).le hK _
  · rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (hp.map_eq ▸ hf.abs.aestronglyMeasurable)]
    rfl

omit [IsFiniteMeasure μ] in
/-- **A quenched replica average of an observable dominated by a function of labels.** If
`|J ω σ| ≤ M |f|`, where `f` depends only on the labels `π (σ (e r))` of the distinct replicas
`e r`, then the quenched average of `J` is at most `M 𝔼 [K ^ |ι|] ∫ |f|`. The factor `K ω` with
`exp A ≤ K ω ∫ exp (E ω ·)` may depend on the disorder, whose law is an arbitrary measure. -/
theorem abs_integral_integral_pi_tilted_le_of_abs_le_mul_comp {β R : Type*} [MeasurableSpace β]
    [Fintype R] [IsProbabilityMeasure μ] {E : Ω → α → ℝ}
    (hE : ∀ ω, Measurable (E ω)) {A : ℝ} (hA : ∀ ω a, E ω a ≤ A) {K : Ω → ℝ}
    (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ)
    (hKi : Integrable (fun ω => K ω ^ Fintype.card ι) P)
    {π : α → β} (hπ : Measurable π) {e : R → ι} (he : Function.Injective e) {f : (R → β) → ℝ}
    (hf : Integrable f (Measure.pi fun _ => μ.map π)) {J : Ω → (ι → α) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ ω σ, |J ω σ| ≤ M * |f fun r => π (σ (e r))|) :
    |∫ ω, ∫ σ, J ω σ ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P| ≤
      M * (∫ ω, K ω ^ Fintype.card ι ∂P) * ∫ b, |f b| ∂(Measure.pi fun _ => μ.map π) := by
  rw [mul_right_comm]
  refine abs_integral_le_const_mul_integral P hKi (ae_of_all _ fun ω => ?_)
  obtain ⟨hi, hle⟩ := integrable_comp_and_integral_pi_tilted_comp_le (hE ω) (hA ω) (hK ω) hπ he hf
  refine (abs_integral_le_const_mul_integral _ hi (ae_of_all _ (hJ ω))).trans ?_
  rw [mul_assoc, mul_comm (∫ _, _ ∂_)]
  exact mul_le_mul_of_nonneg_left hle hM

/-! ### Integrability with the weight `K ω ^ N` -/

omit [IsFiniteMeasure μ] in
/-- An observable that is dominated by one which is integrable with the weight `K ω ^ N` is
integrable with this weight. -/
theorem integrable_pow_mul_of_abs_le {β : Type*} [MeasurableSpace β] {ν : Measure β} {K : Ω → ℝ}
    (hKm : Measurable K) (hK0 : ∀ ω, 0 ≤ K ω) {N : ℕ} {X Y : Ω × β → ℝ}
    (hY : Integrable (fun p => K p.1 ^ N * Y p) (P.prod ν))
    (hX : AEStronglyMeasurable X (P.prod ν)) (h : ∀ p, |X p| ≤ Y p) :
    Integrable (fun p => K p.1 ^ N * X p) (P.prod ν) :=
  hY.mono' (((hKm.comp measurable_fst).pow_const N).aestronglyMeasurable.mul hX)
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hK0 _) _)]
      exact mul_le_mul_of_nonneg_left (h p) (pow_nonneg (hK0 _) _))

/-- An observable that is integrable with a positive measurable weight is measurable. -/
private theorem aestronglyMeasurable_of_integrable_pow_mul {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {K : Ω → ℝ} (hKm : Measurable K) (hK0 : ∀ ω, 0 < K ω) {N : ℕ} {X : Ω × β → ℝ}
    (hX : Integrable (fun p => K p.1 ^ N * X p) (P.prod ν)) :
    AEStronglyMeasurable X (P.prod ν) :=
  (((hKm.comp measurable_fst).pow_const N).inv.aestronglyMeasurable.mul hX.1).congr
    (ae_of_all _ fun p => inv_mul_cancel_left₀ (pow_pos (hK0 p.1) N).ne' (X p))

section Weighted

variable {E E' : Ω → α → ℝ} {A : ℝ} {K : Ω → ℝ} (hKm : Measurable K)
  (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ)
  (hE' : Measurable fun p : Ω × α => E' p.1 p.2) {b : Ω → α → ℝ} (hE'b : ∀ ω a, |E' ω a| ≤ b ω a)
  {Ψ c : Ω × (ι → α) → ℝ} (hΨ : AEStronglyMeasurable Ψ (P.prod (Measure.pi fun _ => μ)))
  (hΨc : ∀ p, |Ψ p| ≤ c p)

omit [IsFiniteMeasure μ] in
include hKm hE' hE'b hΨ hΨc in
/-- An observable with the envelope `c`, times the sum over the replicas of a function with the
envelope `b`, is integrable with the weight `K ω ^ N` if every `c b(σ_i)` is. -/
private theorem integrable_pow_mul_mul_sum (hK0 : ∀ ω, 0 ≤ K ω) {N : ℕ}
    (hcb : ∀ i, Integrable (fun p : Ω × (ι → α) => K p.1 ^ N * (c p * b p.1 (p.2 i)))
      (P.prod (Measure.pi fun _ => μ))) :
    Integrable (fun p : Ω × (ι → α) => K p.1 ^ N * (Ψ p * ∑ i, E' p.1 (p.2 i)))
      (P.prod (Measure.pi fun _ => μ)) := by
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_pow_mul_of_abs_le hKm hK0 (hcb i)
    (hΨ.mul (hE'.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable)
    fun p => abs_mul_le_mul_of_abs_le (hΨc p) (hE'b _ _)

include hKm hK hE' hE'b hΨ hΨc in
/-- An observable with the envelope `c`, times the Gibbs average of a function with the envelope
`b`, is integrable with the weight `K ω ^ N` if `c ∫ b dμ` is integrable with the weight
`K ω ^ (N + 1)`. -/
private theorem integrable_pow_mul_mul_integral_tilted
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (hA : ∀ ω a, E ω a ≤ A)
    (hb : ∀ ω, Integrable (b ω) μ) {N : ℕ}
    (hcμ : Integrable (fun p : Ω × (ι → α) => K p.1 ^ (N + 1) * (c p * ∫ a, b p.1 a ∂μ))
      (P.prod (Measure.pi fun _ => μ))) :
    Integrable (fun p : Ω × (ι → α) => K p.1 ^ N * (Ψ p * ∫ a, E' p.1 a ∂μ.tilted (E p.1)))
      (P.prod (Measure.pi fun _ => μ)) :=
  integrable_pow_mul_of_abs_le hKm
    (fun ω => (one_le_measureReal_mul_of_exp_le_mul (hA ω) (hK ω)).1.le)
    (Y := fun p => K p.1 * (c p * ∫ a, b p.1 a ∂μ))
    (hcμ.congr (ae_of_all _ fun p => by ring))
    (hΨ.mul ((stronglyMeasurable_integral_tilted_dep hE hE'.stronglyMeasurable).measurable.comp
      measurable_fst).aestronglyMeasurable)
    fun p => (abs_mul_le_mul_of_abs_le (hΨc p) (abs_integral_tilted_le_mul_integral_of_exp_le_mul
      (hA p.1) (hK p.1) (hb p.1) (hE'b p.1))).trans_eq (by ring)

end Weighted

/-- The density of the replicas `σ` for the energy `e` of one replica. -/
local notation "ρ[" e ", " σ "]" => Real.exp (Finset.sum Finset.univ (fun i => e (σ i)) -
  (Fintype.card ι : ℝ) * Real.log (∫ a, Real.exp (e a) ∂μ))

section Derivative

variable [NeZero μ] [SFinite P]
    {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable fun p : Ω × α => E r p.1 p.2)
    {A : ℝ} (hA : ∀ r ∈ s, ∀ ω a, E r ω a ≤ A) {K : Ω → ℝ} (hKm : Measurable K)
    (hK : ∀ r ∈ s, ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E r ω a) ∂μ)
    {b : Ω → α → ℝ} (hb : ∀ ω, Integrable (b ω) μ) (hE'b : ∀ r ∈ s, ∀ ω a, |E' r ω a| ≤ b ω a)
    (hd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {Ψ Ψ' : ℝ → Ω → (ι → α) → ℝ}
    (hΨ : ∀ r ∈ s, AEStronglyMeasurable (fun p : Ω × (ι → α) => Ψ r p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)))
    {c β : Ω → (ι → α) → ℝ} (hΨc : ∀ r ∈ s, ∀ ω σ, |Ψ r ω σ| ≤ c ω σ)
    (hΨ'β : ∀ r ∈ s, ∀ ω σ, |Ψ' r ω σ| ≤ β ω σ)
    (hΨd : ∀ ω σ, ∀ r ∈ s, HasDerivAt (fun q => Ψ q ω σ) (Ψ' r ω σ) r)
    (hc : Integrable (fun p : Ω × (ι → α) => K p.1 ^ (Fintype.card ι + 1) * c p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)))
    (hβ : Integrable (fun p : Ω × (ι → α) => K p.1 ^ (Fintype.card ι + 1) * β p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)))
    (hcb : ∀ i, Integrable (fun p : Ω × (ι → α) =>
      K p.1 ^ (Fintype.card ι + 1) * (c p.1 p.2 * b p.1 (p.2 i))) (P.prod (Measure.pi fun _ => μ)))
    (hcμ : Integrable (fun p : Ω × (ι → α) =>
      K p.1 ^ (Fintype.card ι + 1) * (c p.1 p.2 * ∫ a, b p.1 a ∂μ))
      (P.prod (Measure.pi fun _ => μ)))

omit [MeasurableSpace Ω] [NeZero μ] in
include hA hK hb hE'b hΨc hΨ'β in
/-- The envelope of the derivative of the density times the observable. -/
private theorem abs_density_mul_deriv_le {r : ℝ} (hr : r ∈ s) (ω : Ω) (σ : ι → α) :
    |ρ[E r ω, σ] * (Ψ' r ω σ + Ψ r ω σ * ∑ i, E' r ω (σ i) -
        Fintype.card ι * (Ψ r ω σ * ∫ a, E' r ω a ∂μ.tilted (E r ω)))| ≤
      K ω ^ Fintype.card ι * (β ω σ + ∑ i, c ω σ * b ω (σ i)) +
        Fintype.card ι * (K ω ^ (Fintype.card ι + 1) * (c ω σ * ∫ a, b ω a ∂μ)) := by
  have hdens := (abs_of_pos (Real.exp_pos _)).trans_le
    (exp_sum_sub_card_mul_log_le (hA r hr ω) (hK r hr ω) σ)
  have hsum : |Ψ r ω σ * ∑ i, E' r ω (σ i)| ≤ ∑ i, c ω σ * b ω (σ i) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      abs_mul_le_mul_of_abs_le (hΨc r hr _ _) (hE'b r hr _ _))
  have hmean : |(Fintype.card ι : ℝ) * (Ψ r ω σ * ∫ a, E' r ω a ∂μ.tilted (E r ω))| ≤
      Fintype.card ι * (c ω σ * (K ω * ∫ a, b ω a ∂μ)) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_mul_of_abs_le (hΨc r hr _ _)
      (abs_integral_tilted_le_mul_integral_of_exp_le_mul (hA r hr ω) (hK r hr ω) (hb ω)
        (hE'b r hr ω))) (Nat.cast_nonneg _)
  refine (abs_mul_le_mul_of_abs_le hdens ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hΨ'β r hr ω σ) hsum)) hmean))).trans_eq (by ring)

include hs hE hA hKm hK hb hE'b hd hΨ hΨc hΨ'β hΨd hc hβ hcb hcμ in
/-- The derivative of the integral of the density times the observable. -/
private theorem hasDerivAt_integral_density_mul :
    HasDerivAt (fun r => ∫ p : Ω × (ι → α), ρ[E r p.1, p.2] * Ψ r p.1 p.2
        ∂(P.prod (Measure.pi fun _ => μ)))
      (∫ p : Ω × (ι → α), ρ[E t p.1, p.2] * (Ψ' t p.1 p.2 + Ψ t p.1 p.2 * ∑ i, E' t p.1 (p.2 i) -
        Fintype.card ι * (Ψ t p.1 p.2 * ∫ a, E' t p.1 a ∂μ.tilted (E t p.1)))
        ∂(P.prod (Measure.pi fun _ => μ))) t := by
  have ht := mem_of_mem_nhds hs
  have hK0 ω := (one_le_measureReal_mul_of_exp_le_mul (hA t ht ω) (hK t ht ω)).1
  have hF r (hr : r ∈ s) := (integrable_and_integral_integral_pi_tilted_eq (hE r hr) (hA r hr) hKm
    (hK r hr) (Nat.le_succ _) (integrable_pow_mul_of_abs_le hKm (fun ω => (hK0 ω).le) hc (hΨ r hr)
      fun p => hΨc r hr p.1 p.2)).1
  have hβb : Integrable (fun p : Ω × (ι → α) => K p.1 ^ (Fintype.card ι + 1) *
      (β p.1 p.2 + ∑ i, c p.1 p.2 * b p.1 (p.2 i))) (P.prod (Measure.pi fun _ => μ)) := by
    simp only [mul_add, Finset.mul_sum]
    exact hβ.add (integrable_finsetSum _ fun i _ => hcb i)
  refine hasDerivAt_integral_of_dominated_loc_of_hasDerivAt (interior_mem_nhds.2 hs)
    (eventually_of_mem hs fun r hr => (hF r hr).1) (hF t ht)
    (ae_of_all _ fun p r hr => abs_density_mul_deriv_le hA hK hb hE'b hΨc hΨ'β
      (interior_subset hr) p.1 p.2)
    ((integrable_smul_of_abs_le_pow (hA t ht) hKm (hK t ht) (C := 1) hβb
      ((hKm.comp measurable_fst).pow_const _) (Nat.le_succ _) fun p => by
        rw [one_mul, Function.comp_apply, abs_of_pos (pow_pos (hK0 _) _)]).add (hcμ.const_mul _))
    (ae_of_all _ fun p r hr => ?_)
  refine (hasDerivAt_exp_sum_sub_card_mul_log_mul (μ := μ) (mem_interior_iff_mem_nhds.1 hr)
    (e := fun q => E q p.1) (e' := fun q => E' q p.1)
    (fun q hq => (hE q hq).comp measurable_prodMk_left)
    (fun q hq => hA q hq p.1) (hb p.1)
    (fun q hq => hE'b q hq p.1) (fun a q hq => hd p.1 a q hq) (hΨd p.1 p.2 r (interior_subset hr))
    (hasDerivAt_const (Real.log (∫ a, Real.exp (E r p.1 a) ∂μ)) (1 : ℝ)) p.2).congr_deriv ?_
    |>.congr_of_eventuallyEq (.of_forall fun q => by simp only [mul_one, smul_eq_mul])
  ring

include hs hE hA hKm hK hb hE'b hd hΨ hΨc hΨ'β hΨd hc hβ hcb hcμ in
/-- **Derivative of a quenched replica average.** For the parameters `r` near `t` the energy is at
most `A` and `exp A ≤ K ω ∫ exp (E r ω ·) dμ`. The energy has a derivative `E'` with an envelope
`b`, and the observable `Ψ` and its derivative `Ψ'` have the envelopes `c` and `β`. If `c`, `β`,
`c b(σ_i)` and `c ∫ b dμ` are integrable for `P ⊗ μ^ι` with the weight `K ω ^ (|ι| + 1)`, then
`d/dt 𝔼 ⟨Ψ⟩ = 𝔼 ⟨Ψ' + Ψ ∑ i, E'(σ_i)⟩ - |ι| 𝔼 ⟨Ψ E'(σ_none)⟩`, where the replica `none` is fresh.
Neither `Ψ` nor `E'` has to be bounded. -/
theorem hasDerivAt_integral_integral_pi_tilted_of_integrable_envelope :
    HasDerivAt (fun r => ∫ ω, ∫ σ, Ψ r ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E r ω)) ∂P)
      (∫ ω, ∫ σ, (Ψ' t ω σ + Ψ t ω σ * ∑ i, E' t ω (σ i))
          ∂(Measure.pi fun _ : ι => μ.tilted (E t ω)) ∂P -
        Fintype.card ι * ∫ ω, ∫ σ : Option ι → α, Ψ t ω (fun i => σ (some i)) * E' t ω (σ none)
          ∂(Measure.pi fun _ : Option ι => μ.tilted (E t ω)) ∂P) t := by
  have ht := mem_of_mem_nhds hs
  have hK0 ω := (one_le_measureReal_mul_of_exp_le_mul (hA t ht ω) (hK t ht ω)).1.le
  have hF r (hr : r ∈ s) := (integrable_and_integral_integral_pi_tilted_eq (hE r hr) (hA r hr) hKm
    (hK r hr) (Nat.le_succ _) (integrable_pow_mul_of_abs_le hKm hK0 hc (hΨ r hr)
      fun p => hΨc r hr p.1 p.2)).2
  have hΨ' : AEStronglyMeasurable (fun p : Ω × (ι → α) => Ψ' t p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)) :=
    aestronglyMeasurable_of_hasDerivAt_param_of_eventually (G := fun p r => Ψ r p.1 p.2)
      (ae_of_all _ fun p => hΨd p.1 p.2 t ht) (eventually_of_mem hs hΨ)
  have hE' : Measurable fun p : Ω × α => E' t p.1 p.2 :=
    (stronglyMeasurable_of_hasDerivAt_param_of_eventually (G := fun p r => E r p.1 p.2)
      (fun p => hd p.1 p.2 t ht)
      (eventually_of_mem hs fun r hr => (hE r hr).stronglyMeasurable)).measurable
  have h₁ := integrable_and_integral_integral_pi_tilted_eq (hE t ht) (hA t ht) hKm (hK t ht)
    (Nat.le_succ _) (X := fun p => Ψ' t p.1 p.2 + Ψ t p.1 p.2 * ∑ i, E' t p.1 (p.2 i))
    (((integrable_pow_mul_of_abs_le hKm hK0 hβ hΨ' fun p => hΨ'β t ht p.1 p.2).add
      (integrable_pow_mul_mul_sum hKm hE' (hE'b t ht) (hΨ t ht)
        (fun p => hΨc t ht p.1 p.2) hK0 hcb)).congr (ae_of_all _ fun p => (mul_add _ _ _).symm))
  have h₂ := integrable_and_integral_integral_pi_tilted_eq (hE t ht) (hA t ht) hKm (hK t ht) le_rfl
    (X := fun p => Ψ t p.1 p.2 * ∫ a, E' t p.1 a ∂μ.tilted (E t p.1))
    (integrable_pow_mul_mul_integral_tilted hKm (hK t ht) hE' (hE'b t ht) (hΨ t ht)
      (fun p => hΨc t ht p.1 p.2) (hE t ht) (hA t ht) hb hcμ)
  have h₃ : ∀ p : Ω × (ι → α), ρ[E t p.1, p.2] • (Ψ' t p.1 p.2 + Ψ t p.1 p.2 *
      ∑ i, E' t p.1 (p.2 i)) - Fintype.card ι * (ρ[E t p.1, p.2] • (Ψ t p.1 p.2 *
        ∫ a, E' t p.1 a ∂μ.tilted (E t p.1))) = ρ[E t p.1, p.2] * (Ψ' t p.1 p.2 + Ψ t p.1 p.2 *
      ∑ i, E' t p.1 (p.2 i) - Fintype.card ι * (Ψ t p.1 p.2 *
        ∫ a, E' t p.1 a ∂μ.tilted (E t p.1))) := fun p => by simp only [smul_eq_mul]; ring
  refine ((hasDerivAt_integral_density_mul hs hE hA hKm hK hb hE'b hd hΨ hΨc hΨ'β hΨd hc hβ hcb
    hcμ).congr_of_eventuallyEq (eventually_of_mem hs hF)).congr_deriv ?_
  have h₄ := integral_sub h₁.1 (h₂.1.const_mul (Fintype.card ι : ℝ))
  rw [integral_const_mul, ← h₁.2, ← h₂.2] at h₄
  rw [← integral_congr_ae (ae_of_all _ h₃), h₄]
  simp only [integral_mul_const]
  rw [integral_congr_ae (ae_integral_pi_tilted_mul_integral_tilted (E := E t) (e := E' t)
    (hΨ t ht) fun ω => hE'.comp measurable_prodMk_left)]

end Derivative

section Stein

variable [NeZero μ] [SFinite P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (hP : ProbabilityTheory.IsStdGaussianCoord P c upd)
    (hupd : ∀ ω, upd ω (c ω) = ω) {E E' : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (hE' : Measurable fun p : Ω × α => E' p.1 p.2)
    {A : ℝ} (hA : ∀ ω a, E ω a ≤ A) {K : Ω → ℝ} (hKm : Measurable K)
    (hK : ∀ ω, Real.exp A ≤ K ω * ∫ a, Real.exp (E ω a) ∂μ)
    {b : α → ℝ} (hb : Integrable b μ) (hE'b : ∀ ω a, |E' ω a| ≤ b a)
    (hd : ∀ ω a τ, HasDerivAt (fun q => E (upd ω q) a) (E' (upd ω τ) a) τ)
    {Ψ Ψ' : Ω → (ι → α) → ℝ}
    (hcΨ : Integrable (fun p : Ω × (ι → α) =>
      K p.1 ^ (Fintype.card ι + 1) * (c p.1 * Ψ p.1 p.2)) (P.prod (Measure.pi fun _ => μ)))
    (hΨ : Integrable (fun p : Ω × (ι → α) => K p.1 ^ (Fintype.card ι + 1) * Ψ p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)))
    (hΨ' : Integrable (fun p : Ω × (ι → α) => K p.1 ^ (Fintype.card ι + 1) * Ψ' p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)))
    (hΨb : ∀ i, Integrable (fun p : Ω × (ι → α) =>
      K p.1 ^ (Fintype.card ι + 1) * (|Ψ p.1 p.2| * b (p.2 i))) (P.prod (Measure.pi fun _ => μ)))
    (hΨd : ∀ ω σ, HasDerivAt (fun q => Ψ (upd ω q) σ) (Ψ' ω σ) (c ω))
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {C C' : ℝ}
    (hgC : ∀ ω, |g (Real.log (∫ a, Real.exp (E ω a) ∂μ))| ≤ C)
    (hgC' : ∀ ω, |deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ))| ≤ C')

/-- The log partition function of one replica. -/
local notation "L[" ω "]" => Real.log (∫ a, Real.exp (E ω a) ∂μ)

include hP hupd hE hA hb hE'b hd hΨd hg in
/-- Stein's identity for the density times the observable and a function of `log Z`. -/
private theorem integral_coord_mul_density_mul
    (h₁ : Integrable (fun p : Ω × (ι → α) => ρ[E p.1, p.2] * (c p.1 * Ψ p.1 p.2 * g L[p.1]))
      (P.prod (Measure.pi fun _ => μ)))
    (h₂ : Integrable (fun p : Ω × (ι → α) => ρ[E p.1, p.2] *
        ((Ψ' p.1 p.2 + Ψ p.1 p.2 * ∑ i, E' p.1 (p.2 i)) * g L[p.1]) + ρ[E p.1, p.2] *
        (Ψ p.1 p.2 * (∫ a, E' p.1 a ∂μ.tilted (E p.1)) *
          (deriv g L[p.1] - Fintype.card ι * g L[p.1])))
      (P.prod (Measure.pi fun _ => μ))) :
    ∫ p : Ω × (ι → α), ρ[E p.1, p.2] * (c p.1 * Ψ p.1 p.2 * g L[p.1])
        ∂(P.prod (Measure.pi fun _ => μ)) =
      ∫ p : Ω × (ι → α), ρ[E p.1, p.2] *
        ((Ψ' p.1 p.2 + Ψ p.1 p.2 * ∑ i, E' p.1 (p.2 i)) * g L[p.1]) + ρ[E p.1, p.2] *
        (Ψ p.1 p.2 * (∫ a, E' p.1 a ∂μ.tilted (E p.1)) *
          (deriv g L[p.1] - Fintype.card ι * g L[p.1])) ∂(P.prod (Measure.pi fun _ => μ)) := by
  have hc p : ρ[E (Prod.fst p), Prod.snd p] * (c p.1 * Ψ p.1 p.2 * g L[p.1]) =
      c p.1 * (ρ[E (Prod.fst p), Prod.snd p] * (Ψ p.1 p.2 * g L[p.1])) := by ring
  simp only [hc] at h₁ ⊢
  refine hP.prod_left (Q := Measure.pi fun _ : ι => μ)
    (fun p => ρ[E (Prod.fst p), Prod.snd p] * (Ψ p.1 p.2 * g L[p.1])) _ h₁ h₂ fun p => ?_
  have h := hasDerivAt_exp_sum_sub_card_mul_log_mul (μ := μ) (t := c p.1) univ_mem
    (e := fun q => E (upd p.1 q)) (e' := fun q => E' (upd p.1 q))
    (fun q _ => hE.comp measurable_prodMk_left)
    (fun q _ => hA _) hb (fun q _ => hE'b _) (fun a q _ => hd p.1 a q)
    (hΨd p.1 p.2) (hg _).hasDerivAt p.2
  simp only [hupd] at h
  exact h.congr_deriv (by ring)

include hP hupd hE hE' hA hKm hK hb hE'b hd hcΨ hΨ hΨ' hΨb hΨd hg hgC hgC' in
/-- **Gaussian integration by parts for a quenched replica average, in one coordinate of the
disorder.** Let `c` be a standard Gaussian coordinate of `P`, and let `E'` and `Ψ'` be the
derivatives of the energy and of the observable along its lines. Then
`𝔼 [⟨c Ψ⟩ g(log Z)] = 𝔼 [⟨Ψ' + Ψ ∑ i, E'(σ_i)⟩ g(log Z)] +
𝔼 [⟨Ψ E'(σ_none)⟩ (g' - |ι| g)(log Z)]`, where the replica `none` is fresh. The energy is at most
`A` with `exp A ≤ K ω Z ω`, its derivative has an integrable envelope `b` on the state space, and
`c Ψ`, `Ψ`, `Ψ'` and `|Ψ| b(σ_i)` are integrable with the weight `K ω ^ (|ι| + 1)`. -/
theorem _root_.ProbabilityTheory.IsStdGaussianCoord.integral_integral_pi_tilted_mul_comp_log :
    ∫ ω, (∫ σ, c ω * Ψ ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) *
        g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) ∂P =
      ∫ ω, (∫ σ, (Ψ' ω σ + Ψ ω σ * ∑ i, E' ω (σ i))
          ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) *
          g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) ∂P +
        ∫ ω, (∫ σ : Option ι → α, Ψ ω (fun i => σ (some i)) * E' ω (σ none)
          ∂(Measure.pi fun _ : Option ι => μ.tilted (E ω))) *
          (deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) -
            Fintype.card ι * g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) ∂P := by
  have hK0 ω : 0 < K ω := (one_le_measureReal_mul_of_exp_le_mul (hA ω) (hK ω)).1
  have hΨm := aestronglyMeasurable_of_integrable_pow_mul hKm hK0 hΨ
  have hLm : Measurable fun ω => L[ω] :=
    (hE.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log
  have hgm : Measurable fun ω => g L[ω] := hg.continuous.measurable.comp hLm
  have hg'm : Measurable fun ω => deriv g L[ω] - Fintype.card ι * g L[ω] :=
    ((measurable_deriv g).comp hLm).sub (hgm.const_mul _)
  obtain ⟨B, hB⟩ : ∃ B, ∀ ω, |deriv g L[ω] - Fintype.card ι * g L[ω]| ≤ B :=
    exists_abs_le_sub ⟨C', hgC'⟩ (exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ ⟨C, hgC⟩)
  have hbdd {X : Ω × (ι → α) → ℝ} {N : ℕ}
      (hX : Integrable (fun p => K p.1 ^ N * X p) (P.prod (Measure.pi fun _ => μ)))
      {h : Ω → ℝ} (hh : Measurable h) {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
      Integrable (fun p => K p.1 ^ N • (X p * h p.1)) (P.prod (Measure.pi fun _ => μ)) :=
    (hX.mul_bdd (g := fun p => h p.1) (hh.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hB p.1)).congr (ae_of_all _ fun p => mul_assoc _ _ _)
  have h₁ := integrable_and_integral_integral_pi_tilted_eq hE hA hKm hK (Nat.le_succ _)
    (hbdd hcΨ hgm hgC)
  have h₂ := integrable_and_integral_integral_pi_tilted_eq hE hA hKm hK (Nat.le_succ _)
    (hbdd (X := fun p => Ψ' p.1 p.2 + Ψ p.1 p.2 * ∑ i, E' p.1 (p.2 i)) ((hΨ'.add
      (integrable_pow_mul_mul_sum hKm hE' hE'b hΨm (fun _ => le_rfl) (fun ω => (hK0 ω).le)
        hΨb)).congr (ae_of_all _ fun p => (mul_add _ _ _).symm)) hgm hgC)
  have h₃ := integrable_and_integral_integral_pi_tilted_eq hE hA hKm hK le_rfl
    (hbdd (X := fun p => Ψ p.1 p.2 * ∫ a, E' p.1 a ∂μ.tilted (E p.1))
      (integrable_pow_mul_mul_integral_tilted hKm hK hE' hE'b hΨm (fun _ => le_rfl) hE hA
        (fun _ => hb) ((hΨ.abs.mul_const (∫ a, b a ∂μ)).congr (ae_of_all _ fun p => by
          simp only [abs_mul, abs_of_pos (pow_pos (hK0 p.1) _), mul_assoc]))) hg'm hB)
  have h := integral_coord_mul_density_mul hP hupd hE hA hb hE'b hd hΨd hg h₁.1 (h₂.1.add h₃.1)
  simp only [← smul_eq_mul (Real.exp _)] at h
  rw [integral_add h₂.1 h₃.1, ← h₁.2, ← h₂.2, ← h₃.2] at h
  simp only [integral_mul_const] at h
  refine h.trans (congrArg _ (integral_congr_ae
    ((ae_integral_pi_tilted_mul_integral_tilted (E := E) (e := E') hΨm
      fun ω => hE'.comp measurable_prodMk_left).mono fun ω hω => ?_)))
  exact congrArg (· * _) hω

end Stein

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity

/-!
# Replica Gibbs measures on an arbitrary base space

For a finite measure `μ` and a bounded energy `E`, the `ι`-fold product of the Gibbs measure
`μ.tilted E` is the Gibbs measure of the product base law with the energy summed over replicas.
This is the base-space-free analogue of the counting-measure replica API in
`ForMathlib/Probability/Gibbs/ReplicaMarginal.lean`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Topology

namespace MeasureTheory

/-- Any function on a finite type with values in a lattice-ordered additive group (for
instance `ℝ`) is bounded in absolute value. -/
theorem exists_abs_le_of_finite {X G : Type*} [Finite X] [Lattice G] [AddGroup G] (f : X → G) :
    ∃ C : G, ∀ x : X, |f x| ≤ C :=
  Finite.exists_le fun x => |f x|

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The product of copies of the zero measure over a nonempty finite index type is zero. -/
theorem pi_const_zero_eq_zero {α J : Type*} [MeasurableSpace α] [Fintype J] [Nonempty J] :
    Measure.pi (fun _ : J => (0 : Measure α)) = 0 :=
  Measure.measure_univ_eq_zero.mp (by
    simp [Measure.pi_univ, Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary J))])

/-- A finite product of measures each of which is zero or a probability measure is zero or a
probability measure. Every tilted measure `μ.tilted E` is of this kind, so its replica products
are too, with no normalization hypothesis on `E`. -/
instance isZeroOrProbabilityMeasure_pi {J : Type*} [Fintype J] {β : J → Type*}
    [∀ j, MeasurableSpace (β j)] (ν : ∀ j, Measure (β j)) [∀ j, IsZeroOrProbabilityMeasure (ν j)] :
    IsZeroOrProbabilityMeasure (Measure.pi ν) := by
  rw [isZeroOrProbabilityMeasure_iff, Measure.pi_univ]
  by_cases h : ∃ j, ν j Set.univ = 0
  · obtain ⟨j, hj⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  · refine Or.inr (Finset.prod_eq_one fun j _ => ?_)
    exact (IsZeroOrProbabilityMeasure.measure_univ (μ := ν j)).resolve_left fun hj => h ⟨j, hj⟩

omit [IsFiniteMeasure μ] in
/-- The partition function of a product of replicas is the product of partition functions. -/
theorem integral_pi_exp_sum [SigmaFinite μ] (E : α → ℝ) :
    ∫ σ : ι → α, Real.exp (∑ i, E (σ i)) ∂(Measure.pi fun _ => μ) =
      (∫ a, Real.exp (E a) ∂μ) ^ Fintype.card ι := by
  simp_rw [Real.exp_sum]
  exact integral_fintype_prod_eq_pow (fun a => Real.exp (E a))

/-- For a finite family of σ-finite base measures, the product of their exponential tilts
is the tilt of the product base law by the sum of the coordinate energies. This uses
the product-density formula `Measure.pi_withDensity`. -/
theorem Measure.pi_tilted_eq_tilted_sum {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, MeasurableSpace (A j)] (ν : ∀ j, Measure (A j)) [∀ j, SigmaFinite (ν j)]
    (e : ∀ j, A j → ℝ) :
    Measure.pi (fun j => (ν j).tilted (e j)) =
      (Measure.pi ν).tilted (fun x => ∑ j, e j (x j)) := by
  let Z (j : J) := ∫ a, Real.exp (e j a) ∂ν j
  let w (j : J) (a : A j) := ENNReal.ofReal (Real.exp (e j a) / Z j)
  have hw (j : J) : AEMeasurable (w j) (ν j) := by
    by_cases hj : Integrable (fun a => Real.exp (e j a)) (ν j)
    · exact (hj.aemeasurable.div_const _).ennreal_ofReal
    · simp only [w, Z, integral_undef hj, div_zero, ENNReal.ofReal_zero]
      exact aemeasurable_const
  have : ∀ j, SigmaFinite ((ν j).withDensity (w j)) := fun j =>
    inferInstanceAs (SigmaFinite ((ν j).tilted (e j)))
  have hZ : (∫ x, Real.exp (∑ j, e j (x j)) ∂Measure.pi ν) = ∏ j, Z j := by
    simp_rw [Real.exp_sum]
    exact integral_fintype_prod_eq_prod (μ := ν) fun j a => Real.exp (e j a)
  change Measure.pi (fun j => (ν j).withDensity (w j)) =
    (Measure.pi ν).withDensity (fun x =>
      ENNReal.ofReal (Real.exp (∑ j, e j (x j)) /
        ∫ y, Real.exp (∑ j, e j (y j)) ∂Measure.pi ν))
  rw [Measure.pi_withDensity hw, hZ]
  congr 1
  funext x
  simp only [w, Real.exp_sum]
  rw [← Finset.prod_div_distrib]
  have hnonneg (j : J) : 0 ≤ Real.exp (e j (x j)) / Z j :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ => hnonneg j).symm

omit [IsFiniteMeasure μ] in
/-- **Replica product of Gibbs measures.** The `ι`-fold product of `μ.tilted E` is the tilt of the
product base law by the energy summed over replicas, by TauCeti's product-density argument
in `Measure.pi_tilted_eq_tilted_sum`. -/
theorem pi_tilted_eq_tilted_pi [SigmaFinite μ] {E : α → ℝ} :
    Measure.pi (fun _ : ι => μ.tilted E) =
      (Measure.pi fun _ : ι => μ).tilted (fun σ => ∑ i, E (σ i)) :=
  Measure.pi_tilted_eq_tilted_sum (fun _ : ι => μ) (fun _ => E)

/-- Adding an interaction to independent finite Gibbs laws gives the Gibbs law of the sum
of the one-site energies and the interaction, relative to counting measure. -/
theorem tilted_pi_count_tilted {A I : Type*} [Finite A] [Fintype I]
    [MeasurableSpace A] [MeasurableSingletonClass A] (f : A → ℝ) (E : (I → A) → ℝ) :
    (Measure.pi fun _ : I => Measure.count.tilted f).tilted E =
      Measure.count.tilted (fun σ => (∑ i, f (σ i)) + E σ) := by
  rw [pi_tilted_eq_tilted_pi, Measure.pi_count, tilted_tilted Integrable.of_finite]
  rfl

section Counting

variable {A I : Type*} [Fintype A] [Fintype I] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- The partition integral relative to independent normalized Gibbs laws is a counting sum
divided by the product of the one-site normalizing sums. Empty site types are allowed. -/
theorem integral_exp_pi_count_tilted_eq_div [DecidableEq I] (f : A → ℝ) (E : (I → A) → ℝ) :
    (∫ σ, Real.exp (E σ) ∂(Measure.pi fun _ : I => Measure.count.tilted f)) =
      (∑ σ : I → A, Real.exp ((∑ i, f (σ i)) + E σ)) /
        (∑ a, Real.exp (f a)) ^ Fintype.card I := by
  rw [pi_tilted_eq_tilted_pi, Measure.pi_count, integral_exp_tilted,
    integral_count]
  congr 1
  rw [← Measure.pi_count]
  simpa only [integral_count] using
    integral_pi_exp_sum (μ := Measure.count) (ι := I) f

/-- Logarithmic form of the product-law partition normalization. The one-site normalizing
sum contributes once per site, without a restriction on the interaction or its sign. -/
theorem log_integral_exp_pi_count_tilted [DecidableEq I] [Nonempty A]
    (f : A → ℝ) (E : (I → A) → ℝ) :
    Real.log (∫ σ, Real.exp (E σ) ∂(Measure.pi fun _ : I => Measure.count.tilted f)) =
      Real.log (∑ σ : I → A, Real.exp ((∑ i, f (σ i)) + E σ)) -
        (Fintype.card I : ℝ) * Real.log (∑ a, Real.exp (f a)) := by
  rw [integral_exp_pi_count_tilted_eq_div,
    Real.log_div (by positivity) (by positivity), Real.log_pow]

end Counting

omit [IsFiniteMeasure μ] in
/-- The `ι`-replica Gibbs average of an observable `Y` valued in any real normed space, as the
inverse partition function times the Boltzmann-weighted integral against the product base law. -/
theorem integral_pi_tilted_eq_inv_smul [SigmaFinite μ] (E : α → ℝ) (Y : (ι → α) → V) :
    ∫ σ, Y σ ∂(Measure.pi fun _ : ι => μ.tilted E) =
      (∫ σ, Real.exp (∑ i, E (σ i)) ∂(Measure.pi fun _ : ι => μ))⁻¹ •
        ∫ σ, Real.exp (∑ i, E (σ i)) • Y σ ∂(Measure.pi fun _ : ι => μ) := by
  rw [pi_tilted_eq_tilted_pi, integral_tilted_eq_inv_smul]

omit [IsFiniteMeasure μ] in
/-- The `ι`-replica Gibbs average of `Y` as a ratio of integrals against the product base law.
See `integral_pi_tilted_eq_inv_smul` for observables valued in a normed space. -/
theorem integral_pi_tilted_eq_div [SigmaFinite μ] (E : α → ℝ) (Y : (ι → α) → ℝ) :
    ∫ σ, Y σ ∂(Measure.pi fun _ : ι => μ.tilted E) =
      (∫ σ, Y σ * Real.exp (∑ i, E (σ i)) ∂(Measure.pi fun _ : ι => μ)) /
        ∫ σ, Real.exp (∑ i, E (σ i)) ∂(Measure.pi fun _ : ι => μ) := by
  simp only [integral_pi_tilted_eq_inv_smul, smul_eq_mul, mul_comm (Real.exp _), inv_mul_eq_div]

/-- **Numerator and normalizer of a split energy.** Under the base measure `μ`, the replica
numerator of the energy `E + V` is the `|ι|`-th power of the base normalizer times the base-`E`
Gibbs replica average of `Y ∏ e^{V(σ_i)}`. -/
theorem integral_pi_mul_exp_sum_add_eq {E V : α → ℝ} (hZ : ∫ a, Real.exp (E a) ∂μ ≠ 0)
    (Y : (ι → α) → ℝ) :
    ∫ σ, Y σ * Real.exp (∑ i, (E (σ i) + V (σ i))) ∂(Measure.pi fun _ : ι => μ) =
      (∫ a, Real.exp (E a) ∂μ) ^ Fintype.card ι *
        ∫ σ, Y σ * Real.exp (∑ i, V (σ i)) ∂(Measure.pi fun _ : ι => μ.tilted E) := by
  have h := integral_pi_tilted_eq_div (μ := μ) (ι := ι) E (fun σ => Y σ * Real.exp (∑ i, V (σ i)))
  rw [integral_pi_exp_sum, eq_div_iff (pow_ne_zero _ hZ)] at h
  rw [mul_comm, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [Finset.sum_add_distrib, Real.exp_add]
  ring

omit [IsFiniteMeasure μ] in
/-- **Splitting an energy into a base part and a perturbation.** A replica average under the tilt
by `E + V` is the base-`E` replica average of `Y ∏ e^{V(σ_i)}`, divided by the `|ι|`-th power of
the one-replica average of `e^V`. Only the exponential integrability of `E` is needed: the identity
is the double tilt `(μ.tilted E).tilted V = μ.tilted (E + V)` applied replica by replica. -/
theorem integral_pi_tilted_add_eq_div {E V : α → ℝ} (hE : Integrable (fun a => Real.exp (E a)) μ)
    (Y : (ι → α) → ℝ) :
    ∫ σ, Y σ ∂(Measure.pi fun _ : ι => μ.tilted (fun a => E a + V a)) =
      (∫ σ, Y σ * Real.exp (∑ i, V (σ i)) ∂(Measure.pi fun _ : ι => μ.tilted E)) /
        (∫ a, Real.exp (V a) ∂(μ.tilted E)) ^ Fintype.card ι := by
  have h := integral_pi_tilted_eq_div (μ := μ.tilted E) (ι := ι) V Y
  rw [integral_pi_exp_sum] at h
  have e : μ.tilted (fun a => E a + V a) = (μ.tilted E).tilted V := (tilted_tilted hE V).symm
  rw [e, h]

/-- Differentiate a replica observable that moves with the parameter, along a smooth energy path.
A uniform upper energy bound and an integrable bound on the energy derivative justify the exchange
with all replica integrals (also for a continuous base space and an empty replica index type); the
observable is uniformly bounded and its parameter derivative has an integrable envelope `b₂` (with
respect to the product base measure). The derivative is the average of the
observable derivative plus the covariance of the observable with the sum of the replica energy
derivatives. -/
theorem hasDerivAt_integral_pi_tilted_moving_of_integrable {α R : Type*} [MeasurableSpace α]
    [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (E r)) (hE' : Measurable (E' t))
    {B : ℝ} (hEb : ∀ r ∈ s, ∀ a, E r a ≤ B)
    {b : α → ℝ} (hb : Integrable b μ) (hdb : ∀ r ∈ s, ∀ a, |E' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => E q a) (E' r a) r)
    {Ψ Ψ' : ℝ → (R → α) → ℝ} (hΨ : ∀ r ∈ s, Measurable (Ψ r)) (hΨ' : Measurable (Ψ' t))
    {C : ℝ} (hΨb : ∀ r ∈ s, ∀ σ, |Ψ r σ| ≤ C)
    {b₂ : (R → α) → ℝ} (hb₂ : Integrable b₂ (Measure.pi fun _ : R => μ))
    (hΨ'b : ∀ r ∈ s, ∀ σ, |Ψ' r σ| ≤ b₂ σ)
    (hΨd : ∀ σ, ∀ r ∈ s, HasDerivAt (fun q => Ψ q σ) (Ψ' r σ) r) :
    HasDerivAt (fun r => ∫ σ, Ψ r σ ∂(Measure.pi fun _ : R => μ.tilted (E r)))
      ((∫ σ, Ψ' t σ ∂(Measure.pi fun _ : R => μ.tilted (E t))) +
        ((∫ σ, Ψ t σ * (∑ i, E' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t))) -
          (∫ σ, Ψ t σ ∂(Measure.pi fun _ : R => μ.tilted (E t))) *
            ∫ σ, (∑ i, E' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t)))) t := by
  let J := fun (r : ℝ) (σ : R → α) => ∑ i, E r (σ i)
  let J' := fun (r : ℝ) (σ : R → α) => ∑ i, E' r (σ i)
  have hJ (r : ℝ) (hr : r ∈ s) : Measurable (J r) := by
    dsimp only [J]
    fun_prop
  have hJ' : Measurable (J' t) := by
    dsimp only [J']
    fun_prop
  have hJb (r : ℝ) (hr : r ∈ s) (σ : R → α) : J r σ ≤ (Fintype.card R : ℝ) * B := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEb r hr (σ i))
  have hib : Integrable (fun σ : R → α => ∑ i, b (σ i)) (Measure.pi fun _ : R => μ) :=
    integrable_sum_comp_eval fun _ => hb
  have hderb (r : ℝ) (hr : r ∈ s) (σ : R → α) : |J' r σ| ≤ ∑ i, b (σ i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hdb r hr (σ i))
  have hres := hasDerivAt_integral_tilted_of_integrable_moving
    (μ := Measure.pi fun _ : R => μ) (E := J) (E' := J') hs hJ hJ' hJb hib
    hderb (fun σ r hr => HasDerivAt.fun_sum fun i _ => hd (σ i) r hr) hΨ hΨ' hΨb hb₂ hΨ'b hΨd
  simpa only [J, J', ← pi_tilted_eq_tilted_pi] using hres


/-- Differentiate a replica observable that moves with the parameter, along a smooth energy path.
A uniform upper energy bound and an integrable bound on the energy derivative justify the exchange
with all replica integrals (also for a continuous base space and an empty replica index type); the
observable and its parameter derivative are uniformly bounded. The derivative is the average of the
observable derivative plus the covariance of the observable with the sum of the replica energy
derivatives. -/
theorem hasDerivAt_integral_pi_tilted_moving {α R : Type*} [MeasurableSpace α] [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (E r)) (hE' : Measurable (E' t))
    {B : ℝ} (hEb : ∀ r ∈ s, ∀ a, E r a ≤ B)
    {b : α → ℝ} (hb : Integrable b μ) (hdb : ∀ r ∈ s, ∀ a, |E' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => E q a) (E' r a) r)
    {Ψ Ψ' : ℝ → (R → α) → ℝ} (hΨ : ∀ r ∈ s, Measurable (Ψ r)) (hΨ' : Measurable (Ψ' t))
    {C C' : ℝ} (hΨb : ∀ r ∈ s, ∀ σ, |Ψ r σ| ≤ C) (hΨ'b : ∀ r ∈ s, ∀ σ, |Ψ' r σ| ≤ C')
    (hΨd : ∀ σ, ∀ r ∈ s, HasDerivAt (fun q => Ψ q σ) (Ψ' r σ) r) :
    HasDerivAt (fun r => ∫ σ, Ψ r σ ∂(Measure.pi fun _ : R => μ.tilted (E r)))
      ((∫ σ, Ψ' t σ ∂(Measure.pi fun _ : R => μ.tilted (E t))) +
        ((∫ σ, Ψ t σ * (∑ i, E' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t))) -
          (∫ σ, Ψ t σ ∂(Measure.pi fun _ : R => μ.tilted (E t))) *
            ∫ σ, (∑ i, E' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t)))) t :=
  hasDerivAt_integral_pi_tilted_moving_of_integrable hs hE hE' hEb hb hdb hd hΨ hΨ' hΨb
    (integrable_const C') hΨ'b hΨd

/-- Differentiate a bounded replica observable along a smooth energy path. A uniform upper
energy bound and an integrable bound on the energy derivative justify the exchange with all
replica integrals, including for a continuous base space and an empty replica index type.
The derivative is the covariance with the sum of the replica energy derivatives. -/
theorem hasDerivAt_integral_pi_tilted_of_dominated {α R : Type*} [MeasurableSpace α] [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (E r)) (hE' : Measurable (E' t))
    {B : ℝ} (hEb : ∀ r ∈ s, ∀ a, E r a ≤ B)
    {b : α → ℝ} (hb : Integrable b μ) (hdb : ∀ r ∈ s, ∀ a, |E' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => E q a) (E' r a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    HasDerivAt (fun r => ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted (E r)))
      ((∫ σ, F σ * (∑ i, E' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t))) -
        (∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted (E t))) *
          ∫ σ, (∑ i, E' t (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t))) t := by
  have := hasDerivAt_integral_pi_tilted_moving hs hE hE' hEb hb hdb hd (Ψ := fun _ => F)
    (Ψ' := fun _ _ => 0) (fun _ _ => hF) measurable_const (C := C) (C' := 0)
    (fun _ _ σ => hFb σ) (fun _ _ _ => by simp) (fun σ r _ => hasDerivAt_const r (F σ))
  simpa using this

/-- **Fresh replicas factorize.** A function of the replicas `e i` (`e` injective) times a function
of one further replica `r` has the product of the two averages. The functions may take values in
any `RCLike` field, and the replica law may be zero (both sides then vanish). -/
theorem integral_pi_fresh_replica_mul {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]
    (ν : Measure α) [IsZeroOrProbabilityMeasure ν] {e : I → J} (he : Function.Injective e) {r : J}
    (hr : ∀ i, e i ≠ r) (H : (I → α) → 𝕜) (h : α → 𝕜)
    (hH : AEStronglyMeasurable H (Measure.pi fun _ : I => ν)) (hh : AEStronglyMeasurable h ν) :
    ∫ σ : J → α, H (fun i => σ (e i)) * h (σ r) ∂(Measure.pi fun _ : J => ν) =
      (∫ ρ : I → α, H ρ ∂(Measure.pi fun _ : I => ν)) * ∫ a, h a ∂ν := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · have : Nonempty J := ⟨r⟩
    simp [pi_const_zero_eq_zero]
  let ρ : I ⊕ Unit → J := Sum.elim e fun _ => r
  have hρ : Function.Injective ρ := by
    rintro (i | ⟨⟩) (j | ⟨⟩) hij
    · exact congrArg Sum.inl (he hij)
    · exact absurd hij (hr i)
    · exact absurd hij.symm (hr j)
    · rfl
  have hG : AEStronglyMeasurable (fun τ : I ⊕ Unit → α => H (fun i => τ (Sum.inl i)) *
      h (τ (Sum.inr ()))) (Measure.pi fun _ : I ⊕ Unit => ν) := by
    have hl := measurePreserving_pi_comp_injective ν (Sum.inl_injective (α := I) (β := Unit))
    exact (hH.comp_quasiMeasurePreserving hl.quasiMeasurePreserving).mul
      (hh.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : I ⊕ Unit => ν) (Sum.inr ())).quasiMeasurePreserving)
  have h1 := integral_pi_comp_injective ν hρ _ hG
  simp only [ρ, Sum.elim_inl, Sum.elim_inr] at h1
  have h2 := integral_pi_sum_smul ν H (fun τ : Unit → α => h (τ ()))
  simp only [smul_eq_mul] at h2
  rw [h1, h2]
  congr 1
  have := integral_fintype_prod_eq_prod (ι := Unit) (fun _ => h) (μ := fun _ => ν)
  simpa using this

/-- **An extra average as a fresh replica.** For `|R|` i.i.d. replicas, the average of
`G(σ) (∑_r f(σ_r) + E f)` is the average over `|R| + 1` replicas of `G(τ ∘ some) ∑_o f(τ_o)`.
The functions may take values in any `RCLike` field, and the replica law may be zero. -/
theorem integral_pi_option_comp_some_mul_sum_eq {𝕜 R X : Type*} [RCLike 𝕜] [Fintype R]
    [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X] (ν : Measure X)
    [IsZeroOrProbabilityMeasure ν] (G : (R → X) → 𝕜) (f : X → 𝕜) :
    ∫ τ : Option R → X, G (fun r => τ (some r)) * ∑ o, f (τ o)
        ∂(Measure.pi fun _ : Option R => ν) =
      ∫ σ, G σ * (∑ r, f (σ r) + ∫ x, f x ∂ν) ∂(Measure.pi fun _ : R => ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · rcases isEmpty_or_nonempty R with hR | hR <;> simp [pi_const_zero_eq_zero]
  have hfresh := integral_pi_fresh_replica_mul ν (e := some) (Option.some_injective R)
    (r := none) (fun i => Option.some_ne_none i) G f (measurable_of_finite G).aestronglyMeasurable
    (measurable_of_finite f).aestronglyMeasurable
  have hsome := integral_pi_comp_injective ν (Option.some_injective R)
    (fun σ => G σ * ∑ r, f (σ r)) (measurable_of_finite _).aestronglyMeasurable
  simp only [Fintype.sum_option, mul_add]
  rw [integral_add Integrable.of_finite Integrable.of_finite, hfresh, hsome,
    integral_add Integrable.of_finite Integrable.of_finite, integral_mul_const, add_comm]

/-- **A fresh replica that enters through a finite label.** If the integrand depends on the extra
replica only through its label `π`, with finitely many values, the average over that replica is the
sum over the labels, weighted by their probabilities. -/
theorem integral_pi_option_comp_some_mul_label {R α L : Type*} [Fintype R] [MeasurableSpace α]
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (μ : Measure α) [IsProbabilityMeasure μ] {π : α → L} (hπ : Measurable π)
    {f : (R → α) → ℝ} (hf : Integrable f (Measure.pi fun _ : R => μ))
    (I : (R → L) → L → ℝ) :
    ∫ a : Option R → α, f (fun r => a (some r)) * I (fun r => π (a (some r))) (π (a none))
        ∂(Measure.pi fun _ : Option R => μ) =
      ∫ a : R → α, f a * ∑ m, (μ.map π).real {m} * I (fun r => π (a r)) m
        ∂(Measure.pi fun _ : R => μ) := by
  classical
  have hπR : Measurable fun a : R → α => fun r => π (a r) :=
    measurable_pi_iff.2 fun r => hπ.comp (measurable_pi_apply r)
  have hint : ∀ m, Integrable (fun a : R → α => f a * I (fun r => π (a r)) m)
      (Measure.pi fun _ : R => μ) := fun m =>
    hf.mul_bdd ((measurable_of_finite (I · m)).comp hπR).aestronglyMeasurable
      (ae_of_all _ fun a => Finset.single_le_sum (f := fun s => |I s m|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  let g : L → α → ℝ := fun m => (π ⁻¹' {m}).indicator 1
  have hgm : ∀ m, AEStronglyMeasurable (g m) μ := fun m =>
    (measurable_one.indicator (hπ (measurableSet_singleton m))).aestronglyMeasurable
  have hg : ∀ m, ∫ x, g m x ∂μ = (μ.map π).real {m} := fun m => by
    rw [integral_indicator_one (hπ (measurableSet_singleton m)),
      map_measureReal_apply hπ (measurableSet_singleton m)]
  have hsome := measurePreserving_pi_comp_injective μ (Option.some_injective R)
  have hnone := measurePreserving_eval (fun _ : Option R => μ) none
  have hopt : ∀ m, Integrable (fun a : Option R → α =>
      (f (fun r => a (some r)) * I (fun r => π (a (some r))) m) * g m (a none))
      (Measure.pi fun _ : Option R => μ) := fun m =>
    ((hsome.integrable_comp_of_integrable (hint m)).bdd_mul (c := 1)
      ((hgm m).comp_measurePreserving hnone) (ae_of_all _ fun a => by
        by_cases h : π (a none) = m <;> simp [g, h])).congr
      (ae_of_all _ fun a => mul_comm _ _)
  calc _ = ∫ a : Option R → α, ∑ m, (f (fun r => a (some r)) *
        I (fun r => π (a (some r))) m) * g m (a none) ∂(Measure.pi fun _ : Option R => μ) :=
        integral_congr_ae (ae_of_all _ fun a => by
          simp [g, Set.indicator_apply])
    _ = ∑ m, (∫ a : R → α, f a * I (fun r => π (a r)) m ∂(Measure.pi fun _ : R => μ)) *
          (μ.map π).real {m} := by
        rw [integral_finsetSum _ fun m _ => hopt m]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [integral_pi_fresh_replica_mul μ (Option.some_injective R)
          (fun r => Option.some_ne_none r) (fun a => f a * I (fun r => π (a r)) m) (g m)
          (hint m).aestronglyMeasurable (hgm m), hg]
    _ = _ := by
        simp_rw [← integral_mul_const]
        rw [← integral_finsetSum _ fun m _ => (hint m).mul_const _]
        refine integral_congr_ae (ae_of_all _ fun a => ?_)
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring

/-- **One-replica marginal.** A function of a single replica of the product law, valued in any
real normed space, has the average of the replica law. The replica law may be zero (both sides
then vanish). -/
theorem integral_pi_eval (ν : Measure α) [IsZeroOrProbabilityMeasure ν] {J : Type*} [Fintype J]
    (i : J) (h : α → V) (hh : AEStronglyMeasurable h ν) :
    ∫ σ : J → α, h (σ i) ∂(Measure.pi fun _ : J => ν) = ∫ a, h a ∂ν := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · have : Nonempty J := ⟨i⟩
    simp [pi_const_zero_eq_zero]
  · exact integral_comp_eval hh

/-- The mean of a sum of copies of an integrable observable valued in a real normed space is
the number of copies times its one-state mean. No boundedness of the observable is required, and
the replica law may be zero. -/
theorem integral_pi_sum_eval_eq_card_smul (ν : Measure α) [IsZeroOrProbabilityMeasure ν]
    {J : Type*} [Fintype J] (h : α → V) (hh : Integrable h ν) :
    ∫ σ : J → α, (∑ i, h (σ i)) ∂(Measure.pi fun _ : J => ν) =
      (Fintype.card J : ℝ) • ∫ a, h a ∂ν := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · rcases isEmpty_or_nonempty J with hJ | hJ
    · simp
    · simp [pi_const_zero_eq_zero]
  · rw [integral_finsetSum _ fun i _ => integrable_comp_eval hh]
    simp_rw [integral_pi_eval ν _ h hh.aestronglyMeasurable]
    simp [Nat.cast_smul_eq_nsmul]

/-- The mean of a sum of copies of an integrable observable is the number of copies times
its one-state mean. No boundedness of the observable is required. -/
theorem integral_pi_sum_eval (ν : Measure α) [IsZeroOrProbabilityMeasure ν] {J : Type*}
    [Fintype J] (h : α → ℝ) (hh : Integrable h ν) :
    ∫ σ : J → α, (∑ i, h (σ i)) ∂(Measure.pi fun _ : J => ν) =
      (Fintype.card J : ℝ) * ∫ a, h a ∂ν :=
  integral_pi_sum_eval_eq_card_smul ν h hh

/-- The replica difference shape `∑_i L(F h(σ_i)) - |R| L(F h(σ_*))` for a functional `L` on
observables of the `|R| + 1` replicas `Option R` (`some i` observed, `none` fresh). The replica
difference is the case of `L` the product-measure average (`replicaDiff`); its derivative along a
parameter is the case of `L` the covariance with the energy derivative. -/
def replicaDiffWith {α R : Type*} [Fintype R] (L : ((Option R → α) → ℝ) → ℝ)
    (F : (R → α) → ℝ) (h : α → ℝ) : ℝ :=
  (∑ i, L fun σ => F (fun j => σ (some j)) * h (σ (some i))) -
    (Fintype.card R : ℝ) * L fun σ => F (fun j => σ (some j)) * h (σ none)

/-- The replica difference operator `∑_i ⟨F h(σ_i)⟩ - |R| ⟨F h(σ_*)⟩`. -/
noncomputable def replicaDiff {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    (F : (R → α) → ℝ) (h : α → ℝ) : ℝ :=
  replicaDiffWith (fun G => ∫ σ : Option R → α, G σ ∂(Measure.pi fun _ : Option R => ν)) F h

/-- The replica difference written out: `∑_i ⟨F h(σ_i)⟩ - |R| ⟨F h(σ_*)⟩`. -/
theorem replicaDiff_eq {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    (F : (R → α) → ℝ) (h : α → ℝ) :
    replicaDiff ν F h =
      (∑ i, ∫ σ : Option R → α, F (fun j => σ (some j)) * h (σ (some i))
          ∂(Measure.pi fun _ : Option R => ν)) -
        (Fintype.card R : ℝ) * ∫ σ : Option R → α, F (fun j => σ (some j)) * h (σ none)
          ∂(Measure.pi fun _ : Option R => ν) := rfl

/-- The replica difference only sees the observable up to `ν`-null sets: an observable that
vanishes `ν`-almost everywhere has zero replica difference. -/
theorem replicaDiff_eq_zero_of_ae {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    [SigmaFinite ν] (F : (R → α) → ℝ) {h : α → ℝ} (hh : h =ᵐ[ν] 0) :
    replicaDiff ν F h = 0 := by
  have hz (i : Option R) : ∀ᵐ σ ∂(Measure.pi fun _ : Option R => ν), h (σ i) = 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Option R => ν) (i := i)).eventually hh
  rw [replicaDiff_eq]
  have hi (i : Option R) : ∫ σ : Option R → α, F (fun j => σ (some j)) * h (σ i)
      ∂(Measure.pi fun _ : Option R => ν) = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hz i] with σ hσ
    simp [hσ]
  simp [hi]

/-- The zero observable has zero replica difference. -/
theorem replicaDiff_zero {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    (F : (R → α) → ℝ) :
    replicaDiff ν F 0 = 0 := by
  rw [replicaDiff_eq]
  simp only [Pi.zero_apply, mul_zero, integral_zero, Finset.sum_const_zero, sub_zero, mul_zero]

/-- The replica difference operator is homogeneous with respect to scalar multiplication. -/
theorem replicaDiff_const_mul {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    (F : (R → α) → ℝ) (c : ℝ) (h : α → ℝ) :
    replicaDiff ν F (fun x => c * h x) = c * replicaDiff ν F h := by
  simp only [replicaDiff_eq, mul_left_comm _ c, integral_const_mul, ← Finset.mul_sum]
  ring

/-- **The replica difference as one integral.** If the products `F · h(σ_o)` are integrable,
then `replicaDiff ν F h` is the average of `F · (∑_i h(σ_i) - |R| h(σ_*))` over `|R| + 1`
replicas. -/
theorem replicaDiff_eq_integral_of_integrable {α R : Type*} [MeasurableSpace α] [Fintype R]
    (ν : Measure α) (F : (R → α) → ℝ) (h : α → ℝ)
    (hI : ∀ o : Option R, Integrable (fun σ : Option R → α => F (fun j => σ (some j)) * h (σ o))
      (Measure.pi fun _ : Option R => ν)) :
    replicaDiff ν F h =
      ∫ σ : Option R → α, F (fun j => σ (some j)) *
        (∑ i, h (σ (some i)) - (Fintype.card R : ℝ) * h (σ none))
        ∂(Measure.pi fun _ : Option R => ν) := by
  have hc (σ : Option R → α) : F (fun j => σ (some j)) * ((Fintype.card R : ℝ) * h (σ none)) =
      (Fintype.card R : ℝ) * (F (fun j => σ (some j)) * h (σ none)) := by ring
  simp_rw [mul_sub, Finset.mul_sum, hc]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hI (some i)) ((hI none).const_mul _),
    integral_finsetSum _ fun i _ => hI (some i), integral_const_mul, replicaDiff_eq]

/-- **The replica difference as one integral**, for bounded measurable `F` and `h` and any finite
replica law. -/
theorem replicaDiff_eq_integral {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    [IsFiniteMeasure ν] (F : (R → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (h : α → ℝ) (hh : Measurable h) {B : ℝ} (hhb : ∀ a, |h a| ≤ B) :
    replicaDiff ν F h =
      ∫ σ : Option R → α, F (fun j => σ (some j)) *
        (∑ i, h (σ (some i)) - (Fintype.card R : ℝ) * h (σ none))
        ∂(Measure.pi fun _ : Option R => ν) := by
  have hFo : Measurable fun σ : Option R → α => F (fun j => σ (some j)) :=
    hF.comp (by fun_prop)
  refine replicaDiff_eq_integral_of_integrable ν F h fun o =>
    integrable_of_measurable_bound (hFo.mul (hh.comp (measurable_pi_apply o))) (M := M * B)
      fun σ => ?_
  exact abs_mul_le_mul_of_abs_le (hFb _) (hhb _)

/-- A covariance with a sum over the observed replicas is a sum of observed-replica terms
minus the cardinality times one fresh-replica term. Neither the observable nor the one-state
function need be bounded: it suffices that the one-state function and the products
`F σ * h (σ i)` are integrable. The replica law may be zero (both sides then vanish). -/
theorem integral_pi_cov_sum_eq_sum_sub_fresh_of_integrable {α R : Type*} [MeasurableSpace α]
    [Fintype R] (ν : Measure α) [IsZeroOrProbabilityMeasure ν] (F : (R → α) → ℝ)
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : R => ν)) (h : α → ℝ) (hh : Integrable h ν)
    (hFI : ∀ i : R, Integrable (fun σ => F σ * h (σ i)) (Measure.pi fun _ : R => ν)) :
    (∫ σ, F σ * (∑ i, h (σ i)) ∂(Measure.pi fun _ : R => ν)) -
      (∫ σ, F σ ∂(Measure.pi fun _ : R => ν)) *
        (∫ σ, (∑ i, h (σ i)) ∂(Measure.pi fun _ : R => ν)) =
    replicaDiff ν F h := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · rcases isEmpty_or_nonempty R with hR | hR <;> simp [replicaDiff_eq, pi_const_zero_eq_zero]
  have hnum : (∫ σ, F σ * (∑ i, h (σ i)) ∂(Measure.pi fun _ : R => ν)) =
      ∑ i, ∫ σ : Option R → α, F (fun j => σ (some j)) * h (σ (some i))
        ∂(Measure.pi fun _ : Option R => ν) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hFI i]
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_pi_comp_injective ν (Option.some_injective _)
      (fun σ : R → α => F σ * h (σ i)) (hFI i).aestronglyMeasurable).symm
  have hfresh := integral_pi_fresh_replica_mul ν (e := some) (Option.some_injective R)
    (r := none) (fun i => Option.some_ne_none i) F h hF hh.aestronglyMeasurable
  rw [replicaDiff_eq]
  rw [hnum, integral_pi_sum_eval ν h hh, hfresh]
  ring

/-- A covariance with a sum over the observed replicas is a sum of observed-replica terms
minus the cardinality times one fresh-replica term. The observable is bounded and the one-state
function only needs to be integrable, so this also applies to energy derivatives containing
Gaussian coordinates. The replica law may be zero. -/
theorem integral_pi_cov_sum_eq_sum_sub_fresh {α R : Type*} [MeasurableSpace α] [Fintype R]
    (ν : Measure α) [IsZeroOrProbabilityMeasure ν] (F : (R → α) → ℝ)
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : R => ν))
    {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) (h : α → ℝ) (hh : Integrable h ν) :
    (∫ σ, F σ * (∑ i, h (σ i)) ∂(Measure.pi fun _ : R => ν)) -
      (∫ σ, F σ ∂(Measure.pi fun _ : R => ν)) *
        (∫ σ, (∑ i, h (σ i)) ∂(Measure.pi fun _ : R => ν)) =
    replicaDiff ν F h :=
  integral_pi_cov_sum_eq_sum_sub_fresh_of_integrable ν F hF h hh fun _ =>
    (integrable_comp_eval hh).bdd_mul hF (ae_of_all _ hFb)

/-- Additivity needs only one-state integrability of `h₁, h₂`, no product integrability. The
replica law may be zero. -/
theorem replicaDiff_add {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    [IsZeroOrProbabilityMeasure ν] (F : (R → α) → ℝ)
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : R => ν))
    {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) {h₁ h₂ : α → ℝ}
    (hh₁ : Integrable h₁ ν) (hh₂ : Integrable h₂ ν) :
    replicaDiff ν F (fun x => h₁ x + h₂ x) = replicaDiff ν F h₁ + replicaDiff ν F h₂ := by
  have hcov (h : α → ℝ) (hh : Integrable h ν) : replicaDiff ν F h =
      (∫ σ, F σ * (∑ i, h (σ i)) ∂(Measure.pi fun _ : R => ν)) -
      (∫ σ, F σ ∂(Measure.pi fun _ : R => ν)) *
        (∫ σ, (∑ i, h (σ i)) ∂(Measure.pi fun _ : R => ν)) :=
    (integral_pi_cov_sum_eq_sum_sub_fresh ν F hF hFb h hh).symm
  have hS (h : α → ℝ) (hh : Integrable h ν) : Integrable (fun σ : R → α => ∑ i, h (σ i))
      (Measure.pi fun _ : R => ν) := integrable_sum_comp_eval fun _ => hh
  have hFS (h : α → ℝ) (hh : Integrable h ν) :
      Integrable (fun σ : R → α => F σ * ∑ i, h (σ i)) (Measure.pi fun _ : R => ν) :=
    (hS h hh).bdd_mul hF (ae_of_all _ hFb)
  rw [hcov (fun x => h₁ x + h₂ x) (hh₁.add hh₂), hcov _ hh₁, hcov _ hh₂]
  simp only [Finset.sum_add_distrib, mul_add]
  rw [integral_add (hFS h₁ hh₁) (hFS h₂ hh₂), integral_add (hS h₁ hh₁) (hS h₂ hh₂)]
  ring

/-- The replica difference is additive over a finite sum of one-state observables, each only
integrable (no product integrability is needed). The replica law may be zero. -/
theorem replicaDiff_finset_sum {α R ι : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    [IsZeroOrProbabilityMeasure ν] (F : (R → α) → ℝ)
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : R => ν))
    {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) (s : Finset ι) (h : ι → α → ℝ)
    (hh : ∀ i ∈ s, Integrable (h i) ν) :
    replicaDiff ν F (fun x => ∑ i ∈ s, h i x) = ∑ i ∈ s, replicaDiff ν F (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact replicaDiff_zero ν F
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [replicaDiff_add ν F hF hFb (hh a (Finset.mem_insert_self _ _))
      (integrable_finsetSum _ fun i hi => hh i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hh i (Finset.mem_insert_of_mem hi)]

/-- **The replica covariance identity.** For `Y` a function of the replicas `some o`
(`o : Option R`) and `h` a function of one spin, the covariance of `Y` with the sum of `h` over all
`|R| + 2` replicas is the sum over the replicas `some o` of `⟨Y h(σ_{some o})⟩`, minus
`(|R| + 1) ⟨Y⟩⟨h⟩`: the last replica is fresh. -/
theorem integral_replica_cov_identity {R : Type*} [Fintype R] (ν : Measure α)
    [IsZeroOrProbabilityMeasure ν] (H : (Option R → α) → ℝ) (h : α → ℝ) (hH : Measurable H)
    {M B : ℝ} (hHb : ∀ τ, |H τ| ≤ M) (hh : Measurable h) (hhb : ∀ a, |h a| ≤ B) :
    (∫ σ : Option (Option R) → α, H (fun o => σ (some o)) * ∑ i, h (σ i)
        ∂(Measure.pi fun _ => ν)) -
      (∫ σ : Option (Option R) → α, H (fun o => σ (some o)) ∂(Measure.pi fun _ => ν)) *
        ∫ σ : Option (Option R) → α, ∑ i, h (σ i) ∂(Measure.pi fun _ => ν) =
    (∑ o : Option R, ∫ σ : Option (Option R) → α, H (fun o => σ (some o)) * h (σ (some o))
        ∂(Measure.pi fun _ => ν)) -
      (Fintype.card R + 1) * ((∫ τ : Option R → α, H τ ∂(Measure.pi fun _ => ν)) *
        ∫ a, h a ∂ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · simp [pi_const_zero_eq_zero]
  set Y : (Option (Option R) → α) → ℝ := fun σ => H (fun o => σ (some o)) with hY
  have hYm : Measurable Y := hH.comp (by fun_prop)
  have hYb : ∀ σ, |Y σ| ≤ M := fun σ => hHb _
  have hhm : ∀ i : Option (Option R), Measurable fun σ : Option (Option R) → α => h (σ i) :=
    fun i => hh.comp (measurable_pi_apply i)
  have hI1 : ∀ i, Integrable (fun σ : Option (Option R) → α => Y σ * h (σ i))
      (Measure.pi fun _ => ν) := fun i =>
    integrable_of_measurable_bound (hYm.mul (hhm i)) (M := M * B) fun σ =>
      abs_mul_le_mul_of_abs_le (hYb σ) (hhb _)
  have hfresh : ∫ σ : Option (Option R) → α, Y σ * h (σ none) ∂(Measure.pi fun _ => ν) =
      (∫ τ : Option R → α, H τ ∂(Measure.pi fun _ => ν)) * ∫ a, h a ∂ν :=
    integral_pi_fresh_replica_mul ν (e := fun o : Option R => some o) (Option.some_injective _)
      (fun _ => Option.some_ne_none _) H h hH.aestronglyMeasurable hh.aestronglyMeasurable
  have hY0 : ∫ σ : Option (Option R) → α, Y σ ∂(Measure.pi fun _ => ν) =
      ∫ τ : Option R → α, H τ ∂(Measure.pi fun _ => ν) :=
    integral_pi_comp_injective ν (Option.some_injective (Option R)) H hH.aestronglyMeasurable
  have hsum : ∫ σ : Option (Option R) → α, ∑ i, h (σ i) ∂(Measure.pi fun _ => ν) =
      (Fintype.card R + 2) * ∫ a, h a ∂ν := by
    rw [integral_pi_sum_eval ν h (integrable_of_measurable_bound hh hhb)]
    simp only [Fintype.card_option]
    push_cast
    ring
  have hexp : ∫ σ : Option (Option R) → α, Y σ * ∑ i, h (σ i) ∂(Measure.pi fun _ => ν) =
      (∫ σ : Option (Option R) → α, Y σ * h (σ none) ∂(Measure.pi fun _ => ν)) +
        ∑ o : Option R, ∫ σ : Option (Option R) → α, Y σ * h (σ (some o))
          ∂(Measure.pi fun _ => ν) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hI1 i, Fintype.sum_option]
  rw [hexp, hfresh, hY0, hsum]
  ring

/-- **The replica correction term.** The replica combination
`F · (∑ₐ h(σᵃ) - |R| h(σ^{n+1}))` has the average of `F ⟨h⟩`-centered products: the sum over the
replicas `some o` of `⟨F h(σ_{some o})⟩`, minus `(|R| + 1) ⟨F⟩⟨h⟩`. -/
theorem integral_replica_combination {R : Type*} [Fintype R] (ν : Measure α)
    [IsZeroOrProbabilityMeasure ν] (F : (R → α) → ℝ) (h : α → ℝ) (hF : Measurable F)
    {M B : ℝ} (hFb : ∀ ρ, |F ρ| ≤ M) (hh : Measurable h) (hhb : ∀ a, |h a| ≤ B) :
    ∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) *
        (∑ a, h (σ (some (some a))) - Fintype.card R * h (σ (some none)))
        ∂(Measure.pi fun _ => ν) =
      (∑ o : Option R, ∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) *
          h (σ (some o)) ∂(Measure.pi fun _ => ν)) -
        (Fintype.card R + 1) * ((∫ ρ : R → α, F ρ ∂(Measure.pi fun _ => ν)) * ∫ a, h a ∂ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · simp [pi_const_zero_eq_zero]
  set f : (Option (Option R) → α) → ℝ := fun σ => F fun a => σ (some (some a)) with hf
  have hfm : Measurable f := hF.comp (by fun_prop)
  have hhm : ∀ i : Option (Option R), Measurable fun σ : Option (Option R) → α => h (σ i) :=
    fun i => hh.comp (measurable_pi_apply i)
  have hfb : ∀ σ, |f σ| ≤ M := fun σ => hFb _
  have hI : ∀ i, Integrable (fun σ : Option (Option R) → α => f σ * h (σ i))
      (Measure.pi fun _ => ν) := fun i =>
    integrable_of_measurable_bound (hfm.mul (hhm i)) (M := M * B) fun σ =>
      abs_mul_le_mul_of_abs_le (hfb σ) (hhb _)
  have hfresh : ∀ r : Option (Option R), (∀ a : R, some (some a) ≠ r) →
      ∫ σ : Option (Option R) → α, f σ * h (σ r) ∂(Measure.pi fun _ => ν) =
        (∫ ρ : R → α, F ρ ∂(Measure.pi fun _ => ν)) * ∫ a, h a ∂ν := fun r hr =>
    integral_pi_fresh_replica_mul ν (e := fun a : R => some (some a))
      (fun a b hab => Option.some_injective _ (Option.some_injective _ hab)) hr F h
      hF.aestronglyMeasurable hh.aestronglyMeasurable
  have h1 := hfresh (some none) fun a => by simp
  have hL : ∫ σ : Option (Option R) → α, f σ *
      (∑ a, h (σ (some (some a))) - Fintype.card R * h (σ (some none)))
        ∂(Measure.pi fun _ => ν) =
      (∑ a : R, ∫ σ : Option (Option R) → α, f σ * h (σ (some (some a)))
        ∂(Measure.pi fun _ => ν)) -
        Fintype.card R * ((∫ ρ : R → α, F ρ ∂(Measure.pi fun _ => ν)) * ∫ a, h a ∂ν) := by
    simp_rw [mul_sub, Finset.mul_sum]
    rw [integral_sub (integrable_finsetSum _ fun a _ => hI _),
      integral_finsetSum _ fun a _ => hI _]
    · congr 1
      rw [← h1, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun σ => by ring)
    · simpa only [mul_left_comm] using (hI (some none)).const_mul (Fintype.card R : ℝ)
  have hR : (∑ o : Option R, ∫ σ : Option (Option R) → α, f σ * h (σ (some o))
        ∂(Measure.pi fun _ => ν)) =
      (∫ ρ : R → α, F ρ ∂(Measure.pi fun _ => ν)) * (∫ a, h a ∂ν) +
        ∑ a : R, ∫ σ : Option (Option R) → α, f σ * h (σ (some (some a)))
          ∂(Measure.pi fun _ => ν) := by
    rw [Fintype.sum_option, h1]
  rw [hL, hR]
  ring

/-- The replica combination `F · (∑ₐ h(σᵃ) - |R| h(σ^{n+1}))` has the average of the covariance
of `F` with the sum of `h` over all replicas. -/
theorem integral_replica_combination_eq_cov {R : Type*} [Fintype R] (ν : Measure α)
    [IsZeroOrProbabilityMeasure ν] (F : (R → α) → ℝ) (h : α → ℝ) (hF : Measurable F)
    {M B : ℝ} (hFb : ∀ ρ, |F ρ| ≤ M) (hh : Measurable h) (hhb : ∀ a, |h a| ≤ B) :
    ∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) *
        (∑ a, h (σ (some (some a))) - Fintype.card R * h (σ (some none)))
        ∂(Measure.pi fun _ => ν) =
      (∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) * ∑ i, h (σ i)
          ∂(Measure.pi fun _ => ν)) -
        (∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) ∂(Measure.pi fun _ => ν)) *
          ∫ σ : Option (Option R) → α, ∑ i, h (σ i) ∂(Measure.pi fun _ => ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · simp [pi_const_zero_eq_zero]
  rw [integral_replica_combination ν F h hF hFb hh hhb,
    integral_replica_cov_identity ν (fun τ : Option R → α => F fun a => τ (some a)) h
      (hF.comp (by fun_prop)) (M := M) (fun τ => hFb _) hh hhb]
  have : ∫ ρ : R → α, F ρ ∂(Measure.pi fun _ : R => ν) =
      ∫ τ : Option R → α, F (fun a => τ (some a)) ∂(Measure.pi fun _ : Option R => ν) :=
    (integral_pi_comp_injective ν (Option.some_injective R) F hF.aestronglyMeasurable).symm
  rw [this]

/-- **The replica covariance identity in one integral.** The covariance of `Y = H(σ_{some ·})` with
the sum of `h` over all `|R| + 2` replicas is the average of `Y` times
`∑_{o} h(σ_{some o}) - (|R| + 1) h(σ_none)`. -/
theorem integral_replica_cov_identity' {R : Type*} [Fintype R] (ν : Measure α)
    [IsZeroOrProbabilityMeasure ν] (H : (Option R → α) → ℝ) (h : α → ℝ) (hH : Measurable H)
    {M B : ℝ} (hHb : ∀ τ, |H τ| ≤ M) (hh : Measurable h) (hhb : ∀ a, |h a| ≤ B) :
    (∫ σ : Option (Option R) → α, H (fun o => σ (some o)) * ∑ i, h (σ i)
        ∂(Measure.pi fun _ => ν)) -
      (∫ σ : Option (Option R) → α, H (fun o => σ (some o)) ∂(Measure.pi fun _ => ν)) *
        ∫ σ : Option (Option R) → α, ∑ i, h (σ i) ∂(Measure.pi fun _ => ν) =
    ∫ σ : Option (Option R) → α, H (fun o => σ (some o)) *
      (∑ o : Option R, h (σ (some o)) - (Fintype.card R + 1) * h (σ none))
        ∂(Measure.pi fun _ => ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · simp [pi_const_zero_eq_zero]
  rw [integral_replica_cov_identity ν H h hH hHb hh hhb]
  have hHm : Measurable fun σ : Option (Option R) → α => H (fun o => σ (some o)) :=
    hH.comp (measurable_pi_iff.2 fun o => measurable_pi_apply (some o))
  have hhm : ∀ i : Option (Option R), Measurable fun σ : Option (Option R) → α => h (σ i) :=
    fun i => hh.comp (measurable_pi_apply i)
  have hI : ∀ i, Integrable (fun σ : Option (Option R) → α => H (fun o => σ (some o)) * h (σ i))
      (Measure.pi fun _ => ν) := fun i =>
    integrable_of_measurable_bound (hHm.mul (hhm i)) (M := M * B) fun σ =>
      abs_mul_le_mul_of_abs_le (hHb _) (hhb _)
  have hfresh : ∫ σ : Option (Option R) → α, H (fun o => σ (some o)) * h (σ none)
      ∂(Measure.pi fun _ => ν) =
      (∫ τ : Option R → α, H τ ∂(Measure.pi fun _ => ν)) * ∫ a, h a ∂ν :=
    integral_pi_fresh_replica_mul ν (e := fun o : Option R => some o) (Option.some_injective _)
      (fun _ => Option.some_ne_none _) H h hH.aestronglyMeasurable hh.aestronglyMeasurable
  simp_rw [mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ fun o _ => hI _), integral_finsetSum _ fun o _ => hI _]
  · rw [show (∫ σ : Option (Option R) → α, H (fun o => σ (some o)) *
        ((Fintype.card R + 1) * h (σ none)) ∂(Measure.pi fun _ => ν)) =
        (Fintype.card R + 1) * ∫ σ : Option (Option R) → α, H (fun o => σ (some o)) * h (σ none)
          ∂(Measure.pi fun _ => ν) from by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun σ => by ring), hfresh]
  · simpa only [mul_left_comm] using (hI none).const_mul ((Fintype.card R : ℝ) + 1)

/-- The two-replica difference combination appearing in the cavity and smart-path derivatives
(Talagrand (2.24)--(2.25)):
`∑_{r < r'} U(σ^r, σ^{r'}) - n ∑_r U(σ^r, σ^{n+1}) + n(n+1)/2 U(σ^{n+1}, σ^{n+2})`. -/
noncomputable def replicaPairCombination {R α : Type*} [Fintype R] [LinearOrder R]
    (U : α → α → ℝ) (τ : Option (Option R) → α) : ℝ :=
  (∑ p : R × R with p.1 < p.2, U (τ (some (some p.1))) (τ (some (some p.2)))) -
    (Fintype.card R : ℝ) * (∑ r : R, U (τ (some (some r))) (τ (some none))) +
    (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * U (τ (some none)) (τ none)

theorem replicaPairCombination_eq {R α : Type*} [Fintype R] [LinearOrder R]
    (U : α → α → ℝ) (τ : Option (Option R) → α) :
    replicaPairCombination U τ =
      (∑ p : R × R with p.1 < p.2, U (τ (some (some p.1))) (τ (some (some p.2)))) -
        (Fintype.card R : ℝ) * (∑ r : R, U (τ (some (some r))) (τ (some none))) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * U (τ (some none)) (τ none) := rfl

/-- For `R = Fin n` the two-replica combination is the explicit three-family sum of the cavity
method: `∑_{r < r'} U - n ∑_r U(r, n+1) + n(n+1)/2 U(n+1, n+2)`. -/
theorem replicaPairCombination_fin {α : Type*} (n : ℕ) (U : α → α → ℝ)
    (τ : Option (Option (Fin n)) → α) :
    replicaPairCombination U τ =
      ∑ p : Fin n × Fin n with p.1 < p.2, U (τ (some (some p.1))) (τ (some (some p.2))) -
        (n : ℝ) * ∑ r, U (τ (some (some r))) (τ (some none)) +
        (n : ℝ) * ((n : ℝ) + 1) / 2 * U (τ (some none)) (τ none) := by
  simp [replicaPairCombination, Fintype.card_fin]

theorem replicaPairCombination_const_mul {R α : Type*} [Fintype R] [LinearOrder R]
    (c : ℝ) (U : α → α → ℝ) (τ : Option (Option R) → α) :
    replicaPairCombination (fun a b => c * U a b) τ = c * replicaPairCombination U τ := by
  simp only [replicaPairCombination, mul_sub, mul_add, ← Finset.mul_sum]
  ring

theorem replicaPairCombination_add {R α : Type*} [Fintype R] [LinearOrder R]
    (U₁ U₂ : α → α → ℝ) (τ : Option (Option R) → α) :
    replicaPairCombination (fun a b => U₁ a b + U₂ a b) τ =
      replicaPairCombination U₁ τ + replicaPairCombination U₂ τ := by
  simp only [replicaPairCombination, Finset.sum_add_distrib]
  ring

theorem replicaPairCombination_sum {R α ι : Type*} [Fintype R] [LinearOrder R] [Fintype ι]
    (U : ι → α → α → ℝ) (τ : Option (Option R) → α) :
    replicaPairCombination (fun a b => ∑ k, U k a b) τ =
      ∑ k, replicaPairCombination (U k) τ := by
  dsimp only [replicaPairCombination]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm
    (s := Finset.filter (fun p : R × R => p.1 < p.2) Finset.univ) (t := Finset.univ)]
  congr 1
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset R)) (t := Finset.univ)]

/-- The pair combination is additive over a finite set of kernels. -/
theorem replicaPairCombination_finset_sum {R α ι : Type*} [Fintype R] [LinearOrder R]
    (s : Finset ι) (U : ι → α → α → ℝ) (τ : Option (Option R) → α) :
    replicaPairCombination (fun a b => ∑ k ∈ s, U k a b) τ =
      ∑ k ∈ s, replicaPairCombination (U k) τ := by
  dsimp only [replicaPairCombination]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.filter (fun p : R × R => p.1 < p.2) Finset.univ) (t := s)]
  congr 1
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset R)) (t := s)]

/-- The replica average of `F` against the pair combination of the kernel `U`; the two-fresh-replica
analogue of `replicaDiff`. -/
noncomputable def replicaPairAverage {R α : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] (ν : Measure α) (F : (R → α) → ℝ) (U : α → α → ℝ) : ℝ :=
  ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) * replicaPairCombination U τ
    ∂(Measure.pi fun _ => ν)

theorem replicaPairAverage_eq {R α : Type*} [MeasurableSpace α] [Fintype R] [LinearOrder R]
    (ν : Measure α) (F : (R → α) → ℝ) (U : α → α → ℝ) :
    replicaPairAverage ν F U =
      ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) * replicaPairCombination U τ
        ∂(Measure.pi fun _ => ν) := rfl

/-- A bounded replica observable and a bounded one-spin observable have a bounded replica
difference. -/
theorem abs_replicaDiff_le {α R : Type*} [MeasurableSpace α] [Fintype R] (ν : Measure α)
    [IsProbabilityMeasure ν] (F : (R → α) → ℝ) (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (h : α → ℝ) (hh : Measurable h) {H : ℝ} (hhb : ∀ a, |h a| ≤ H) :
    |replicaDiff ν F h| ≤ C * ((Fintype.card R : ℝ) * H + (Fintype.card R : ℝ) * H) := by
  rw [replicaDiff_eq_integral ν F hF hFb h hh hhb]
  refine abs_integral_le_of_forall_abs_le _ fun σ => ?_
  rw [abs_mul]
  refine mul_le_mul (hFb _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hFb fun j => σ (some j)))
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hhb (σ (some i))
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hhb _) (Nat.cast_nonneg _)

/-- A bounded replica observable has a bounded average against any pair combination whose
integrand is uniformly bounded; the bound does not depend on the replica law. -/
theorem abs_replicaPairAverage_le {α R : Type*} [MeasurableSpace α] [Fintype R] [LinearOrder R]
    (ν : Measure α) [IsProbabilityMeasure ν] (F : (R → α) → ℝ) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) {U : α → α → ℝ} {K : ℝ}
    (hK : ∀ τ : Option (Option R) → α, |replicaPairCombination U τ| ≤ K) :
    |replicaPairAverage ν F U| ≤ C * K := by
  rw [replicaPairAverage_eq]
  refine abs_integral_le_of_forall_abs_le _ fun τ => ?_
  exact abs_mul_le_mul_of_abs_le (hFb _) (hK τ)

/-- If a finite family of functions `f k`, valued in a real normed space, are integrable under
`P` and all have identical integrals, the integral of their sum equals the cardinality of the
index set times the integral of any fixed component `k₀`. -/
theorem integral_sum_eq_card_smul_of_forall_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] (f : ι → Ω → V) (k₀ : ι) (hf : ∀ k, Integrable (f k) P)
    (h : ∀ k, ∫ ω, f k ω ∂P = ∫ ω, f k₀ ω ∂P) :
    ∫ ω, ∑ k, f k ω ∂P = (Fintype.card ι : ℝ) • ∫ ω, f k₀ ω ∂P := by
  rw [integral_finsetSum _ fun k _ => hf k]
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- **Strong measurability of a replica Gibbs average in the random environment**, for an
observable valued in any real normed space. The energy and observable may both depend jointly
measurably on the environment. -/
theorem stronglyMeasurable_integral_pi_tilted {Ω α ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] {μ : Measure α} [SigmaFinite μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {G : Ω → (ι → α) → V} (hG : StronglyMeasurable fun p : Ω × (ι → α) => G p.1 p.2) :
    StronglyMeasurable fun ω => ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) := by
  simp_rw [pi_tilted_eq_tilted_pi]
  have hJ : Measurable fun p : Ω × (ι → α) => ∑ i, E p.1 (p.2 i) :=
    Finset.measurable_sum _ fun i _ => hE.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  exact stronglyMeasurable_integral_tilted_dep hJ hG

/-- **Measurability of a replica Gibbs average in the random environment.** The energy and
observable may both depend jointly measurably on the environment. See
`stronglyMeasurable_integral_pi_tilted` for observables valued in a normed space. -/
theorem measurable_integral_pi_tilted {Ω α ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] {μ : Measure α} [SigmaFinite μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {G : Ω → (ι → α) → ℝ} (hG : Measurable fun p : Ω × (ι → α) => G p.1 p.2) :
    Measurable fun ω => ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) :=
  (stronglyMeasurable_integral_pi_tilted hE hG.stronglyMeasurable).measurable

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A uniformly norm-bounded, jointly strongly measurable replica observable valued in a real
normed space has an integrable Gibbs average in the environment. Its dependence on the
environment may be shared with the energy. No normalization of the Gibbs measures is needed:
`μ.tilted (E ω)` is always zero or a probability measure, so each average has norm at most `|M|`. -/
theorem integrable_integral_pi_tilted_of_norm_le {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {P : Measure Ω} [IsFiniteMeasure P]
    {G : Ω → (ι → α) → V} (hG : StronglyMeasurable fun p : Ω × (ι → α) => G p.1 p.2)
    {M : ℝ} (hGb : ∀ ω σ, ‖G ω σ‖ ≤ M) :
    Integrable (fun ω => ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P := by
  refine (integrable_const |M|).mono'
    (stronglyMeasurable_integral_pi_tilted hE hG).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => μ.tilted (E ω))
    (f := G ω) (C := M) (Filter.Eventually.of_forall fun σ => hGb ω σ)
  have h1 : (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ ≤ 1 := measureReal_le_one
  have h0 : 0 ≤ (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ := measureReal_nonneg
  calc _ ≤ M * (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ := h
    _ ≤ |M| * (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ :=
        mul_le_mul_of_nonneg_right (le_abs_self M) h0
    _ ≤ |M| := mul_le_of_le_one_right (abs_nonneg M) h1

/-- A uniformly bounded, jointly measurable replica observable has an integrable Gibbs average
in the environment. Its dependence on the environment may be shared with the energy. No
normalization of the Gibbs measures is needed (see `integrable_integral_pi_tilted_of_norm_le`,
which also allows observables valued in a normed space). -/
theorem integrable_integral_pi_tilted {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {P : Measure Ω} [IsFiniteMeasure P]
    {G : Ω → (ι → α) → ℝ} (hG : Measurable fun p : Ω × (ι → α) => G p.1 p.2)
    {M : ℝ} (hGb : ∀ ω σ, |G ω σ| ≤ M) :
    Integrable (fun ω => ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P :=
  integrable_integral_pi_tilted_of_norm_le hE hG.stronglyMeasurable hGb

/-- An essential bound on the replica sections gives both section integrability and
integrability of the absolute section moment over the environment. No normalization of the Gibbs
measures is needed: `μ.tilted (E ω)` is always zero or a probability measure. -/
theorem integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {G : Ω → (ι → α) → ℝ} (hG : Measurable fun p : Ω × (ι → α) => G p.1 p.2)
    {M : ℝ}
    (hGb : ∀ᵐ ω ∂P, ∀ᵐ a ∂(Measure.pi fun _ : ι => μ.tilted (E ω)), |G ω a| ≤ M) :
    (∀ᵐ ω ∂P, Integrable (G ω) (Measure.pi fun _ : ι => μ.tilted (E ω))) ∧
      Integrable (fun ω => ∫ a, |G ω a| ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P := by
  constructor
  · filter_upwards [hGb] with ω hb
    exact Integrable.of_bound
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (by simpa only [Real.norm_eq_abs] using hb)
  · have hm : Measurable fun p : Ω × (ι → α) => |G p.1 p.2| := by
      simpa only [Real.norm_eq_abs] using hG.norm
    refine (integrable_const |M|).mono'
      (measurable_integral_pi_tilted hE hm).aestronglyMeasurable ?_
    filter_upwards [hGb] with ω hb
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => μ.tilted (E ω))
      (f := fun a => |G ω a|) (C := M) (by simpa only [Real.norm_eq_abs, abs_abs] using hb)
    have h1 : (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ ≤ 1 := measureReal_le_one
    have h0 : 0 ≤ (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ := measureReal_nonneg
    calc _ ≤ M * (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ := h
      _ ≤ |M| * (Measure.pi fun _ : ι => μ.tilted (E ω)).real Set.univ :=
          mul_le_mul_of_nonneg_right (le_abs_self M) h0
      _ ≤ |M| := mul_le_of_le_one_right (abs_nonneg M) h1

omit [IsFiniteMeasure μ] in
/-- A uniform norm bound on a function of the disorder and replicas, valued in a real normed
space, bounds the norm of its disorder-averaged Gibbs average. The observable may depend on the
same disorder as the energy. -/
theorem norm_integral_integral_pi_tilted_le {E : Ω → α → ℝ}
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → (ι → α) → V} {C : ℝ} (hG : ∀ ω σ, ‖G ω σ‖ ≤ C) :
    ‖∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P‖ ≤ C := by
  exact norm_integral_integral_le_of_ae_norm_le P
    (fun ω => Measure.pi fun _ : ι => μ.tilted (E ω)) G
    (ae_of_all _ fun ω => ae_of_all _ fun σ => hG ω σ)

omit [IsFiniteMeasure μ] in
/-- A uniform bound on a function of the disorder and replicas bounds its disorder-averaged
Gibbs average. The observable may depend on the same disorder as the energy. -/
theorem abs_integral_integral_pi_tilted_le {E : Ω → α → ℝ}
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → (ι → α) → ℝ} {C : ℝ} (hG : ∀ ω σ, |G ω σ| ≤ C) :
    |∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P| ≤ C := by
  simpa only [Real.norm_eq_abs] using norm_integral_integral_pi_tilted_le (P := P) hprob
    fun ω σ => (Real.norm_eq_abs (G ω σ)).trans_le (hG ω σ)

omit [IsFiniteMeasure μ] in
/-- **Measurability of the replica difference in the environment.** For a jointly measurable energy
and observable and a measurable `F`, `ω ↦ replicaDiff (μ.tilted (E ω)) F (h ω)` is measurable. No
boundedness or normalization is needed: each of the summands in `replicaDiff_eq` is measurable by
`measurable_integral_pi_tilted`. -/
theorem measurable_replicaDiff_tilted {R : Type*} [Fintype R] [SigmaFinite μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2) {h : Ω → α → ℝ}
    (hh : Measurable fun p : Ω × α => h p.1 p.2) {F : (R → α) → ℝ} (hF : Measurable F) :
    Measurable fun ω => replicaDiff (μ.tilted (E ω)) F (h ω) := by
  have hFo : Measurable fun p : Ω × (Option R → α) => F (fun j => p.2 (some j)) :=
    hF.comp (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd)
  have hhi (i : Option R) : Measurable fun p : Ω × (Option R → α) => h p.1 (p.2 i) :=
    hh.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  simp_rw [replicaDiff_eq]
  refine (Finset.measurable_sum _ fun i _ => ?_).sub
    ((measurable_integral_pi_tilted hE (hFo.mul (hhi none))).const_mul _)
  exact measurable_integral_pi_tilted hE (hFo.mul (hhi (some i)))

omit [IsFiniteMeasure μ] in
/-- **Measurability of the pair average in the environment.** -/
theorem measurable_replicaPairAverage_tilted {R : Type*} [Fintype R] [LinearOrder R]
    [SigmaFinite μ] {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {U : Ω → α → α → ℝ} (hU : Measurable fun p : Ω × (α × α) => U p.1 p.2.1 p.2.2)
    {F : (R → α) → ℝ} (hF : Measurable F) :
    Measurable fun ω => replicaPairAverage (μ.tilted (E ω)) F (U ω) := by
  simp only [replicaPairAverage_eq]
  simp only [replicaPairCombination_eq]
  refine measurable_integral_pi_tilted (ι := Option (Option R)) hE ?_
  have hF' : Measurable fun p : Ω × (Option (Option R) → α) =>
      F (fun r => p.2 (some (some r))) :=
    hF.comp (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_snd)
  have hu (i j : Option (Option R)) : Measurable fun p : Ω × (Option (Option R) → α) =>
      U p.1 (p.2 i) (p.2 j) :=
    (hU.comp (measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply j).comp measurable_snd)) :
      Measurable fun p : Ω × (Option (Option R) → α) => (p.1, (p.2 i, p.2 j))))
  refine hF'.mul ?_
  refine (((Finset.measurable_sum _ fun p _ => hu _ _).sub
    ((Finset.measurable_sum _ fun r _ => hu _ _).const_mul _))).add ?_
  exact (hu _ _).const_mul _

end Measurability

/-- An almost-everywhere property of the old disorder and replica states is preserved by
attaching independent coordinates and tilting the extended replica law. -/
theorem ae_pi_tilted_prod_fst {Ω W α β R : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace α] [MeasurableSpace β] [Fintype R]
    (P : Measure Ω) (η : Measure W) [IsProbabilityMeasure η]
    (ν : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ν ω)]
    (γ : Measure β) [IsProbabilityMeasure γ]
    (E : Ω × W → α × β → ℝ) {p : Ω → (R → α) → Prop}
    (hp : ∀ᵐ ω ∂P, ∀ᵐ a ∂(Measure.pi fun _ : R => ν ω), p ω a) :
    ∀ᵐ w ∂(P.prod η),
      ∀ᵐ a ∂(Measure.pi fun _ : R => ((ν w.1).prod γ).tilted (E w)),
        p w.1 (fun r => (a r).1) := by
  filter_upwards [(measurePreserving_fst (μ := P) (ν := η)).quasiMeasurePreserving.ae hp]
    with w hw
  have hproj : MeasurePreserving (fun a : R → α × β => fun r => (a r).1)
      (Measure.pi fun _ : R => (ν w.1).prod γ) (Measure.pi fun _ : R => ν w.1) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_fst
  rw [pi_tilted_eq_tilted_pi]
  exact (tilted_absolutelyContinuous _ _).ae_le (hproj.quasiMeasurePreserving.ae hw)

/-- Measurability of a replica average after attaching independent coordinates to a tilted law,
and adding a second tilt. -/
theorem measurable_integral_pi_tilted_prod_tilted
    {Ω W α β R : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace α]
    [MeasurableSpace β] [Fintype R]
    (μ : Measure α) [IsFiniteMeasure μ] (γ : Measure β) [IsProbabilityMeasure γ]
    {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ)
    {V : Ω × W → α × β → ℝ}
    (hV : Measurable fun p : (Ω × W) × (α × β) => V p.1 p.2)
    {F : Ω × W → (R → α × β) → ℝ}
    (hF : Measurable fun p : (Ω × W) × (R → α × β) => F p.1 p.2) :
    Measurable fun p => ∫ σ : R → α × β, F p σ
      ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod γ).tilted (V p)) := by
  let H (p : Ω × W) (a : α × β) := E p.1 a.1 + V p a
  have hH : Measurable fun p : (Ω × W) × (α × β) => H p.1 p.2 :=
    (hE.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).add hV
  have hν (p : Ω × W) : ((μ.tilted (E p.1)).prod γ).tilted (V p) =
      (μ.prod γ).tilted (H p) := by
    rw [← tilted_prod_comp_fst, tilted_tilted ((hEi p.1).comp_fst γ)]
    rfl
  simp_rw [hν]
  exact measurable_integral_pi_tilted hH hF

/-- Integral of a nine-term linear combination of integrable functions. -/
theorem integral_nine_combination {β : Type*} [MeasurableSpace β] {m : Measure β}
    {g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ : β → ℝ} (h₁ : Integrable g₁ m) (h₂ : Integrable g₂ m)
    (h₃ : Integrable g₃ m) (h₄ : Integrable g₄ m) (h₅ : Integrable g₅ m) (h₆ : Integrable g₆ m)
    (h₇ : Integrable g₇ m) (h₈ : Integrable g₈ m) (h₉ : Integrable g₉ m) (c₃ c₄ c₅ c₆ c₉ : ℝ) :
    ∫ x, (g₁ x + g₂ x - c₃ * g₃ x - c₄ * g₄ x - c₅ * g₅ x + c₆ * g₆ x - g₇ x - g₈ x +
        c₉ * g₉ x) ∂m =
      (∫ x, g₁ x ∂m) + (∫ x, g₂ x ∂m) - c₃ * ∫ x, g₃ x ∂m - c₄ * ∫ x, g₄ x ∂m -
        c₅ * ∫ x, g₅ x ∂m + c₆ * ∫ x, g₆ x ∂m - (∫ x, g₇ x ∂m) - (∫ x, g₈ x ∂m) +
        c₉ * ∫ x, g₉ x ∂m := by
  have e3 := h₃.const_mul c₃
  have e4 := h₄.const_mul c₄
  have e5 := h₅.const_mul c₅
  have e6 := h₆.const_mul c₆
  have e9 := h₉.const_mul c₉
  have hfun : (fun x => g₁ x + g₂ x - c₃ * g₃ x - c₄ * g₄ x - c₅ * g₅ x + c₆ * g₆ x - g₇ x -
      g₈ x + c₉ * g₉ x) = g₁ + g₂ - (fun x => c₃ * g₃ x) - (fun x => c₄ * g₄ x) -
        (fun x => c₅ * g₅ x) + (fun x => c₆ * g₆ x) - g₇ - g₈ + (fun x => c₉ * g₉ x) := by
    ext x; simp
  rw [hfun, integral_add' (((((((h₁.add h₂).sub e3).sub e4).sub e5).add e6).sub h₇).sub h₈) e9,
    integral_sub' ((((((h₁.add h₂).sub e3).sub e4).sub e5).add e6).sub h₇) h₈,
    integral_sub' (((((h₁.add h₂).sub e3).sub e4).sub e5).add e6) h₇,
    integral_add' ((((h₁.add h₂).sub e3).sub e4).sub e5) e6,
    integral_sub' (((h₁.add h₂).sub e3).sub e4) e5,
    integral_sub' ((h₁.add h₂).sub e3) e4, integral_sub' (h₁.add h₂) e3, integral_add' h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- Integral of a four-term linear combination of integrable functions valued in a real normed
space. -/
theorem integral_four_combination {β : Type*} [MeasurableSpace β] {m : Measure β}
    {g₁ g₂ g₃ g₄ : β → V} (h₁ : Integrable g₁ m) (h₂ : Integrable g₂ m) (h₃ : Integrable g₃ m)
    (h₄ : Integrable g₄ m) :
    ∫ x, (g₁ x - g₂ x - g₃ x + g₄ x) ∂m =
      (∫ x, g₁ x ∂m) - (∫ x, g₂ x ∂m) - (∫ x, g₃ x ∂m) + ∫ x, g₄ x ∂m := by
  have hfun : (fun x => g₁ x - g₂ x - g₃ x + g₄ x) = g₁ - g₂ - g₃ + g₄ := by ext x; simp
  rw [hfun, integral_add' ((h₁.sub h₂).sub h₃) h₄, integral_sub' (h₁.sub h₂) h₃,
    integral_sub' h₁ h₂]

/-- Integral of a four-term sum of integrable functions valued in a real normed space. -/
theorem integral_add_four {β : Type*} [MeasurableSpace β] {m : Measure β}
    {g₁ g₂ g₃ g₄ : β → V} (h₁ : Integrable g₁ m) (h₂ : Integrable g₂ m) (h₃ : Integrable g₃ m)
    (h₄ : Integrable g₄ m) :
    ∫ x, (g₁ x + g₂ x + g₃ x + g₄ x) ∂m =
      (∫ x, g₁ x ∂m) + (∫ x, g₂ x ∂m) + (∫ x, g₃ x ∂m) + ∫ x, g₄ x ∂m := by
  rw [integral_add (f := fun x => g₁ x + g₂ x + g₃ x) (g := g₄) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun x => g₁ x + g₂ x) (g := g₃) (h₁.add h₂) h₃,
    integral_add (f := g₁) (g := g₂) h₁ h₂]

/-- The integral of a sum of four functions, when the last three integrals are known up to the
errors `ε₁`, `ε₂` and `ε₃`. -/
theorem norm_integral_sub_add_le_of_eq_add_four {β : Type*} [MeasurableSpace β] {m : Measure β}
    {F g₀ g₁ g₂ g₃ : β → V} (h₀ : Integrable g₀ m) (h₁ : Integrable g₁ m) (h₂ : Integrable g₂ m)
    (h₃ : Integrable g₃ m) (hF : ∀ x, F x = g₀ x + g₁ x + g₂ x + g₃ x) {a a₁ a₂ a₃ : V}
    (ha : a = a₁ + a₂ + a₃) {ε₁ ε₂ ε₃ : ℝ} (h₁' : ‖∫ x, g₁ x ∂m - a₁‖ ≤ ε₁)
    (h₂' : ‖∫ x, g₂ x ∂m - a₂‖ ≤ ε₂) (h₃' : ‖∫ x, g₃ x ∂m - a₃‖ ≤ ε₃) :
    ‖∫ x, F x ∂m - (∫ x, g₀ x ∂m + a)‖ ≤ ε₁ + ε₂ + ε₃ := by
  have e : ∫ x, F x ∂m - (∫ x, g₀ x ∂m + a) = (∫ x, g₁ x ∂m - a₁) + (∫ x, g₂ x ∂m - a₂) +
      (∫ x, g₃ x ∂m - a₃) := by
    rw [integral_congr_ae (ae_of_all _ hF), integral_add_four h₀ h₁ h₂ h₃, ha]
    abel
  exact e ▸ norm_add₃_le.trans (add_le_add_three h₁' h₂' h₃')

section Exchangeability

variable {J : Type*} [Fintype J] (ν : Measure α) [IsZeroOrProbabilityMeasure ν]

/-- **Two distinct replicas have the product law.** The average of a function of two distinct
replicas of an i.i.d. family is the integral against `ν ⊗ ν`; the replica law may be zero. -/
theorem integral_pi_pair_eq_prod {x y : J} (hxy : x ≠ y) (φ : α → α → ℝ)
    (hφ : Measurable fun p : α × α => φ p.1 p.2) :
    ∫ σ : J → α, φ (σ x) (σ y) ∂(Measure.pi fun _ : J => ν) =
      ∫ p : α × α, φ p.1 p.2 ∂(ν.prod ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · have : Nonempty J := ⟨x⟩
    simp [pi_const_zero_eq_zero]
  · exact integral_pi_pair_eq_prod_of_aestronglyMeasurable ν hxy φ hφ.aestronglyMeasurable

/-- **Exchangeability of pairs of replicas**, for a function valued in a real normed space that
is only almost everywhere strongly measurable for `ν ⊗ ν`. A function of two distinct replicas of
an i.i.d. family has the same average for every choice of the two replicas. -/
theorem integral_pi_pair_eq_of_aestronglyMeasurable {x y x' y' : J} (hxy : x ≠ y)
    (hxy' : x' ≠ y') (φ : α → α → V)
    (hφ : AEStronglyMeasurable (fun p : α × α => φ p.1 p.2) (ν.prod ν)) :
    ∫ σ : J → α, φ (σ x) (σ y) ∂(Measure.pi fun _ : J => ν) =
      ∫ σ : J → α, φ (σ x') (σ y') ∂(Measure.pi fun _ : J => ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · have : Nonempty J := ⟨x⟩
    simp [pi_const_zero_eq_zero]
  · rw [(TauCeti.measurePreserving_eval_pair
        (fun _ : J => ν) hxy).integral_comp_of_aestronglyMeasurable hφ,
      (TauCeti.measurePreserving_eval_pair
        (fun _ : J => ν) hxy').integral_comp_of_aestronglyMeasurable hφ]

/-- **Exchangeability of single replicas**, for a function valued in a real normed space whose
diagonal is almost everywhere strongly measurable. -/
theorem integral_pi_diag_eq_of_aestronglyMeasurable {x x' : J} (φ : α → α → V)
    (hφ : AEStronglyMeasurable (fun a : α => φ a a) ν) :
    ∫ σ : J → α, φ (σ x) (σ x) ∂(Measure.pi fun _ : J => ν) =
      ∫ σ : J → α, φ (σ x') (σ x') ∂(Measure.pi fun _ : J => ν) := by
  rw [integral_pi_eval ν x (fun a => φ a a) hφ, integral_pi_eval ν x' (fun a => φ a a) hφ]

end Exchangeability

section ReplicaSymmetry

variable {R : Type*} [Fintype R] [DecidableEq R] (ν : Measure α) [IsZeroOrProbabilityMeasure ν]
  (F : (R → α) → ℝ)

omit [DecidableEq R] in
/-- **Exchanging the two fresh replicas.** For `F` a function of the old replicas, a kernel
`K(σ_a, σ_{n+1})` can be moved to `K(σ_a, σ_{n+2})`; this is the replica symmetry used to
reach the form (1.376). -/
theorem integral_replica_swap_fresh (hF : Measurable F) {K : α → α → ℝ}
    (hK : Measurable fun p : α × α => K p.1 p.2) (a : R) :
    ∫ σ : Option (Option R) → α, (F fun c => σ (some (some c))) * K (σ (some (some a))) (σ none)
        ∂(Measure.pi fun _ => ν) =
      ∫ σ : Option (Option R) → α, (F fun c => σ (some (some c))) *
        K (σ (some (some a))) (σ (some none)) ∂(Measure.pi fun _ => ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · simp [pi_const_zero_eq_zero]
  classical
  let e : Option R → Option (Option R) := fun o => Option.elim o none fun c => some (some c)
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  have hx₀ : ∀ o, e o ≠ some none := by
    rintro (_ | a) <;> simp [e]
  have hFm : Measurable fun τ : Option R → α => F fun c => τ (some c) :=
    hF.comp (measurable_pi_iff.2 fun c => measurable_pi_apply (some c))
  have hm : AEStronglyMeasurable (fun σ : Option R → α => (F fun c => σ (some c)) *
      K (σ (some a)) (σ none)) (Measure.pi fun _ : Option R => ν) :=
    (hFm.mul (hK.comp ((measurable_pi_apply (some a)).prodMk
      (measurable_pi_apply none)))).aestronglyMeasurable
  exact integral_pi_replace_replica ν (e := e) (i := some a) (k := none) he hx₀
    (Option.some_ne_none a) (fun τ => F fun c => τ (some c))
    (fun σ x => by simp [Function.update_of_ne]) K hm

/-- **The replica pattern of Eq. (1.376).** For a symmetric bounded kernel `H` and a bounded
function `C`, the average of `F` times the bilinear replica combination of `H` minus the
`C`-combination is the combination of averages appearing in Proposition 1.12.4 (with the diagonal
`C` merged into the old-old terms). -/
theorem integral_replica_pattern (hF : Measurable F) {M : ℝ} (hFb : ∀ ρ, |F ρ| ≤ M)
    {H : α → α → ℝ} (hH : Measurable fun p : α × α => H p.1 p.2) {BH : ℝ}
    (hHb : ∀ x y, |H x y| ≤ BH) (hHs : ∀ x y, H x y = H y x)
    {C : α → ℝ} (hC : Measurable C) {BC : ℝ} (hCb : ∀ x, |C x| ≤ BC) :
    ∫ σ : Option (Option R) → α, (F fun c => σ (some (some c))) *
        (((∑ a, ∑ o : Option R, H (σ (some (some a))) (σ (some o))) -
          (Fintype.card R + 1) * ∑ a, H (σ (some (some a))) (σ none) -
          Fintype.card R * ∑ o : Option R, H (σ (some none)) (σ (some o)) +
          Fintype.card R * (Fintype.card R + 1) * H (σ (some none)) (σ none)) -
        (∑ o : Option R, C (σ (some o)) - (Fintype.card R + 1) * C (σ none)))
        ∂(Measure.pi fun _ => ν) =
      (∑ a, ∑ b, ∫ σ : Option (Option R) → α, (F fun c => σ (some (some c))) *
          (H (σ (some (some a))) (σ (some (some b))) -
            if a = b then C (σ (some (some a))) else 0) ∂(Measure.pi fun _ => ν)) -
        2 * Fintype.card R * ∑ a, ∫ σ : Option (Option R) → α,
          (F fun c => σ (some (some c))) * H (σ (some (some a))) (σ (some none))
            ∂(Measure.pi fun _ => ν) -
        Fintype.card R * ∫ σ : Option (Option R) → α, (F fun c => σ (some (some c))) *
          (H (σ (some none)) (σ (some none)) - C (σ (some none))) ∂(Measure.pi fun _ => ν) +
        Fintype.card R * (Fintype.card R + 1) * ∫ σ : Option (Option R) → α,
          (F fun c => σ (some (some c))) * H (σ (some none)) (σ none)
            ∂(Measure.pi fun _ => ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · simp [pi_const_zero_eq_zero]
  set f : (Option (Option R) → α) → ℝ := fun σ => F fun c => σ (some (some c)) with hf
  have hfm : Measurable f := hF.comp (measurable_pi_iff.2 fun c => measurable_pi_apply _)
  have hfb : ∀ σ, |f σ| ≤ M := fun σ => hFb _
  have hHm : ∀ x y : Option (Option R), Measurable fun σ : Option (Option R) → α =>
      H (σ x) (σ y) := fun x y =>
    Measurable.comp (g := fun p : α × α => H p.1 p.2)
      (f := fun σ : Option (Option R) → α => (σ x, σ y)) hH
      ((measurable_pi_apply x).prodMk (measurable_pi_apply y))
  have hI2 : ∀ x y : Option (Option R), Integrable (fun σ : Option (Option R) → α =>
      f σ * H (σ x) (σ y)) (Measure.pi fun _ => ν) := fun x y =>
    integrable_of_measurable_bound (hfm.mul (hHm x y)) (M := M * BH) fun σ =>
      abs_mul_le_mul_of_abs_le (hfb σ) (hHb _ _)
  have hI1 : ∀ x : Option (Option R), Integrable (fun σ : Option (Option R) → α =>
      f σ * C (σ x)) (Measure.pi fun _ => ν) := fun x =>
    integrable_of_measurable_bound (hfm.mul (hC.comp (measurable_pi_apply x)))
      (M := M * BC) fun σ =>
      abs_mul_le_mul_of_abs_le (hfb σ) (hCb _)
  have hdec : ∀ σ : Option (Option R) → α, f σ * (((∑ a, ∑ o : Option R,
        H (σ (some (some a))) (σ (some o))) -
          (Fintype.card R + 1) * ∑ a, H (σ (some (some a))) (σ none) -
          Fintype.card R * ∑ o : Option R, H (σ (some none)) (σ (some o)) +
          Fintype.card R * (Fintype.card R + 1) * H (σ (some none)) (σ none)) -
        (∑ o : Option R, C (σ (some o)) - (Fintype.card R + 1) * C (σ none))) =
      (∑ a, ∑ b, f σ * H (σ (some (some a))) (σ (some (some b)))) +
        (∑ a, f σ * H (σ (some (some a))) (σ (some none))) -
        (Fintype.card R + 1) * ∑ a, f σ * H (σ (some (some a))) (σ none) -
        Fintype.card R * ∑ b, f σ * H (σ (some none)) (σ (some (some b))) -
        Fintype.card R * (f σ * H (σ (some none)) (σ (some none))) +
        Fintype.card R * (Fintype.card R + 1) * (f σ * H (σ (some none)) (σ none)) -
        (∑ b, f σ * C (σ (some (some b)))) - f σ * C (σ (some none)) +
        (Fintype.card R + 1) * (f σ * C (σ none)) := by
    intro σ
    simp only [Fintype.sum_option, Finset.sum_add_distrib, mul_sub, mul_add, Finset.mul_sum,
      mul_left_comm (f σ)]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hdec)]
  rw [integral_nine_combination
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI2 _ _)
    (integrable_finsetSum _ fun a _ => hI2 _ _) (integrable_finsetSum _ fun a _ => hI2 _ _)
    (integrable_finsetSum _ fun a _ => hI2 _ _) (hI2 _ _) (hI2 _ _)
    (integrable_finsetSum _ fun a _ => hI1 _) (hI1 _) (hI1 _)]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI2 _ _]
  simp_rw [integral_finsetSum _ fun a _ => hI2 _ _, integral_finsetSum _ fun a _ => hI1 _]
  -- the two exchanges of fresh replicas and the symmetry of the kernel
  have hswap : ∀ a : R, ∫ σ : Option (Option R) → α, f σ * H (σ (some (some a))) (σ none)
      ∂(Measure.pi fun _ => ν) = ∫ σ : Option (Option R) → α,
        f σ * H (σ (some (some a))) (σ (some none)) ∂(Measure.pi fun _ => ν) := fun a =>
    integral_replica_swap_fresh ν F hF hH a
  have hsymm : ∀ b : R, ∫ σ : Option (Option R) → α, f σ * H (σ (some none)) (σ (some (some b)))
      ∂(Measure.pi fun _ => ν) = ∫ σ : Option (Option R) → α,
        f σ * H (σ (some (some b))) (σ (some none)) ∂(Measure.pi fun _ => ν) := fun b =>
    integral_congr_ae (Filter.Eventually.of_forall fun σ => by simp only [hHs (σ (some none))])
  have hfresh : ∀ r : Option (Option R), (∀ c : R, some (some c) ≠ r) →
      ∫ σ : Option (Option R) → α, f σ * C (σ r) ∂(Measure.pi fun _ => ν) =
        (∫ ρ : R → α, F ρ ∂(Measure.pi fun _ => ν)) * ∫ a, C a ∂ν := fun r hr =>
    integral_pi_fresh_replica_mul ν (e := fun c : R => some (some c))
      (fun a b hab => Option.some_injective _ (Option.some_injective _ hab)) hr F C
      hF.aestronglyMeasurable hC.aestronglyMeasurable
  have hC1 : ∫ σ : Option (Option R) → α, f σ * C (σ none) ∂(Measure.pi fun _ => ν) =
      ∫ σ : Option (Option R) → α, f σ * C (σ (some none)) ∂(Measure.pi fun _ => ν) := by
    rw [hfresh none (fun c => by simp), hfresh (some none) (fun c => by simp)]
  have hdiag : ∀ a : R, ∑ b, ∫ σ : Option (Option R) → α, f σ *
        (H (σ (some (some a))) (σ (some (some b))) - if a = b then C (σ (some (some a))) else 0)
        ∂(Measure.pi fun _ => ν) = (∑ b, ∫ σ : Option (Option R) → α,
          f σ * H (σ (some (some a))) (σ (some (some b))) ∂(Measure.pi fun _ => ν)) -
          ∫ σ : Option (Option R) → α, f σ * C (σ (some (some a))) ∂(Measure.pi fun _ => ν) := by
    intro a
    have hite : ∀ b : R, ∫ σ : Option (Option R) → α, f σ *
        (H (σ (some (some a))) (σ (some (some b))) - if a = b then C (σ (some (some a))) else 0)
        ∂(Measure.pi fun _ => ν) = (∫ σ : Option (Option R) → α,
          f σ * H (σ (some (some a))) (σ (some (some b))) ∂(Measure.pi fun _ => ν)) -
          if a = b then ∫ σ : Option (Option R) → α, f σ * C (σ (some (some a)))
            ∂(Measure.pi fun _ => ν) else 0 := by
      intro b
      by_cases hab : a = b
      · simp only [hab, ite_true, mul_sub]
        rw [integral_sub (hI2 _ _) (hI1 _)]
      · simp [hab]
    simp only [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h00 : ∫ σ : Option (Option R) → α, f σ * (H (σ (some none)) (σ (some none)) -
      C (σ (some none))) ∂(Measure.pi fun _ => ν) =
      (∫ σ : Option (Option R) → α, f σ * H (σ (some none)) (σ (some none))
        ∂(Measure.pi fun _ => ν)) -
        ∫ σ : Option (Option R) → α, f σ * C (σ (some none)) ∂(Measure.pi fun _ => ν) := by
    simp only [mul_sub]
    exact integral_sub (hI2 _ _) (hI1 _)
  simp only [hf] at hswap hsymm hC1 hdiag h00 ⊢
  simp only [hdiag, hswap, hsymm, hC1, h00, Finset.sum_sub_distrib]
  ring

end ReplicaSymmetry

section Bounded

variable {β : Type*}

/-- The class of uniformly bounded functions is closed under the operations used to build
observables (sums, differences, products, constants); a bound is only claimed to exist. The
additive closure properties hold in any linearly ordered additive commutative group. -/
theorem exists_abs_le_add {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {f g : β → G} (hf : ∃ B, ∀ x, |f x| ≤ B) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    ∃ B, ∀ x, |f x + g x| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hf
  obtain ⟨B₂, h₂⟩ := hg
  exact ⟨B₁ + B₂, fun x => (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

/-- Differences of uniformly bounded functions valued in a linearly ordered additive commutative
group are uniformly bounded. -/
theorem exists_abs_le_sub {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {f g : β → G} (hf : ∃ B, ∀ x, |f x| ≤ B) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    ∃ B, ∀ x, |f x - g x| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hf
  obtain ⟨B₂, h₂⟩ := hg
  exact ⟨B₁ + B₂, fun x => (abs_sub _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

/-- Products of uniformly bounded functions valued in a linearly ordered ring are uniformly
bounded. -/
theorem exists_abs_le_mul {G : Type*} [Ring G] [LinearOrder G] [IsStrictOrderedRing G]
    {f g : β → G} (hf : ∃ B, ∀ x, |f x| ≤ B) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    ∃ B, ∀ x, |f x * g x| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hf
  obtain ⟨B₂, h₂⟩ := hg
  exact ⟨B₁ * B₂, fun x => by
    rw [abs_mul]
    exact mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) ((abs_nonneg _).trans (h₁ x))⟩

/-- A constant function valued in a lattice-ordered additive group is uniformly bounded. -/
theorem exists_abs_le_const {G : Type*} [Lattice G] [AddGroup G] (c : G) :
    ∃ B, ∀ _ : β, |c| ≤ B :=
  ⟨|c|, fun _ => le_rfl⟩

/-- Finite sums of uniformly bounded functions valued in a linearly ordered additive commutative
group are uniformly bounded. -/
theorem exists_abs_le_sum {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {ι : Type*} (s : Finset ι) {f : ι → β → G}
    (hf : ∀ i ∈ s, ∃ B, ∀ x, |f i x| ≤ B) : ∃ B, ∀ x, |∑ i ∈ s, f i x| ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact exists_abs_le_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The two-replica combination uses only pairs of distinct indices. A bound on the kernel
at those indices suffices, even if two indices carry the same state. -/
theorem abs_replicaPairCombination_le_of_ne {R α : Type*} [Fintype R] [LinearOrder R]
    {U : α → α → ℝ} {c : ℝ} (τ : Option (Option R) → α)
    (hU : ∀ i j, i ≠ j → |U (τ i) (τ j)| ≤ c) :
    |replicaPairCombination U τ| ≤ 2 * (Fintype.card R : ℝ) ^ 2 * c := by
  have hn : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have hcard : ((((Finset.univ : Finset (R × R)).filter fun p => p.1 < p.2).card : ℕ) : ℝ) =
      ((Fintype.card R : ℝ) ^ 2 - Fintype.card R) / 2 := by
    have h := sum_filter_lt_add_swap (ι := R) (fun _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
    linarith [show (((Finset.univ : Finset (R × R)).filter fun p => p.1 < p.2).card : ℝ) * 2 =
      ((Finset.univ : Finset (R × R)).filter fun p => p.1 < p.2).card * (1 + 1) by ring]
  have h1 : |∑ p : R × R with p.1 < p.2, U (τ (some (some p.1))) (τ (some (some p.2)))| ≤
      ((Fintype.card R : ℝ) ^ 2 - Fintype.card R) / 2 * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ c fun p hp =>
      hU _ _ (by simpa using (Finset.mem_filter.1 hp).2.ne)).trans ?_
    rw [nsmul_eq_mul, hcard]
  have h2 : |∑ r : R, U (τ (some (some r))) (τ (some none))| ≤ (Fintype.card R : ℝ) * c :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => hU _ _ (by simp)
  have h3 := hU (some none) none (by simp)
  rw [replicaPairCombination_eq]
  calc _ ≤ |∑ p : R × R with p.1 < p.2, U (τ (some (some p.1))) (τ (some (some p.2)))| +
        |(Fintype.card R : ℝ) * ∑ r : R, U (τ (some (some r))) (τ (some none))| +
        |(Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * U (τ (some none)) (τ none)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ ((Fintype.card R : ℝ) ^ 2 - Fintype.card R) / 2 * c +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) * c) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * c := by
        refine add_le_add (add_le_add h1 ?_) ?_
        · rw [abs_mul, abs_of_nonneg hn]
          exact mul_le_mul_of_nonneg_left h2 hn
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card R : ℝ) *
            ((Fintype.card R : ℝ) + 1) / 2)]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **Explicit bound for the two-replica combination.** A kernel bounded by `c` gives a combination
bounded by `2 n² c`, where `n = |R|`; the constant depends only on `n`. The strictly ordered pairs
number exactly `n (n - 1) / 2`. -/
theorem abs_replicaPairCombination_le {R α : Type*} [Fintype R] [LinearOrder R]
    {U : α → α → ℝ} {c : ℝ} (hU : ∀ a b, |U a b| ≤ c) (τ : Option (Option R) → α) :
    |replicaPairCombination U τ| ≤ 2 * (Fintype.card R : ℝ) ^ 2 * c:=
  abs_replicaPairCombination_le_of_ne τ fun i j _ => hU (τ i) (τ j)

/-- **Linearity of an environment-averaged `replicaPairAverage`.** When each pair term
`F (τ ∘ some ∘ some) * U ω (τ i) (τ j)` is inner- and outer-integrable, the environment integral
of `replicaPairAverage` expands into the `replicaPairCombination` of the integrated pair terms. -/
theorem integral_replicaPairAverage_eq_combination
    {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [LinearOrder R]
    (P : Measure Ω) (ν : Ω → Measure α)
    (F : (R → α) → ℝ) (U : Ω → α → α → ℝ)
    (h_in : ∀ (i j : Option (Option R)) (ω : Ω),
      Integrable (fun τ : Option (Option R) → α =>
        F (fun r => τ (some (some r))) * U ω (τ i) (τ j)) (Measure.pi fun _ => ν ω))
    (h_out : ∀ i j : Option (Option R),
      Integrable (fun ω => ∫ τ : Option (Option R) → α,
        F (fun r => τ (some (some r))) * U ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω)) P) :
    let T (i j : Option (Option R)) : ℝ :=
      ∫ ω, ∫ τ : Option (Option R) → α,
        F (fun r => τ (some (some r))) * U ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω) ∂P
    (∫ ω, replicaPairAverage (ν ω) F (U ω) ∂P) =
      (∑ p : R × R with p.1 < p.2, T (some (some p.1)) (some (some p.2))) -
        (Fintype.card R : ℝ) * (∑ r : R, T (some (some r)) (some none)) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * T (some none) none := by
  intro T
  let φ (i j : Option (Option R)) (ω : Ω) (τ : Option (Option R) → α) : ℝ :=
    F (fun r => τ (some (some r))) * U ω (τ i) (τ j)
  let c₁ : ℝ := Fintype.card R
  let c₂ : ℝ := (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2
  have hpt (ω : Ω) : replicaPairAverage (ν ω) F (U ω) =
      (∑ p : R × R with p.1 < p.2, ∫ τ, φ (some (some p.1)) (some (some p.2)) ω τ
        ∂(Measure.pi fun _ => ν ω)) -
      c₁ * (∑ r : R, ∫ τ, φ (some (some r)) (some none) ω τ
        ∂(Measure.pi fun _ => ν ω)) +
      c₂ * ∫ τ, φ (some none) none ω τ ∂(Measure.pi fun _ => ν ω) := by
    rw [replicaPairAverage_eq]
    have heq (τ : Option (Option R) → α) :
        F (fun r => τ (some (some r))) * replicaPairCombination (U ω) τ =
        (∑ p : R × R with p.1 < p.2, φ (some (some p.1)) (some (some p.2)) ω τ) -
        c₁ * (∑ r : R, φ (some (some r)) (some none) ω τ) +
        c₂ * φ (some none) none ω τ := by
      simp only [replicaPairCombination_eq, φ, c₁, c₂, mul_add, mul_sub, Finset.mul_sum]
      refine congrArg₂ _ (congrArg₂ _ rfl ?_) (by ring)
      exact Finset.sum_congr rfl fun r _ => by ring
    simp_rw [heq]
    let g₁ (τ : Option (Option R) → α) :=
      ∑ p : R × R with p.1 < p.2, φ (some (some p.1)) (some (some p.2)) ω τ
    let g₂ (τ : Option (Option R) → α) :=
      ∑ r : R, φ (some (some r)) (some none) ω τ
    let g₃ (τ : Option (Option R) → α) := φ (some none) none ω τ
    have h1 : Integrable g₁ (Measure.pi fun _ => ν ω) :=
      integrable_finsetSum _ fun p _ => h_in (some (some p.1)) (some (some p.2)) ω
    have h2 : Integrable g₂ (Measure.pi fun _ => ν ω) :=
      integrable_finsetSum _ fun r _ => h_in (some (some r)) (some none) ω
    have h3 : Integrable g₃ (Measure.pi fun _ => ν ω) := h_in (some none) none ω
    have hlin : (fun τ => g₁ τ - c₁ * g₂ τ + c₂ * g₃ τ) =
        (g₁ - fun τ => c₁ * g₂ τ) + fun τ => c₂ * g₃ τ := rfl
    change ∫ τ, g₁ τ - c₁ * g₂ τ + c₂ * g₃ τ ∂(Measure.pi fun _ => ν ω) = _
    rw [hlin, integral_add' (h1.sub (h2.const_mul c₁)) (h3.const_mul c₂),
      integral_sub' h1 (h2.const_mul c₁),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun p _ => h_in _ _ ω,
      integral_finsetSum _ fun r _ => h_in _ _ ω]
  simp_rw [hpt]
  let G₁ (ω : Ω) := ∑ p : R × R with p.1 < p.2,
    ∫ τ, φ (some (some p.1)) (some (some p.2)) ω τ ∂(Measure.pi fun _ => ν ω)
  let G₂ (ω : Ω) := ∑ r : R,
    ∫ τ, φ (some (some r)) (some none) ω τ ∂(Measure.pi fun _ => ν ω)
  let G₃ (ω : Ω) := ∫ τ, φ (some none) none ω τ ∂(Measure.pi fun _ => ν ω)
  have h1 : Integrable G₁ P :=
    integrable_finsetSum _ fun p _ => h_out (some (some p.1)) (some (some p.2))
  have h2 : Integrable G₂ P :=
    integrable_finsetSum _ fun r _ => h_out (some (some r)) (some none)
  have h3 : Integrable G₃ P := h_out (some none) none
  have hlin : (fun ω => G₁ ω - c₁ * G₂ ω + c₂ * G₃ ω) =
      (G₁ - fun ω => c₁ * G₂ ω) + fun ω => c₂ * G₃ ω := rfl
  change ∫ ω, G₁ ω - c₁ * G₂ ω + c₂ * G₃ ω ∂P = _
  rw [hlin, integral_add' (h1.sub (h2.const_mul c₁)) (h3.const_mul c₂),
    integral_sub' h1 (h2.const_mul c₁),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun p _ => h_out _ _,
    integral_finsetSum _ fun r _ => h_out _ _]

/-- **Off-diagonal scalar bound for `replicaPairCombination`.** Since every pair occurring in
`replicaPairCombination` has distinct indices, a bound `|T i j| ≤ b` for `i ≠ j` bounds the whole
combination by `2 |R|² b`. -/
theorem abs_replicaPairCombination_scalar_le {R : Type*} [Fintype R] [LinearOrder R]
    (T : Option (Option R) → Option (Option R) → ℝ) {b : ℝ}
    (hT : ∀ i j, i ≠ j → |T i j| ≤ b) :
    |(∑ p : R × R with p.1 < p.2, T (some (some p.1)) (some (some p.2))) -
      (Fintype.card R : ℝ) * (∑ r : R, T (some (some r)) (some none)) +
      (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * T (some none) none| ≤
    2 * (Fintype.card R : ℝ) ^ 2 * b := by
  simpa only [replicaPairCombination_eq, id_eq] using abs_replicaPairCombination_le_of_ne id hT

/-- A bounded kernel has a uniformly bounded two-replica combination. -/
theorem exists_abs_replicaPairCombination_le {R α : Type*} [Fintype R] [LinearOrder R]
    {U : α → α → ℝ} (hU : ∃ K, ∀ a b, |U a b| ≤ K) :
    ∃ K, ∀ τ : Option (Option R) → α, |replicaPairCombination U τ| ≤ K := by
  obtain ⟨c, hc⟩ := hU
  exact ⟨_, abs_replicaPairCombination_le hc⟩

/-- **Integrability of the pair average in the environment.** A jointly measurable kernel with a
uniform bound `K` and a bounded measurable observable give a pair average of the Gibbs measures
`μ.tilted (E ω)` that is integrable under any finite environment law. The explicit
replica-cardinality bound stays inside this lemma. -/
theorem integrable_replicaPairAverage_tilted_of_bound {Ω R : Type*} [MeasurableSpace Ω]
    [Fintype R] [LinearOrder R] {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → α → α → ℝ} (hU : Measurable fun p : Ω × (α × α) => U p.1 p.2.1 p.2.2) {K : ℝ}
    (hKb : ∀ ω a b, |U ω a b| ≤ K) {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) :
    Integrable (fun ω => replicaPairAverage (μ.tilted (E ω)) F (U ω)) P :=
  integrable_of_measurable_bound (measurable_replicaPairAverage_tilted hE hU hF)
    (M := |C * (2 * (Fintype.card R : ℝ) ^ 2 * K)|) fun ω => by
    rcases eq_zero_or_isProbabilityMeasure (μ.tilted (E ω)) with h0 | hp
    · have : Nonempty (Option (Option R)) := ⟨none⟩
      simp only [replicaPairAverage_eq, h0, pi_const_zero_eq_zero, integral_zero_measure,
        abs_zero]
      positivity
    · exact (abs_replicaPairAverage_le _ F hFb (abs_replicaPairCombination_le (hKb ω))).trans
        (le_abs_self _)

/-- A replica difference of the Gibbs measures `μ.tilted (E ω)` with a bounded jointly measurable
observable is integrable in the environment. -/
theorem integrable_replicaDiff_tilted_of_bound {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {h : Ω → α → ℝ} (hh : Measurable fun p : Ω × α => h p.1 p.2) {H : ℝ}
    (hhb : ∀ ω a, |h ω a| ≤ H) {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) :
    Integrable (fun ω => replicaDiff (μ.tilted (E ω)) F (h ω)) P :=
  integrable_of_measurable_bound (measurable_replicaDiff_tilted hE hh hF)
    (M := |C * ((Fintype.card R : ℝ) * H + (Fintype.card R : ℝ) * H)|) fun ω => by
      rcases eq_zero_or_isProbabilityMeasure (μ.tilted (E ω)) with h0 | hp
      · have : Nonempty (Option R) := ⟨none⟩
        simp only [replicaDiff_eq, h0, pi_const_zero_eq_zero, integral_zero_measure,
          Finset.sum_const_zero, mul_zero, sub_zero, abs_zero]
        positivity
      · exact (abs_replicaDiff_le _ F hF hFb _ hh.of_uncurry_left (hhb ω)).trans (le_abs_self _)

end Bounded

/-- Square integrability of a function of distinct replicas from a one-replica moment. -/
theorem memLp_two_pi_comp_injective_of_poly_bound
    {α E R S : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype R] [Fintype S] (μ : Measure α) [IsProbabilityMeasure μ]
    {ι : R → S} (hι : Function.Injective ι) {X : α → E} (hX : Measurable X)
    {g : (R → E) → ℝ} (hg : Measurable g) {C : ℝ} {m : ℕ}
    (hgb : ∀ x, |g x| ≤ C * ∏ l, (1 + ‖x l‖) ^ m)
    (hm : Integrable (fun a => (1 + ‖X a‖) ^ (2 * m)) μ) :
    MemLp (fun σ : S → α => |g (fun l => X (σ (ι l)))|) 2 (Measure.pi fun _ : S => μ) := by
  have hmeas : Measurable (fun σ : S → α => |g (fun l => X (σ (ι l)))|) :=
    continuous_abs.measurable.comp (hg.comp (Measurable.of_eval fun l =>
      hX.comp (measurable_pi_apply (ι l))))
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hprod : Integrable (fun σ : R → α => C ^ 2 * ∏ l, (1 + ‖X (σ l)‖) ^ (2 * m))
      (Measure.pi fun _ : R => μ) :=
    (Integrable.fintype_prod (f := fun _ : R => fun a => (1 + ‖X a‖) ^ (2 * m))
      (fun _ => hm)).const_mul (C ^ 2)
  have hdom := (measurePreserving_pi_comp_injective μ hι).integrable_comp_of_integrable hprod
  refine hdom.mono' (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hgb (fun l => X (σ (ι l)))) 2).trans_eq ?_
  rw [mul_pow, ← Finset.prod_pow]
  simp only [Function.comp_apply, ← pow_mul, mul_comm m 2]

end MeasureTheory

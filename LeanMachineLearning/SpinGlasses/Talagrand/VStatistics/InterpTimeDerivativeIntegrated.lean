/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivative

/-!
# Section 5.5, free energy: the Grönwall bound averaged over the quenched parameters

Talagrand, *Spin Glasses* Vol. I, Corollary 5.2.3 transported to the interpolating system, after
the average over the quenched parameters `z` (the shared Gaussians of `θ_k`) and `b` (the external
field `b_i = √(1-s) z'_i √r`): see `InterpTimeDerivative` for the fixed-parameter statements.
The parameters range over any finite measure space with measurable maps `z` and `b`; the Gaussian
laws of the free-energy application are an instance.

* `measurable_interpEff`, `measurable_smartPathFieldEnergy_interpEff`, `measurable_extField`: the
  effective energy, the smart-path energy and the external field depend measurably on the
  parameters;
* `integrable_integral_integral_pi_interpEffective`: the quenched spin-only average
  `(z, b) ↦ ν_t^{z,b}(f)` is integrable for every `t` (only `V` measurable is needed: by
  `tilted_smartBase_extSpin` the external field is a spin energy and the replica average of a
  jointly measurable energy is jointly measurable);
* `integral_integral_integral_pi_interpEffective_le_exp_mul`: Grönwall,
  `ν_{t,s}(f) ≤ exp(2 n² (M D²/(N+1) + v)(1 - t)) ν_{1,s}(f)`;
* `integral_integral_integral_pi_interp_pairFieldEnergy_le_exp_mul`: **Corollary 5.2.3** for the
  interpolating system, `ν_{t,s}(f) ≤ e^{4 n²} ν_{1,s}(f)` for the V-statistics energy under
  `D² α³ ≤ 1`, `v ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.InterpTimeNotation

namespace SpinGlasses

/-- The effective field energy of the interpolating system is jointly measurable in the
parameter `z` and the field `S`. -/
theorem measurable_interpEff {M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (q s : ℝ) :
    Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => interpEff[M, V, q, s, p.1] p.2 := by
  change Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => Real.log (∫ ξ : Fin M → ℝ,
    Real.exp (V fun j => Real.sqrt s * p.2 j +
      Real.sqrt (1 - s) * (Real.sqrt q * p.1 j + Real.sqrt (1 - q) * ξ j))
    ∂Measure.pi fun _ : Fin M => gaussianReal 0 1)
  refine Real.measurable_log.comp ?_
  have hm : Measurable fun p : ((Fin M → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ) =>
      Real.exp (V fun j => Real.sqrt s * p.1.2 j +
        Real.sqrt (1 - s) * (Real.sqrt q * p.1.1 j + Real.sqrt (1 - q) * p.2 j)) :=
    Real.measurable_exp.comp (hV.comp (measurable_pi_iff.2 fun j => by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_right
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)).measurable

/-- The smart-path energy of the effective field energy is jointly measurable in the parameter
`z`, the disorder and the configuration. -/
theorem measurable_smartPathFieldEnergy_interpEff {N M : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {z : Ω' → Fin M → ℝ} (hz : Measurable z) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (s q t : ℝ) :
    Measurable fun p : (Ω' × SmartPathDisorder N M) × SmartPathState N M =>
      smartPathFieldEnergy interpEff[M, V, q, s, z p.1.1] t p.1.2 p.2 := by
  have h1 : Measurable fun p : (Ω' × SmartPathDisorder N M) × SmartPathState N M =>
      (z p.1.1, smartPathField t p.1.2 p.2) := by
    -- elaborated before it is unified with the goal, which is much cheaper
    have h := (hz.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_smartPathField_vec (N := N) (M := M) t).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact h
  have hEff := (measurable_interpEff hV q s).comp h1
  simp only [smartPathFieldEnergy_eq]
  refine Measurable.add ?_ hEff
  fun_prop

/-- The external field `∑_i σ_i b_i` of the spin part of a configuration is jointly measurable in
the parameter `b` and the configuration. -/
theorem measurable_extField {N M : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {b : Ω' → Fin (N + 1) → ℝ} (hb : Measurable b) :
    Measurable fun p : Ω' × SmartPathState N M => ∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst (Prod.fst p.2))
        (Prod.snd (Prod.fst p.2)) i : ℤˣ) : ℤ) : ℝ) * b p.1 i :=
  Finset.measurable_sum _ fun i _ =>
    (((measurable_of_countable (fun σ : PerceptronSpin N =>
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ))
      ).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_pi_apply i).comp (hb.comp measurable_fst)))

/-- **Measurability and integrability in the quenched parameters `(z, b)`.** For a measurable
field energy `V` and a spin-only observable, the smart-path average of the interpolating system
with the external spin law is an integrable function of the parameters `(z, b)`, for every finite
law of the parameters. -/
theorem integrable_integral_integral_pi_interpEffective {N M : ℕ} {R : Type*} [Fintype R]
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsFiniteMeasure P]
    {z : Ω' → Fin M → ℝ} (hz : Measurable z) {b : Ω' → Fin (N + 1) → ℝ} (hb : Measurable b)
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (s q t : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) :
    Integrable (fun a => ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b a], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, z a] t ω))
        ∂smartPathDisorder Pold v) P := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hF : Measurable fun x : R → SmartPathState N M => f (fun r => (x r).1) :=
    measurable_spin_only f
  have hEn := measurable_smartPathFieldEnergy_interpEff (N := N) hz hV s q t
  have hE := (measurable_extField (M := M) (hb.comp measurable_fst)).add hEn
  have hint := integrable_integral_pi_tilted_of_norm_le
    (μ := (Measure.count : Measure (PerceptronSpin N)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (ι := R)
    (P := P.prod (smartPathDisorder Pold v))
    (E := fun (p : Ω' × SmartPathDisorder N M) (x : SmartPathState N M) =>
      (∑ i : Fin (N + 1), (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst (Prod.fst x))
        (Prod.snd (Prod.fst x)) i : ℤˣ) : ℤ) : ℝ) * b p.1 i) +
        smartPathFieldEnergy interpEff[M, V, q, s, z p.1] t p.2 x) hE
    (G := fun _ σ => f (fun r => (σ r).1))
    (hF.comp (measurable_pi_iff.2 fun r => (measurable_pi_apply r).comp measurable_snd)
      |>.stronglyMeasurable) (M := C) fun _ σ => by
        rw [Real.norm_eq_abs]; exact hC _
  refine (hint.integral_prod_left (μ := P)).congr (ae_of_all _ fun a => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hslice : Measurable (smartPathFieldEnergy interpEff[M, V, q, s, z a] t ω) := by
    -- elaborated before it is unified with the goal, which is much cheaper
    have h := hEn.comp (measurable_const.prodMk measurable_id :
        Measurable fun x : SmartPathState N M => ((a, ω), x))
    exact h
  simp only [tilted_smartBase_extSpin (b a) hslice]

/-- **Grönwall along the smart path for the interpolating system, averaged over the quenched
parameters `(z, b)`** (Corollary 5.2.3 with the factor `s`, for the average `ν_{t,s}`): for any
finite law `P` of `(z, b)` and `f ≥ 0` spin-only,
`ν_t(f) ≤ exp(2 n² (M D²/(N+1) + v)(1 - t)) ν_1(f)`. -/
theorem integral_integral_integral_pi_interpEffective_le_exp_mul {N M : ℕ} {R : Type*}
    [Fintype R] [LinearOrder R] {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsFiniteMeasure P] {z : Ω' → Fin M → ℝ} (hz : Measurable z) {b : Ω' → Fin (N + 1) → ℝ}
    (hb : Measurable b) {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q : ℝ)
    (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ a, ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b a], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, z a] t ω))
        ∂smartPathDisorder Pold v ∂P ≤
      Real.exp (2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * (1 - t)) *
        ∫ a, ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
          ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b a], M]).tilted
            (smartPathFieldEnergy interpEff[M, V, q, s, z a] 1 ω))
          ∂smartPathDisorder Pold v ∂P := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => integral_nonneg fun _ => hf0 _)
    ((integrable_integral_integral_pi_interpEffective hz hb hV.measurable s q 1 v f).const_mul _)
    (ae_of_all _ fun a => integral_integral_pi_interpEffective_le_exp_mul hV hs q (z a) (b a) v f
      hf0 ht)

/-- **Corollary 5.2.3 for the interpolating system** (the free-energy form of (5.19)): for the
V-statistics energy with `c = 1/(N+1)`, `D² α³ ≤ 1` (`α = M/(N+1)`), `s ≤ 1` and `v ≤ 1`
(the variance of `y` is `v = s r`), every spin-only `f ≥ 0` of `n` replicas satisfies
`ν_{t,s}(f) ≤ e^{4 n²} ν_{1,s}(f)` for `t ∈ [0, 1]`, the averages being over the quenched
parameters `(z, b)` of any finite law `P`. -/
theorem integral_integral_integral_pi_interp_pairFieldEnergy_le_exp_mul {N M : ℕ} {R : Type*}
    [Fintype R] [LinearOrder R] {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsFiniteMeasure P] {z : Ω' → Fin M → ℝ} (hz : Measurable z) {b : Ω' → Fin (N + 1) → ℝ}
    (hb : Measurable b) {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    (hα : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1) {s : ℝ} (hs : s ≤ 1) (q : ℝ) {v : ℝ≥0}
    (hv : (v : ℝ) ≤ 1) {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ a, ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b a], M]).tilted
          (smartPathFieldEnergy
            interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z a] t ω))
        ∂smartPathDisorder Pold v ∂P ≤
      Real.exp (4 * (Fintype.card R : ℝ) ^ 2) *
        ∫ a, ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
          ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b a], M]).tilted
            (smartPathFieldEnergy
              interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z a] 1 ω))
          ∂smartPathDisorder Pold v ∂P := by
  refine (integral_integral_integral_pi_interpEffective_le_exp_mul hz hb
    (hu.toField (1 / ((N : ℝ) + 1))) hs q v f hf0 ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (gronwall_exponent_pairFieldEnergy_le _ hα hv ht)) ?_)
  exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => hf0 _

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavitySecondDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapSharpRate

/-!
# The Shcherbina--Tirozzi model: a product of last spins against a centered overlap

Along the cavity path at the replica-symmetric parameters, the average of a product of last spins
times a centered overlap is of order `1/(N+1)`. This is the quantity
`ν_t (ε₁ ... ε_k (R_{a,b} - m_{a,b}))` needed for the derivative at zero in Theorem 3.2.14 of
Talagrand, *Spin Glasses*, Vol. I. The book treats a product of two last spins through the
symmetry between sites. For more last spins that symmetry does not produce overlaps, and the
proof here uses instead that at time zero the last spins are independent of the other spins.

## Main declarations

* `SpinGlasses.exists_integral_shcherbinaTirozziCavity_prod_last_sq_le`: uniform second moment of
  a product of last spins along the cavity path.
* `SpinGlasses.integral_integral_pi_shcherbinaTirozziCavity_zero_mul`: at time zero a function of
  the last spins and a function of the other spins are uncorrelated.
* `SpinGlasses.exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_le`: the
  rate `1/(N+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal RealInnerProductSpace

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The disorder `(y, g, g₀)` of the cavity system. -/
local notation "Dis[" N ", " M "]" => ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))

/-- The law of the cavity disorder, with `y ~ 𝒩(0, r)`. -/
local notation "cavLaw[" N ", " M ", " r "]" =>
  Measure.prod (gaussianReal 0 r)
    (Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

local notation "AuxDis[" N ", " M "]" =>
  (ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ

local notation "auxLaw[" N ", " M ", " r "]" =>
  Measure.prod
    (Measure.prod (gaussianReal 0 r)
      (Measure.prod
        (Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
    (gaussianReal 0 1)

local notation "cfield[" N ", " t ", " g ", " k ", " σ "]" =>
  (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k (Fin.castSucc i) * σ (Fin.castSucc i)) +
    Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))

/-- The second moment of a product of last spins, read on any replicas with repetitions, is
uniformly bounded along the cavity path with `M + 1` constraints. -/
theorem exists_integral_shcherbinaTirozziCavity_prod_last_sq_le
    (I : Type*) [Fintype I] (κ₀ h₀ D R : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J]
      (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a : I → J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → rBar ≤ r → (r : ℝ) ≤ R →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) →
      (∫ d, ∫ σ : J → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : J => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 x)
        ∂cavLaw[N, M + 1, r]) ≤ K := by
  obtain ⟨K, hK, haux⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le I κ₀ h₀ D R hκ₀
  refine ⟨K, hK, ?_⟩
  intro J _ N M κ h t rBar r u D₂ a hκ hh ht hrr hrR hM hconc hu0 hu1 hu2 hDu hD₂
  have hbound := (haux N M κ h t 1 0 0 rBar r u D₂ a hκ hh ht ⟨zero_le_one, le_rfl⟩ hrr hrR hM
    hconc hu0 hu1 hu2 hDu hD₂).2.2
  have hone := integral_pi_shcherbinaTirozziAuxCavity_one (R := J) (N := N) (M := M) κ h r rBar t
    0 0 u (fun σ => (∏ z, σ (a z) (Fin.last N)) ^ 2)
  exact hone.symm.trans_le hbound

/-- The squared product of two last spins, a family of last spins and a centered overlap has
mean of order `1/(N+1)` along the auxiliary path at the physical centers. -/
private theorem exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le
    (J I : Type*) [Fintype J] [Fintype I] (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (a : I → J) (i j o₁ o₂ : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      ∀ m : ℝ, |m| ≤ Q →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar 1 d.1 u d.2.1 d.2.2 x)
        ∂cavLaw[N, M + 1, r]) = m →
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 u
          (fun k => w.1.2.1 k.castSucc) w.1.2.2 σ
      let S (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
        Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G (w : AuxDis[N, M]) :=
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S w p)
      let F (σ : J → ℝ^(N + 1) × ℝ) :=
        ((∏ z, (σ (a z)).1 (Fin.last N)) *
            ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N))) *
          (((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - m)
      Integrable (fun w => ∫ σ, F σ ^ 2 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] ∧
        (∫ w, ∫ σ, F σ ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
          K / ((N : ℝ) + 1) := by
  obtain ⟨K₄, hK₄, hprod⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le ((I ⊕ Fin 2) × Fin 2)
      κ₀ h₀ D R hκ₀
  obtain ⟨K₂, hK₂, hover⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff Q hκ₀
  refine ⟨Real.sqrt K₄ * Real.sqrt K₂, mul_pos (Real.sqrt_pos.2 hK₄) (Real.sqrt_pos.2 hK₂), ?_⟩
  intro N M κ h t v q ρ rBar r u a i j o₁ o₂ hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN hconc
    hu0 hu1 hu2 hD hD₂ huD m hm hmean E_old S G F
  let lab : I ⊕ Fin 2 → J := Sum.elim a ![o₁, o₂]
  let P (σ : J → ℝ^(N + 1) × ℝ) := ∏ z, (σ (lab z)).1 (Fin.last N)
  let X (σ : J → ℝ^(N + 1) × ℝ) := ((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - m
  have hP (σ : J → ℝ^(N + 1) × ℝ) : P σ = (∏ z, (σ (a z)).1 (Fin.last N)) *
      ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N)) := by
    simp only [P, lab, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hF (σ : J → ℝ^(N + 1) × ℝ) : F σ = P σ * X σ := by rw [hP]
  have hsq (σ : J → ℝ^(N + 1) × ℝ) :
      (∏ z : (I ⊕ Fin 2) × Fin 2, (σ (lab z.1)).1 (Fin.last N)) = P σ ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, ← sq, P, Finset.prod_pow]
  obtain ⟨hPLp, hPi, hPb⟩ := hprod (J := J) N M κ h t v q ρ rBar r u D (fun z => lab z.1)
    hκ hh ht hv hrr hrR (Nat.le_succ M |>.trans hM) hconc hu0 hu1 hu2 hD hD₂
  simp only [hsq] at hPLp hPi hPb
  obtain ⟨hXLp, hXi, hXb⟩ := hover N M κ h t v q ρ rBar r u i j hκ hh ht hv hq0 hqρ hρQ hrr
    hrR hdiff hM hN hconc hu0 hu1 hu2 hD hD₂ huD (by rw [hmean]; exact hm)
  simp only [hmean] at hXLp hXi hXb
  change (∀ w, MemLp X 4 (Measure.pi fun _ : J => G w)) at hXLp
  change Integrable (fun w => ∫ σ, X σ ^ 4 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] at hXi
  change (∫ w, ∫ σ, X σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
    K₂ / ((N : ℝ) + 1) ^ 2 at hXb
  change (∀ w, MemLp (fun σ => P σ ^ 2) 2 (Measure.pi fun _ : J => G w)) at hPLp
  change Integrable (fun w => ∫ σ, (P σ ^ 2) ^ 2 ∂(Measure.pi fun _ : J => G w))
    auxLaw[N, M, r] at hPi
  change (∫ w, ∫ σ, (P σ ^ 2) ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤ K₄ at hPb
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hXLp2 (w : AuxDis[N, M]) :
      MemLp (fun σ => X σ ^ 2) 2 (Measure.pi fun _ : J => G w) := by
    refine (memLp_two_iff_integrable_sq ((hXLp w).aestronglyMeasurable.pow 2)).2 ?_
    change Integrable (fun σ => (X σ ^ 2) ^ 2) (Measure.pi fun _ : J => G w)
    simpa only [← pow_mul, Nat.reduceMul, Real.norm_eq_abs, (show Even 4 by decide).pow_abs]
      using (hXLp w).integrable_norm_pow (by norm_num)
  have hcoord (k : J) : Measurable (fun σ : J → ℝ^(N + 1) × ℝ => (σ k).1) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hPm : Measurable P := Finset.measurable_prod _ fun z _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).comp
      (hcoord (lab z))
  have hXm : Measurable X :=
    (((hcoord i).inner (hcoord j)).const_mul _).sub_const _
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have h4 (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have h := abs_integral_integral_mul_le_of_integral_sq_le
    (U := fun _ σ => P σ ^ 2) (V := fun _ σ => X σ ^ 2) hPLp hXLp2
    (hstate.2.2 _ ((hPm.pow_const 2).mul (hXm.pow_const 2))).aestronglyMeasurable
    hPi (by simpa only [h4] using hXi) (Real.sqrt_nonneg K₄)
    (Real.sqrt_nonneg (K₂ / ((N : ℝ) + 1) ^ 2))
    (hPb.trans_eq (Real.sq_sqrt hK₄.le).symm)
    (by simpa only [h4, Real.sq_sqrt (by positivity : 0 ≤ K₂ / ((N : ℝ) + 1) ^ 2)] using hXb)
  have hFsq (σ : J → ℝ^(N + 1) × ℝ) : F σ ^ 2 = P σ ^ 2 * X σ ^ 2 := by rw [hF, mul_pow]
  simp only [hFsq]
  refine ⟨h.1, (le_abs_self _).trans (h.2.trans_eq ?_)⟩
  rw [Real.sqrt_div hK₂.le, Real.sqrt_sq hn.le, mul_div_assoc]

/-- Split a spin configuration into the last spin and the others. -/
private theorem exists_measurableEquiv_last_spin (N : ℕ) :
    ∃ e : ℝ^(N + 1) ≃ᵐ ℝ × (Fin N → ℝ), MeasurePreserving e volume (volume.prod volume) ∧
      (∀ x, (e x).1 = x (Fin.last N)) ∧ ∀ x, (e x).2 = fun i => x i.castSucc := by
  refine ⟨(MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N)),
    (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).comp
      (PiLp.volume_preserving_ofLp (Fin (N + 1))), fun x => rfl, fun x => funext fun i => ?_⟩
  change x ((Fin.last N).succAbove i) = x i.castSucc
  rw [Fin.succAbove_last]

/-- The disorder splits into the part felt by the last spin and the part felt by the others. -/
private theorem measurePreserving_cavity_disorder_split (N M : ℕ) (r : ℝ≥0) :
    MeasurePreserving
      (fun d : Dis[N, M] =>
        ((d.1, d.2.2 (Fin.last N)),
          (fun k (i : Fin N) => d.2.1 k i.castSucc, fun i : Fin N => d.2.2 i.castSucc)))
      cavLaw[N, M, r]
      (((gaussianReal 0 r).prod (gaussianReal 0 1)).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1))) := by
  have h0 := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => gaussianReal 0 1)
    (Fin.last N)
  have hrow := measurePreserving_snd.comp h0
  have hg := measurePreserving_pi
    (fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) fun _ => hrow
  have h := measurePreserving_prodProd_split (μ := gaussianReal 0 r) hg h0
  have hc (a : Fin (N + 1) → ℝ) :
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N) a).2 =
        fun i => a i.castSucc := funext fun i => by
    change a ((Fin.last N).succAbove i) = a i.castSucc
    rw [Fin.succAbove_last]
  have hfun : (fun d : Dis[N, M] => ((d.1, d.2.2 (Fin.last N)),
        (fun k (i : Fin N) => d.2.1 k i.castSucc, fun i : Fin N => d.2.2 i.castSucc))) =
      fun d => ((d.1, (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N) d.2.2).1),
        (fun k => (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N) (d.2.1 k)).2,
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last N) d.2.2).2)) := by
    funext d
    simp only [hc]
    rfl
  rw [hfun]
  exact h

/-- The energy of the spins other than the last one at time zero is jointly measurable. -/
private theorem measurable_cavity_zero_rest {N M : ℕ} (κ h : ℝ) {u : ℝ → ℝ}
    (hu : Measurable u) :
    Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) =>
      (∑ k, u ((Real.sqrt (N + 1))⁻¹ * ∑ i, p.1.1 k i * p.2 i)) - κ * (∑ i, p.2 i ^ 2) +
        h * ∑ i, p.1.2 i * p.2 i := by
  have hz (k : Fin M) (i : Fin N) :
      Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) => p.1.1 k i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst.fst)
  have hv (i : Fin N) :
      Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hg (i : Fin N) :
      Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) => p.1.2 i :=
    (measurable_pi_apply i).comp measurable_fst.snd
  exact ((Finset.measurable_sum _ fun k _ => hu.comp
    ((Finset.measurable_sum _ fun i _ => (hz k i).mul (hv i)).const_mul _)).sub
    ((Finset.measurable_sum _ fun i _ => (hv i).pow_const 2).const_mul _)).add
    ((Finset.measurable_sum _ fun i _ => (hg i).mul (hv i)).const_mul _)

/-- **The decoupled endpoint for several replicas.** At time zero, the average of a function of
the last spins times a function of the other spins is the product of the two averages. -/
theorem integral_integral_pi_shcherbinaTirozziCavity_zero_mul
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {u : ℝ → ℝ}
    (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) {I : Type*} [Fintype I]
    {F : (I → ℝ) → ℝ} (hF : Measurable F) {G : (I → Fin N → ℝ) → ℝ} (hG : Measurable G) :
    let P := cavLaw[N, M, r]
    let Gc (d : Dis[N, M]) := Measure.pi fun _ : I =>
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar 0 d.1 u d.2.1 d.2.2 x
    (∫ d, ∫ σ, F (fun i => σ i (Fin.last N)) * G (fun i k => σ i k.castSucc) ∂(Gc d) ∂P) =
      (∫ d, ∫ σ, F (fun i => σ i (Fin.last N)) ∂(Gc d) ∂P) *
        ∫ d, ∫ σ, G (fun i k => σ i k.castSucc) ∂(Gc d) ∂P := by
  intro P Gc
  obtain ⟨e, he, he1, he2⟩ := exists_measurableEquiv_last_spin N
  let E (d : Dis[N, M]) (x : ℝ^(N + 1)) :=
    -shcherbinaTirozziCavityHamiltonian κ h r rBar 0 d.1 u d.2.1 d.2.2 x
  let E₁ (z : ℝ × ℝ) (x : ℝ) := (h * z.2 + z.1) * x - (2 * κ + r - rBar) * x ^ 2 / 2
  let E₂ (z : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) (v : Fin N → ℝ) :=
    (∑ k, u ((Real.sqrt (N + 1))⁻¹ * ∑ i, z.1 k i * v i)) - κ * (∑ i, v i ^ 2) +
      h * ∑ i, z.2 i * v i
  have hE (d : Dis[N, M]) (x : ℝ^(N + 1)) :
      E d x = E₁ (d.1, d.2.2 (Fin.last N)) (e x).1 +
        E₂ (fun k i => d.2.1 k i.castSucc, fun i => d.2.2 i.castSucc) (e x).2 := by
    rw [he1, he2]
    exact (neg_shcherbinaTirozziCavityHamiltonian_zero κ h r rBar d.1 u d.2.1 d.2.2 x).trans
      (add_comm _ _)
  have hE₁m : Measurable fun p : (ℝ × ℝ) × ℝ => E₁ p.1 p.2 := by
    dsimp only [E₁]
    fun_prop
  have hE₂m : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) =>
      E₂ p.1 p.2 := measurable_cavity_zero_rest κ h hu
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure ((volume : Measure (ℝ^(N + 1))).tilted
      (E d)) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ hrr zero_le_one hu hu0 d.2.1 d.2.2
  have hGc (d : Dis[N, M]) : Gc d =
      Measure.pi fun _ : I => (volume : Measure (ℝ^(N + 1))).tilted (E d) := rfl
  simp only [hGc]
  clear_value E E₁ E₂
  have hfactor (F' : (I → ℝ) → ℝ) (hF' : Measurable F') (G' : (I → Fin N → ℝ) → ℝ)
      (hG' : Measurable G') :
      (∫ d, ∫ σ : I → ℝ^(N + 1), F' (fun i => σ i (Fin.last N)) *
          G' (fun i k => σ i k.castSucc)
          ∂(Measure.pi fun _ : I => (volume : Measure (ℝ^(N + 1))).tilted (E d)) ∂P) =
        (∫ z, ∫ b, F' b ∂(Measure.pi fun _ : I => volume.tilted (E₁ z))
          ∂((gaussianReal 0 r).prod (gaussianReal 0 1))) *
        ∫ z, ∫ c, G' c ∂(Measure.pi fun _ : I => volume.tilted (E₂ z))
          ∂((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
    have h := integral_integral_pi_tilted_eq_mul_of_measurePreserving P _ _
      (measurePreserving_cavity_disorder_split N M r) volume volume volume e he
      E E₁ E₂ hE F' G'
      (measurable_integral_pi_tilted (ι := I) (μ := volume) hE₁m
        (hF'.comp measurable_snd)).aestronglyMeasurable
      (measurable_integral_pi_tilted (ι := I) (μ := volume) hE₂m
        (hG'.comp measurable_snd)).aestronglyMeasurable
    simpa only [he1, he2] using h
  have hFG := hfactor F hF G hG
  have hF1 := hfactor F hF (fun _ => 1) measurable_const
  have h1G := hfactor (fun _ => 1) measurable_const G hG
  have h11 := hfactor (fun _ => 1) measurable_const (fun _ => 1) measurable_const
  simp only [mul_one, one_mul] at hF1 h1G h11
  have hone : (∫ d, ∫ _σ : I → ℝ^(N + 1), (1 : ℝ)
      ∂(Measure.pi fun _ : I => (volume : Measure (ℝ^(N + 1))).tilted (E d)) ∂P) = 1 := by
    have (d : Dis[N, M]) := hprob d
    simp only [integral_const, probReal_univ, one_smul]
  rw [hone] at h11
  rw [hFG, hF1, h1G]
  conv_lhs => rw [← mul_one (_ * _), h11]
  ring

/-- **A product of last spins against a centered overlap.** Along the cavity path with `M + 1`
constraints at the replica-symmetric parameters, `ν_t (ε_{a 1} ... ε_{a k} (R_{i,j} - m_{i,j}))`
is of order `1/(N+1)`, uniformly in `t`. Here `m_{i,j}` is `ρ` on the diagonal and `q` off it. -/
theorem exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_le
    (R I : Type) [Fintype R] [Fintype I] (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (a : I → R) (i j : R)
      [Decidable (i = j)],
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ k < 4, Differentiable ℝ (iteratedDeriv k u)) →
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let G (d : Dis[N, M + 1]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t d.1 u d.2.1 d.2.2 x
      |∫ d, ∫ σ : R → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) *
          (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q)
          ∂(Measure.pi fun _ : R => G d) ∂cavLaw[N, M + 1, r.toNNReal]| ≤
        K / ((N : ℝ) + 1) := by
  classical
  let _ : LinearOrder R := LinearOrder.lift' _ (Fintype.equivFin R).injective
  obtain ⟨Q, hQ0, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  set B_r : ℝ := 10 * D ^ 2 with hB_r
  set B_diff : ℝ := 10 * (2 * D ^ 2 + D) with hB_diff
  obtain ⟨K_d, hK_d, hderiv⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le (R_rep := R)
      κ₀ h₀ D Q B_r B_diff hκ₀
  obtain ⟨K_one, hK_one, haux₁⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le (Option R) I
      κ₀ h₀ D Q B_r B_diff hκ₀
  obtain ⟨K_two, hK_two, haux₂⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le (Option (Option R)) I
      κ₀ h₀ D Q B_r B_diff hκ₀
  obtain ⟨K_c, hK_c, hconc⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le κ₀ h₀ D B_r B_diff hκ₀
  obtain ⟨K_r, hK_r, hrate⟩ :=
    exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_rsParameters κ₀ h₀ D hκ₀
  obtain ⟨K_P, hK_P, hmomP⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le I κ₀ h₀ D B_r hκ₀
  obtain ⟨K_ee, hK_ee, hmom_ee⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le (Fin 2) κ₀ h₀ D B_r hκ₀
  obtain ⟨K_Pee, hK_Pee, hmomPee⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le (I ⊕ Fin 2) κ₀ h₀ D B_r hκ₀
  set K_a : ℝ := max K_one K_two with hK_a
  have hK_a0 : 0 < K_a := lt_max_of_lt_left hK_one
  set E : ℝ := 2 * Real.sqrt K_c + 1 with hE
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  set K : ℝ := Real.sqrt K_P * (K_r + Real.sqrt K_ee) + Real.sqrt K_Pee +
    K_d * Real.sqrt K_a * E + 1 with hK_def
  have hK0 : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK0, fun N M κ h t u a i j _ hκ hh ht hM hN hconcu hu0 huD hud huDk => ?_⟩
  intro P_full G_full ρ q r rBar G
  have hκpos := hκ₀.trans_le hκ
  set n : ℝ := (N : ℝ) + 1 with hn_def
  have hn : 0 < n := by dsimp only [n]; positivity
  have hn1 : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hu3 : Differentiable ℝ (deriv (deriv u)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hud 2 (by omega)
  have hu4 : Differentiable ℝ (deriv (deriv (deriv u))) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hud 3 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huDk 1 le_rfl (by omega)
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 2 (by omega) (by omega)
  have hD3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 3 (by omega) (by omega)
  have hD4 : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 4 (by omega) le_rfl
  have hum : Measurable u := hu1.continuous.measurable
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD
  have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := Nat.cast_add_one M
  have hp := hphys N (M + 1) κ h D u hκ hh hM hconcu hu0 hgrow hu1 hu2 hD1 hD2
  rw [hcast] at hp
  obtain ⟨hq0, hqρ, hρQ, hr0, hrR, hrr, hdiff⟩ :
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ 0 ≤ r ∧ r ≤ B_r ∧ rBar ≤ r ∧ r - rBar ≤ B_diff := hp
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rwa [hr_coe]
  have hrR' : (r.toNNReal : ℝ) ≤ B_r := by rwa [hr_coe]
  have hdiff' : (r.toNNReal : ℝ) - rBar ≤ B_diff := by rwa [hr_coe]
  set m : ℝ := if i = j then ρ else q with hm_def
  have hm : |m| ≤ Q := by
    dsimp only [m]
    split
    · rw [abs_of_nonneg (hq0.trans hqρ)]
      exact hρQ
    · rw [abs_of_nonneg hq0]
      exact hqρ.trans hρQ
  let law := cavLaw[N, M + 1, r.toNNReal]
  let Gc (s : ℝ) (d : Dis[N, M + 1]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
    -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 u d.2.1 d.2.2 x
  -- the time one means of the overlaps are the physical ones
  have hmean {J : Type} [Fintype J] (k l : J) [Decidable (k = l)] :
      (∫ d, ∫ σ : J → ℝ^(N + 1), n⁻¹ * ⟪σ k, σ l⟫ ∂(Measure.pi fun _ : J => Gc 1 d) ∂law) =
        if k = l then ρ else q :=
    integral_integral_pi_overlap_shcherbinaTirozziCavity_one (N := N) (M := M + 1) (h := h)
      (r := (r.toNNReal : ℝ)) (rBar := rBar) hκpos hum hu0 k l P_full (gaussianReal 0 r.toNNReal)
  have hlast_m : Measurable fun x : ℝ^(N + 1) => x (Fin.last N) := by
    fun_prop
  -- the observable and its growth
  let Pa (σ : R → ℝ^(N + 1)) := ∏ z, σ (a z) (Fin.last N)
  let X (σ : R → ℝ^(N + 1)) := n⁻¹ * ⟪σ i, σ j⟫ - m
  let F (σ : R → ℝ^(N + 1)) := Pa σ * X σ
  have hPam : Measurable Pa := Finset.measurable_prod _ fun z _ =>
    hlast_m.comp (measurable_pi_apply (a z))
  have hPab (σ : R → ℝ^(N + 1)) : |Pa σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I :=
    abs_prod_last_le_prod_one_add_norm_pow σ a
  have hXm : Measurable X :=
    (((measurable_pi_apply i).inner (measurable_pi_apply j)).const_mul _).sub_const _
  have hXb (σ : R → ℝ^(N + 1)) : |X σ| ≤ (1 + |m|) * ∏ k, (1 + ‖σ k‖) ^ 2 := by
    have hk (k : R) : |‖σ k‖| ≤ 1 * ∏ l, (1 + ‖σ l‖) ^ 1 := by
      rw [abs_norm, one_mul]
      exact (show ‖σ k‖ ≤ (1 + ‖σ k‖) ^ 1 by simp).trans (one_add_norm_pow_le_prod σ 1 k)
    have h2 := abs_mul_le_mul_prod_one_add_norm_pow (hk i) (hk j)
    rw [one_mul, one_mul, abs_mul, abs_norm, abs_norm] at h2
    have h1 : 1 ≤ ∏ k, (1 + ‖σ k‖) ^ 2 :=
      Finset.one_le_prod₀ fun k _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have hinner : |n⁻¹ * ⟪σ i, σ j⟫| ≤ ∏ k, (1 + ‖σ k‖) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hn1)).trans
        ((abs_real_inner_le_norm _ _).trans h2)
    refine (abs_sub _ _).trans ((add_le_add hinner
      (le_mul_of_one_le_right (abs_nonneg m) h1)).trans_eq ?_)
    ring
  have hFm : Measurable F := hPam.mul hXm
  have hFb (σ : R → ℝ^(N + 1)) :
      |F σ| ≤ 1 * (1 + |m|) * ∏ k, (1 + ‖σ k‖) ^ (Fintype.card I + 2) :=
    abs_mul_le_mul_prod_one_add_norm_pow (hPab σ) (hXb σ)
  let φ (s : ℝ) := ∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => Gc s d) ∂law
  -- the derivative along the cavity path
  have hErr (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (∫ d, ∫ p : Fin 2 → ℝ^(N + 1), (n⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Gc s d) ∂law) +
        Real.sqrt (∫ d, ∫ x : ℝ^(N + 1), (n⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(Gc s d) ∂law) +
        n⁻¹ ≤ E / Real.sqrt n := by
    have hmom {J : Type} [Fintype J] (k l : J) [Decidable (k = l)] :
        (∫ d, ∫ σ : J → ℝ^(N + 1), (n⁻¹ * ⟪σ k, σ l⟫ - if k = l then ρ else q) ^ 2
          ∂(Measure.pi fun _ : J => Gc s d) ∂law) ≤ K_c / n := by
      have h' := (hconc (J := J) k l N (M + 1) 1 κ h s rBar r.toNNReal u hκ hh hs hrr' hrR'
        hdiff' hM (by omega) hconcu hu0 huD hu1 hu2 hD1 hD2).2
      simp only [mul_one, Nat.cast_one, pow_one] at h'
      have hc := hmean k l
      change (∫ d, ∫ σ : J → ℝ^(N + 1), (n⁻¹ * ⟪σ k, σ l⟫ -
        ∫ d', ∫ τ : J → ℝ^(N + 1), n⁻¹ * ⟪τ k, τ l⟫ ∂(Measure.pi fun _ : J => Gc 1 d') ∂law) ^ 2
          ∂(Measure.pi fun _ : J => Gc s d) ∂law) ≤ K_c / n at h'
      rwa [hc] at h'
    have hoff := hmom (J := Fin 2) 0 1
    rw [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)] at hoff
    have hdiag := hmom (J := Fin 1) 0 0
    rw [ite_eq_left rfl] at hdiag
    have hone : (∫ d, ∫ x : ℝ^(N + 1), (n⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(Gc s d) ∂law) =
        ∫ d, ∫ σ : Fin 1 → ℝ^(N + 1), (n⁻¹ * ⟪σ 0, σ 0⟫ - ρ) ^ 2
          ∂(Measure.pi fun _ : Fin 1 => Gc s d) ∂law := by
      refine integral_congr_ae (ae_of_all _ fun d => ?_)
      have : IsProbabilityMeasure (Gc s d) :=
        isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκpos hrr' hs.2 hum hu0 d.2.1 d.2.2
      simp only [real_inner_self_eq_norm_sq]
      exact (integral_pi_eval (Gc s d) (0 : Fin 1)
        (fun x : ℝ^(N + 1) => (n⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2)
        (((measurable_norm.pow_const 2).const_mul _).sub_const _
          |>.pow_const 2).aestronglyMeasurable).symm
    have h3 : n⁻¹ ≤ 1 / Real.sqrt n := by
      rw [one_div]
      exact inv_anti₀ (Real.sqrt_pos.2 hn)
        (Real.sqrt_le_iff.2 ⟨hn.le, by nlinarith⟩)
    rw [hone]
    refine (add_le_add (add_le_add (Real.sqrt_le_sqrt hoff) (Real.sqrt_le_sqrt hdiag))
      h3).trans_eq ?_
    rw [Real.sqrt_div hK_c.le]
    dsimp only [E]
    ring
  have hder (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ d, HasDerivAt φ d s ∧ |d| ≤ K_d * Real.sqrt K_a * E / n := by
    set A : ℝ := Real.sqrt (K_a / n) with hA
    have hA2 : A ^ 2 = K_a / n := Real.sq_sqrt (div_nonneg hK_a0.le hn.le)
    have h1 := hderiv N M κ h s q ρ u (f := F) (A := A) hκ hh hs.1 hs.2 hq0 hqρ hρQ
      (by omega) hconcu hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD hFm hFb (Real.sqrt_nonneg _)
    have h2 := h1 hrR hdiff
    obtain ⟨d, hd, hdb⟩ := h2 (fun o v hv => by
        have h' := haux₁ N M κ h s v q ρ rBar r.toNNReal u (fun z => some (a z)) (some i)
          (some j) o o hκ hh (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hv) hq0 hqρ hρQ hrr'
          hrR' hdiff' hM hN hconcu hu0 hu1 hu2 hD1 hD2 huD m hm
          (by
            have hc := hmean (J := Option R) (some i) (some j)
            simpa only [Option.some.injEq] using hc)
        have heq (σ : Option R → ℝ^(N + 1) × ℝ) :
            (F (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2 =
            (((∏ z, (σ (some (a z))).1 (Fin.last N)) *
                ((σ o).1 (Fin.last N) * (σ o).1 (Fin.last N))) *
              (n⁻¹ * ⟪(σ (some i)).1, (σ (some j)).1⟫ - m)) ^ 2 := by
          dsimp only [F, Pa, X]
          ring
        simp only [heq, hA2]
        exact ⟨h'.1, h'.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)⟩)
      (fun b c v hv => by
        have h' := haux₂ N M κ h s v q ρ rBar r.toNNReal u (fun z => some (some (a z)))
          (some (some i)) (some (some j)) b c hκ hh (Ioo_subset_Icc_self hs)
          (Ioo_subset_Icc_self hv) hq0 hqρ hρQ hrr' hrR' hdiff' hM hN hconcu hu0 hu1 hu2 hD1
          hD2 huD m hm
          (by
            have hc := hmean (J := Option (Option R)) (some (some i)) (some (some j))
            simpa only [Option.some.injEq] using hc)
        have heq (σ : Option (Option R) → ℝ^(N + 1) × ℝ) :
            (F (fun l => (σ (some (some l))).1) *
                ((σ b).1 (Fin.last N) * (σ c).1 (Fin.last N))) ^ 2 =
            (((∏ z, (σ (some (some (a z)))).1 (Fin.last N)) *
                ((σ b).1 (Fin.last N) * (σ c).1 (Fin.last N))) *
              (n⁻¹ * ⟪(σ (some (some i))).1, (σ (some (some j))).1⟫ - m)) ^ 2 := by
          dsimp only [F, Pa, X]
          ring
        simp only [heq, hA2]
        exact ⟨h'.1, h'.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn.le)⟩)
    refine ⟨d, hd, hdb.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (hErr s (Ioo_subset_Icc_self hs))
      (mul_nonneg hK_d.le (Real.sqrt_nonneg _))).trans_eq ?_
    have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
    rw [Real.sqrt_div hK_a0.le]
    calc _ = K_d * Real.sqrt K_a * E / (Real.sqrt n * Real.sqrt n) := by ring
      _ = _ := by rw [hs2]
  -- the value at time zero
  have hzero : |φ 0| ≤ (Real.sqrt K_P * (K_r + Real.sqrt K_ee) + Real.sqrt K_Pee) / n := by
    have hprob (d : Dis[N, M + 1]) : IsProbabilityMeasure (Gc 0 d) :=
      isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκpos hrr' zero_le_one hum hu0
        d.2.1 d.2.2
    have hint (Φ : (R → ℝ^(N + 1)) → ℝ) (hΦ : Measurable Φ) {C : ℝ} {k : ℕ}
        (hΦb : ∀ σ, |Φ σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ k) :
        (∀ d, Integrable Φ (Measure.pi fun _ : R => Gc 0 d)) ∧
          Integrable (fun d => ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Gc 0 d)) law := by
      refine ⟨fun d => ?_, integrable_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1)
        (R := R) (h := h) hκpos r.toNNReal hrr' (t := 0) ⟨le_rfl, zero_le_one⟩ hu0 hu1 hD1
        (f := fun _ => Φ) (fun _ σ => hΦb σ) (hΦ.comp measurable_snd)⟩
      exact integrable_pi_tilted_of_confining (μ := volume) hκpos
        (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r.toNNReal rBar 0 d.1 hum
          d.2.1 d.2.2).neg.aestronglyMeasurable
        (A := 0) (B := |h| * (∑ i, |d.2.2 i|) + |d.1|) (fun x => by
          rw [zero_add]
          exact neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr' le_rfl zero_le_one hu0
            d.2.1 d.2.2 x)
        hΦ.aestronglyMeasurable (fun σ => (Real.norm_eq_abs _).trans_le (hΦb σ))
    -- Cauchy--Schwarz against the constant one
    have hCS (Φ : (R → ℝ^(N + 1)) → ℝ) (hΦ : Measurable Φ) {C : ℝ} {k : ℕ}
        (hΦb : ∀ σ, |Φ σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ k) {B : ℝ} (hB : 0 ≤ B)
        (hsq : (∫ d, ∫ σ, Φ σ ^ 2 ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) ≤ B) :
        |∫ d, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law| ≤ Real.sqrt B := by
      have hsqb (σ : R → ℝ^(N + 1)) :
          |Φ σ ^ 2| ≤ C * C * ∏ l, (1 + ‖σ l‖) ^ (k + k) := by
        rw [sq]
        exact abs_mul_le_mul_prod_one_add_norm_pow (hΦb σ) (hΦb σ)
      have h2 := hint (fun σ => Φ σ ^ 2) (hΦ.pow_const 2) hsqb
      have h1 := hint (fun _ => (1 : ℝ)) measurable_const (C := 1) (k := 0) (fun σ => by simp)
      have hLp (d) : MemLp Φ 2 (Measure.pi fun _ : R => Gc 0 d) :=
        (memLp_two_iff_integrable_sq hΦ.aestronglyMeasurable).2 (h2.1 d)
      have h := abs_integral_integral_mul_le_of_integral_sq_le (P := law)
        (U := fun _ σ => Φ σ) (V := fun _ _ => (1 : ℝ))
        (μ := fun d => Measure.pi fun _ : R => Gc 0 d) hLp (fun _ => memLp_const _)
        (by simpa only [mul_one] using (hint Φ hΦ hΦb).2.aestronglyMeasurable) h2.2
        (by simpa only [one_pow] using h1.2) (Real.sqrt_nonneg B) zero_le_one
        (hsq.trans_eq (Real.sq_sqrt hB).symm)
        (by simp only [one_pow, integral_const, probReal_univ, one_smul, le_refl])
      simpa only [mul_one] using h.2
    -- split off the last spin from the overlap
    let Y (σ : R → ℝ^(N + 1)) := σ i (Fin.last N) * σ j (Fin.last N)
    let Z (y : R → Fin N → ℝ) := n⁻¹ * (∑ k, y i k * y j k) - m
    let Zσ (σ : R → ℝ^(N + 1)) := Z (fun l k => σ l k.castSucc)
    have hXsplit (σ : R → ℝ^(N + 1)) : X σ = Zσ σ + n⁻¹ * Y σ := by
      have hi : ⟪σ i, σ j⟫ = (∑ k : Fin N, σ i k.castSucc * σ j k.castSucc) +
          σ i (Fin.last N) * σ j (Fin.last N) := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
        simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      dsimp only [X, Zσ, Z, Y]
      rw [hi]
      ring
    have hY (σ : R → ℝ^(N + 1)) : Y σ = ∏ z : Fin 2, σ (![i, j] z) (Fin.last N) := by
      simp only [Y, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    have hYm : Measurable Y :=
      (hlast_m.comp (measurable_pi_apply i)).mul (hlast_m.comp (measurable_pi_apply j))
    have hYb (σ : R → ℝ^(N + 1)) : |Y σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card (Fin 2) := by
      rw [hY]
      exact abs_prod_last_le_prod_one_add_norm_pow σ ![i, j]
    have hPY (σ : R → ℝ^(N + 1)) :
        Pa σ * Y σ = ∏ z : I ⊕ Fin 2, σ (Sum.elim a ![i, j] z) (Fin.last N) := by
      rw [Fintype.prod_sum_type, hY]
      rfl
    have hPYm : Measurable fun σ => Pa σ * Y σ := hPam.mul hYm
    have hPYb (σ : R → ℝ^(N + 1)) :
        |Pa σ * Y σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card (I ⊕ Fin 2) := by
      rw [hPY]
      exact abs_prod_last_le_prod_one_add_norm_pow σ _
    have hZσm : Measurable Zσ := by
      have h : Zσ = fun σ => X σ - n⁻¹ * Y σ := funext fun σ => by rw [hXsplit]; ring
      rw [h]
      exact hXm.sub (hYm.const_mul _)
    have hZm : Measurable Z :=
      ((Finset.measurable_sum _ fun k _ =>
        (((measurable_pi_apply k).comp (measurable_pi_apply i)).mul
          ((measurable_pi_apply k).comp (measurable_pi_apply j)))).const_mul _).sub_const _
    have hZσb (σ : R → ℝ^(N + 1)) : |Zσ σ| ≤
        ((1 + |m|) + n⁻¹) * ∏ k, (1 + ‖σ k‖) ^ 2 := by
      have h : Zσ σ = X σ - n⁻¹ * Y σ := by rw [hXsplit]; ring
      have hY2 := hYb σ
      rw [Fintype.card_fin, one_mul] at hY2
      rw [h, add_mul]
      refine (abs_sub _ _).trans (add_le_add (hXb σ) ?_)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
      exact mul_le_mul_of_nonneg_left hY2 (inv_nonneg.2 hn.le)
    have hP := hCS Pa hPam hPab hK_P.le
      (hmomP (J := R) N M κ h 0 rBar r.toNNReal u D a hκ hh ⟨le_rfl, zero_le_one⟩ hrr' hrR'
        (by omega) hconcu hu0 hu1 hu2 hD1 hD2)
    have hee := hCS Y hYm hYb hK_ee.le (by
      simp only [hY]
      exact hmom_ee (J := R) N M κ h 0 rBar r.toNNReal u D ![i, j] hκ hh
        ⟨le_rfl, zero_le_one⟩ hrr' hrR' (by omega) hconcu hu0 hu1 hu2 hD1 hD2)
    have hPee := hCS (fun σ => Pa σ * Y σ) hPYm hPYb hK_Pee.le (by
      simp only [hPY]
      exact hmomPee (J := R) N M κ h 0 rBar r.toNNReal u D (Sum.elim a ![i, j]) hκ hh
        ⟨le_rfl, zero_le_one⟩ hrr' hrR' (by omega) hconcu hu0 hu1 hu2 hD1 hD2)
    -- the rate of the overlap at time zero
    have hover : |∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law| ≤ K_r / n := by
      have h := hrate N (M + 1) κ h 0 u hκ hh ⟨le_rfl, zero_le_one⟩ hM hconcu hu0 huD hud huDk
      rw [hcast] at h
      obtain ⟨hdiag, hoff⟩ :
          |(∫ d, ∫ x, n⁻¹ * ‖x‖ ^ 2 ∂Gc 0 d ∂law) - ρ| ≤ K_r / n ∧
            |(∫ d, ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
              ∂(Measure.pi fun _ : Fin 2 => Gc 0 d) ∂law) - q| ≤ K_r / n := h
      have hXint := hint X hXm hXb
      have hOm : Measurable fun σ : R → ℝ^(N + 1) => n⁻¹ * ⟪σ i, σ j⟫ :=
        ((measurable_pi_apply i).inner (measurable_pi_apply j)).const_mul _
      have hOb (σ : R → ℝ^(N + 1)) : |n⁻¹ * ⟪σ i, σ j⟫| ≤
          (1 + |m| + |m|) * ∏ k, (1 + ‖σ k‖) ^ 2 := by
        have h1 : 1 ≤ ∏ k, (1 + ‖σ k‖) ^ 2 :=
          Finset.one_le_prod₀ fun k _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
        have h : n⁻¹ * ⟪σ i, σ j⟫ = X σ + m := by dsimp only [X]; ring
        rw [h, add_mul (1 + |m|)]
        exact (abs_add_le _ _).trans (add_le_add (hXb σ)
          (le_mul_of_one_le_right (abs_nonneg _) h1))
      have hOint := hint _ hOm hOb
      have hsub : (∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) =
          (∫ d, ∫ σ : R → ℝ^(N + 1), n⁻¹ * ⟪σ i, σ j⟫
            ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) - m := by
        have h1 (d : Dis[N, M + 1]) : (∫ σ, X σ ∂(Measure.pi fun _ : R => Gc 0 d)) =
            (∫ σ : R → ℝ^(N + 1), n⁻¹ * ⟪σ i, σ j⟫ ∂(Measure.pi fun _ : R => Gc 0 d)) - m := by
          have := hprob d
          dsimp only [X]
          rw [integral_sub (hOint.1 d) (integrable_const _), integral_const, probReal_univ,
            one_smul]
        simp_rw [h1]
        rw [integral_sub hOint.2 (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [hsub]
      by_cases hij : i = j
      · have h1 : (∫ d, ∫ σ : R → ℝ^(N + 1), n⁻¹ * ⟪σ i, σ j⟫
            ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) =
            ∫ d, ∫ x, n⁻¹ * ‖x‖ ^ 2 ∂Gc 0 d ∂law := by
          refine integral_congr_ae (ae_of_all _ fun d => ?_)
          have := hprob d
          simp only [← hij, real_inner_self_eq_norm_sq]
          exact integral_pi_eval (Gc 0 d) i (fun x : ℝ^(N + 1) => n⁻¹ * ‖x‖ ^ 2)
            ((measurable_norm.pow_const 2).const_mul _).aestronglyMeasurable
        rw [h1, show m = ρ from ite_eq_left hij]
        exact hdiag
      · have h1 : (∫ d, ∫ σ : R → ℝ^(N + 1), n⁻¹ * ⟪σ i, σ j⟫
            ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) =
            ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
              ∂(Measure.pi fun _ : Fin 2 => Gc 0 d) ∂law := by
          refine integral_congr_ae (ae_of_all _ fun d => ?_)
          have := hprob d
          have he : Function.Injective ![i, j] := by
            intro x y hxy
            fin_cases x <;> fin_cases y
            · rfl
            · exact absurd hxy hij
            · exact absurd hxy.symm hij
            · rfl
          exact integral_pi_comp_injective (Gc 0 d) he
            (fun p : Fin 2 → ℝ^(N + 1) => n⁻¹ * ⟪p 0, p 1⟫)
            (((measurable_pi_apply 0).inner (measurable_pi_apply 1)).const_mul
              _).aestronglyMeasurable
        rw [h1, show m = q from ite_eq_right hij]
        exact hoff
    -- factor the part which does not contain the last spin
    have hfac : (∫ d, ∫ σ, Pa σ * Zσ σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) =
        (∫ d, ∫ σ, Pa σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) *
          ∫ d, ∫ σ, Zσ σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law :=
      integral_integral_pi_shcherbinaTirozziCavity_zero_mul (N := N) (M := M + 1) (h := h)
        hκpos r.toNNReal hrr' hum hu0 (I := R)
        (F := fun x => ∏ z, x (a z))
        (Finset.measurable_prod _ fun z _ => measurable_pi_apply (a z)) hZm
    have hZint := hint Zσ hZσm hZσb
    have hYint := hint Y hYm hYb
    have hZbound : |∫ d, ∫ σ, Zσ σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law| ≤
        (K_r + Real.sqrt K_ee) / n := by
      have h1 (d : Dis[N, M + 1]) : (∫ σ, Zσ σ ∂(Measure.pi fun _ : R => Gc 0 d)) =
          (∫ σ, X σ ∂(Measure.pi fun _ : R => Gc 0 d)) -
            n⁻¹ * ∫ σ, Y σ ∂(Measure.pi fun _ : R => Gc 0 d) := by
        rw [← integral_const_mul, ← integral_sub ((hint X hXm hXb).1 d)
          ((hYint.1 d).const_mul _)]
        exact integral_congr_ae (ae_of_all _ fun σ => by dsimp only; rw [hXsplit]; ring)
      simp_rw [h1]
      rw [integral_sub (hint X hXm hXb).2 (hYint.2.const_mul _), integral_const_mul, add_div]
      refine (abs_sub _ _).trans (add_le_add hover ?_)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hee (inv_nonneg.2 hn.le)
    have hsplit : φ 0 = (∫ d, ∫ σ, Pa σ * Zσ σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law) +
        n⁻¹ * ∫ d, ∫ σ, Pa σ * Y σ ∂(Measure.pi fun _ : R => Gc 0 d) ∂law := by
      have hPZ := hint (fun σ => Pa σ * Zσ σ) (hPam.mul hZσm)
        (fun σ => abs_mul_le_mul_prod_one_add_norm_pow (hPab σ) (hZσb σ))
      have hPY' := hint _ hPYm hPYb
      have h1 (d : Dis[N, M + 1]) : (∫ σ, F σ ∂(Measure.pi fun _ : R => Gc 0 d)) =
          (∫ σ, Pa σ * Zσ σ ∂(Measure.pi fun _ : R => Gc 0 d)) +
            n⁻¹ * ∫ σ, Pa σ * Y σ ∂(Measure.pi fun _ : R => Gc 0 d) := by
        rw [← integral_const_mul, ← integral_add (hPZ.1 d) ((hPY'.1 d).const_mul _)]
        exact integral_congr_ae (ae_of_all _ fun σ => by dsimp only [F]; rw [hXsplit]; ring)
      dsimp only [φ]
      simp_rw [h1]
      rw [integral_add hPZ.2 (hPY'.2.const_mul _), integral_const_mul]
    rw [hsplit, hfac, add_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_div_assoc]
      exact mul_le_mul hP hZbound (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hPee (inv_nonneg.2 hn.le)
  have hcont : ContinuousOn φ (Icc 0 1) :=
    continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (R := R)
      (h := h) hκpos r.toNNReal hrr' hu0 hu1 hD1 hFm hFb
  have hmv := abs_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont hder
    (x := 0) (y := t) ⟨le_rfl, zero_le_one⟩ ht
  rw [sub_zero, abs_of_nonneg ht.1] at hmv
  change |φ t| ≤ K / n
  have hC : 0 ≤ K_d * Real.sqrt K_a * E / n :=
    div_nonneg (mul_nonneg (mul_nonneg hK_d.le (Real.sqrt_nonneg _)) hE0) hn.le
  have hmv' : |φ t - φ 0| ≤ K_d * Real.sqrt K_a * E / n :=
    hmv.trans (mul_le_of_le_one_right hC ht.2)
  have htri : |φ t| ≤ |φ 0| + |φ t - φ 0| := by
    simpa only [add_sub_cancel] using abs_add_le (φ 0) (φ t - φ 0)
  refine htri.trans ((add_le_add hzero hmv').trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn.le

end SpinGlasses

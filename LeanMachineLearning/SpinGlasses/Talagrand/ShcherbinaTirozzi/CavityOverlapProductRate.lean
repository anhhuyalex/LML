/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Haar.EuclideanSpaceLast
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
* `SpinGlasses.exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_truncated_sub_le`: the
  effect of a weight of the last site in the overlap.
* `SpinGlasses.exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_le`: the
  rate `1/(N+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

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
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x)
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

/-- The disorder splits into the part felt by the last spin and the part felt by the others. -/
private theorem measurePreserving_cavity_disorder_split (N M : ℕ) (r : ℝ≥0) :
    MeasurePreserving
      (fun d : CavDis[N, M] =>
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
  have hfun : (fun d : CavDis[N, M] => ((d.1, d.2.2 (Fin.last N)),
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
    let Gc (d : CavDis[N, M]) := Measure.pi fun _ : I =>
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar 0 d.1 (fun _ => u) d.2.1 d.2.2 x
    (∫ d, ∫ σ, F (fun i => σ i (Fin.last N)) * G (fun i k => σ i k.castSucc) ∂(Gc d) ∂P) =
      (∫ d, ∫ σ, F (fun i => σ i (Fin.last N)) ∂(Gc d) ∂P) *
        ∫ d, ∫ σ, G (fun i k => σ i k.castSucc) ∂(Gc d) ∂P := by
  intro P Gc
  obtain ⟨e, he, he1, he2⟩ := EuclideanSpace.exists_measurableEquiv_last N
  let E (d : CavDis[N, M]) (x : ℝ^(N + 1)) :=
    -shcherbinaTirozziCavityHamiltonian κ h r rBar 0 d.1 (fun _ => u) d.2.1 d.2.2 x
  let E₁ (z : ℝ × ℝ) (x : ℝ) := (h * z.2 + z.1) * x - (2 * κ + r - rBar) * x ^ 2 / 2
  let E₂ (z : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) (v : Fin N → ℝ) :=
    (∑ k, u ((Real.sqrt (N + 1))⁻¹ * ∑ i, z.1 k i * v i)) - κ * (∑ i, v i ^ 2) +
      h * ∑ i, z.2 i * v i
  have hE (d : CavDis[N, M]) (x : ℝ^(N + 1)) :
      E d x = E₁ (d.1, d.2.2 (Fin.last N)) (e x).1 +
        E₂ (fun k i => d.2.1 k i.castSucc, fun i => d.2.2 i.castSucc) (e x).2 := by
    rw [he1, he2]
    exact (neg_shcherbinaTirozziCavityHamiltonian_zero κ h r rBar d.1 (fun _ => u) d.2.1 d.2.2
      x).trans
      (add_comm _ _)
  have hE₁m : Measurable fun p : (ℝ × ℝ) × ℝ => E₁ p.1 p.2 := by
    dsimp only [E₁]
    fun_prop
  have hE₂m : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) =>
      E₂ p.1 p.2 := measurable_cavity_zero_rest κ h hu
  have hprob (d : CavDis[N, M]) : IsProbabilityMeasure ((volume : Measure (ℝ^(N + 1))).tilted
      (E d)) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ hrr zero_le_one (fun _ => hu)
      (fun _ => hu0) d.2.1 d.2.2
  have hGc (d : CavDis[N, M]) : Gc d =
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
    have (d : CavDis[N, M]) := hprob d
    simp only [integral_const, probReal_univ, one_smul]
  rw [hone] at h11
  rw [hFG, hF1, h1G]
  conv_lhs => rw [← mul_one (_ * _), h11]
  ring

/-- **The weight of the last site in the overlap.** Along the cavity path, giving the last term of
the overlap the weight `s ∈ [0, 1]` changes the average of a product of last spins times the
centered overlap by at most `K / (N + 1)`. -/
theorem exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_truncated_sub_le
    (I : Type*) [Fintype I] (κ₀ h₀ D R : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J] (N M : ℕ) (κ h t s m rBar : ℝ) (r : ℝ≥0)
      (u : ℝ → ℝ) (a : I → J) (i j : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → rBar ≤ r → (r : ℝ) ≤ R →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      |(∫ d, ∫ σ : J → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) * (cavOverlap[N, s, σ i, σ j] - m)
          ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
          ∂cavLaw[N, M + 1, r]) -
        ∫ d, ∫ σ : J → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) *
            (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - m)
          ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
          ∂cavLaw[N, M + 1, r]| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le (I ⊕ Fin 2) κ₀ h₀ D R hκ₀
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, fun {J} _ N M κ h t s m rBar r u a i j hκ hh ht hs hrr
    hrR hM hconc hu0 hu1 hu2 hD hD₂ => ?_⟩
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  let P (σ : J → ℝ^(N + 1)) := ∏ z, σ (Sum.elim a ![i, j] z) (Fin.last N)
  let X (σ : J → ℝ^(N + 1)) :=
    (∏ z, σ (a z) (Fin.last N)) * (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - m)
  have hP (σ : J → ℝ^(N + 1)) : (∏ z, σ (a z) (Fin.last N)) * (cavOverlap[N, s, σ i, σ j] - m) =
      X σ - (1 - s) / ((N : ℝ) + 1) * P σ := by
    have hi : ⟪σ i, σ j⟫ = (∑ k : Fin N, σ i k.castSucc * σ j k.castSucc) +
        σ i (Fin.last N) * σ j (Fin.last N) := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    simp only [X, P, hi, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hXm : Measurable X := by fun_prop
  have hPm : Measurable P := by fun_prop
  have hXb (σ : J → ℝ^(N + 1)) := abs_mul_le_mul_prod_one_add_norm_pow
    (abs_prod_apply_le_prod_one_add_norm_pow (j := Fin.last N) σ a)
    (abs_scaled_inner_sub_le_prod_one_add_norm (X := id) (fun _ => le_rfl) ((N : ℝ) + 1)⁻¹ m i j σ)
  have hPb (σ : J → ℝ^(N + 1)) :=
    abs_prod_apply_le_prod_one_add_norm_pow (j := Fin.last N) σ (Sum.elim a ![i, j])
  have hum := hu1.continuous.measurable
  have h1 (d : CavDis[N, M + 1]) := (integral_sub
    (integrable_pi_shcherbinaTirozziCavity (h := h) hκpos hrr ht hum hu0 hXm hXb d)
    ((integrable_pi_shcherbinaTirozziCavity hκpos hrr ht hum hu0 hPm hPb d).const_mul
      ((1 - s) / ((N : ℝ) + 1)))).trans (congrArg _ (integral_const_mul _ _))
  have h2 := (integral_sub (integrable_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1)
      (h := h) hκpos r hrr ht hu0 hu1 hD (fun _ => hXb) (hXm.comp measurable_snd))
    ((integrable_integral_pi_shcherbinaTirozziCavity (h := h) hκpos r hrr ht hu0 hu1 hD
      (fun _ => hPb) (hPm.comp measurable_snd)).const_mul ((1 - s) / ((N : ℝ) + 1)))).trans
    ((congrArg _ (integral_const_mul _ _)).trans (sub_eq_add_neg _ _))
  simp_rw [hP, h1]
  refine (congrArg abs (sub_eq_of_eq_add' h2)).trans_le ?_
  rw [abs_neg, abs_mul, div_eq_inv_mul (Real.sqrt K)]
  refine mul_le_mul ?_ ((abs_integral_shcherbinaTirozziCavity_le_sqrt_integral_sq hκpos r hrr ht
    hu0 hu1 hD hPm hPb).trans (Real.sqrt_le_sqrt (hmom N M κ h t rBar r u D _ hκ hh ht hrr hrR hM
      hconc hu0 hu1 hu2 hD hD₂))) (abs_nonneg _) (inv_nonneg.2 hn.le)
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 hs.2) hn.le), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hn.le) (sub_le_self _ hs.1)

/-- **Time zero.** The last spins are independent of the other spins at time zero. So if the
centered overlap has mean of order `1/(N+1)`, then so does its product with last spins. -/
private theorem exists_abs_integral_shcherbinaTirozziCavity_zero_prod_last_mul_overlap_sub_le
    (I : Type*) [Fintype I] (κ₀ h₀ D R ε : ℝ) (hκ₀ : 0 < κ₀) (hε : 0 ≤ ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J] (N M : ℕ) (κ h m rBar : ℝ) (r : ℝ≥0)
      (u : ℝ → ℝ) (a : I → J) (i j : J),
      κ₀ ≤ κ → |h| ≤ h₀ → rBar ≤ r → (r : ℝ) ≤ R →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      |∫ d, ∫ σ : J → ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - m)
          ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 0, u, d])
          ∂cavLaw[N, M + 1, r]| ≤ ε / ((N : ℝ) + 1) →
      |∫ d, ∫ σ : J → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) *
            (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - m)
          ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 0, u, d])
          ∂cavLaw[N, M + 1, r]| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₀, hK₀, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le I κ₀ h₀ D R hκ₀
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_truncated_sub_le I κ₀ h₀ D R hκ₀
  obtain ⟨K₂, hK₂, h₂⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_truncated_sub_le Empty κ₀ h₀ D R hκ₀
  refine ⟨Real.sqrt K₀ * (K₂ + ε) + K₁, by positivity, fun {J} _ N M κ h m rBar r u a i j hκ hh hrr
    hrR hM hconc hu0 hu1 hu2 hD hD₂ hX => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hκpos := hκ₀.trans_le hκ
  have h₁ := h₁ N M κ h 0 0 m rBar r u a i j hκ hh h0 h0 hrr hrR hM hconc hu0 hu1 hu2 hD hD₂
  have h₂ := h₂ N M κ h 0 0 m rBar r u Empty.elim i j hκ hh h0 h0 hrr hrR hM hconc hu0 hu1 hu2 hD
    hD₂
  have hfac := integral_integral_pi_shcherbinaTirozziCavity_zero_mul (N := N) (M := M + 1)
    (h := h) hκpos r hrr hu1.continuous.measurable hu0 (F := fun x : J → ℝ => ∏ z, x (a z))
    (by fun_prop) (G := fun y => ((N : ℝ) + 1)⁻¹ * (∑ k, y i k * y j k) - m) (by fun_prop)
  have hp := (abs_integral_shcherbinaTirozziCavity_le_sqrt_integral_sq (N := N) (M := M + 1)
    (h := h) hκpos r hrr h0 hu0 hu1 hD (f := fun σ : J → ℝ^(N + 1) => ∏ z, σ (a z) (Fin.last N))
    (by fun_prop) (abs_prod_apply_le_prod_one_add_norm_pow · a)).trans (Real.sqrt_le_sqrt
      (hmom N M κ h 0 rBar r u D a hκ hh h0 hrr hrR hM hconc hu0 hu1 hu2 hD hD₂))
  simp only [zero_mul, add_zero, Fintype.prod_empty, one_mul] at h₁ h₂
  rw [hfac, abs_sub_comm] at h₁
  have hZ := (abs_add_le _ _).trans (add_le_add h₂ hX)
  rw [sub_add_cancel, ← add_div] at hZ
  have h := (abs_add_le _ _).trans (add_le_add h₁
    ((abs_mul _ _).trans_le (mul_le_mul hp hZ (abs_nonneg _) (Real.sqrt_nonneg _))))
  rw [sub_add_cancel] at h
  exact h.trans_eq (by ring)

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
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let G (d : CavDis[N, M + 1]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t d.1 (fun _ => u) d.2.1 d.2.2 x
      |∫ d, ∫ σ : R → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) *
          (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q)
          ∂(Measure.pi fun _ : R => G d) ∂cavLaw[N, M + 1, r.toNNReal]| ≤
        K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozziCavity_rsParameters_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_r, hK_r, hrate⟩ :=
    exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_rsParameters κ₀ h₀ D hκ₀
  obtain ⟨K₀, hK₀, hzero⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_zero_prod_last_mul_overlap_sub_le I κ₀ h₀ D
      (10 * D ^ 2) K_r hκ₀ hK_r.le
  obtain ⟨K_d, hK_d, hder⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_abs_le R I κ₀ h₀ D Q
      (10 * D ^ 2) (10 * (2 * D ^ 2 + D)) hκ₀
  refine ⟨K_d + K₀, by positivity, fun N M κ h t u a i j _ hκ hh ht hM hN hconcu hu0 huD hud huDk =>
    ?_⟩
  intro P_full G_full ρ q r rBar G
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨⟨hu1, hu2, -⟩, hD1, hD2, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  obtain ⟨⟨hq0, hqρ, hρQ⟩, ⟨hcoe, hrr, hrR, hdiff⟩, hρ, hq⟩ := hphys N M κ h u ρ q r rBar hκ hh hM
    hconcu hu0 huD hu1 hu2 hD1 hD2 rfl rfl rfl rfl
  have hr := hrate N (M + 1) κ h 0 u hκ hh ⟨le_rfl, zero_le_one⟩ hM hconcu hu0 huD hud huDk
  rw [Nat.cast_add_one] at hr
  have h0 := hzero N M κ h (if i = j then ρ else q) rBar r.toNNReal u a i j hκ hh hrr hrR
    ((Nat.le_succ M).trans hM) hconcu hu0 hu1 hu2 hD1 hD2 (by
      rw [integral_shcherbinaTirozziCavity_overlap_sub hκpos r.toNNReal hrr
        ⟨le_rfl, zero_le_one⟩ hu0 hu1 hD1,
        integral_shcherbinaTirozziCavity_overlap_eq_ite hκpos hrr zero_le_one
          hu1.continuous.measurable hu0]
      split_ifs
      exacts [hr.1, hr.2])
  have hcont := continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1)
    (h := h) hκpos r.toNNReal hrr hu0 hu1 hD1
    (f := fun σ : R → ℝ^(N + 1) => (∏ z, σ (a z) (Fin.last N)) *
      (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q)) (by fun_prop)
    (fun σ => abs_mul_le_mul_prod_one_add_norm_pow (abs_prod_apply_le_prod_one_add_norm_pow σ a)
      (abs_scaled_inner_sub_le_prod_one_add_norm (X := id) (fun _ => le_rfl) _ _ i j σ))
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont (fun s hs =>
    hder N M κ h s q ρ r rBar u a i j hκ hh hs hq0 hqρ hρQ hM hN hconcu hu0 huD hud huDk rfl rfl
      hcoe hrr hrR hdiff hρ hq)
    (x := 0) (y := t) ⟨le_rfl, zero_le_one⟩ ht
  rw [sub_zero, abs_of_nonneg ht.1] at hmv
  have h := (abs_add_le _ _).trans (add_le_add
    (hmv.trans (mul_le_of_le_one_right (by positivity) ht.2)) h0)
  rwa [sub_add_cancel, ← add_div] at h

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceIntersectionLowerTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint

/-!
# The good event of the cavity in `M` on the discrete cube

For `M` standard Gaussian patterns `x a` in `ℝ^N`, the good event of Talagrand, *Mean Field Models
for Spin Glasses*, Volume II, Lemma 9.3.8, asks that many configurations satisfy all the
constraints (9.39) and that the entries of one coordinate are at most `√N` (9.40). It fails with an
exponentially small probability at small density, with a constant that does not depend on the
level `τ`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The inner product of two sign vectors divided by `√N` is their overlap. -/
private theorem inner_toLp_sign_div_sqrt {N : ℕ} (s t : Fin N → ℤˣ) :
    ⟪(WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) : EuclideanSpace ℝ (Fin N)),
      WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * ((t i : ℤ) : ℝ)⟫ = overlap[N, s, t] := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N),
    mul_comm ((t i : ℤ) : ℝ)]

/-- The uniform mass of the configurations that satisfy the constraints is their fraction. -/
private theorem measureReal_uniformOn_forall_le_inner_eq {N M : ℕ} (τ : ℝ)
    (x : Fin M → Fin N → ℝ) :
    (uniformOn (univ : Set (Fin N → ℤˣ))).real {s | ∀ a, τ ≤
        ⟪(WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) : EuclideanSpace ℝ (Fin N)),
          WithLp.toLp 2 (x a)⟫} =
      ({s : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, s, x a]}.ncard : ℝ) / 2 ^ N := by
  have hc := ncard_patternField_mem_div_eq_integral (Ici τ) x
  simp only [mem_Ici] at hc
  rw [hc, ← integral_indicator_one .of_discrete]
  have hf (s : Fin N → ℤˣ) (a : Fin M) :
      ⟪(WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) : EuclideanSpace ℝ (Fin N)),
        WithLp.toLp 2 (x a)⟫ = patternField[N, s, x a] := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  classical
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [indicator, mem_ofPred_eq, hf, mem_Ici, Pi.one_apply, Finset.prod_boole,
    Finset.mem_univ, true_implies]

/-- **The solutions of the half-space constraints are rarely exponentially few** (Talagrand,
Volume II, (9.39), with the level `τ` in place of `τ + 3`). For every `ε > 0` there is `L` such
that if `L α (1 + τ²) ≤ 1` and `M ≤ α N`, the fraction of the configurations that satisfy all `M`
constraints is at most `exp (-ε N)` with probability at most `L exp (-N / L)`. -/
theorem exists_forall_measureReal_ncard_halfspace_le_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (τ α : ℝ) (N M : ℕ), 0 ≤ α → L * α * (1 + τ ^ 2) ≤ 1 → (M : ℝ) ≤ α * N →
      patternLaw[M, N].real {x | ({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) /
        2 ^ N ≤ Real.exp (-(ε * N))} ≤ L * Real.exp (-(N / L)) := by
  obtain ⟨c, hc, H⟩ := exists_forall_measureReal_mass_forall_inner_le_exp.{0, 0}
  obtain ⟨L₁, hL₁, h⟩ := H (c ^ 2 / 2) ε (by positivity) hε
  refine ⟨max L₁ 1, by positivity, fun τ α N M hα hsmall hM => ?_⟩
  have hL : 1 ≤ max L₁ 1 := le_max_right _ _
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans hL
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set σ : (Fin N → ℤˣ) → EuclideanSpace ℝ (Fin N) := fun s =>
    WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) with hσ
  have hinner (s t : Fin N → ℤˣ) : ⟪σ s, σ t⟫ = overlap[N, s, t] :=
    inner_toLp_sign_div_sqrt s t
  have hnorm (s : Fin N → ℤˣ) : ‖σ s‖ = 1 := by
    have hsq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have h : ((fun i => ((s i : ℤ) : ℝ)) ⬝ᵥ fun i => ((s i : ℤ) : ℝ)) = N := by
      simp [dotProduct, hsq]
    rw [norm_eq_sqrt_real_inner, hinner, h, inv_mul_cancel₀ hN'.ne', Real.sqrt_one]
  have hov : ((uniformOn (univ : Set (Fin N → ℤˣ))).prod (uniformOn univ)).real
      {q | c < ⟪σ q.1, σ q.2⟫} ≤ Real.exp (-(c ^ 2 / 2 * N)) := by
    refine (measureReal_mono fun q hq => ?_).trans
      ((measureReal_prod_uniformOn_le_overlap_le hN hc.le).trans_eq (by ring_nf))
    exact (hq.out.trans_eq (hinner _ _)).le
  have hmp : MeasurePreserving (fun (x : Fin M → Fin N → ℝ) a => WithLp.toLp 2 (x a))
      patternLaw[M, N] (Measure.pi fun _ => stdGaussian (EuclideanSpace ℝ (Fin N))) :=
    measurePreserving_pi (f := fun _ => WithLp.toLp 2) _ _ fun _ =>
      ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have key := h (EuclideanSpace ℝ (Fin N)) (Fin N → ℤˣ) (uniformOn univ) σ α τ N M
    (measurable_of_finite _) hnorm hov hN'.le hM hα
    (le_trans (by gcongr; exact le_max_left _ _) hsmall)
  have hS : MeasurableSet {p : (Fin M → EuclideanSpace ℝ (Fin N)) × (Fin N → ℤˣ) |
      ∀ a, τ ≤ ⟪σ p.2, p.1 a⟫} := by
    rw [show {p : (Fin M → EuclideanSpace ℝ (Fin N)) × (Fin N → ℤˣ) | ∀ a, τ ≤ ⟪σ p.2, p.1 a⟫} =
      ⋂ a, {p | τ ≤ ⟪σ p.2, p.1 a⟫} by ext; simp]
    exact .iInter fun a => measurableSet_le measurable_const (continuous_inner.measurable2
      ((measurable_of_finite σ).comp measurable_snd) ((measurable_pi_apply a).comp measurable_fst))
  have hpre := hmp.measureReal_preimage (s := {g | (uniformOn (univ : Set (Fin N → ℤˣ))).real
    {s | ∀ a, τ ≤ ⟪σ s, g a⟫} ≤ Real.exp (-(ε * N))})
    (measurableSet_le (measurable_measure_prodMk_left hS).ennreal_toReal
      measurable_const).nullMeasurableSet
  refine (Eq.trans ?_ hpre).trans_le (key.trans (mul_le_mul (le_max_left _ _)
    (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left hN'.le hL₁ (le_max_left _ _))))
    (Real.exp_pos _).le (by positivity)))
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, hσ,
    measureReal_uniformOn_forall_le_inner_eq]

/-- **The entries of one coordinate are rarely larger than `√N`** (Talagrand, Volume II,
(9.40)). -/
theorem measureReal_patternLaw_exists_sqrt_lt_abs_le {N M : ℕ} (i : Fin N) :
    patternLaw[M, N].real {x | ∃ a, √(N : ℝ) < |x a i|} ≤ 2 * M * Real.exp (-(N / 2)) := by
  have h1 : (gaussianReal 0 1).real {y | √(N : ℝ) < |y|} ≤ 2 * Real.exp (-(N / 2)) := by
    have h := hasSubgaussianMGF_id_gaussianReal 1
    have hle (f : ℝ → ℝ) (hf : HasSubgaussianMGF f 1 (gaussianReal 0 1)) :
        (gaussianReal 0 1).real {y | √(N : ℝ) ≤ f y} ≤ Real.exp (-(N / 2)) := by
      refine (hf.measure_ge_le (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sq_sqrt (Nat.cast_nonneg N), NNReal.coe_one, mul_one, neg_div]
    refine (measureReal_mono (s₂ := {y | √(N : ℝ) ≤ id y} ∪ {y | √(N : ℝ) ≤ (-id) y})
      fun y hy => ?_).trans ((measureReal_union_le _ _).trans
        (by linarith [hle _ h, hle _ h.neg]))
    exact (lt_abs.1 hy.out).imp le_of_lt le_of_lt
  rw [show {x : Fin M → Fin N → ℝ | ∃ a, √(N : ℝ) < |x a i|} =
    ⋃ a, {x | √(N : ℝ) < |x a i|} by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 * Real.exp (-(N / 2))) fun a _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hmp := (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).comp
    (measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) a)
  have hm : MeasurableSet {y : ℝ | √(N : ℝ) < |y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (hmp.measureReal_preimage hm.nullMeasurableSet).trans_le h1

end SpinGlasses

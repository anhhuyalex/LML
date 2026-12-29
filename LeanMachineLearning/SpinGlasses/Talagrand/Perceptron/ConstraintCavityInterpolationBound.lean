/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityFieldInterpolation
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityDecomposition
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityRotation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds

/-!
# The derivative of the cavity in `M` (Lemma 2.3.2)

Talagrand Section 2.3, Lemma 2.3.2, Eqs. (2.40) and (2.41). The last of `M + 1` constraints has the
field `S_v = √v S + √(1 - v) θ`, where `S` is the field of the smart path and
`θ = √q z + √(1 - q) ξ` does not depend on the spins. The lemma bounds the
derivative in `v` of the average of `f B_v`, where `f` is an observable of the first `M` constraints
and `B_v` is a product of factors `u'(S_v^r)`.

The field `S_v` interpolates between two Gaussian fields of the variance one, and `u (S_v)` is a new
term in the energy of the system with `M` constraints. The lemma is therefore a case of
`exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le`. The covariances of `S` and `θ` for two
replicas differ by at most `|R - q| + 1 / (N + 1)`, where `R` is the overlap.

## Main declarations

* `SpinGlasses.integral_integral_cavity_v_eq_two_fields`: the average with the field `S_v` is the
  average with `M` constraints and a new field that interpolates between two Gaussian fields.
* `SpinGlasses.hasDerivAt_cavity_v`: the derivative in `v` before the integration by parts, for any
  factors `ψ r (S_v^r)`, and `SpinGlasses.hasDerivAt_cavity_v_deriv_mul_deriv` for the factor
  `B_v = u'(S_v^i) u'(S_v^j)`, which is Eq. (2.41).
* `SpinGlasses.hasDerivAt_cavity_v_ibp`: the derivative after the integration by parts.
* `SpinGlasses.exists_hasDerivAt_cavity_v_abs_le_of_pair_le`: the derivative for any factors
  `ψ r (S_v^r)`, bounded by the averages of `|f| |R - q|` for pairs of replicas.
* `SpinGlasses.exists_hasDerivAt_cavity_v_prod_deriv_holder`, `…_first_moment` and
  `…_of_ae_abs_le`: Lemma 2.3.2 with conjugate exponents and at the two endpoints. The factors are
  `u'(S_v^r)` for `r` in any set `T` of replicas. The book has `T = ∅` (`B_v = 1`) and `T = {1, 2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace SpinGlasses

universe uR

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The coefficients of the shared Gaussian vector in the field of the smart path. -/
local notation "X[" N ", " t ", " σ "]" => Sum.elim (cavityCoef N t σ) (0 : Unit → ℝ)

/-- The coefficients of the shared Gaussian vector in the field `√q z + √(1 - q) ξ`. -/
local notation "Y[" N ", " q "]" =>
  Sum.elim (0 : Fin N ⊕ Unit → ℝ) fun _ : Unit => Real.sqrt q

/-- The field `S` of the smart path in the coordinates of the shared Gaussian vector `w` and of the
state `a`. -/
local notation "S₁[" N ", " t ", " w ", " a "]" => X[N, t, Prod.fst (Prod.fst a)] ⬝ᵥ w +
  ![Real.sqrt ((1 - t) / (N + 1)), 0] ⬝ᵥ Prod.snd a

/-- The field `θ = √q z + √(1 - q) ξ` in the same coordinates. -/
local notation "θ₁[" N ", " q ", " w ", " a "]" =>
  Y[N, q] ⬝ᵥ w + ![0, Real.sqrt (1 - q)] ⬝ᵥ Prod.snd a

/-- The field `x S + y θ` in the coordinates of the shared Gaussian vector `w` and of the state
`a`. -/
local notation "S[" N ", " t ", " q ", " x ", " y ", " w ", " a "]" =>
  x * (S₁[N, t, w, a]) + y * (θ₁[N, q, w, a])

/-- The field `θ = √q z + √(1 - q) ξ` for the disorder `p` and the state `a`. -/
local notation "θ[" q ", " p ", " a "]" =>
  Real.sqrt q * Prod.snd p + Real.sqrt (1 - q) * Prod.snd a

/-- The field `x S + y θ` for the disorder `p` and the state `a` with `M + 1` constraints. -/
local notation "S'[" M ", " t ", " q ", " x ", " y ", " p ", " a "]" =>
  x * smartPathField t (Prod.fst p) (Prod.fst a) (Fin.last M) + y * (θ[q, p, a])

/-- The disorder of the first `M` constraints. -/
local notation "ω₀[" p "]" => ((Fin.init (Prod.fst (Prod.fst (Prod.fst p))),
  Fin.init (Prod.snd (Prod.fst (Prod.fst p)))), Prod.snd (Prod.fst p))

/-- The state of the first `M` constraints. -/
local notation "a₀[" a "]" => (Prod.fst (Prod.fst a), Fin.init (Prod.snd (Prod.fst a)))

/-- The Gibbs law of one replica with `M` constraints and the new field. -/
local notation "ν[" N ", " M ", " u ", " t ", " q ", " x ", " y ", " p "]" => Measure.tilted
  (Measure.prod (Measure.tilted (smartPathBase N M) (smartPathEnergy u t (Prod.fst p))) γ[Fin 2])
    fun a : SmartPathState N M × (Fin 2 → ℝ) => u (S[N, t, q, x, y, Prod.snd p, a])

/-- The Gibbs law of one replica of the system with the field `x S + y θ` of the last constraint. -/
local notation "ν'[" N ", " M ", " u ", " t ", " q ", " x ", " y ", " p "]" => Measure.tilted
  (Measure.prod (smartPathBase N (M + 1)) (gaussianReal 0 1))
    fun a : SmartPathState N (M + 1) × ℝ =>
      smartPathEnergy u t (ω₀[p]) (a₀[a]) + u (S'[M, t, q, x, y, p, a])

/-- The law of the disorder with `M` constraints. -/
local notation "P[" N ", " M ", " v "]" =>
  smartPathDisorder (Measure.pi fun _ : Fin M => γ[Fin N]) v

/-- The distance of the overlap of two spin configurations from `q`. -/
local notation "δ[" N ", " q "](" σ ", " τ ")" => |((∑ i, (((Prod.fst σ i : ℤˣ) : ℤ) : ℝ) *
  (((Prod.fst τ i : ℤˣ) : ℤ) : ℝ)) + (((Prod.snd σ : ℤˣ) : ℤ) : ℝ) *
    (((Prod.snd τ : ℤˣ) : ℤ) : ℝ)) / (N + 1) - q|

section Fields

variable {N M : ℕ} {R : Type*} [Fintype R] {u : ℝ → ℝ} {D t q : ℝ}

private theorem measurable_two_fields (t q x y : ℝ) :
    Measurable fun p : ((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (SmartPathState N M × (Fin 2 → ℝ)) =>
      S[N, t, q, x, y, p.1, p.2] := by
  have hπ : Measurable (Prod.fst : SmartPathState N M → PerceptronSpin N) := measurable_fst
  exact ((measurable_dotProduct_label_add_dotProduct_label hπ (fun σ => X[N, t, σ])
    fun _ => ![Real.sqrt ((1 - t) / (N + 1)), 0]).const_mul x).add
    ((measurable_dotProduct_label_add_dotProduct_label hπ (fun _ => Y[N, q])
      fun _ => ![0, Real.sqrt (1 - q)]).const_mul y)

/-- **The last constraint as an interpolation between two new fields.** The average with `M + 1`
constraints, where the last field is `x S + y θ` with `θ = √q z + √(1 - q) ξ`, is the average for
the smart path with `M` constraints to which the term `u (x S + y θ)` is added in the energy. The
observable may depend on `S` and `θ` of every replica. These fields are linear in a standard
Gaussian vector `w` that the replicas share, and in a standard Gaussian vector with two coordinates
that they do not share. -/
theorem integral_integral_cavity_v_eq_two_fields (hu : Measurable u) (hD : ∀ x, u x ≤ D)
    (t q x y : ℝ) (variance : ℝ≥0)
    {Ψ : SmartPathDisorder N M → (R → SmartPathState N M) → (R → ℝ) → (R → ℝ) → ℝ}
    (hΨ : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) × (R → ℝ) ×
      (R → ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
        Ψ (ω₀[p]) (fun r => a₀[a r]) (fun r => smartPathField t p.1 (a r).1 (Fin.last M))
          fun r => θ[q, p, a r]
        ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, x, y, p])
        ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)) =
      ∫ p, ∫ a : R → SmartPathState N M × (Fin 2 → ℝ),
        Ψ p.1 (fun r => (a r).1) (fun r => S₁[N, t, p.2, a r]) fun r => θ₁[N, q, p.2, a r]
        ∂(Measure.pi fun _ : R => ν[N, M, u, t, q, x, y, p])
        ∂(P[N, M, variance].prod γ[(Fin N ⊕ Unit) ⊕ Unit]) := by
  have hS := measurable_two_fields (N := N) (M := M) t q x y
  have hS₁ := measurable_dotProduct_label_add_dotProduct_label
    (measurable_fst : Measurable (Prod.fst : SmartPathState N M → PerceptronSpin N))
    (fun σ => X[N, t, σ]) fun _ => ![Real.sqrt ((1 - t) / (N + 1)), 0]
  have hθ₁ := measurable_dotProduct_label_add_dotProduct_label
    (measurable_fst : Measurable (Prod.fst : SmartPathState N M → PerceptronSpin N))
    (fun _ => Y[N, q]) fun _ => ![0, Real.sqrt (1 - q)]
  have hr (r : R) : Measurable fun p : (SmartPathDisorder N M × ((Fin N ⊕ Unit) ⊕ Unit → ℝ)) ×
      (R → SmartPathState N M × (Fin 2 → ℝ)) => (p.1.2, p.2 r) := by fun_prop
  have hφ : MeasurePreserving (fun a : SmartPathState N (M + 1) × ℝ =>
      ((a₀[a], ![a.1.2 (Fin.last M), a.2]) : SmartPathState N M × (Fin 2 → ℝ)))
      ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)) ((smartPathBase N M).prod γ[Fin 2]) := by
    have h := ((MeasurePreserving.id (smartPathBase N M)).prod (measurePreserving_piFinTwo
      fun _ => gaussianReal 0 1).symm).comp ((measurePreserving_prodAssoc _ _ _).comp
        ((measurePreserving_smartPathStateSplit N M).prod
          (MeasurePreserving.id (gaussianReal 0 1))))
    convert h using 1
    refine funext fun a => Eq.trans (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))
      (congrArg (fun c : SmartPathState N M × ℝ => (c.1, (MeasurableEquiv.piFinTwo fun _ => ℝ).symm
        (c.2, a.2))) (smartPathStateSplit_apply a.1).symm)
  refine Eq.trans ?_ (integral_integral_pi_tilted_eq_of_split _ _ (smartPathBase N M) γ[Fin 2]
    (measurable_smartPathEnergy hu t)
    (fun ω => integrable_exp_perceptron_smart_path_energy hu hD ω t)
    (measurePreserving_smartPathDisorder_cavitySplit N M variance) hφ
    (V := fun w a => u (S[N, t, q, x, y, w, a])) (hu.comp hS)
    (E' := fun p a => smartPathEnergy u t (ω₀[p]) (a₀[a]) + u (S'[M, t, q, x, y, p, a]))
    (fun p a => ?_)
    (G := fun p a => Ψ p.1 (fun r => (a r).1) (fun r => S₁[N, t, p.2, a r]) fun r =>
      θ₁[N, q, p.2, a r])
    (hΨ.comp ((measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk (by fun_prop)
      ((Measurable.of_eval fun r => hS₁.comp (hr r)).prodMk
        (Measurable.of_eval fun r => hθ₁.comp (hr r)))))))
  · simp [smartPathField_last_eq_dotProduct, dotProduct]
  · simp [smartPathField_last_eq_dotProduct, dotProduct]

omit [Fintype R] in
/-- The coefficients of the two fields: the covariances for two replicas, and equal variances. -/
private theorem two_fields_dotProduct (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∀ σ τ, (X[N, t, σ]) ⬝ᵥ (X[N, t, τ]) = cavityCoef N t σ ⬝ᵥ cavityCoef N t τ) ∧
      (Y[N, q]) ⬝ᵥ (Y[N, q]) = q ∧
      ∀ σ, (X[N, t, σ]) ⬝ᵥ (X[N, t, σ]) +
          ![Real.sqrt ((1 - t) / (N + 1)), 0] ⬝ᵥ ![Real.sqrt ((1 - t) / (N + 1)), 0] =
        (Y[N, q]) ⬝ᵥ (Y[N, q]) + ![0, Real.sqrt (1 - q)] ⬝ᵥ ![0, Real.sqrt (1 - q)] := by
  have hE : ![0, Real.sqrt (1 - q)] ⬝ᵥ ![0, Real.sqrt (1 - q)] = 1 - q := by
    simp [dotProduct, Real.mul_self_sqrt (sub_nonneg.2 hq.2)]
  have hY : (Y[N, q]) ⬝ᵥ (Y[N, q]) = q := by simp [dotProduct, Real.mul_self_sqrt hq.1]
  have hX (σ τ : PerceptronSpin N) :
      (X[N, t, σ]) ⬝ᵥ (X[N, t, τ]) = cavityCoef N t σ ⬝ᵥ cavityCoef N t τ := by
    simp [dotProduct]
  refine ⟨hX, hY, fun σ => ?_⟩
  rw [hX, hY, hE, add_sub_cancel]
  simpa [dotProduct, sq] using cavityCoef_dotProduct_self_add ht σ

end Fields

section Derivative

variable {N M : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t q v : ℝ} (variance : ℝ≥0) {u : ℝ → ℝ}
  {B D D₂ : ℝ} {ψ : R → ℝ → ℝ} (hψd : ∀ r, Differentiable ℝ (ψ r)) {M₀ M₁ M₂ : R → ℝ}
  (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
  {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ}
  (hf : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2)
  (hfi : ∀ᵐ ω ∂P[N, M, variance], Integrable (f ω)
    (Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)))
  (hfi₁ : Integrable (fun ω => ∫ a, |f ω a|
    ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)))
      P[N, M, variance])

/-- The derivative of `ψ r * exp u` relative to `exp u`. -/
local notation "ψ₁[" r ", " x "]" => deriv (ψ r) x + ψ r x * deriv u x

include hψd hM₀ hM₁ hf hfi hfi₁ in
/-- **The derivative (2.41), before the integration by parts.** Let `f` be an observable of the
first `M` constraints and of `n` replicas, and let `S_v = √v S + √(1 - v) θ` be the field of the
last constraint, for `0 < v < 1`. Its derivative in `v` is `S_v' = S / (2 √v) - θ / (2 √(1 - v))`.
The average of `f ∏ r, ψ r (S_v^r)` has a derivative with one term for each replica `i`, in which
`ψ i` is replaced by `S_v'^i (ψ i' + ψ i u')`, and with a term for one fresh replica. The last term
comes from the denominator, and its coefficient is `-n`. The book has `ψ r = 1`, or `ψ r = u'` for
two of the replicas (`hasDerivAt_cavity_v_deriv_mul_deriv`). -/
theorem hasDerivAt_cavity_v (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hu : SmartPathPotential u B D) :
    HasDerivAt (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
        f (ω₀[p]) (fun r => a₀[a r]) * ∏ r, ψ r (S'[M, t, q, √v, √(1 - v), p, a r])
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)))
      (∑ i, ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a r]) * S'[M, t, q, 1 / (2 * √v), -(1 / (2 * √(1 - v))), p, a i] *
            (ψ₁[i, S'[M, t, q, √v, √(1 - v), p, a i]] *
              ∏ r ∈ Finset.univ.erase i, ψ r (S'[M, t, q, √v, √(1 - v), p, a r]))
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)) -
        Fintype.card R * ∫ p, ∫ a : Option R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a (some r)]) *
            S'[M, t, q, 1 / (2 * √v), -(1 / (2 * √(1 - v))), p, a none] *
            ((∏ r, ψ r (S'[M, t, q, √v, √(1 - v), p, a (some r)])) *
              deriv u (S'[M, t, q, √v, √(1 - v), p, a none]))
          ∂(Measure.pi fun _ : Option R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) v := by
  have hψ r := (hψd r).continuous.measurable
  have hdψ r := measurable_deriv (ψ r)
  have hdu := measurable_deriv u
  have hT {κ : Type _} [Fintype κ] (x y : ℝ) {Ψ : SmartPathDisorder N M → (κ → SmartPathState N M) →
      (κ → ℝ) → (κ → ℝ) → ℝ} hΨ := integral_integral_cavity_v_eq_two_fields (Ψ := Ψ)
    hu.measurable (fun x => hu.le x) t q x y variance hΨ
  refine ((hasDerivAt_integral_prod_comp_cavity_field P[N, M, variance] (smartPathBase N M)
    (E := smartPathEnergy u t) (measurable_smartPathEnergy hu.measurable t)
    (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) measurable_fst
    (fun σ => X[N, t, σ]) (fun _ => Y[N, q]) (fun _ => ![√((1 - t) / (N + 1)), 0])
    (fun _ => ![0, √(1 - q)]) hu.differentiable hu.abs_le hu.abs_deriv_le hψd hM₀ hM₁ hf hfi hfi₁
    hv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => hT √v √(1 - v)
      (Ψ := fun ω a S θ => f ω a * ∏ r, ψ r (√v * S r + √(1 - v) * θ r)) (by fun_prop))).congr_deriv
        (congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => (hT √v √(1 - v)
          (Ψ := fun ω a S θ => f ω a * (1 / (2 * √v) * S i + -(1 / (2 * √(1 - v))) * θ i) *
            (ψ₁[i, √v * S i + √(1 - v) * θ i] *
              ∏ r ∈ Finset.univ.erase i, ψ r (√v * S r + √(1 - v) * θ r))) (by fun_prop)).symm)
          (congrArg (_ * ·) (hT √v √(1 - v) (Ψ := fun ω a S θ => f ω (fun r => a (some r)) *
            (1 / (2 * √v) * S none + -(1 / (2 * √(1 - v))) * θ none) *
              ((∏ r, ψ r (√v * S (some r) + √(1 - v) * θ (some r))) *
                deriv u (√v * S none + √(1 - v) * θ none))) (by fun_prop)).symm))

include hf hfi hfi₁ in
/-- **Eq. (2.41) for `B_v = u'(S_v^i) u'(S_v^j)`.** The first two terms contain the derivatives of
the two factors of `B_v`, together with the terms `ℓ = i` and `ℓ = j` of the sum over the replicas
of `f`. The last term has the coefficient `-n`, where the book prints `-(n + 1)`. -/
theorem hasDerivAt_cavity_v_deriv_mul_deriv (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hu : SmartPathPotential₂ u B D D₂) {i j : R} (hij : i ≠ j) :
    HasDerivAt (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
        f (ω₀[p]) (fun r => a₀[a r]) * (deriv u (S'[M, t, q, √v, √(1 - v), p, a i]) *
            deriv u (S'[M, t, q, √v, √(1 - v), p, a j]))
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)))
      ((∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a r]) * S'[M, t, q, 1 / (2 * √v), -(1 / (2 * √(1 - v))), p, a i] *
            ((deriv (deriv u) (S'[M, t, q, √v, √(1 - v), p, a i]) +
              deriv u (S'[M, t, q, √v, √(1 - v), p, a i]) *
                deriv u (S'[M, t, q, √v, √(1 - v), p, a i])) *
              deriv u (S'[M, t, q, √v, √(1 - v), p, a j]))
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) +
        (∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a r]) * S'[M, t, q, 1 / (2 * √v), -(1 / (2 * √(1 - v))), p, a j] *
            ((deriv (deriv u) (S'[M, t, q, √v, √(1 - v), p, a j]) +
              deriv u (S'[M, t, q, √v, √(1 - v), p, a j]) *
                deriv u (S'[M, t, q, √v, √(1 - v), p, a j])) *
              deriv u (S'[M, t, q, √v, √(1 - v), p, a i]))
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) +
        ∑ l ∈ (Finset.univ.erase i).erase j, ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a r]) * S'[M, t, q, 1 / (2 * √v), -(1 / (2 * √(1 - v))), p, a l] *
            (deriv u (S'[M, t, q, √v, √(1 - v), p, a l]) *
              (deriv u (S'[M, t, q, √v, √(1 - v), p, a i]) *
                deriv u (S'[M, t, q, √v, √(1 - v), p, a j])))
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)) -
        Fintype.card R * ∫ p, ∫ a : Option R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a (some r)]) *
            S'[M, t, q, 1 / (2 * √v), -(1 / (2 * √(1 - v))), p, a none] *
            (deriv u (S'[M, t, q, √v, √(1 - v), p, a (some i)]) *
              deriv u (S'[M, t, q, √v, √(1 - v), p, a (some j)]) *
              deriv u (S'[M, t, q, √v, √(1 - v), p, a none]))
          ∂(Measure.pi fun _ : Option R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) v := by
  let ψ : R → ℝ → ℝ := fun r => if r = i ∨ r = j then deriv u else fun _ => 1
  have hi : ψ i = deriv u := by simp [ψ]
  have hj : ψ j = deriv u := by simp [ψ]
  have hr {r : R} (h₁ : r ≠ i) (h₂ : r ≠ j) : ψ r = fun _ => 1 := by simp [ψ, h₁, h₂]
  have hD := (abs_nonneg _).trans (hu.abs_deriv_le 0)
  have hD₂ := (abs_nonneg _).trans (hu.abs_deriv₂_le 0)
  have hall {p : (ℝ → ℝ) → Prop} (h₁ : p (deriv u)) (h₂ : p fun _ => 1) r : p (ψ r) := by
    by_cases h : r = i ∨ r = j
    · simpa [ψ, h] using h₁
    · simpa [ψ, h] using h₂
  have h := hasDerivAt_cavity_v variance (q := q)
    (hall (p := Differentiable ℝ) hu.differentiable_deriv (differentiable_const 1))
    (M₀ := fun _ => D + 1) (M₁ := fun _ => D₂)
    (hall (p := fun g => ∀ x, |g x| ≤ D + 1) (fun x => by linarith [hu.abs_deriv_le x])
      fun x => by simpa using hD)
    (hall (p := fun g => ∀ x, |deriv g x| ≤ D₂) hu.abs_deriv₂_le fun x => by simpa using hD₂)
    hf hfi hfi₁ hv hu.toSmartPathPotential
  have hprod {T : Finset R} (h₁ : i ∈ T) (h₂ : j ∈ T) (x : R → ℝ) :
      ∏ r ∈ T, ψ r (x r) = deriv u (x i) * deriv u (x j) := by
    rw [Finset.prod_eq_mul_of_mem i j h₁ h₂ hij fun r _ h => by simp [hr h.1 h.2], hi, hj]
  have hi' (x : R → ℝ) : ∏ r ∈ Finset.univ.erase i, ψ r (x r) = deriv u (x j) := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
      fun r h h' => by simp [hr (Finset.ne_of_mem_erase h) h'], hj]
  have hj' (x : R → ℝ) : ∏ r ∈ Finset.univ.erase j, ψ r (x r) = deriv u (x i) := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
      fun r h h' => by simp [hr h' (Finset.ne_of_mem_erase h)], hi]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← add_assoc] at h
  simp only [hprod (Finset.mem_univ i) (Finset.mem_univ j), hi', hj', hi, hj] at h
  refine h.congr_deriv (congrArg (_ + · - _) (Finset.sum_congr rfl fun l hl => ?_))
  have hli := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
  have hlj := Finset.ne_of_mem_erase hl
  simp only [hprod (Finset.mem_erase.2 ⟨hli.symm, Finset.mem_univ i⟩)
    (Finset.mem_erase.2 ⟨hlj.symm, Finset.mem_univ j⟩), hr hli hlj, deriv_const, zero_add, one_mul]

/-- The difference of the covariance `R^t` of the fields `S` of two replicas and of `q`. -/
local notation "C[" a ", " b "]" => cavityCoef N t (Prod.fst (Prod.fst a)) ⬝ᵥ
  cavityCoef N t (Prod.fst (Prod.fst b)) - q

include hψd hM₀ hM₁ hf hfi hfi₁ in
/-- **The derivative (2.41), after the integration by parts.** The system is that of
`hasDerivAt_cavity_v`. The covariance of the fields `S` of two replicas is `R^t`, that of the fields
`θ` is `q`, and the derivative `S_v'` of the field of one replica has the covariance
`(R^t - q) / 2` with the field of another replica, Eq. (2.58). -/
theorem hasDerivAt_cavity_v_ibp (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hu : SmartPathPotential₂ u B D D₂)
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r))) (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r) :
    HasDerivAt (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
        f (ω₀[p]) (fun r => a₀[a r]) * ∏ r, ψ r (S'[M, t, q, √v, √(1 - v), p, a r])
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)))
      ((∑ i, ∑ j ∈ Finset.univ.erase i, ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a r]) * (C[a i, a j]) *
            (ψ₁[i, S'[M, t, q, √v, √(1 - v), p, a i]] *
              ψ₁[j, S'[M, t, q, √v, √(1 - v), p, a j]] *
              ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S'[M, t, q, √v, √(1 - v), p, a r]))
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) / 2 -
        Fintype.card R * ∑ i, ∫ p, ∫ a : Option R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a (some r)]) * (C[a (some i), a none]) *
            (ψ₁[i, S'[M, t, q, √v, √(1 - v), p, a (some i)]] *
              ∏ r ∈ Finset.univ.erase i, ψ r (S'[M, t, q, √v, √(1 - v), p, a (some r)])) *
            deriv u (S'[M, t, q, √v, √(1 - v), p, a none])
          ∂(Measure.pi fun _ : Option R => ν'[N, M, u, t, q, √v, √(1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)) +
        Fintype.card R * (Fintype.card R + 1) / 2 *
          ∫ p, ∫ a : Option (Option R) → SmartPathState N (M + 1) × ℝ,
            f (ω₀[p]) (fun r => a₀[a (some (some r))]) *
              (C[a (some none), a none]) *
              (∏ r, ψ r (S'[M, t, q, √v, √(1 - v), p, a (some (some r))])) *
              deriv u (S'[M, t, q, √v, √(1 - v), p, a (some none)]) *
              deriv u (S'[M, t, q, √v, √(1 - v), p, a none])
            ∂(Measure.pi fun _ : Option (Option R) => ν'[N, M, u, t, q, √v, √(1 - v), p])
            ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) v := by
  have hψ r := (hψd r).continuous.measurable
  have hdψ r := measurable_deriv (ψ r)
  have hdu := measurable_deriv u
  have hπ : Measurable fun s : SmartPathState N M => cavityCoef N t s.1 :=
    (measurable_of_finite fun σ : PerceptronSpin N => cavityCoef N t σ).comp measurable_fst
  obtain ⟨hX, hY, hvar⟩ := two_fields_dotProduct (N := N) ht hq
  have hT {κ : Type _} [Fintype κ] (x y : ℝ) {Ψ : SmartPathDisorder N M → (κ → SmartPathState N M) →
      (κ → ℝ) → (κ → ℝ) → ℝ} hΨ := integral_integral_cavity_v_eq_two_fields (Ψ := Ψ)
    hu.measurable (fun x => hu.le x) t q x y variance hΨ
  have h := hasDerivAt_integral_prod_comp_cavity_field_ibp P[N, M, variance] (smartPathBase N M)
    (E := smartPathEnergy u t) (measurable_smartPathEnergy hu.measurable t)
    (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) measurable_fst
    (fun σ => X[N, t, σ]) (fun _ => Y[N, q]) (fun _ => ![√((1 - t) / (N + 1)), 0])
    (fun _ => ![0, √(1 - q)]) hu.differentiable hu.abs_le hu.abs_deriv_le hψd hM₀ hM₁ hf hfi hfi₁
    (fun _ _ => by simp [dotProduct]) (fun _ _ => by simp [dotProduct]) hvar
    hu.differentiable_deriv hu.abs_deriv₂_le hψ₂d hM₂ hv
  simp only [hX, hY] at h
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => hT √v √(1 - v)
    (Ψ := fun ω a S θ => f ω a * ∏ r, ψ r (√v * S r + √(1 - v) * θ r)) (by fun_prop))).congr_deriv
      (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (· / 2) (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => (hT √v √(1 - v) (Ψ := fun ω a S θ => f ω a *
          (cavityCoef N t (a i).1 ⬝ᵥ cavityCoef N t (a j).1 - q) *
            (ψ₁[i, √v * S i + √(1 - v) * θ i] * ψ₁[j, √v * S j + √(1 - v) * θ j] *
              ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (√v * S r + √(1 - v) * θ r)))
          (by fun_prop)).symm)) (congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => (hT √v √(1 - v)
            (Ψ := fun ω a S θ => f ω (fun r => a (some r)) *
              (cavityCoef N t (a (some i)).1 ⬝ᵥ cavityCoef N t (a none).1 - q) *
              (ψ₁[i, √v * S (some i) + √(1 - v) * θ (some i)] *
                ∏ r ∈ Finset.univ.erase i, ψ r (√v * S (some r) + √(1 - v) * θ (some r))) *
              deriv u (√v * S none + √(1 - v) * θ none)) (by fun_prop)).symm)))
        (congrArg (_ * ·) (hT √v √(1 - v) (Ψ := fun ω a S θ => f ω (fun r => a (some (some r))) *
          (cavityCoef N t (a (some none)).1 ⬝ᵥ cavityCoef N t (a none).1 - q) *
          (∏ r, ψ r (√v * S (some (some r)) + √(1 - v) * θ (some (some r)))) *
          deriv u (√v * S (some none) + √(1 - v) * θ (some none)) *
          deriv u (√v * S none + √(1 - v) * θ none)) (by fun_prop)).symm))

end Derivative

/-- **Lemma 2.3.2, Eq. (2.40), general form.** Let `f` be an observable of the first `M` constraints
and let `ψ r` be bounded together with its first two derivatives. The average of
`f ∏ r, ψ r (S_v^r)` is differentiable in `v`. Let `m` bound the averages of `|f| |R - q|` at the
same `v`, for all pairs of the replicas of `f` and two fresh ones. The derivative is at most a
constant times `m` plus the average of `|f|` divided by `N + 1`. The constant does not depend on the
bound `B` for `u`. -/
theorem exists_hasDerivAt_cavity_v_abs_le_of_pair_le {N M : ℕ} {R : Type*} [Fintype R] {t q v : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (variance : ℝ≥0) {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂) {ψ : R → ℝ → ℝ}
    (hψd : ∀ r, Differentiable ℝ (ψ r)) (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r)
    {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ}
    (hf : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2)
    (hfi : ∀ᵐ ω ∂P[N, M, variance], Integrable (f ω)
      (Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)))
    (hfi₁ : Integrable (fun ω => ∫ a, |f ω a|
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)))
      P[N, M, variance]) {m : ℝ} (hm : ∀ i j : Option (Option R), i ≠ j →
        ∫ p, ∫ a : Option (Option R) → SmartPathState N M × (Fin 2 → ℝ),
          |f p.1 fun r => (a (some (some r))).1| * δ[N, q]((a i).1.1, (a j).1.1)
            ∂(Measure.pi fun _ : Option (Option R) =>
              ν[N, M, u, t, q, Real.sqrt v, Real.sqrt (1 - v), p])
            ∂(P[N, M, variance].prod γ[(Fin N ⊕ Unit) ⊕ Unit]) ≤ m) :
    ∃ y, HasDerivAt (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
        f (ω₀[p]) (fun r => a₀[a r]) *
          ∏ r, ψ r (S'[M, t, q, Real.sqrt v, Real.sqrt (1 - v), p, a r])
        ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, Real.sqrt v, Real.sqrt (1 - v), p])
        ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) y v ∧
      |y| ≤ Fintype.card R * (Fintype.card R + 1) * (1 + D) ^ 2 *
        (∏ r, (M₀ r + (M₁ r + M₀ r * D))) / 2 * (m + 1 / (N + 1) *
          ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ, |f (ω₀[p]) fun r => a₀[a r]|
            ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, Real.sqrt v, Real.sqrt (1 - v), p])
            ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) := by
  have hf' : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) × (R → ℝ) ×
      (R → ℝ) => f p.1 p.2.1 := hf.comp (by fun_prop : Measurable fun p : SmartPathDisorder N M ×
        (R → SmartPathState N M) × (R → ℝ) × (R → ℝ) => (p.1, p.2.1))
  have hW (x y : ℝ) := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    x y variance (Ψ := fun ω a S θ => f ω a * ∏ r, ψ r (x * S r + y * θ r)) (hf'.mul
      (Finset.measurable_prod _ fun r _ => (hψd r).continuous.measurable.comp (by fun_prop)))
  have hA := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    (Real.sqrt v) (Real.sqrt (1 - v)) variance (Ψ := fun ω a (_ _ : R → ℝ) => |f ω a|) hf'.norm
  dsimp only at hW hA
  simp only [hW, hA]
  obtain ⟨hX, hY, hvar⟩ := two_fields_dotProduct (N := N) ht hq
  exact exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le P[N, M, variance]
    (smartPathBase N M) (E := smartPathEnergy u t) (π := Prod.fst) (fun σ => X[N, t, σ])
    (fun _ => Y[N, q]) (fun _ => ![Real.sqrt ((1 - t) / (N + 1)), 0])
    (fun _ => ![0, Real.sqrt (1 - q)]) (d := fun σ τ => δ[N, q](σ, τ))
    (measurable_smartPathEnergy hu.measurable t)
    (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) measurable_fst
    (fun _ _ => by simp [dotProduct]) (fun _ _ => by simp [dotProduct])
    hvar
    hu.differentiable hu.differentiable_deriv hu.abs_le hu.abs_deriv_le hu.abs_deriv₂_le hψd hψ₂d
    hM₀ hM₁ hM₂ hf hfi hfi₁ hv (fun _ _ => abs_nonneg _) (fun σ τ => by
      rw [hX, hY]
      exact abs_sub_cavityCoef_dotProduct_le ht q σ τ) hm

/-- Lemma 2.3.2 for the product of the factors `u'(S_v^r)` over a set `T` of replicas, bounded by
the averages of `|f| |R - q|` for pairs of replicas. The constant depends on `|R|` and `D` only. -/
private theorem exists_hasDerivAt_cavity_v_prod_deriv_of_pair_le (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (T : Finset R) {t q v : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      q ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 → ∀ (variance : ℝ≥0) {u : ℝ → ℝ},
      (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
      (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
      (∀ᵐ ω ∂P[N, M, variance], Integrable (f ω)
        (Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω))) →
      Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R =>
        (smartPathBase N M).tilted (smartPathEnergy u t ω))) P[N, M, variance] → ∀ {m : ℝ},
      (∀ i j : Option (Option R), i ≠ j →
        ∫ p, ∫ a : Option (Option R) → SmartPathState N M × (Fin 2 → ℝ),
          |f p.1 fun r => (a (some (some r))).1| * δ[N, q]((a i).1.1, (a j).1.1)
            ∂(Measure.pi fun _ : Option (Option R) =>
              ν[N, M, u, t, q, Real.sqrt v, Real.sqrt (1 - v), p])
            ∂(P[N, M, variance].prod γ[(Fin N ⊕ Unit) ⊕ Unit]) ≤ m) →
      ∃ y, HasDerivAt (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
          f (ω₀[p]) (fun r => a₀[a r]) *
            ∏ r ∈ T, deriv u (S'[M, t, q, Real.sqrt v, Real.sqrt (1 - v), p, a r])
          ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, Real.sqrt v, Real.sqrt (1 - v), p])
          ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) y v ∧
        |y| ≤ K * (m + 1 / (N + 1) *
          ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ, |f (ω₀[p]) fun r => a₀[a r]|
            ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, Real.sqrt v, Real.sqrt (1 - v), p])
            ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) := by
  classical
  refine ⟨Fintype.card R * (Fintype.card R + 1) * (1 + |D|) ^ 2 *
    (∏ _r : R, (1 + |D| + (|D| + (1 + |D|) * |D|))) / 2, by positivity, ?_⟩
  intro N M T t q v ht hq hv variance u hd hb f hf hfi hfi₁ m hm
  obtain ⟨hu, h2d, hb3⟩ := smartPathPotential_two_of_iteratedDeriv
    hd fun j hj x => (hb j hj x).trans (le_abs_self D)
  obtain ⟨hψd, hψ₂d, hM₀, hM₁, hM₂⟩ := differentiable_and_abs_deriv_le_ite_one (p := fun r => r ∈ T)
    (B₀ := 1 + |D|) hu.differentiable_deriv h2d
    (fun x => (hu.abs_deriv_le x).trans (by linarith)) hu.abs_deriv₂_le hb3
    (by linarith [abs_nonneg D])
  have key := exists_hasDerivAt_cavity_v_abs_le_of_pair_le ht hq hv variance hu hψd hψ₂d
    (M₀ := fun _ => 1 + |D|) (M₁ := fun _ => |D|) (M₂ := fun _ => |D|) hM₀ hM₁ hM₂ hf hfi hfi₁ hm
  simpa only [Fintype.prod_ite_mem] using key

/-- **Lemma 2.3.2, Eq. (2.40), interior Hölder exponents.** The weight is the product of the factors
`u'(S_v^r)` over an arbitrary set `T` of replicas. The book has the two cases `T = ∅` (`B_v ≡ 1`)
and `T = {1, 2}` (`B_v = u'(S_v¹) u'(S_v²)`). Under (2.7), the constant `K ≥ 0` depends on `|R|` and
`D` only. For conjugate `p₁, p₂` the derivative of `ν_{t,v}(B_v f)` is at most `K` times the product
of the two Hölder moments plus the first moment divided by `N + 1`. -/
theorem exists_hasDerivAt_cavity_v_prod_deriv_holder
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) (T : Finset R),
        ∀ {t q v : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        v ∈ Set.Ioo (0 : ℝ) 1 → ∀ (variance : ℝ≥0)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
        (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
        ∀ {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
        (∀ᵐ ω ∂P[N, M, variance], Integrable (fun a => |f ω a| ^ p₁)
          (Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω))) →
        Integrable (fun ω => ∫ a, |f ω a| ^ p₁
          ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)))
          P[N, M, variance] →
        ∃ d',
          HasDerivAt
            (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                f (ω₀[p]) (fun r => a₀[a r]) *
                  ∏ r ∈ T, deriv u (S'[M, t, q, √v, √(1 - v), p, a r])
              ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
              ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)))
            d' v ∧
          |d'| ≤ K *
            ((∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                |f (ω₀[p]) fun r => a₀[a r]| ^ p₁
                  ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
                ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) ^ (1 / p₁) *
              (∫ p, ∫ a : Fin 2 → SmartPathState N (M + 1) × ℝ,
                δ[N, q]((a 0).1.1, (a 1).1.1) ^ p₂
                ∂(Measure.pi fun _ : Fin 2 => ν'[N, M, u, t, q, √v, √(1 - v), p])
                ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) ^ (1 / p₂) +
              1 / (N + 1) *
                ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                  |f (ω₀[p]) fun r => a₀[a r]|
                    ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
                ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) := by
  obtain ⟨K, hK, key⟩ := exists_hasDerivAt_cavity_v_prod_deriv_of_pair_le R D
  refine ⟨K, hK, ?_⟩
  intro N M T t q v ht hq hv variance u hd hb f hf p₁ p₂ hp hfp hfp₁
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_rpow P[N, M, variance]
    (μ := smartPathBase N M) (measurable_smartPathEnergy hu.measurable t) hf hp.lt.le hfp hfp₁
  have hA := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    √v √(1 - v) variance (Ψ := fun ω a (_ _ : R → ℝ) => |f ω a| ^ p₁)
    ((hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).norm.pow_const p₁)
  have hB := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    √v √(1 - v) variance (Ψ := fun (_ : SmartPathDisorder N M) a
      (_ _ : Fin 2 → ℝ) => δ[N, q]((a 0).1, (a 1).1) ^ p₂)
    ((measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop)).pow_const p₂)
  exact key N M T ht hq hv variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_holder
      P[N, M, variance] γ[(Fin N ⊕ Unit) ⊕ Unit] (smartPathBase N M) γ[Fin 2]
      (E := smartPathEnergy u t) (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w a => u (S[N, t, q, √v, √(1 - v), w, a]))
      (hu.measurable.comp (measurable_two_fields t q _ _)) (fun _ _ => hu.abs_le _)
      (d := fun a b : SmartPathState N M => δ[N, q](a.1, b.1))
      (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _) hp hfp
      hfp₁).trans_eq (congrArg₂ (fun x y => x ^ (1 / p₁) * y ^ (1 / p₂)) hA.symm hB.symm)

/-- **Lemma 2.3.2, Eq. (2.40), `(1, ∞)` endpoint**, for the product of `u'(S_v^r)` over any set `T`
of replicas. -/
theorem exists_hasDerivAt_cavity_v_prod_deriv_first_moment
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) (T : Finset R),
        ∀ {t q v : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        v ∈ Set.Ioo (0 : ℝ) 1 → ∀ (variance : ℝ≥0)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
        (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
        (∀ᵐ ω ∂P[N, M, variance], Integrable (f ω)
          (Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω))) →
        Integrable (fun ω => ∫ a, |f ω a|
          ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)))
          P[N, M, variance] →
        ∃ d',
          HasDerivAt
            (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                f (ω₀[p]) (fun r => a₀[a r]) *
                  ∏ r ∈ T, deriv u (S'[M, t, q, √v, √(1 - v), p, a r])
              ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
              ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)))
            d' v ∧
          |d'| ≤ K * ((2 + 1 / (N + 1)) *
            ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
              |f (ω₀[p]) fun r => a₀[a r]|
                ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
                ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) := by
  obtain ⟨K, hK, key⟩ := exists_hasDerivAt_cavity_v_prod_deriv_of_pair_le R D
  refine ⟨K, hK, ?_⟩
  intro N M T t q v ht hq hv variance u hd hb f hf hfi hfi₁
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hA := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    √v √(1 - v) variance (Ψ := fun ω a (_ _ : R → ℝ) => |f ω a|)
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).norm
  obtain ⟨y, hy, hyb⟩ := key N M T ht hq hv variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_first_moment
      P[N, M, variance] γ[(Fin N ⊕ Unit) ⊕ Unit] (smartPathBase N M) γ[Fin 2]
      (E := smartPathEnergy u t) (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf hfi hfi₁
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w a => u (S[N, t, q, √v, √(1 - v), w, a]))
      (hu.measurable.comp (measurable_two_fields t q _ _)) (fun _ _ => hu.abs_le _)
      (d := fun a b : SmartPathState N M => δ[N, q](a.1, b.1))
      (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
      (fun _ _ => abs_nonneg _) fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _).trans_eq
        (congrArg (· * 2) hA.symm)
  exact ⟨y, hy, hyb.trans_eq (by rw [mul_comm _ (2 : ℝ), ← add_mul])⟩

/-- **Lemma 2.3.2, Eq. (2.40), `(∞, 1)` endpoint**, for the product of `u'(S_v^r)` over any set `T`
of replicas. -/
theorem exists_hasDerivAt_cavity_v_prod_deriv_of_ae_abs_le
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) (T : Finset R),
        ∀ {t q v : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        v ∈ Set.Ioo (0 : ℝ) 1 → ∀ (variance : ℝ≥0)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
        (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
        ∀ {M_f : ℝ},
        (∀ᵐ ω ∂P[N, M, variance], ∀ᵐ a
          ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)),
            |f ω a| ≤ M_f) →
        ∃ d',
          HasDerivAt
            (fun v => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                f (ω₀[p]) (fun r => a₀[a r]) *
                  ∏ r ∈ T, deriv u (S'[M, t, q, √v, √(1 - v), p, a r])
              ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
              ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)))
            d' v ∧
          |d'| ≤ K *
            (M_f * (∫ p, ∫ a : Fin 2 → SmartPathState N (M + 1) × ℝ,
                δ[N, q]((a 0).1.1, (a 1).1.1)
                  ∂(Measure.pi fun _ : Fin 2 => ν'[N, M, u, t, q, √v, √(1 - v), p])
                ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) +
              1 / (N + 1) *
                ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                  |f (ω₀[p]) fun r => a₀[a r]|
                    ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, √v, √(1 - v), p])
                ∂(P[N, M + 1, variance].prod (gaussianReal 0 1))) := by
  obtain ⟨K, hK, key⟩ := exists_hasDerivAt_cavity_v_prod_deriv_of_pair_le R D
  refine ⟨K, hK, ?_⟩
  intro N M T t q v ht hq hv variance u hd hb f hf M_f  hOld
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le
    (measurable_smartPathEnergy hu.measurable t) hf hOld
  have hB := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    √v √(1 - v) variance (Ψ := fun (_ : SmartPathDisorder N M) a
      (_ _ : Fin 2 → ℝ) => δ[N, q]((a 0).1, (a 1).1))
    (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
  exact key N M T ht hq hv variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_of_ae_abs_le
      P[N, M, variance] γ[(Fin N ⊕ Unit) ⊕ Unit] (smartPathBase N M) γ[Fin 2]
      (E := smartPathEnergy u t) (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w a => u (S[N, t, q, √v, √(1 - v), w, a]))
      (hu.measurable.comp (measurable_two_fields t q _ _)) (fun _ _ => hu.abs_le _)
      (d := fun a b : SmartPathState N M => δ[N, q](a.1, b.1))
      (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _)
      hOld).trans_eq (congrArg (M_f * ·) hB.symm)

end SpinGlasses

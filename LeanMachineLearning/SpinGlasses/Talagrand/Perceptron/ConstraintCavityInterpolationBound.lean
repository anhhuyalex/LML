/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityRotation
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityDecomposition

/-!
# The derivative of the cavity in `M` (Lemma 2.3.2)

Talagrand Section 2.3, Lemma 2.3.2, Eq. (2.40). The last of `M + 1` constraints has the field
`S_v = √v S + √(1 - v) θ`, where `S` is the field of the smart path and `θ = √q z + √(1 - q) ξ` does
not depend on the spins. The lemma bounds the derivative in `v` of the average of `f B_v`, where `f`
is an observable of the first `M` constraints and `B_v` is a product of factors `u'(S_v^r)`.

The field `S_v` interpolates between two Gaussian fields of the variance one, and `u (S_v)` is a new
term in the energy of the system with `M` constraints. The lemma is therefore a case of
`exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le`. The covariances of `S` and `θ` for two
replicas differ by at most `|R - q| + 1 / (N + 1)`, where `R` is the overlap.

## Main declarations

* `SpinGlasses.integral_integral_cavity_v_eq_two_fields`: the average with the field `S_v` is the
  average with `M` constraints and a new field that interpolates between two Gaussian fields.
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

/-- The field `x S + y θ` in the coordinates of the shared Gaussian vector `w` and of the state
`a`. -/
local notation "S[" N ", " t ", " q ", " x ", " y ", " w ", " a "]" =>
  x * (X[N, t, Prod.fst (Prod.fst a)] ⬝ᵥ w +
      ![Real.sqrt ((1 - t) / (N + 1)), 0] ⬝ᵥ Prod.snd a) +
    y * (Y[N, q] ⬝ᵥ w + ![0, Real.sqrt (1 - q)] ⬝ᵥ Prod.snd a)

/-- The field `x S + y θ` for the disorder `p` and the state `a` with `M + 1` constraints. -/
local notation "S'[" M ", " t ", " q ", " x ", " y ", " p ", " a "]" =>
  x * smartPathField t (Prod.fst p) (Prod.fst a) (Fin.last M) +
    y * (Real.sqrt q * Prod.snd p + Real.sqrt (1 - q) * Prod.snd a)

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
fields `S` and `θ` are linear in a standard Gaussian vector `w` that the replicas share, and in a
standard Gaussian vector with two coordinates that they do not share. -/
theorem integral_integral_cavity_v_eq_two_fields (hu : Measurable u) (hD : ∀ x, u x ≤ D)
    (t q x y : ℝ) (variance : ℝ≥0)
    {Ψ : SmartPathDisorder N M → (R → SmartPathState N M) → (R → ℝ) → ℝ}
    (hΨ : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) × (R → ℝ) =>
      Ψ p.1 p.2.1 p.2.2) :
    ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
        Ψ (ω₀[p]) (fun r => a₀[a r]) (fun r => S'[M, t, q, x, y, p, a r])
        ∂(Measure.pi fun _ : R => ν'[N, M, u, t, q, x, y, p])
        ∂(P[N, M + 1, variance].prod (gaussianReal 0 1)) =
      ∫ p, ∫ a : R → SmartPathState N M × (Fin 2 → ℝ),
        Ψ p.1 (fun r => (a r).1) (fun r => S[N, t, q, x, y, p.2, a r])
        ∂(Measure.pi fun _ : R => ν[N, M, u, t, q, x, y, p])
        ∂(P[N, M, variance].prod γ[(Fin N ⊕ Unit) ⊕ Unit]) := by
  have hS := measurable_two_fields (N := N) (M := M) t q x y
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
    (G := fun p a => Ψ p.1 (fun r => (a r).1) (fun r => S[N, t, q, x, y, p.2, a r]))
    (hΨ.comp ((measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk (by fun_prop)
      (Measurable.of_eval fun r => hS.comp (by fun_prop : Measurable fun p :
        (SmartPathDisorder N M × ((Fin N ⊕ Unit) ⊕ Unit → ℝ)) ×
          (R → SmartPathState N M × (Fin 2 → ℝ)) => (p.1.2, p.2 r)))))))
  · simp [smartPathField_last_eq_dotProduct, dotProduct]
  · simp [smartPathField_last_eq_dotProduct, dotProduct]

end Fields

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
  have hf' : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) × (R → ℝ) =>
      f p.1 p.2.1 := hf.comp (by fun_prop : Measurable fun p : SmartPathDisorder N M ×
        (R → SmartPathState N M) × (R → ℝ) => (p.1, p.2.1))
  have hW (x y : ℝ) := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    x y variance (Ψ := fun ω a S => f ω a * ∏ r, ψ r (S r)) (hf'.mul
      (Finset.measurable_prod _ fun r _ => (hψd r).continuous.measurable.comp (by fun_prop)))
  have hA := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    (Real.sqrt v) (Real.sqrt (1 - v)) variance (Ψ := fun ω a (_ : R → ℝ) => |f ω a|) hf'.norm
  dsimp only at hW hA
  simp only [hW, hA]
  have hE : ![0, Real.sqrt (1 - q)] ⬝ᵥ ![0, Real.sqrt (1 - q)] = 1 - q := by
    simp [dotProduct, Real.mul_self_sqrt (sub_nonneg.2 hq.2)]
  have hY : (Y[N, q]) ⬝ᵥ (Y[N, q]) = q := by simp [dotProduct, Real.mul_self_sqrt hq.1]
  have hX (σ τ : PerceptronSpin N) :
      (X[N, t, σ]) ⬝ᵥ (X[N, t, τ]) = cavityCoef N t σ ⬝ᵥ cavityCoef N t τ := by
    simp [dotProduct]
  exact exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le P[N, M, variance]
    (smartPathBase N M) (E := smartPathEnergy u t) (π := Prod.fst) (fun σ => X[N, t, σ])
    (fun _ => Y[N, q]) (fun _ => ![Real.sqrt ((1 - t) / (N + 1)), 0])
    (fun _ => ![0, Real.sqrt (1 - q)]) (d := fun σ τ => δ[N, q](σ, τ))
    (measurable_smartPathEnergy hu.measurable t)
    (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) measurable_fst
    (fun _ _ => by simp [dotProduct]) (fun _ _ => by simp [dotProduct])
    (fun σ => by
      rw [hX, hY, hE, add_sub_cancel]
      simpa [dotProduct, sq] using cavityCoef_dotProduct_self_add ht σ)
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
        let P₀ := smartPathDisorder (Measure.pi fun _ : Fin M =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₀ (ω : SmartPathDisorder N M) :=
          (smartPathBase N M).tilted (smartPathEnergy u t ω)
        let Pfull := (smartPathDisorder (Measure.pi fun _ : Fin (M + 1) =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance).prod (gaussianReal 0 1)
        let S_v (v' : ℝ) (p : SmartPathDisorder N (M + 1) × ℝ)
            (x : SmartPathState N (M + 1) × ℝ) : ℝ :=
          Real.sqrt v' * smartPathField t p.1 x.1 (Fin.last M) +
            Real.sqrt (1 - v') * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2)
        let νfull (v' : ℝ) (p : SmartPathDisorder N (M + 1) × ℝ) :=
          ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)).tilted
            fun x : SmartPathState N (M + 1) × ℝ =>
              smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
                (x.1.1, Fin.init x.1.2) + u (S_v v' p x)
        let f_ext (p : SmartPathDisorder N (M + 1) × ℝ)
            (a : R → SmartPathState N (M + 1) × ℝ) : ℝ :=
          f ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
            (fun r => ((a r).1.1, Fin.init (a r).1.2))
        let d_spin (σ τ : PerceptronSpin N) : ℝ :=
          |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
            ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|
        (∀ᵐ ω ∂P₀, Integrable (fun a => |f ω a| ^ p₁) (Measure.pi fun _ : R => μ₀ ω)) →
        Integrable (fun ω => ∫ a, |f ω a| ^ p₁ ∂(Measure.pi fun _ : R => μ₀ ω)) P₀ →
        ∃ d',
          HasDerivAt
            (fun v' => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                f_ext p a * ∏ r ∈ T, deriv u (S_v v' p (a r))
              ∂(Measure.pi fun _ : R => νfull v' p) ∂Pfull)
            d' v ∧
          |d'| ≤ K *
            ((∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                |f_ext p a| ^ p₁ ∂(Measure.pi fun _ : R => νfull v p) ∂Pfull) ^ (1 / p₁) *
              (∫ p, ∫ a : Fin 2 → SmartPathState N (M + 1) × ℝ,
                d_spin (a 0).1.1 (a 1).1.1 ^ p₂
                ∂(Measure.pi fun _ : Fin 2 => νfull v p) ∂Pfull) ^ (1 / p₂) +
              1 / (N + 1) *
                ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                  |f_ext p a| ∂(Measure.pi fun _ : R => νfull v p) ∂Pfull) := by
  obtain ⟨K, hK, key⟩ := exists_hasDerivAt_cavity_v_prod_deriv_of_pair_le R D
  refine ⟨K, hK, ?_⟩
  intro N M T t q v ht hq hv variance u hd hb f hf p₁ p₂ hp P₀ μ₀ Pfull S_v νfull f_ext d_spin hfp
    hfp₁
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_rpow P₀
    (μ := smartPathBase N M) (measurable_smartPathEnergy hu.measurable t) hf hp.lt.le hfp hfp₁
  have hA := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    (Real.sqrt v) (Real.sqrt (1 - v)) variance (Ψ := fun ω a (_ : R → ℝ) => |f ω a| ^ p₁)
    ((hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).norm.pow_const p₁)
  have hB := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    (Real.sqrt v) (Real.sqrt (1 - v)) variance (Ψ := fun (_ : SmartPathDisorder N M) a
      (_ : Fin 2 → ℝ) => d_spin (a 0).1 (a 1).1 ^ p₂)
    ((measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop)).pow_const p₂)
  exact key N M T ht hq hv variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_holder P₀ γ[(Fin N ⊕ Unit) ⊕ Unit]
      (smartPathBase N M) γ[Fin 2] (E := smartPathEnergy u t)
      (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w a => u (S[N, t, q, Real.sqrt v, Real.sqrt (1 - v), w, a]))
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
        let P₀ := smartPathDisorder (Measure.pi fun _ : Fin M =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₀ (ω : SmartPathDisorder N M) :=
          (smartPathBase N M).tilted (smartPathEnergy u t ω)
        let Pfull := (smartPathDisorder (Measure.pi fun _ : Fin (M + 1) =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance).prod (gaussianReal 0 1)
        let S_v (v' : ℝ) (p : SmartPathDisorder N (M + 1) × ℝ)
            (x : SmartPathState N (M + 1) × ℝ) : ℝ :=
          Real.sqrt v' * smartPathField t p.1 x.1 (Fin.last M) +
            Real.sqrt (1 - v') * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2)
        let νfull (v' : ℝ) (p : SmartPathDisorder N (M + 1) × ℝ) :=
          ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)).tilted
            fun x : SmartPathState N (M + 1) × ℝ =>
              smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
                (x.1.1, Fin.init x.1.2) + u (S_v v' p x)
        let f_ext (p : SmartPathDisorder N (M + 1) × ℝ)
            (a : R → SmartPathState N (M + 1) × ℝ) : ℝ :=
          f ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
            (fun r => ((a r).1.1, Fin.init (a r).1.2))
        (∀ᵐ ω ∂P₀, Integrable (f ω) (Measure.pi fun _ : R => μ₀ ω)) →
        Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ₀ ω)) P₀ →
        ∃ d',
          HasDerivAt
            (fun v' => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                f_ext p a * ∏ r ∈ T, deriv u (S_v v' p (a r))
              ∂(Measure.pi fun _ : R => νfull v' p) ∂Pfull)
            d' v ∧
          |d'| ≤ K * ((2 + 1 / (N + 1)) *
            ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
              |f_ext p a| ∂(Measure.pi fun _ : R => νfull v p) ∂Pfull) := by
  obtain ⟨K, hK, key⟩ := exists_hasDerivAt_cavity_v_prod_deriv_of_pair_le R D
  refine ⟨K, hK, ?_⟩
  intro N M T t q v ht hq hv variance u hd hb f hf P₀ μ₀ Pfull S_v νfull f_ext hfi hfi₁
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hA := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    (Real.sqrt v) (Real.sqrt (1 - v)) variance (Ψ := fun ω a (_ : R → ℝ) => |f ω a|)
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).norm
  obtain ⟨y, hy, hyb⟩ := key N M T ht hq hv variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_first_moment P₀ γ[(Fin N ⊕ Unit) ⊕ Unit]
      (smartPathBase N M) γ[Fin 2] (E := smartPathEnergy u t)
      (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf hfi hfi₁
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w a => u (S[N, t, q, Real.sqrt v, Real.sqrt (1 - v), w, a]))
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
        let P₀ := smartPathDisorder (Measure.pi fun _ : Fin M =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₀ (ω : SmartPathDisorder N M) :=
          (smartPathBase N M).tilted (smartPathEnergy u t ω)
        let Pfull := (smartPathDisorder (Measure.pi fun _ : Fin (M + 1) =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance).prod (gaussianReal 0 1)
        let S_v (v' : ℝ) (p : SmartPathDisorder N (M + 1) × ℝ)
            (x : SmartPathState N (M + 1) × ℝ) : ℝ :=
          Real.sqrt v' * smartPathField t p.1 x.1 (Fin.last M) +
            Real.sqrt (1 - v') * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2)
        let νfull (v' : ℝ) (p : SmartPathDisorder N (M + 1) × ℝ) :=
          ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)).tilted
            fun x : SmartPathState N (M + 1) × ℝ =>
              smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
                (x.1.1, Fin.init x.1.2) + u (S_v v' p x)
        let f_ext (p : SmartPathDisorder N (M + 1) × ℝ)
            (a : R → SmartPathState N (M + 1) × ℝ) : ℝ :=
          f ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
            (fun r => ((a r).1.1, Fin.init (a r).1.2))
        let d_spin (σ τ : PerceptronSpin N) : ℝ :=
          |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
            ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|
        (∀ᵐ ω ∂P₀, ∀ᵐ a ∂(Measure.pi fun _ : R => μ₀ ω), |f ω a| ≤ M_f) →
        ∃ d',
          HasDerivAt
            (fun v' => ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                f_ext p a * ∏ r ∈ T, deriv u (S_v v' p (a r))
              ∂(Measure.pi fun _ : R => νfull v' p) ∂Pfull)
            d' v ∧
          |d'| ≤ K *
            (M_f * (∫ p, ∫ a : Fin 2 → SmartPathState N (M + 1) × ℝ,
                d_spin (a 0).1.1 (a 1).1.1 ∂(Measure.pi fun _ : Fin 2 => νfull v p) ∂Pfull) +
              1 / (N + 1) *
                ∫ p, ∫ a : R → SmartPathState N (M + 1) × ℝ,
                  |f_ext p a| ∂(Measure.pi fun _ : R => νfull v p) ∂Pfull) := by
  obtain ⟨K, hK, key⟩ := exists_hasDerivAt_cavity_v_prod_deriv_of_pair_le R D
  refine ⟨K, hK, ?_⟩
  intro N M T t q v ht hq hv variance u hd hb f hf M_f P₀ μ₀ Pfull S_v νfull f_ext d_spin hOld
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le
    (measurable_smartPathEnergy hu.measurable t) hf hOld
  have hB := integral_integral_cavity_v_eq_two_fields hu.measurable (fun x => hu.le x) t q
    (Real.sqrt v) (Real.sqrt (1 - v)) variance (Ψ := fun (_ : SmartPathDisorder N M) a
      (_ : Fin 2 → ℝ) => d_spin (a 0).1 (a 1).1)
    (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
  exact key N M T ht hq hv variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_of_ae_abs_le P₀ γ[(Fin N ⊕ Unit) ⊕ Unit]
      (smartPathBase N M) γ[Fin 2] (E := smartPathEnergy u t)
      (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w a => u (S[N, t, q, Real.sqrt v, Real.sqrt (1 - v), w, a]))
      (hu.measurable.comp (measurable_two_fields t q _ _)) (fun _ _ => hu.abs_le _)
      (d := fun a b : SmartPathState N M => δ[N, q](a.1, b.1))
      (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _)
      hOld).trans_eq (congrArg (M_f * ·) hB.symm)

end SpinGlasses

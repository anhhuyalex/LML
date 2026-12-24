/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TrigSquareParam
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedRotationBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization

/-!
# Decoupling a Gaussian constraint from a Gibbs state

An old system with the Gibbs laws `μ.tilted (E ω)` receives one new term `u (S)` in its energy. The
field `S` of the old state `a` is Gaussian, with a part `X (π a) ⬝ᵥ w` that all replicas share and a
part `b ⬝ᵥ ξ` that is drawn again for each replica, and has the same variance `v` for every state.
If the covariance `X (π a) ⬝ᵥ X (π a')` of two replicas is close to a constant `q`, then `S` can be
replaced by the field `√q z + √(v - q) ξ`, which does not depend on the old state. The proof rotates
one field into the other and bounds the derivative in the angle.

## Main declarations

* `MeasureTheory.integral_integral_pi_tilted_eq_of_split`: a system whose energy is a sum of an old
  energy and of one new term.
* `MeasureTheory.integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod`: the old and the
  new averages of `|f|`, for an old observable `f`, differ by at most a factor `exp (2 n B)`, if the
  new term of the energy is at most `B`.
* `MeasureTheory.integral_integral_pi_tilted_prod_abs_le_exp_mul`: the averages of `|f|` for two
  new terms of the energy, both at most `B`, differ by at most a factor `exp (4 n B)`.
* `MeasureTheory.integral_integral_pi_tilted_prod_abs_mul_le_first_moment`, `…_holder` and
  `…_of_ae_abs_le`: Hölder bounds, in the new system, for the average of `|f| d`, where `d` depends
  on two replicas of the old state.
* `ProbabilityTheory.abs_integral_prod_comp_cavity_field_sub_le`: the new average of
  `f ∏ r, ψ r (S r)` is close to the old average of `f` times the average of `∏ r, ψ r` for the
  decoupled fields.
* `ProbabilityTheory.abs_integral_mul_comp_mul_comp_cavity_field_sub_le`: the difference between the
  new averages of `f φ (S r₁) φ (S r₂)` and of `f`, times a constant, is bounded by the new averages
  of `|f| d`, where `d` controls the distance of the covariance from `q`.
* `ProbabilityTheory.exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le`: the derivative of
  the interpolation `√v S + √(1 - v) S'` between two fields, bounded by averages at the same `v`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MeasureTheory

section NewTerm

variable {Ω W α β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace α]
  [MeasurableSpace β] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure W)
  [IsProbabilityMeasure ρ] (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] (γ : Measure β)
  [IsProbabilityMeasure γ] {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
  (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) {B : ℝ} {f : Ω → (ι → α) → ℝ}
  (hf : Measurable fun p : Ω × (ι → α) => f p.1 p.2)
  (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : ι => μ.tilted (E ω)))
  (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P)

include hE hEi hf hfi hfi₁ in
/-- **Old observables under a bounded new term of the energy.** Attach independent coordinates with
the law `γ` to every replica, and add to the energy a term `V w` with `|V w| ≤ B`, where `w` is new
disorder with the law `ρ`. An old observable `f` whose average of `|f|` is integrable keeps this
property, and the old average of `|f|` is at most `exp (2 |ι| B)` times the new one. -/
theorem integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod {V : W → α × β → ℝ}
    (hV : Measurable fun p : W × (α × β) => V p.1 p.2) (hVb : ∀ w x, |V w x| ≤ B) :
    (∀ᵐ p ∂P.prod ρ, Integrable (fun a : ι → α × β => f p.1 fun r => (a r).1)
      (Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted (V p.2))) ∧
    Integrable (fun p : Ω × W => ∫ a : ι → α × β, |f p.1 fun r => (a r).1|
      ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted (V p.2))) (P.prod ρ) ∧
    ∫ ω, ∫ a, |f ω a| ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P ≤
      Real.exp (2 * (Fintype.card ι : ℝ) * B) *
        ∫ p : Ω × W, ∫ a : ι → α × β, |f p.1 fun r => (a r).1|
          ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted (V p.2)) ∂(P.prod ρ) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hVm w : Measurable (V w) := hV.comp measurable_prodMk_left
  have hfm ω : Measurable (f ω) := hf.comp measurable_prodMk_left
  have hfst : Measurable fun (a : ι → α × β) r => (a r).1 := by fun_prop
  have hlift := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ρ)).ae hfi |>.mono fun p hp =>
    integrable_pi_tilted_prod_fst_abs_and_le (μ.tilted (E p.1)) γ (hVm p.2) (hVb p.2)
      Function.injective_id hp
  have hm : Measurable fun q : (Ω × W) × (ι → α × β) => |f q.1.1 fun r => (q.2 r).1| := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using (hf.comp (by fun_prop :
      Measurable fun q : (Ω × W) × (ι → α × β) => (q.1.1, fun r => (q.2 r).1))).norm
  have hint : Integrable (fun p : Ω × W => ∫ a : ι → α × β, |f p.1 fun r => (a r).1|
      ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted (V p.2))) (P.prod ρ) :=
    ((hfi₁.comp_fst ρ).const_mul _).mono' (measurable_integral_pi_tilted_prod_tilted μ γ hE hEi
      (V := fun p => V p.2) (hV.comp (by fun_prop :
        Measurable fun p : (Ω × W) × (α × β) => (p.1.2, p.2))) hm).aestronglyMeasurable
      (hlift.mono fun p hp => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact hp.2)
  refine ⟨hlift.mono fun p hp => (integrable_norm_iff ((hfm p.1).comp
    hfst).aestronglyMeasurable).1 hp.1, hint, ?_⟩
  rw [← integral_prod_fun_fst_of_isProbabilityMeasure P ρ, ← integral_const_mul]
  refine integral_mono_ae (hfi₁.comp_fst ρ) (hint.const_mul _) (hlift.mono fun p hp => ?_)
  have h := integral_pi_tilted_le_exp_mul_of_abs_sub_le (μ := (μ.tilted (E p.1)).prod γ)
    (E₀ := V p.2) (E₁ := 0) (integrable_exp_of_ae_le (C := B) (hVm p.2).aemeasurable
      (ae_of_all _ fun x => le_of_abs_le (hVb _ x))) (measurable_const.sub (hVm p.2)) (C := B)
    (fun x => by simpa using hVb p.2 x) (fun _ => abs_nonneg _) hp.1
  have h0 := integral_pi_tilted_comp_of_measurePreserving (R := ι) (e := 0)
    (f := fun a => |f p.1 a|) (measurePreserving_fst (μ := μ.tilted (E p.1)) (ν := γ))
    aemeasurable_const
    (by simpa only [Real.norm_eq_abs] using (hfm p.1).norm.aestronglyMeasurable)
  simp only [tilted_zero, Pi.zero_comp] at h h0
  exact h0.symm.trans_le h

include hE hEi hf hfi hfi₁ in
/-- **Comparison of two bounded new terms of the energy.** The averages of `|f|`, for an old
observable `f`, with the new terms `V` and `V'` differ by at most a factor `exp (4 |ι| B)`, if both
terms are at most `B`. -/
theorem integral_integral_pi_tilted_prod_abs_le_exp_mul {V V' : W → α × β → ℝ}
    (hV : Measurable fun p : W × (α × β) => V p.1 p.2) (hVb : ∀ w x, |V w x| ≤ B)
    (hV' : Measurable fun p : W × (α × β) => V' p.1 p.2) (hVb' : ∀ w x, |V' w x| ≤ B) :
    ∫ p : Ω × W, ∫ a : ι → α × β, |f p.1 fun r => (a r).1|
        ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted (V p.2)) ∂(P.prod ρ) ≤
      Real.exp (4 * (Fintype.card ι : ℝ) * B) *
        ∫ p : Ω × W, ∫ a : ι → α × β, |f p.1 fun r => (a r).1|
          ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted (V' p.2)) ∂(P.prod ρ) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  obtain ⟨-, h₁, -⟩ := integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod P ρ μ γ
    hE hEi hf hfi hfi₁ hV hVb
  obtain ⟨h, h₂, -⟩ := integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod P ρ μ γ
    hE hEi hf hfi hfi₁ hV' hVb'
  rw [← integral_const_mul]
  refine integral_mono_ae h₁ (h₂.const_mul _) (h.mono fun p hp => ?_)
  have hVm := hV.comp (measurable_prodMk_left (x := p.2))
  have hVm' := hV'.comp (measurable_prodMk_left (x := p.2))
  refine (integral_pi_tilted_le_exp_mul_of_abs_sub_le (μ := (μ.tilted (E p.1)).prod γ)
    (E₀ := V' p.2) (E₁ := V p.2) (integrable_exp_of_ae_le (C := B) hVm'.aemeasurable
      (ae_of_all _ fun x => le_of_abs_le (hVb' _ x))) (hVm.sub hVm') (C := 2 * B)
    (fun x => (abs_sub _ _).trans ((add_le_add (hVb _ x) (hVb' _ x)).trans_eq (two_mul B).symm))
    (fun _ => abs_nonneg _) hp.abs).trans_eq ?_
  rw [show 2 * (Fintype.card ι : ℝ) * (2 * B) = 4 * Fintype.card ι * B by ring]

omit [IsProbabilityMeasure P] in
include hE hEi hf hfi hfi₁ in
/-- The new average of an old observable `f` times bounded functions `ψ r` of a field `S` is a
measurable function of the disorder, and is integrable. The new term of the energy is `u (S)`. -/
theorem measurable_and_integrable_integral_pi_tilted_prod_mul_prod_comp {S : W → α × β → ℝ}
    (hS : Measurable fun p : W × (α × β) => S p.1 p.2) {u : ℝ → ℝ} (hu : Measurable u)
    (hB : ∀ x, |u x| ≤ B) {ψ : ι → ℝ → ℝ} (hψ : ∀ r, Measurable (ψ r)) {M : ι → ℝ}
    (hM : ∀ r x, |ψ r x| ≤ M r) :
    Measurable (fun p : Ω × W => ∫ a : ι → α × β,
      f p.1 (fun r => (a r).1) * ∏ r, ψ r (S p.2 (a r))
        ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted fun x => u (S p.2 x))) ∧
    Integrable (fun p : Ω × W => ∫ a : ι → α × β,
      f p.1 (fun r => (a r).1) * ∏ r, ψ r (S p.2 (a r))
        ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted fun x => u (S p.2 x)))
      (P.prod ρ) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hm : Measurable fun q : (Ω × W) × (ι → α × β) =>
      f q.1.1 (fun r => (q.2 r).1) * ∏ r, ψ r (S q.1.2 (q.2 r)) :=
    (hf.comp (by fun_prop :
      Measurable fun q : (Ω × W) × (ι → α × β) => (q.1.1, fun r => (q.2 r).1))).mul
      (Finset.measurable_prod _ fun r _ => (hψ r).comp (hS.comp (by fun_prop :
        Measurable fun q : (Ω × W) × (ι → α × β) => (q.1.2, q.2 r))))
  have hJ := measurable_integral_pi_tilted_prod_tilted μ γ hE hEi
    (V := fun p : Ω × W => fun x => u (S p.2 x)) (hu.comp (hS.comp (by fun_prop :
      Measurable fun p : (Ω × W) × (α × β) => (p.1.2, p.2))))
    (F := fun p a => f p.1 (fun r => (a r).1) * ∏ r, ψ r (S p.2 (a r))) hm
  refine ⟨hJ, ((hfi₁.comp_fst ρ).const_mul
    ((∏ r, M r) * Real.exp (2 * (Fintype.card ι : ℝ) * B))).mono' hJ.aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst (μ := P) (ν := ρ)).ae hfi |>.mono fun p hp => ?_)⟩
  exact abs_integral_pi_tilted_prod_fst_mul_le (μ.tilted (E p.1)) γ
    (hu.comp (hS.comp measurable_prodMk_left)) (fun _ => hB _) Function.injective_id hp
    (fun a : ι → α × β => ∏ r, ψ r (S p.2 (a r))) (M_H := ∏ r, M r)
    (Finset.prod_nonneg fun r _ => (abs_nonneg _).trans (hM r 0)) fun a => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hM r _

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] [NeZero μ] in
include hE hEi in
/-- **Splitting off the last term of the energy.** Let the measure-preserving maps `Φ` and `φ` split
the disorder and the states of a system into an old system and new independent coordinates, and let
the energy be the sum of the old energy and of a term `V`. Then the average for the system is the
average for the old Gibbs laws, to which the term `V` is added. -/
theorem integral_integral_pi_tilted_eq_of_split {Ω' α' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α'] {P' : Measure Ω'} {μ' : Measure α'} {Φ : Ω' → Ω × W}
    (hΦ : MeasurePreserving Φ P' (P.prod ρ)) {φ : α' → α × β}
    (hφ : MeasurePreserving φ μ' (μ.prod γ)) {V : W → α × β → ℝ}
    (hV : Measurable fun p : W × (α × β) => V p.1 p.2) {E' : Ω' → α' → ℝ}
    (hE' : ∀ ω x, E' ω x = E (Φ ω).1 (φ x).1 + V (Φ ω).2 (φ x)) {G : Ω × W → (ι → α × β) → ℝ}
    (hG : Measurable fun p : (Ω × W) × (ι → α × β) => G p.1 p.2) :
    ∫ ω, ∫ a : ι → α', G (Φ ω) (fun r => φ (a r)) ∂(Measure.pi fun _ : ι => μ'.tilted (E' ω)) ∂P' =
      ∫ p, ∫ a : ι → α × β, G p a
        ∂(Measure.pi fun _ : ι => ((μ.tilted (E p.1)).prod γ).tilted (V p.2)) ∂(P.prod ρ) := by
  have hJ := measurable_integral_pi_tilted_prod_tilted μ γ hE hEi (V := fun p => V p.2)
    (hV.comp (by fun_prop : Measurable fun p : (Ω × W) × (α × β) => (p.1.2, p.2))) hG
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
    (hΦ.integral_comp_of_aestronglyMeasurable hJ.aestronglyMeasurable)
  have hEω : Measurable (E (Φ ω).1) := hE.comp measurable_prodMk_left
  have h := integral_pi_tilted_comp_of_measurePreserving (R := ι) hφ
    (e := fun x => E (Φ ω).1 x.1 + V (Φ ω).2 x) ((hEω.comp measurable_fst).add
      (hV.comp measurable_prodMk_left)).aemeasurable (f := G (Φ ω))
    (hG.comp measurable_prodMk_left).aestronglyMeasurable
  have hadd : ((μ.tilted (E (Φ ω).1)).prod γ).tilted (V (Φ ω).2) =
      (μ.prod γ).tilted fun x => E (Φ ω).1 x.1 + V (Φ ω).2 x := by
    rw [← tilted_prod_comp_fst, tilted_tilted ((hEi (Φ ω).1).comp_fst γ)]
    rfl
  rw [hadd, ← h]
  exact congrArg (fun e => ∫ a : ι → α', G (Φ ω) (fun r => φ (a r))
    ∂(Measure.pi fun _ : ι => μ'.tilted e)) (funext (hE' ω))

section PairBounds

variable {κ : Type*} [Fintype κ] {e : ι → κ} (he : Function.Injective e) {i j : κ} (hij : i ≠ j)
  {V : W → α × β → ℝ} (hV : Measurable fun p : W × (α × β) => V p.1 p.2) (hVb : ∀ w x, |V w x| ≤ B)
  {d : α → α → ℝ} (hd : Measurable fun p : α × α => d p.1 p.2) (hd0 : ∀ a b, 0 ≤ d a b) {Md : ℝ}
  (hdb : ∀ a b, d a b ≤ Md)

/-- The Gibbs law of one replica of the new system, with the new term `V` in the energy. -/
local notation "ν[" p "]" => Measure.tilted (Measure.prod (Measure.tilted μ (E (Prod.fst p))) γ)
  (V (Prod.snd p))

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
include hEi hV hVb in
private theorem isProbabilityMeasure_tilted_prod_tilted (p : Ω × W) :
    IsProbabilityMeasure ν[p] :=
  have := isProbabilityMeasure_tilted (hEi p.1)
  isProbabilityMeasure_tilted_of_ae_le (hV.comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun _ => le_of_abs_le (hVb _ _))

include hE hEi hV hVb hd hd0 hdb in
/-- A power of a bounded function of two old states is integrable for the new system. -/
private theorem integrable_integral_pi_tilted_prod_rpow {q : ℝ} (hq : 0 ≤ q) :
    (∀ᵐ p ∂P.prod ρ, Integrable (fun a : Fin 2 → α × β => d (a 0).1 (a 1).1 ^ q)
      (Measure.pi fun _ : Fin 2 => ν[p])) ∧
    Integrable (fun p : Ω × W => ∫ a : Fin 2 → α × β, d (a 0).1 (a 1).1 ^ q
      ∂(Measure.pi fun _ : Fin 2 => ν[p])) (P.prod ρ) := by
  have hm : Measurable fun p : Ω × (Fin 2 → α) => d (p.2 0) (p.2 1) ^ q :=
    (hd.comp (by fun_prop : Measurable fun p : Ω × (Fin 2 → α) => (p.2 0, p.2 1))).pow_const q
  have hb (a b : α) : |d a b ^ q| ≤ Md ^ q := by
    rw [abs_of_nonneg (Real.rpow_nonneg (hd0 a b) q)]
    exact Real.rpow_le_rpow (hd0 a b) (hdb a b) hq
  obtain ⟨hi, hi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le (P := P)
    (μ := μ) hE (G := fun _ (a : Fin 2 → α) => d (a 0) (a 1) ^ q) hm
    (ae_of_all _ fun _ => ae_of_all _ fun a => hb _ _)
  obtain ⟨h, h₁, -⟩ := integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod P ρ μ γ
    hE hEi (f := fun _ (a : Fin 2 → α) => d (a 0) (a 1) ^ q) hm hi hi₁ hV hVb
  exact ⟨h, by simpa only [abs_of_nonneg (Real.rpow_nonneg (hd0 _ _) q)] using h₁⟩

include hE hEi hf hfi hfi₁ he hij hV hVb hd hd0 hdb in
/-- **Overlap error in the new system, first moment.** The new average of `|f| d`, where `f` is an
old observable and `0 ≤ d ≤ Md` depends on two different replicas, is at most `Md` times the new
average of `|f|`. -/
theorem integral_integral_pi_tilted_prod_abs_mul_le_first_moment :
    ∫ p, ∫ a : κ → α × β, |f p.1 fun r => (a (e r)).1| * d (a i).1 (a j).1
        ∂(Measure.pi fun _ : κ => ν[p]) ∂(P.prod ρ) ≤
      (∫ p, ∫ a : ι → α × β, |f p.1 fun r => (a r).1|
        ∂(Measure.pi fun _ : ι => ν[p]) ∂(P.prod ρ)) * Md :=
  have := isProbabilityMeasure_tilted_prod_tilted μ γ hEi hV hVb
  have h := integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod P ρ μ γ hE hEi hf
    hfi hfi₁ hV hVb
  integral_integral_pair_holder_one_top (P.prod ρ) (fun p => ν[p]) he hij
    (f := fun p a => f p.1 fun r => (a r).1) (d := fun a b => d a.1 b.1) (fun _ _ => hd0 _ _)
    (hd.comp (by fun_prop : Measurable fun p : (α × β) × (α × β) => (p.1.1, p.2.1)))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => hdb _ _) h.1 h.2.1

omit hfi hfi₁ in
include hE hEi hf he hij hV hVb hd hd0 hdb in
/-- **Overlap error in the new system, conjugate exponents.** The new average of `|f| d` is bounded
by Hölder's inequality with the exponents `p₁` and `p₂`, if `|f| ^ p₁` is integrable for the old
system. -/
theorem integral_integral_pi_tilted_prod_abs_mul_le_holder {p₁ p₂ : ℝ}
    (hp : p₁.HolderConjugate p₂)
    (hfp : ∀ᵐ ω ∂P, Integrable (fun a => |f ω a| ^ p₁) (Measure.pi fun _ : ι => μ.tilted (E ω)))
    (hfp₁ : Integrable (fun ω => ∫ a, |f ω a| ^ p₁ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P) :
    ∫ p, ∫ a : κ → α × β, |f p.1 fun r => (a (e r)).1| * d (a i).1 (a j).1
        ∂(Measure.pi fun _ : κ => ν[p]) ∂(P.prod ρ) ≤
      (∫ p, ∫ a : ι → α × β, |f p.1 fun r => (a r).1| ^ p₁
        ∂(Measure.pi fun _ : ι => ν[p]) ∂(P.prod ρ)) ^ (1 / p₁) *
      (∫ p, ∫ a : Fin 2 → α × β, d (a 0).1 (a 1).1 ^ p₂
        ∂(Measure.pi fun _ : Fin 2 => ν[p]) ∂(P.prod ρ)) ^ (1 / p₂) := by
  have := isProbabilityMeasure_tilted_prod_tilted μ γ hEi hV hVb
  have habs (x : ℝ) : |(|x| ^ p₁)| = |x| ^ p₁ := abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
  have hfm : Measurable fun p : Ω × (ι → α) => |f p.1 p.2| ^ p₁ := by
    simpa only [Real.norm_eq_abs] using hf.norm.pow_const p₁
  obtain ⟨h, h₁, -⟩ := integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod P ρ μ γ
    hE hEi (f := fun ω a => |f ω a| ^ p₁) hfm hfp (by simpa only [habs] using hfp₁) hV hVb
  simp only [habs] at h₁
  obtain ⟨hdi, hdi₁⟩ := integrable_integral_pi_tilted_prod_rpow P ρ μ γ hE hEi hV hVb hd hd0 hdb
    hp.symm.pos.le
  refine integral_integral_pair_holder_prob (P.prod ρ) (fun p => ν[p]) he hij
    (f := fun p a => f p.1 fun r => (a r).1) (d := fun a b => d a.1 b.1) (fun _ _ => hd0 _ _) hp
    (h.mono fun p hpi => ?_) h₁ (ae_of_all _ fun p => ?_) hdi₁
  · refine (integrable_norm_rpow_iff (hf.comp (by fun_prop : Measurable fun a : ι → α × β =>
      (p.1, fun r => (a r).1))).aestronglyMeasurable (by simp [hp.pos]) ENNReal.ofReal_ne_top).1 ?_
    simpa only [ENNReal.toReal_ofReal hp.pos.le, Real.norm_eq_abs, Function.comp_def] using hpi
  · exact MemLp.of_bound (hd.comp (by fun_prop : Measurable fun a : Fin 2 → α × β =>
      ((a 0).1, (a 1).1))).aestronglyMeasurable Md (ae_of_all _ fun a =>
        (Real.norm_of_nonneg (hd0 _ _)).trans_le (hdb _ _))

omit hfi hfi₁ in
include hE hEi hf he hij hV hVb hd hd0 hdb in
/-- **Overlap error in the new system, bounded observables.** The new average of `|f| d` is at most
`Mf` times the new average of `d`, if `|f| ≤ Mf` holds almost everywhere for the old system. -/
theorem integral_integral_pi_tilted_prod_abs_mul_le_of_ae_abs_le {Mf : ℝ}
    (hfb : ∀ᵐ ω ∂P, ∀ᵐ a ∂(Measure.pi fun _ : ι => μ.tilted (E ω)), |f ω a| ≤ Mf) :
    ∫ p, ∫ a : κ → α × β, |f p.1 fun r => (a (e r)).1| * d (a i).1 (a j).1
        ∂(Measure.pi fun _ : κ => ν[p]) ∂(P.prod ρ) ≤
      Mf * ∫ p, ∫ a : Fin 2 → α × β, d (a 0).1 (a 1).1
        ∂(Measure.pi fun _ : Fin 2 => ν[p]) ∂(P.prod ρ) := by
  have := isProbabilityMeasure_tilted_prod_tilted μ γ hEi hV hVb
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  obtain ⟨hdi, hdi₁⟩ := integrable_integral_pi_tilted_prod_rpow P ρ μ γ hE hEi hV hVb hd hd0 hdb
    zero_le_one
  simp only [Real.rpow_one] at hdi hdi₁
  exact integral_integral_pair_holder_top_one (P.prod ρ) (fun p => ν[p]) he hij
    (f := fun p a => f p.1 fun r => (a r).1) (d := fun a b => d a.1 b.1)
    (ae_of_all _ fun p => (hf.comp (by fun_prop : Measurable fun a : ι → α × β =>
      (p.1, fun r => (a r).1))).aestronglyMeasurable)
    (ae_pi_tilted_prod_fst P ρ (fun ω => μ.tilted (E ω)) γ (fun p => V p.2) hfb)
    (fun _ _ => hd0 _ _) hdi hdi₁

end PairBounds

end NewTerm

/-- An observable of some of the replicas times a bounded function of all of them is integrable for
the replicas, and then for the disorder. -/
private theorem integrable_integral_pi_tilted_comp_mul {Ω α R κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] [Fintype κ] {P : Measure Ω} {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    [∀ ω, IsProbabilityMeasure (μ.tilted (E ω))] {f : Ω → (R → α) → ℝ}
    (hf : Measurable fun p : Ω × (R → α) => f p.1 p.2)
    (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)))
    (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P)
    {e : R → κ} (he : Function.Injective e) {c : (κ → α) → ℝ} (hc : Measurable c) {C : ℝ}
    (hcb : ∀ a, |c a| ≤ C) :
    (Measurable fun p : Ω × (κ → α) => f p.1 (fun r => p.2 (e r)) * c p.2) ∧
    (∀ᵐ ω ∂P, Integrable (fun a : κ → α => f ω (fun r => a (e r)) * c a)
      (Measure.pi fun _ : κ => μ.tilted (E ω))) ∧
    Integrable (fun ω => ∫ a : κ → α, |f ω (fun r => a (e r)) * c a|
      ∂(Measure.pi fun _ : κ => μ.tilted (E ω))) P := by
  have hm : Measurable fun p : Ω × (κ → α) => f p.1 (fun r => p.2 (e r)) * c p.2 :=
    (hf.comp (by fun_prop : Measurable fun p : Ω × (κ → α) => (p.1, fun r => p.2 (e r)))).mul
      (hc.comp measurable_snd)
  have hcomp (ω : Ω) := measurePreserving_pi_comp_injective (μ.tilted (E ω)) he
  have hi : ∀ᵐ ω ∂P, Integrable (fun a : κ → α => f ω (fun r => a (e r)) * c a)
      (Measure.pi fun _ : κ => μ.tilted (E ω)) := hfi.mono fun ω hω =>
    ((hcomp ω).integrable_comp_of_integrable hω).mul_bdd (c := C) hc.aestronglyMeasurable
      (ae_of_all _ hcb)
  refine ⟨hm, hi, (hfi₁.mul_const C).mono' (measurable_integral_pi_tilted hE (G := fun ω a =>
    |f ω (fun r => a (e r)) * c a|) (by simpa only [Real.norm_eq_abs] using
      hm.norm)).aestronglyMeasurable ?_⟩
  filter_upwards [hfi, hi] with ω hω hiω
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _), ← integral_mul_const,
    ← integral_pi_comp_injective _ he (fun a => |f ω a| * C)
      (hω.abs.mul_const C).aestronglyMeasurable]
  exact integral_mono hiω.abs ((hcomp ω).integrable_comp_of_integrable (hω.abs.mul_const C))
    fun a => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hcb a) (abs_nonneg _))

section Labels

variable {Ω W α β L R : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace α]
  [MeasurableSpace β] [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype R]
  (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure W) [IsProbabilityMeasure ρ]
  (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] (γ : Measure β) [IsProbabilityMeasure γ]
  {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
  (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) {π : α → L} (hπ : Measurable π)
  {f : Ω → (R → α) → ℝ} (hf : Measurable fun p : Ω × (R → α) => f p.1 p.2)
  (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)))
  (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P)
  {V : W → α × β → ℝ} (hV : Measurable fun p : W × (α × β) => V p.1 p.2) {B : ℝ}
  (hVb : ∀ w x, |V w x| ≤ B) (i j : Option (Option R))

/-- The Gibbs law of one replica of the new system, with the new term `V` in the energy. -/
local notation "ν[" p "]" =>
  Measure.tilted (Measure.prod (Measure.tilted μ (E (Prod.fst p))) γ) (V (Prod.snd p))

include hE hEi hπ hf hfi hfi₁ hV hVb in
/-- An old observable `f` times a function `c` of the labels of two replicas is integrable in the
new system, and its old average is bounded by the new one. -/
private theorem integrable_and_integral_abs_mul_label_le_exp_mul (c : L → L → ℝ) :
    (∀ᵐ p ∂P.prod ρ, Integrable (fun a : Option (Option R) → α × β =>
      f p.1 (fun r => (a (some (some r))).1) * c (π (a i).1) (π (a j).1))
      (Measure.pi fun _ : Option (Option R) => ν[p])) ∧
    Integrable (fun p : Ω × W => ∫ a : Option (Option R) → α × β,
      |f p.1 (fun r => (a (some (some r))).1) * c (π (a i).1) (π (a j).1)|
        ∂(Measure.pi fun _ : Option (Option R) => ν[p])) (P.prod ρ) ∧
    ∫ ω, ∫ a : Option (Option R) → α, |f ω (fun r => a (some (some r))) * c (π (a i)) (π (a j))|
        ∂(Measure.pi fun _ : Option (Option R) => μ.tilted (E ω)) ∂P ≤
      Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) *
        ∫ p : Ω × W, ∫ a : Option (Option R) → α × β,
          |f p.1 (fun r => (a (some (some r))).1) * c (π (a i).1) (π (a j).1)|
            ∂(Measure.pi fun _ : Option (Option R) => ν[p]) ∂(P.prod ρ) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite fun l : L × L => c l.1 l.2
  obtain ⟨h₁, h₂, h₃⟩ := integrable_integral_pi_tilted_comp_mul (P := P) hE hf hfi hfi₁
    (e := fun r : R => some (some r)) ((Option.some_injective _).comp (Option.some_injective _))
    (c := fun a => c (π (a i)) (π (a j))) ((measurable_of_finite fun l : L × L => c l.1 l.2).comp
      (by fun_prop : Measurable fun a : Option (Option R) → α => (π (a i), π (a j))))
    fun a => hC (π (a i), π (a j))
  have hcard : ((Fintype.card (Option (Option R)) : ℕ) : ℝ) = Fintype.card R + 2 := by
    simp [add_assoc, one_add_one_eq_two]
  exact hcard ▸ integrable_and_integral_pi_abs_le_exp_mul_integral_pi_tilted_prod P ρ μ γ hE hEi
    h₁ h₂ h₃ hV hVb

include hE hEi hπ hf hfi hfi₁ hV hVb in
/-- If `|c| ≤ d + ε`, then the new average of `|f c|` is at most that of `|f| d` plus `ε` times that
of `|f|`. -/
private theorem integral_abs_mul_label_le {c d : L → L → ℝ} {ε : ℝ} (hd0 : ∀ l l', 0 ≤ d l l')
    (hd : ∀ l l', |c l l'| ≤ d l l' + ε) :
    ∫ p : Ω × W, ∫ a : Option (Option R) → α × β,
        |f p.1 (fun r => (a (some (some r))).1) * c (π (a i).1) (π (a j).1)|
          ∂(Measure.pi fun _ : Option (Option R) => ν[p]) ∂(P.prod ρ) ≤
      (∫ p : Ω × W, ∫ a : Option (Option R) → α × β,
        |f p.1 (fun r => (a (some (some r))).1)| * d (π (a i).1) (π (a j).1)
          ∂(Measure.pi fun _ : Option (Option R) => ν[p]) ∂(P.prod ρ)) +
      ε * ∫ p : Ω × W, ∫ a : R → α × β, |f p.1 fun r => (a r).1|
        ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod ρ) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hν := isProbabilityMeasure_tilted_prod_tilted μ γ hEi hV hVb
  have hT := integrable_and_integral_abs_mul_label_le_exp_mul P ρ μ γ hE hEi hπ hf hfi hfi₁ hV hVb
    i j
  obtain ⟨hC, hC₁, -⟩ := hT c
  obtain ⟨hD, hD₁, -⟩ := hT d
  obtain ⟨hO, hO₁, -⟩ := hT fun _ _ => 1
  have he : Function.Injective fun r : R => some (some r) :=
    (Option.some_injective _).comp (Option.some_injective _)
  have hmarg (p : Ω × W) := integral_pi_comp_injective ν[p] he
    (fun a : R → α × β => |f p.1 fun r => (a r).1|) ((hf.comp (by fun_prop :
      Measurable fun a : R → α × β => (p.1, fun r => (a r).1))).norm.aestronglyMeasurable)
  refine (integral_mono_ae hC₁ (hD₁.add (hO₁.const_mul ε)) ?_).trans_eq ?_
  · filter_upwards [hC, hD, hO] with p h₁ h₂ h₃
    simp only [Pi.add_apply]
    rw [← integral_const_mul, ← integral_add h₂.abs (h₃.abs.const_mul ε)]
    refine integral_mono h₁.abs (h₂.abs.add (h₃.abs.const_mul ε)) fun a => ?_
    simp only [abs_mul, mul_one, abs_of_nonneg (hd0 _ _)]
    linarith [mul_le_mul_of_nonneg_left (hd (π (a i).1) (π (a j).1))
      (abs_nonneg (f p.1 fun r => (a (some (some r))).1))]
  · simp only [Pi.add_apply]
    rw [integral_add hD₁ (hO₁.const_mul ε), integral_const_mul]
    simp only [abs_mul, mul_one, abs_of_nonneg (hd0 _ _), hmarg]

end Labels

end MeasureTheory

namespace ProbabilityTheory

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

private theorem sumElim_zero_dotProduct {K : Type*} [Fintype K] (c : K → ℝ) (w : K ⊕ Unit → ℝ) :
    Sum.elim c (0 : Unit → ℝ) ⬝ᵥ w = c ⬝ᵥ fun k => w (Sum.inl k) := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem measurePreserving_comp_inl {K : Type*} [Fintype K] : MeasurePreserving
    (fun (w : K ⊕ Unit → ℝ) k => w (Sum.inl k)) γ[K ⊕ Unit] γ[K] :=
  measurePreserving_pi_comp_injective (gaussianReal 0 1) Sum.inl_injective

private theorem measurePreserving_eval_inr {K : Type*} [Fintype K] : MeasurePreserving
    (fun w : K ⊕ Unit → ℝ => w (Sum.inr ())) γ[K ⊕ Unit] (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : K ⊕ Unit => gaussianReal 0 1) (Sum.inr ())

section NewField

variable {Ω α L K₁ K₂ R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Finite L]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K₁] [Fintype K₂] [Fintype R]
  (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
  {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
  (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ)
  {π : α → L} (hπ : Measurable π) (X : L → K₁ → ℝ) (b : K₂ → ℝ)
  {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hB : ∀ x, |u x| ≤ B)
  {f : Ω → (R → α) → ℝ} (hf : Measurable fun p : Ω × (R → α) => f p.1 p.2)
  (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)))
  (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P)

/-- The Gibbs law of one replica of the new system, with the new term `u (S)` in the energy. -/
local notation "ν[" p "]" => Measure.tilted (Measure.prod (Measure.tilted μ (E (Prod.fst p))) γ[K₂])
  fun x => u (X (π (Prod.fst x)) ⬝ᵥ Prod.snd p + b ⬝ᵥ Prod.snd x)

include hE hEi hπ hB hf hfi hfi₁ in
/-- The new field, written with one more shared and one more individual coordinate which it does not
use, as at the angle `0` of the rotation. -/
private theorem integral_cavity_field_sumElim_eq (hu : Measurable u) {ψ : R → ℝ → ℝ}
    (hψ : ∀ r, Measurable (ψ r)) {M : R → ℝ} (hM : ∀ r x, |ψ r x| ≤ M r) :
    ∫ ω, ∫ w : K₁ ⊕ Unit → ℝ, ∫ σ : R → α × (K₂ ⊕ Unit → ℝ), f ω (fun r => (σ r).1) *
        ∏ r, ψ r (Sum.elim (X (π (σ r).1)) (0 : Unit → ℝ) ⬝ᵥ w + Sum.elim b 0 ⬝ᵥ (σ r).2)
        ∂(Measure.pi fun _ : R => ((μ.tilted (E ω)).prod γ[K₂ ⊕ Unit]).tilted fun x =>
          u (Sum.elim (X (π x.1)) (0 : Unit → ℝ) ⬝ᵥ w + Sum.elim b 0 ⬝ᵥ x.2)) ∂γ[K₁ ⊕ Unit] ∂P =
      ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), f p.1 (fun r => (a r).1) *
        ∏ r, ψ r (X (π (a r).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r).2)
        ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁]) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hS := measurable_dotProduct_label_add_dotProduct_label hπ X fun _ => b
  obtain ⟨hJ, hJi⟩ := measurable_and_integrable_integral_pi_tilted_prod_mul_prod_comp P γ[K₁] μ
    γ[K₂] hE hEi hf hfi hfi₁ (S := fun w x => X (π x.1) ⬝ᵥ w + b ⬝ᵥ x.2) hS hu hB hψ hM
  rw [integral_prod _ hJi]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h (w : K₁ ⊕ Unit → ℝ) := integral_pi_tilted_comp_of_measurePreserving (R := R)
    ((MeasurePreserving.id (μ.tilted (E ω))).prod (measurePreserving_comp_inl (K := K₂)))
    (e := fun x => u (X (π x.1) ⬝ᵥ (fun k => w (Sum.inl k)) + b ⬝ᵥ x.2))
    (hu.comp (hS.comp measurable_prodMk_left)).aemeasurable (f := fun a => f ω (fun r => (a r).1) *
      ∏ r, ψ r (X (π (a r).1) ⬝ᵥ (fun k => w (Sum.inl k)) + b ⬝ᵥ (a r).2))
    (((hf.comp (by fun_prop : Measurable fun a : R → α × (K₂ → ℝ) => (ω, fun r => (a r).1))).mul
      (Finset.measurable_prod _ fun r _ => (hψ r).comp ((hS.comp measurable_prodMk_left).comp
        (measurable_pi_apply r)))).aestronglyMeasurable)
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] at h
  simp only [sumElim_zero_dotProduct, h]
  exact measurePreserving_comp_inl.integral_comp_of_aestronglyMeasurable
    (g := fun w₁ => ∫ a : R → α × (K₂ → ℝ), f ω (fun r => (a r).1) *
      ∏ r, ψ r (X (π (a r).1) ⬝ᵥ w₁ + b ⬝ᵥ (a r).2) ∂(Measure.pi fun _ : R => ν[(ω, w₁)]))
    (hJ.comp (measurable_prodMk_left (x := ω))).aestronglyMeasurable

omit [IsProbabilityMeasure P] [IsFiniteMeasure μ] [NeZero μ] in
include hf in
/-- The decoupled field `√q z + √(v - q) ξ` does not see the old state, and factors out. -/
private theorem integral_decoupled_field_eq [∀ ω, IsProbabilityMeasure (μ.tilted (E ω))]
    (hu : Measurable u) {ψ : R → ℝ → ℝ} (hψ : ∀ r, Measurable (ψ r)) (c d : ℝ) :
    ∫ ω, ∫ w : K₁ ⊕ Unit → ℝ, ∫ σ : R → α × (K₂ ⊕ Unit → ℝ), f ω (fun r => (σ r).1) *
        ∏ r, ψ r (c * w (Sum.inr ()) + d * (σ r).2 (Sum.inr ()))
        ∂(Measure.pi fun _ : R => ((μ.tilted (E ω)).prod γ[K₂ ⊕ Unit]).tilted fun x =>
          u (c * w (Sum.inr ()) + d * x.2 (Sum.inr ()))) ∂γ[K₁ ⊕ Unit] ∂P =
      (∫ z, ∏ r, ∫ ξ, ψ r (c * z + d * ξ)
        ∂((gaussianReal 0 1).tilted fun ξ => u (c * z + d * ξ)) ∂(gaussianReal 0 1)) *
        ∫ ω, ∫ a, f ω a ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  have hz : Measurable fun z => ∏ r, ∫ ξ, ψ r (c * z + d * ξ)
      ∂((gaussianReal 0 1).tilted fun ξ => u (c * z + d * ξ)) :=
    Finset.measurable_prod _ fun r _ => measurable_integral_tilted_dep
      (hu.comp (by fun_prop : Measurable fun p : ℝ × ℝ => c * p.1 + d * p.2))
      ((hψ r).comp (by fun_prop : Measurable fun p : ℝ × ℝ => c * p.1 + d * p.2))
  have h (ω : Ω) (w : K₁ ⊕ Unit → ℝ) := (integral_pi_tilted_comp_of_measurePreserving (R := R)
    ((MeasurePreserving.id (μ.tilted (E ω))).prod (measurePreserving_eval_inr (K := K₂)))
    (e := fun x => (0 : α → ℝ) x.1 + u (c * w (Sum.inr ()) + d * x.2)) (by fun_prop)
    (f := fun a => f ω (fun r => (a r).1) * ∏ r, ψ r (c * w (Sum.inr ()) + d * (a r).2))
    (((hf.comp (by fun_prop : Measurable fun a : R → α × ℝ => (ω, fun r => (a r).1))).mul
      (Finset.measurable_prod _ fun r _ => (hψ r).comp (by fun_prop))).aestronglyMeasurable)).trans
    (integral_pi_tilted_prod_add_mul (μ := μ.tilted (E ω)) (ν := gaussianReal 0 1) (ι := R) 0
      (fun ξ => u (c * w (Sum.inr ()) + d * ξ)) (f ω)
      fun ξ => ∏ r, ψ r (c * w (Sum.inr ()) + d * ξ r))
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, Pi.zero_apply, zero_add,
    tilted_zero] at h
  simp only [h, integral_const_mul, integral_mul_const]
  rw [mul_comm]
  refine congrArg (· * _) ?_
  refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans
    (measurePreserving_eval_inr.integral_comp_of_aestronglyMeasurable hz.aestronglyMeasurable)
  exact integral_fintype_prod_eq_prod (fun r ξ => ψ r (c * w (Sum.inr ()) + d * ξ))

variable {q v : ℝ} (hq : 0 ≤ q) (hqv : q ≤ v) (hX : ∀ l, X l ⬝ᵥ X l + b ⬝ᵥ b = v)
  (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
  (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)

include hE hEi hπ hB hf hfi hfi₁ hq hqv hX hu hu₂ hD₁ hD₂ in
/-- **Decoupling of the new field.** Let the field `S = X (π a) ⬝ᵥ w + b ⬝ᵥ ξ` have the variance
`v`. The new average of `f ∏ r, ψ r (S r)` differs from the old average of `f` times the average of
`∏ r, ψ r` for the fields `√q z + √(v - q) ξ r` by at most a constant times `∫ Q`. Here `Q ω`
bounds the old average of `|f (q - X (π a) ⬝ᵥ X (π a'))|` for every pair of the replicas of `f` and
two fresh ones. -/
theorem abs_integral_prod_comp_cavity_field_sub_le (ψ : R → ℝ → ℝ)
    (hψd : ∀ r, Differentiable ℝ (ψ r)) (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r) {Q : Ω → ℝ} (hQi : Integrable Q P)
    (hQ : ∀ᵐ ω ∂P, ∀ i j : Option (Option R), i ≠ j → ∫ a : Option (Option R) → α,
      |f ω (fun r => a (some (some r))) * (q - X (π (a i)) ⬝ᵥ X (π (a j)))|
        ∂(Measure.pi fun _ : Option (Option R) => μ.tilted (E ω)) ≤ Q ω) :
    |(∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), f p.1 (fun r => (a r).1) *
        ∏ r, ψ r (X (π (a r).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r).2)
        ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁])) -
      (∫ z, ∏ r, ∫ ξ, ψ r (Real.sqrt q * z + Real.sqrt (v - q) * ξ) ∂((gaussianReal 0 1).tilted
        fun ξ => u (Real.sqrt q * z + Real.sqrt (v - q) * ξ)) ∂(gaussianReal 0 1)) *
        ∫ ω, ∫ a, f ω a ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P| ≤
      ((Fintype.card R : ℝ) + 1) ^ 2 * (1 + D₁) ^ 2 * (∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) *
        Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) * (∫ ω, Q ω ∂P) / 2 := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hψm r : Measurable (ψ r) := (hψd r).continuous.measurable
  let X' (l : L) : K₁ ⊕ Unit → ℝ := Sum.elim (X l) 0
  let Y' : K₁ ⊕ Unit → ℝ := Sum.elim 0 fun _ => Real.sqrt q
  let b' : K₂ ⊕ Unit → ℝ := Sum.elim b 0
  let c' : K₂ ⊕ Unit → ℝ := Sum.elim 0 fun _ => Real.sqrt (v - q)
  have hXX l l' : X' l ⬝ᵥ X' l' = X l ⬝ᵥ X l' := by simp [X', sumElim_dotProduct_sumElim]
  have hYY : Y' ⬝ᵥ Y' = q := by
    simp [Y', dotProduct, Real.mul_self_sqrt hq]
  have hbb : b' ⬝ᵥ b' = b ⬝ᵥ b := by simp [b', sumElim_dotProduct_sumElim]
  have hcc : c' ⬝ᵥ c' = v - q := by
    simp [c', dotProduct, Real.mul_self_sqrt (sub_nonneg.2 hqv)]
  have hS (s : ℝ) := ((measurable_dotProduct_label_add_dotProduct_label hπ X' fun _ => b').const_mul
    (Real.cos s)).add ((measurable_dotProduct_label_add_dotProduct_label hπ (fun _ => Y')
      fun _ => c').const_mul (Real.sin s))
  have key := Real.abs_sub_le_half_of_exists_hasDerivAt fun s =>
    (exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le_of_pair_le P
      (fun ω => μ.tilted (E ω)) π hπ X' (fun _ => Y') (fun _ => b') (fun _ => c')
      (fun _ _ => by simp [X', Y', sumElim_dotProduct_sumElim])
      (fun _ _ => by simp [b', c', sumElim_dotProduct_sumElim])
      (fun l => by rw [hXX, hYY, hbb, hcc, hX, add_sub_cancel])
      hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hfi hfi₁ hQi (by simpa only [hXX, hYY] using hQ)
      (fun s => ((measurable_and_integrable_integral_pi_tilted_prod_mul_prod_comp P γ[K₁ ⊕ Unit] μ
        γ[K₂ ⊕ Unit] hE hEi hf hfi hfi₁ (S := fun w x =>
          Real.cos s * (X' (π x.1) ⬝ᵥ w + b' ⬝ᵥ x.2) + Real.sin s * (Y' ⬝ᵥ w + c' ⬝ᵥ x.2)) (hS s)
        hu.continuous.measurable hB hψm hM₀).1.stronglyMeasurable.integral_prod_right'
          (ν := γ[K₁ ⊕ Unit])).aestronglyMeasurable) s).imp fun _ h => ⟨h.1, fun _ => h.2⟩
  have hY' (w : K₁ ⊕ Unit → ℝ) : Y' ⬝ᵥ w = Real.sqrt q * w (Sum.inr ()) := by
    simp [Y', dotProduct, Fintype.sum_sum_type]
  have hc' (w : K₂ ⊕ Unit → ℝ) : c' ⬝ᵥ w = Real.sqrt (v - q) * w (Sum.inr ()) := by
    simp [c', dotProduct, Fintype.sum_sum_type]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_mul,
    one_mul, zero_add, add_zero, hY', hc'] at key
  rw [integral_decoupled_field_eq P μ hf hu.continuous.measurable hψm,
    integral_cavity_field_sumElim_eq P μ hE hEi hπ X b hB hf hfi hfi₁ hu.continuous.measurable hψm
      hM₀, abs_sub_comm] at key
  exact key

section TwoWeights

variable {d : L → L → ℝ} {ε m : ℝ} (hd0 : ∀ l l', 0 ≤ d l l')
  (hd : ∀ l l', |q - X l ⬝ᵥ X l'| ≤ d l l' + ε)

omit hq hqv hX hu₂ hD₁ hD₂ in
include hE hEi hπ hB hf hfi hfi₁ hu hd0 hd in
/-- The old average of `|f (q - X (π a) ⬝ᵥ X (π a'))|` is bounded by new averages. -/
private theorem integral_abs_mul_covariance_le {i j : Option (Option R)}
    (hm : ∫ p : Ω × (K₁ → ℝ), ∫ a : Option (Option R) → α × (K₂ → ℝ),
      |f p.1 (fun r => (a (some (some r))).1)| * d (π (a i).1) (π (a j).1)
        ∂(Measure.pi fun _ : Option (Option R) => ν[p]) ∂(P.prod γ[K₁]) ≤ m) :
    ∫ ω, ∫ a : Option (Option R) → α,
        |f ω (fun r => a (some (some r))) * (q - X (π (a i)) ⬝ᵥ X (π (a j)))|
        ∂(Measure.pi fun _ : Option (Option R) => μ.tilted (E ω)) ∂P ≤
      Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) * (m + ε * ∫ p : Ω × (K₁ → ℝ),
        ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
          ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁])) := by
  have hV : Measurable fun p : (K₁ → ℝ) × (α × (K₂ → ℝ)) =>
      u (X (π p.2.1) ⬝ᵥ p.1 + b ⬝ᵥ p.2.2) := hu.continuous.measurable.comp
    (measurable_dotProduct_label_add_dotProduct_label hπ X fun _ => b)
  exact (integrable_and_integral_abs_mul_label_le_exp_mul P γ[K₁] μ γ[K₂] hE hEi hπ hf hfi hfi₁
    (V := fun w x => u (X (π x.1) ⬝ᵥ w + b ⬝ᵥ x.2)) hV (fun _ _ => hB _) i j
    fun l l' => q - X l ⬝ᵥ X l').2.2.trans (mul_le_mul_of_nonneg_left
      ((integral_abs_mul_label_le P γ[K₁] μ γ[K₂] hE hEi hπ hf hfi hfi₁
        (V := fun w x => u (X (π x.1) ⬝ᵥ w + b ⬝ᵥ x.2)) hV (fun _ _ => hB _) i j hd0 hd).trans
        (add_le_add_left hm _)) (Real.exp_pos _).le)

omit hq hqv hX hu₂ hD₁ hD₂ in
include hE hEi hπ hB hf hfi hfi₁ hu hd0 hd in
/-- One function of the disorder bounds the old averages for all pairs of replicas. -/
private theorem exists_integrable_pair_bound (hm : ∀ i j : Option (Option R), i ≠ j →
      ∫ p : Ω × (K₁ → ℝ), ∫ a : Option (Option R) → α × (K₂ → ℝ),
        |f p.1 (fun r => (a (some (some r))).1)| * d (π (a i).1) (π (a j).1)
          ∂(Measure.pi fun _ : Option (Option R) => ν[p]) ∂(P.prod γ[K₁]) ≤ m) :
    ∃ Q : Ω → ℝ, Integrable Q P ∧
      (∀ᵐ ω ∂P, ∀ i j : Option (Option R), i ≠ j → ∫ a : Option (Option R) → α,
        |f ω (fun r => a (some (some r))) * (q - X (π (a i)) ⬝ᵥ X (π (a j)))|
          ∂(Measure.pi fun _ : Option (Option R) => μ.tilted (E ω)) ≤ Q ω) ∧
      0 ≤ ∫ ω, Q ω ∂P ∧ ∫ ω, Q ω ∂P ≤ ((Fintype.card R : ℝ) + 2) ^ 2 *
        (Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) * (m + ε * ∫ p : Ω × (K₁ → ℝ),
          ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
            ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁]))) := by
  classical
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hle i j hij := integral_abs_mul_covariance_le P μ hE hEi hπ X b hB hf hfi hfi₁ hu hd0 hd
    (hm i j hij)
  let F (i j : Option (Option R)) (ω : Ω) : ℝ := if i = j then 0 else
    ∫ a : Option (Option R) → α, |f ω (fun r => a (some (some r))) *
      (q - X (π (a i)) ⬝ᵥ X (π (a j)))| ∂(Measure.pi fun _ : Option (Option R) => μ.tilted (E ω))
  have hF0 i j ω : 0 ≤ F i j ω := by
    dsimp only [F]
    split_ifs
    exacts [le_rfl, integral_nonneg fun _ => abs_nonneg _]
  have hFi i j : Integrable (F i j) P := by
    by_cases hij : i = j
    · simp [F, hij]
    obtain ⟨C, hC⟩ := exists_abs_le_of_finite fun l : L × L => q - X l.1 ⬝ᵥ X l.2
    simpa only [F, ite_eq_right hij] using
      (integrable_integral_pi_tilted_comp_mul (P := P) hE hf hfi hfi₁ (e := fun r => some (some r))
      ((Option.some_injective _).comp (Option.some_injective _))
      (c := fun a => q - X (π (a i)) ⬝ᵥ X (π (a j))) ((measurable_of_finite fun l : L × L =>
        q - X l.1 ⬝ᵥ X l.2).comp (by fun_prop : Measurable fun a : Option (Option R) → α =>
          (π (a i), π (a j)))) fun a => hC (π (a i), π (a j))).2.2
  refine ⟨fun ω => ∑ i, ∑ j, F i j ω, integrable_finsetSum _ fun i _ => integrable_finsetSum _
    fun j _ => hFi i j, ae_of_all _ fun ω i j hij => ?_, integral_nonneg fun ω =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF0 i j ω, ?_⟩
  · refine (le_of_eq (by simp only [F, ite_eq_right hij])).trans
      ((Finset.single_le_sum (fun j _ => hF0 i j ω) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, F i j ω) (fun i _ => Finset.sum_nonneg fun j _ =>
          hF0 i j ω) (Finset.mem_univ i)))
  · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hFi i j]
    simp only [integral_finsetSum _ fun j _ => hFi _ j]
    have hnn := (integral_nonneg fun ω => integral_nonneg fun _ => abs_nonneg _).trans
      (hle none (some none) (by simp))
    have hFle i j : ∫ ω, F i j ω ∂P ≤ Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) *
        (m + ε * ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
          ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁])) := by
      by_cases hij : i = j
      · simpa [F, hij] using hnn
      · simpa only [F, ite_eq_right hij] using hle i j hij
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ =>
      hFle i j).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_option, nsmul_eq_mul]
    push_cast
    ring

omit [Fintype K₁] [Fintype K₂] in
private theorem abs_sub_mul_le_of_common_value {W U O ρ C₁ C₂ I Y M : ℝ}
    (h₂ : |W - ρ * O| ≤ C₂ * I / 2) (h₁ : |U - O| ≤ C₁ * I / 2) (hρ : |ρ| ≤ M) (hI : 0 ≤ I)
    (hIY : I ≤ Y) (hC : C₁ ≤ C₂) (hC₂ : 0 ≤ C₂) : |W - ρ * U| ≤ (1 + M) * C₂ * Y / 2 := by
  have hM : 0 ≤ M := (abs_nonneg ρ).trans hρ
  have h₃ : |U - O| ≤ C₂ * Y / 2 := h₁.trans (by gcongr)
  calc |W - ρ * U| = |(W - ρ * O) - ρ * (U - O)| := by ring_nf
    _ ≤ |W - ρ * O| + |ρ| * |U - O| := (abs_sub _ _).trans_eq (by rw [abs_mul])
    _ ≤ C₂ * Y / 2 + M * (C₂ * Y / 2) := by gcongr; exact h₂.trans (by gcongr)
    _ = (1 + M) * C₂ * Y / 2 := by ring

omit [Fintype K₁] [Fintype K₂] in
/-- The average of `φ (S r₁) φ (S r₂)` for the decoupled fields is the average of a square, as the
other replicas have the weight one. -/
private theorem integral_prod_ite_eq [DecidableEq R] (hu : Continuous u) (hB : ∀ x, |u x| ≤ B)
    {r₁ r₂ : R} (hr : r₁ ≠ r₂) (φ : ℝ → ℝ) (c c' : ℝ) :
    ∫ z, ∏ r, ∫ ξ, (if r = r₁ ∨ r = r₂ then φ (c * z + c' * ξ) else 1)
        ∂((gaussianReal 0 1).tilted fun ξ => u (c * z + c' * ξ)) ∂(gaussianReal 0 1) =
      ∫ z, (∫ ξ, φ (c * z + c' * ξ) ∂((gaussianReal 0 1).tilted fun ξ => u (c * z + c' * ξ))) ^ 2
        ∂(gaussianReal 0 1) := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have : IsProbabilityMeasure ((gaussianReal 0 1).tilted fun ξ => u (c * z + c' * ξ)) :=
    isProbabilityMeasure_tilted_of_ae_le (hu.measurable.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun _ => le_of_abs_le (hB _))
  have h := Fintype.prod_ite_mem ({r₁, r₂} : Finset R) fun _ =>
    ∫ ξ, φ (c * z + c' * ξ) ∂((gaussianReal 0 1).tilted fun ξ => u (c * z + c' * ξ))
  rw [Finset.prod_pair hr, ← sq] at h
  refine Eq.trans ?_ h
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hr' : r = r₁ ∨ r = r₂ <;> simp [hr']

include hE hEi hπ hB hf hfi hfi₁ hq hqv hX hu hu₂ hD₁ hD₂ hd0 hd in
/-- **Decoupling of the new field in two replicas.** Let the field `S = X (π a) ⬝ᵥ w + b ⬝ᵥ ξ` have
the variance `v`, and let `d` control the distance of the covariances `X l ⬝ᵥ X l'` from `q`, up to
the constant `ε`. The new average of `f φ (S r₁) φ (S r₂)` is the new average of `f` times
`𝔼 ⟨φ (√q z + √(v - q) ξ)⟩ ^ 2`, up to a constant times the new averages of `|f| d` and `ε |f|`. -/
theorem abs_integral_mul_comp_mul_comp_cavity_field_sub_le {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hφ₂ : Differentiable ℝ (deriv φ)) {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀)
    (hM₁ : ∀ x, |deriv φ x| ≤ M₁) (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) {r₁ r₂ : R} (hr : r₁ ≠ r₂)
    (hm : ∀ i j : Option (Option R), i ≠ j →
      ∫ p : Ω × (K₁ → ℝ), ∫ a : Option (Option R) → α × (K₂ → ℝ),
        |f p.1 (fun r => (a (some (some r))).1)| * d (π (a i).1) (π (a j).1)
          ∂(Measure.pi fun _ : Option (Option R) => ν[p]) ∂(P.prod γ[K₁]) ≤ m) :
    |(∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), f p.1 (fun r => (a r).1) *
        (φ (X (π (a r₁).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r₁).2) * φ (X (π (a r₂).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r₂).2))
        ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁])) -
      (∫ z, (∫ ξ, φ (Real.sqrt q * z + Real.sqrt (v - q) * ξ) ∂((gaussianReal 0 1).tilted
        fun ξ => u (Real.sqrt q * z + Real.sqrt (v - q) * ξ))) ^ 2 ∂(gaussianReal 0 1)) *
        ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), f p.1 (fun r => (a r).1)
          ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁])| ≤
      (1 + M₀ ^ 2) * (((Fintype.card R : ℝ) + 1) * (Fintype.card R + 2) * (1 + D₁) *
          Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B)) ^ 2 *
        (1 + M₀ + (M₁ + (1 + M₀) * D₁)) ^ Fintype.card R / 2 *
        (m + ε * ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
          ∂(Measure.pi fun _ : R => ν[p]) ∂(P.prod γ[K₁])) := by
  classical
  have h0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have h1 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  obtain ⟨Q, hQi, hQ, hQ0, hQle⟩ := exists_integrable_pair_bound P μ hE hEi hπ X b hB hf hfi hfi₁ hu
    hd0 hd hm
  have hone := abs_integral_prod_comp_cavity_field_sub_le P μ hE hEi hπ X b hB hf hfi hfi₁ hq hqv hX
    hu hu₂ hD₁ hD₂ (fun (_ : R) _ => 1) (fun _ => by fun_prop) (fun _ => by simp) (M₀ := fun _ => 1)
    (M₁ := fun _ => 0) (M₂ := fun _ => 0) (by simp) (by simp) (by simp) hQi hQ
  obtain ⟨g₀, g₁, g₂, g₃, g₄⟩ := differentiable_and_abs_deriv_le_ite_one
    (p := fun r : R => r = r₁ ∨ r = r₂) hφ hφ₂ (B₀ := 1 + M₀)
    (fun x => (hM₀ x).trans (by linarith)) hM₁ hM₂ (by linarith)
  have htwo := abs_integral_prod_comp_cavity_field_sub_le P μ hE hEi hπ X b hB hf hfi hfi₁ hq hqv hX
    hu hu₂ hD₁ hD₂ _ g₀ g₁ g₂ g₃ g₄ hQi hQ
  rw [integral_prod_ite_eq hu.continuous hB hr φ] at htwo
  have hprob z : IsProbabilityMeasure ((gaussianReal 0 1).tilted fun ξ =>
      u (Real.sqrt q * z + Real.sqrt (v - q) * ξ)) := isProbabilityMeasure_tilted_of_ae_le
    (hu.continuous.measurable.comp (by fun_prop)).aemeasurable (ae_of_all _ fun _ =>
      le_of_abs_le (hB _))
  have hprod (x : R → ℝ) : ∏ r, (if r = r₁ ∨ r = r₂ then φ (x r) else 1) = φ (x r₁) * φ (x r₂) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_pair hr] using
      Fintype.prod_ite_mem ({r₁, r₂} : Finset R) fun r => φ (x r)
  simp only [hprod, Finset.prod_const_one, mul_one, integral_const,
    probReal_univ, smul_eq_mul, one_mul, zero_add, Finset.prod_const, Finset.card_univ] at hone htwo
  have hρ : |∫ z, (∫ ξ, φ (Real.sqrt q * z + Real.sqrt (v - q) * ξ) ∂((gaussianReal 0 1).tilted
      fun ξ => u (Real.sqrt q * z + Real.sqrt (v - q) * ξ))) ^ 2 ∂(gaussianReal 0 1)| ≤ M₀ ^ 2 :=
    abs_integral_le_of_forall_abs_le _ fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_of_forall_abs_le _ fun _ => hM₀ _) 2
  have hK : 1 + D₁ ≤ 1 + M₀ + (M₁ + (1 + M₀) * D₁) := by nlinarith [mul_nonneg h0 hD0]
  exact (abs_sub_mul_le_of_common_value htwo hone hρ hQ0 hQle (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK _) (by positivity))
    (Real.exp_pos _).le) (by positivity)).trans_eq (by ring)

end TwoWeights

end NewField

section TwoFields

variable {Ω α L K₁ K₂ R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Finite L]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K₁] [Fintype K₂] [Fintype R]
  (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
  {E : Ω → α → ℝ} {π : α → L} (X Y : L → K₁ → ℝ) (X' Y' : L → K₂ → ℝ) {u : ℝ → ℝ} {B D₁ D₂ : ℝ}
  {f : Ω → (R → α) → ℝ} {ψ : R → ℝ → ℝ} {M₀ M₁ M₂ : R → ℝ} {d : L → L → ℝ}
  {v ε m : ℝ}

/-- The new field at the parameter `v`, with the shared Gaussian vector `w` and the state `x`. -/
local notation "S[" v ", " w ", " x "]" =>
  Real.sqrt v * (X (π (Prod.fst x)) ⬝ᵥ w + X' (π (Prod.fst x)) ⬝ᵥ Prod.snd x) +
    Real.sqrt (1 - v) * (Y (π (Prod.fst x)) ⬝ᵥ w + Y' (π (Prod.fst x)) ⬝ᵥ Prod.snd x)

/-- The Gibbs law of one replica, with the new term `u (S)` in the energy. -/
local notation "ν[" v ", " p "]" =>
  Measure.tilted (Measure.prod (Measure.tilted μ (E (Prod.fst p))) γ[K₂])
    fun x : α × (K₂ → ℝ) => u (S[v, Prod.snd p, x])

/-- **Derivative of the interpolation between two new fields.** An old system with the Gibbs laws
`μ.tilted (E ω)` receives the new term `u (S)` in its energy, where
`S = √v (X ⬝ᵥ w + X' ⬝ᵥ ξ) + √(1 - v) (Y ⬝ᵥ w + Y' ⬝ᵥ ξ)` interpolates between two independent
Gaussian fields of the same variance. The coefficients depend on the old state, `w` is shared by the
replicas and `ξ` is not. The average of `f ∏ r, ψ r (S r)`, for an old observable `f`, is
differentiable in `v`. Let `d` control the difference of the covariances `Y ⬝ᵥ Y` and `X ⬝ᵥ X` up
to the constant `ε`, and let `m` bound the averages of `|f| d` at the same `v`, for all pairs of
the replicas of `f` and two fresh ones. Then the derivative is at most a constant times `m` plus
`ε` times the average of `|f|`. The constant does not depend on the bound for `u`. -/
theorem exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) (hπ : Measurable π)
    (hXY : ∀ l l', X l ⬝ᵥ Y l' = 0) (hXY' : ∀ l l', X' l ⬝ᵥ Y' l' = 0)
    (hvar : ∀ l, X l ⬝ᵥ X l + X' l ⬝ᵥ X' l = Y l ⬝ᵥ Y l + Y' l ⬝ᵥ Y' l)
    (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u)) (hB : ∀ x, |u x| ≤ B)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (hψd : ∀ r, Differentiable ℝ (ψ r)) (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r)
    (hf : Measurable fun p : Ω × (R → α) => f p.1 p.2)
    (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)))
    (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hd0 : ∀ l l', 0 ≤ d l l')
    (hd : ∀ l l', |Y l ⬝ᵥ Y l' - X l ⬝ᵥ X l'| ≤ d l l' + ε) (hm : ∀ i j : Option (Option R),
      i ≠ j → ∫ p : Ω × (K₁ → ℝ), ∫ a : Option (Option R) → α × (K₂ → ℝ),
        |f p.1 (fun r => (a (some (some r))).1)| * d (π (a i).1) (π (a j).1)
          ∂(Measure.pi fun _ : Option (Option R) => ν[v, p]) ∂(P.prod γ[K₁]) ≤ m) :
    ∃ y, HasDerivAt (fun v => ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ),
        f p.1 (fun r => (a r).1) * ∏ r, ψ r (S[v, p.2, a r])
          ∂(Measure.pi fun _ : R => ν[v, p]) ∂(P.prod γ[K₁])) y v ∧
      |y| ≤ Fintype.card R * (Fintype.card R + 1) * (1 + D₁) ^ 2 *
        (∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) / 2 * (m + ε * ∫ p : Ω × (K₁ → ℝ),
          ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
            ∂(Measure.pi fun _ : R => ν[v, p]) ∂(P.prod γ[K₁])) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hS (s : ℝ) := ((measurable_dotProduct_label_add_dotProduct_label hπ X X').const_mul
    (Real.cos s)).add ((measurable_dotProduct_label_add_dotProduct_label hπ Y Y').const_mul
      (Real.sin s))
  have hJ (s : ℝ) := measurable_and_integrable_integral_pi_tilted_prod_mul_prod_comp P γ[K₁] μ
    γ[K₂] hE hEi hf hfi hfi₁ (S := fun w x => Real.cos s * (X (π x.1) ⬝ᵥ w + X' (π x.1) ⬝ᵥ x.2) +
      Real.sin s * (Y (π x.1) ⬝ᵥ w + Y' (π x.1) ⬝ᵥ x.2)) (hS s) hu.continuous.measurable hB
    (fun r => (hψd r).continuous.measurable) hM₀
  have hcos (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : Real.cos (Real.arccos √v) = √v :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg v]) (Real.sqrt_le_one.2 hv.2.le)
  have hsin (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : Real.sin (Real.arccos √v) = √(1 - v) := by
    rw [Real.sin_arccos, Real.sq_sqrt hv.1.le]
  have hV : Measurable fun p : (K₁ → ℝ) × (α × (K₂ → ℝ)) => u (S[v, p.1, p.2]) := by
    have h := hu.continuous.measurable.comp (hS (Real.arccos √v))
    simp only [hcos v hv, hsin v hv] at h
    exact h
  have hpair (i j : Option (Option R)) := (integrable_and_integral_abs_mul_label_le_exp_mul P γ[K₁]
    μ γ[K₂] hE hEi hπ hf hfi hfi₁ (V := fun w x => u (S[v, w, x])) hV (fun _ _ => hB _) i j
    fun l l' => Y l ⬝ᵥ Y l' - X l ⬝ᵥ X l').2.1
  obtain ⟨z, hz, hzm⟩ :=
    exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le_of_integral_pair_le P
      (fun ω => μ.tilted (E ω)) π hπ X Y X' Y' hXY hXY' hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁
      hM₂ hfi hfi₁ (fun s => ((hJ s).1.stronglyMeasurable.integral_prod_right'
        (ν := γ[K₁])).aestronglyMeasurable) (Real.arccos √v)
      (fun i j _ => by simpa only [hcos v hv, hsin v hv] using (hpair i j).integral_prod_left)
      fun i j hij => by
        simp only [hcos v hv, hsin v hv]
        exact (integral_prod _ (hpair i j)).symm.trans_le ((integral_abs_mul_label_le P γ[K₁] μ
          γ[K₂] hE hEi hπ hf hfi hfi₁ (V := fun w x => u (S[v, w, x])) hV (fun _ _ => hB _) i j hd0
          hd).trans (add_le_add_left (hm i j hij) _))
  refine ⟨-z / 2, (HasDerivAt.comp_arccos_sqrt_of_sin_cos hv.1 hv.2 hz).congr_of_eventuallyEq ?_,
    ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hv] with v' hv'
    refine Eq.trans ?_ (integral_prod _ (hJ (Real.arccos √v')).2)
    simp only [hcos v' hv', hsin v' hv']
  · rw [abs_div, abs_neg, abs_two]
    exact (div_le_div_of_nonneg_right hzm zero_le_two).trans_eq (by ring)

end TwoFields

end ProbabilityTheory

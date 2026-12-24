/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein

/-!
# Integration by parts for observables of a Gaussian vector field

`ProbabilityTheory.integral_fieldFirstDeriv_eq_integral_fieldCrossTerm` is stated for an energy and
an observable of the replicas whose derivatives along every Gaussian coordinate are given. Here
the energy `h ω (π a) + V (S ω a)` and the observable `Φ(π(σ_r), S(σ_r))` depend on the disorder
through a field vector `S ω a : κ → ℝ`, and every Gaussian coordinate moves only the coordinate `k`
of the field, at a constant speed. Then all these derivatives follow from the partial derivatives
of `V` and `Φ` in the coordinate `k`.

* `ProbabilityTheory.integral_fieldFirstDeriv_comp_field_eq_integral_fieldCrossTerm`: the
  integration by parts for such a field.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

/-- **A field of one replica moves along a line.** If the state of the replica `r` runs along a
path `g` through `σ r` on which the label `π` is constant and the field `S` moves only in the
coordinate `k`, at the constant speed `b`, then an observable `W` of the labels and the fields of
the replicas changes at the speed `b W'_r`. -/
theorem hasDerivAt_comp_field_update_replica {α X R κ : Type*} [Fintype R] [DecidableEq R]
    [DecidableEq κ] {S : α → κ → ℝ} {π : α → X} {k : κ} {W : (R → X) → (R → κ → ℝ) → ℝ}
    {W' : R → (R → X) → (R → κ → ℝ) → ℝ}
    (hW : ∀ x Y (c : R → ℝ), HasDerivAt (fun τ => W x fun r => update (Y r) k (Y r k + c r * τ))
      (∑ r, c r * W' r x Y) 0)
    (σ : R → α) (r : R) {g : ℝ → α} (hπ : ∀ τ, π (g τ) = π (σ r)) {A b : ℝ}
    (hg : ∀ τ, S (g τ) = update (S (σ r)) k (A + b * τ)) {z : ℝ} (hz : g z = σ r) :
    HasDerivAt (fun τ => W (fun r' => π (update σ r (g τ) r')) fun r' => S (update σ r (g τ) r'))
      (b * W' r (fun r' => π (σ r')) fun r' => S (σ r')) z := by
  have hx (τ : ℝ) : (fun r' => π (update σ r (g τ) r')) = fun r' => π (σ r') :=
    funext fun r' => by rcases eq_or_ne r' r with rfl | h <;> simp [*]
  have hY (τ : ℝ) : (fun r' => S (update σ r (g τ) r')) = fun r' => update (S (σ r')) k
      ((if r' = r then A else S (σ r') k) + (if r' = r then b else 0) * τ) :=
    funext fun r' => by rcases eq_or_ne r' r with rfl | h <;> simp [*]
  have e := hY z
  rw [hz, update_eq_self] at e
  simp only [hx, hY]
  refine (hasDerivAt_comp_pi_update_const_add_mul (hW _) _ _ _ z).congr_deriv ?_
  rw [← e]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- **Integration by parts of a first field derivative, for a Gaussian vector field.** The energy
`h ω (π a) + V (S ω a)` and the observable `Φ(π(σ_r), S(σ_r))` depend on a label `π a` of the state
and on a field vector `S ω a`. Every quenched Gaussian coordinate `c_i` and every Gaussian
coordinate `d_l` of the one-replica law moves only the coordinate `k` of the field, with slopes
`b_i(π a)` and `b'_l(π a)`. The speed is `w ω a = ∑_i β_i(π a) c_i(ω) + ∑_l β'_l(π a) d_l(a)`, with
covariance kernel `Γ(x, x') = ∑_i b_i(x) β_i(x')`, and it is uncorrelated with the field at one
point: `Γ(x, x) + ∑_l b'_l(x) β'_l(x) = 0`. Then the expected first derivative of the Gibbs
average of `Φ` in the coordinate `k` of the field, in the direction `w`, is the expected
cross-replica part with kernel `Γ`. -/
theorem integral_fieldFirstDeriv_comp_field_eq_integral_fieldCrossTerm
    {Ω α X R I L κ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace X]
    [Fintype R] [DecidableEq R] [Fintype I] [Fintype L] [DecidableEq κ]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P]
    -- the field, the label, the energy and the observable
    {S : Ω → α → κ → ℝ} (hS : Measurable (uncurry S)) {π : α → X} (hπ : Measurable π) {k : κ}
    {h : Ω → X → ℝ} (hh : Measurable (uncurry h)) (hhb : ∀ ω, ∃ B, ∀ x, h ω x ≤ B)
    {V V' V'' : (κ → ℝ) → ℝ} (hVm : Measurable V) (hV'm : Measurable V') (hV''m : Measurable V'')
    (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' (update S k r)) (V'' (update S k r)) r)
    {B D₁ D₂ : ℝ} (hVb : ∀ S, V S ≤ B) (hV'b : ∀ S, |V' S| ≤ D₁) (hV''b : ∀ S, |V'' S| ≤ D₂)
    {Φ : (R → X) → (R → κ → ℝ) → ℝ} {Φ' : R → (R → X) → (R → κ → ℝ) → ℝ}
    {Φ'' : R → R → (R → X) → (R → κ → ℝ) → ℝ} (hΦ : Measurable (uncurry Φ))
    (hΦ' : ∀ r, Measurable (uncurry (Φ' r))) (hΦ'' : ∀ r r', Measurable (uncurry (Φ'' r r')))
    {C C' C'' : ℝ} (hΦb : ∀ x Y, |Φ x Y| ≤ C) (hΦ'b : ∀ r x Y, |Φ' r x Y| ≤ C')
    (hΦ''b : ∀ r r' x Y, |Φ'' r r' x Y| ≤ C'')
    (hΦd : ∀ x Y (c : R → ℝ), HasDerivAt (fun τ => Φ x fun r => update (Y r) k (Y r k + c r * τ))
      (∑ r, c r * Φ' r x Y) 0)
    (hΦ'd : ∀ r₀ x Y (c : R → ℝ), HasDerivAt
      (fun τ => Φ' r₀ x fun r => update (Y r) k (Y r k + c r * τ)) (∑ r, c r * Φ'' r₀ r x Y) 0)
    -- the quenched coordinates
    {c : I → Ω → ℝ} {upd : I → Ω → ℝ → Ω} (hP : ∀ i, IsStdGaussianCoord P (c i) (upd i))
    (hc : ∀ i, Integrable (c i) P) (hupd : ∀ i ω, upd i ω (c i ω) = ω)
    (hhupd : ∀ i ω τ, h (upd i ω τ) = h ω) {Bb Bβ : ℝ} {b β : I → X → ℝ}
    (hb : ∀ i, Measurable (b i)) (hβ : ∀ i, Measurable (β i)) (hbb : ∀ i x, |b i x| ≤ Bb)
    (hββ : ∀ i x, |β i x| ≤ Bβ)
    (hSupd : ∀ i ω a, ∃ A, ∀ τ, S (upd i ω τ) a = update (S ω a) k (A + b i (π a) * τ))
    -- the coordinates of the one-replica law
    {d : L → α → ℝ} {updb : L → α → ℝ → α} (hμ : ∀ l, IsStdGaussianCoord μ (d l) (updb l))
    (hd : ∀ l, Integrable (d l) μ) (hupdb : ∀ l a, updb l a (d l a) = a)
    (hπupd : ∀ l a τ, π (updb l a τ) = π a) {b' β' : L → X → ℝ}
    (hb' : ∀ l, Measurable (b' l)) (hβ' : ∀ l, Measurable (β' l)) (hbb' : ∀ l x, |b' l x| ≤ Bb)
    (hββ' : ∀ l x, |β' l x| ≤ Bβ)
    (hSupdb : ∀ l ω a, ∃ A, ∀ τ, S ω (updb l a τ) = update (S ω a) k (A + b' l (π a) * τ))
    -- the speed, its covariance kernel, and the cancellation at one point
    {w : Ω → α → ℝ} (hw : ∀ ω a, w ω a = ∑ i, β i (π a) * c i ω + ∑ l, β' l (π a) * d l a)
    {Γ : X → X → ℝ} (hΓ : ∀ x x', Γ x x' = ∑ i, b i x * β i x')
    (hcancel : ∀ x, Γ x x + ∑ l, b' l x * β' l x = 0) :
    Integrable (fun ω => (∫ σ, ∑ r, Φ' r (fun r => π (σ r)) (fun r => S ω (σ r)) * w ω (σ r)
          ∂(Measure.pi fun _ => μ.tilted fun a => h ω (π a) + V (S ω a))) +
        replicaDiff (μ.tilted fun a => h ω (π a) + V (S ω a))
          (fun σ => Φ (fun r => π (σ r)) fun r => S ω (σ r)) fun a => V' (S ω a) * w ω a) P ∧
    ∫ ω, ((∫ σ, ∑ r, Φ' r (fun r => π (σ r)) (fun r => S ω (σ r)) * w ω (σ r)
          ∂(Measure.pi fun _ => μ.tilted fun a => h ω (π a) + V (S ω a))) +
        replicaDiff (μ.tilted fun a => h ω (π a) + V (S ω a))
          (fun σ => Φ (fun r => π (σ r)) fun r => S ω (σ r)) fun a => V' (S ω a) * w ω a) ∂P =
      ∫ ω, fieldCrossTerm (μ.tilted fun a => h ω (π a) + V (S ω a))
        (fun σ => Φ (fun r => π (σ r)) fun r => S ω (σ r))
        (fun r σ => Φ' r (fun r => π (σ r)) fun r => S ω (σ r))
        (fun r r' σ => Φ'' r r' (fun r => π (σ r)) fun r => S ω (σ r))
        (fun a => V' (S ω a)) (fun a a' => Γ (π a) (π a')) ∂P := by
  have hm : Measurable fun p : Ω × (R → α) => (fun r => π (p.2 r), fun r => S p.1 (p.2 r)) :=
    (Measurable.of_eval fun r => by fun_prop).prodMk (Measurable.of_eval fun r =>
      hS.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd)))
  have hline {W : (R → X) → (R → κ → ℝ) → ℝ} {W' : R → (R → X) → (R → κ → ℝ) → ℝ}
      (hW : ∀ x Y (c : R → ℝ), HasDerivAt
        (fun τ => W x fun r => update (Y r) k (Y r k + c r * τ)) (∑ r, c r * W' r x Y) 0)
      (i : I) (ω : Ω) (σ : R → α) (z : ℝ) :
      HasDerivAt (fun τ => W (fun r => π (σ r)) fun r => S (upd i ω τ) (σ r))
        (∑ r', b i (π (σ r')) * W' r' (fun r => π (σ r)) fun r => S (upd i ω z) (σ r)) z := by
    choose A hA using fun r => hSupd i ω (σ r)
    simp only [hA]
    exact hasDerivAt_comp_pi_update_const_add_mul (hW _) _ A _ z
  have hlineb {W W' : (κ → ℝ) → ℝ}
      (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r)
      (l : L) (ω : Ω) (a : α) :
      HasDerivAt (fun τ => W (S ω (updb l a τ))) (b' l (π a) * W' (S ω a)) (d l a) := by
    simpa only [hupdb] using hasDerivAt_comp_of_eq_update hW (hSupdb l ω a).choose_spec (d l a)
  choose Bh hBh using hhb
  have key := integral_fieldFirstDeriv_eq_integral_fieldCrossTerm (μ := μ) (P := P)
    (E := fun ω a => h ω (π a) + V (S ω a))
    (F := fun ω σ => Φ (fun r => π (σ r)) fun r => S ω (σ r))
    (F' := fun ω r σ => Φ' r (fun r => π (σ r)) fun r => S ω (σ r))
    (F'' := fun ω r r' σ => Φ'' r r' (fun r => π (σ r)) fun r => S ω (σ r))
    (v₁ := fun ω a => V' (S ω a)) (v₂ := fun ω a => V'' (S ω a)) (b := fun i a => b i (π a))
    (β := fun i a => β i (π a)) (b' := fun l a => b' l (π a)) (β' := fun l a => β' l (π a))
    (by fun_prop) (fun ω => ⟨Bh ω + B, fun a => add_le_add (hBh ω _) (hVb _)⟩)
    (hΦ.comp hm) (fun r => (hΦ' r).comp hm) (fun r r' => (hΦ'' r r').comp hm) (hV'm.comp hS)
    (hV''m.comp hS) (fun _ _ => hΦb _ _) (fun _ r _ => hΦ'b r _ _) (fun _ r r' _ => hΦ''b r r' _ _)
    (fun _ _ => hV'b _) (fun _ _ => hV''b _) hP hc hupd
    (fun i ω => ⟨Bh ω + B, fun r a => add_le_add (by rw [hhupd]; exact hBh ω _) (hVb _)⟩)
    (fun i => (hb i).comp hπ) (fun i => (hβ i).comp hπ) (fun i a => hbb i _) (fun i a => hββ i _)
    (fun i ω a r => by
      simpa only [hhupd] using
        (hasDerivAt_comp_of_eq_update hV (hSupd i ω a).choose_spec r).const_add _)
    (fun i ω a r => hasDerivAt_comp_of_eq_update hV' (hSupd i ω a).choose_spec r)
    (hline hΦd) (fun i ω σ r₀ r => hline (hΦ'd r₀) i ω σ r) hμ hd hupdb
    (fun l => (hb' l).comp hπ) (fun l => (hβ' l).comp hπ) (fun l a => hbb' l _)
    (fun l a => hββ' l _)
    (fun l ω a => by simpa only [hπupd] using (hlineb hV l ω a).const_add _) (hlineb hV')
    (fun l a τ => by rw [hπupd])
    (fun l ω σ r => hasDerivAt_comp_field_update_replica hΦd σ r (hπupd l _)
      (hSupdb l ω (σ r)).choose_spec (hupdb l _))
    (fun l ω σ r => hasDerivAt_comp_field_update_replica (hΦ'd r) σ r (hπupd l _)
      (hSupdb l ω (σ r)).choose_spec (hupdb l _))
    fun a => by rw [← hΓ]; exact hcancel _
  simpa only [← hw, ← hΓ] using key

end ProbabilityTheory

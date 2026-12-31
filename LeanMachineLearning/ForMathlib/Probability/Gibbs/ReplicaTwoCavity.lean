/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Two replicas of a cavity system: `E U₁ U₂ = E (E₁ U₁)²`

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.1, (5.73)--(5.74).

* `MeasureTheory.integral_integral_pi_tilted_pi_two_cavity`: let `z_k ∼ μ` (`k ∈ κ`) and, for each
  replica `r`, let `ξ̂^r ∈ κ → Ξ` be tilted jointly by `exp ∑_{j ∈ J} γ(θ(z_j, ξ̂_j))`. For
  distinct `k₀ k₁ k₂ ∈ J` and distinct replicas `r₁ ≠ r₂`, the average of
  `w(θ^{r₁}_{k₀}, θ^{r₁}_{k₁}) w(θ^{r₂}_{k₀}, θ^{r₂}_{k₂})` is
  `∫ (∫ g(θ(z, ξ)) d(tilted)(ξ))² dμ(z)`, `g(x) = ∫∫ w(x, θ(z', ξ')) d(tilted)(ξ') dμ(z')`.
  The proof uses that distinct replicas are independent (`integral_pi_mul_of_ne`), that distinct
  coordinates are independent under the tilted product law, and Fubini over the `z`-coordinates.
* `MeasureTheory.integral_pi_tilted_sum_two_coordinates`,
  `MeasureTheory.integral_pi_tilted_sum_mul_two_coordinates`: the average of a function of two
  coordinates under a product law tilted by a sum over the coordinates in `J`, for one replica and
  for a product over two replicas.

* `MeasureTheory.integral_integral_pi_tilted_prod_add_mul_comp_snd`: the quenched replica average
  of an additively split energy factors as a product also when the second observable depends on
  the second disorder variable.

No model enters: `θ`, `w`, `γ` are arbitrary measurable (bounded) maps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function

namespace MeasureTheory

/-- **A random replica average factors even when the second observable depends on the second
disorder variable.** An additively split energy `E₁(z₁, a) + E₂(z₂, b)` on a product state space,
disorder `ω ↦ (z₁, z₂)` with independent parts, and an observable `F(a-replicas) G(z₂, b-replicas)`:
the quenched average is the product of the `z₁`-average of `F` and the `z₂`-average of `G`.
This is `integral_integral_integral_pi_tilted_prod_add_comp_mul` with the product law of `(z₁, z₂)`
in place of two nested integrals, and a joint (not only `z₂`-parametrized) observable. -/
theorem integral_integral_pi_tilted_prod_add_mul_comp_snd
    {𝕜 Ω Z₁ Z₂ A B I : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Z₁]
    [MeasurableSpace Z₂] [MeasurableSpace A] [MeasurableSpace B] [Fintype I]
    {P : Measure Ω} {η₁ : Measure Z₁} {η₂ : Measure Z₂} [SFinite η₁] [SFinite η₂]
    {Φ : Ω → Z₁ × Z₂} (hΦ : MeasurePreserving Φ P (η₁.prod η₂))
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]
    (E₁ : Z₁ → A → ℝ) (E₂ : Z₂ → B → ℝ) (F : (I → A) → 𝕜) (G : Z₂ → (I → B) → 𝕜)
    (hF : AEStronglyMeasurable (fun z => ∫ a, F a ∂(Measure.pi fun _ : I => μ.tilted (E₁ z))) η₁)
    (hG : AEStronglyMeasurable
      (fun z => ∫ b, G z b ∂(Measure.pi fun _ : I => ν.tilted (E₂ z))) η₂) :
    (∫ ω, ∫ σ : I → A × B, F (fun i => (σ i).1) * G (Φ ω).2 (fun i => (σ i).2)
      ∂(Measure.pi fun _ : I => (μ.prod ν).tilted
        fun p => E₁ (Φ ω).1 p.1 + E₂ (Φ ω).2 p.2) ∂P) =
    (∫ z, ∫ a, F a ∂(Measure.pi fun _ : I => μ.tilted (E₁ z)) ∂η₁) *
      ∫ z, ∫ b, G z b ∂(Measure.pi fun _ : I => ν.tilted (E₂ z)) ∂η₂ := by
  have h (ω : Ω) : (∫ σ : I → A × B, F (fun i => (σ i).1) * G (Φ ω).2 (fun i => (σ i).2)
        ∂(Measure.pi fun _ : I => (μ.prod ν).tilted
          fun p => E₁ (Φ ω).1 p.1 + E₂ (Φ ω).2 p.2)) =
      (∫ a, F a ∂(Measure.pi fun _ : I => μ.tilted (E₁ (Φ ω).1))) *
        ∫ b, G (Φ ω).2 b ∂(Measure.pi fun _ : I => ν.tilted (E₂ (Φ ω).2)) :=
    integral_pi_tilted_prod_add_mul _ _ F (G (Φ ω).2)
  simp_rw [h]
  rw [← integral_prod_mul]
  exact hΦ.integral_comp_of_aestronglyMeasurable (hF.comp_fst.mul hG.comp_snd)

/-- **Two coordinates of a product law tilted by a sum over a set of coordinates.** -/
theorem integral_pi_tilted_sum_two_coordinates {κ Ξ E : Type*} [Fintype κ] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : κ → Measure Ξ) [∀ k, IsProbabilityMeasure (ν k)]
    {J : Finset κ} (e : κ → Ξ → ℝ) (he : ∀ j ∈ J, Integrable (fun x => Real.exp (e j x)) (ν j))
    {k k' : κ} (hk : k ∈ J) (hk' : k' ∈ J) (hkk' : k ≠ k') {g : Ξ → Ξ → E}
    (hg : Integrable (fun p : Ξ × Ξ => g p.1 p.2)
      (((ν k).tilted (e k)).prod ((ν k').tilted (e k')))) :
    ∫ a, g (a k) (a k') ∂((Measure.pi ν).tilted fun b => ∑ j ∈ J, e j (b j)) =
      ∫ x, ∫ y, g x y ∂((ν k').tilted (e k')) ∂((ν k).tilted (e k)) := by
  obtain ⟨ρ, hρ, hρe, h⟩ := Measure.exists_tilted_pi_sum_eq_pi ν e he
  rw [h, ← hρe k hk, ← hρe k' hk']
  exact integral_pi_two_coordinates ρ hkk' (by rwa [hρe k hk, hρe k' hk'])

/-- **Two replicas of a tilted product law, two coordinates each.** -/
theorem integral_pi_tilted_sum_mul_two_coordinates {κ Ξ R : Type*} [Fintype κ] [Fintype R]
    [MeasurableSpace Ξ] (ν : κ → Measure Ξ) [∀ k, IsProbabilityMeasure (ν k)] {J : Finset κ}
    (e : κ → Ξ → ℝ) (he : ∀ j ∈ J, Integrable (fun x => Real.exp (e j x)) (ν j)) {r r' : R}
    (hr : r ≠ r') {k l k' l' : κ} (hk : k ∈ J) (hl : l ∈ J) (hkl : k ≠ l) (hk' : k' ∈ J)
    (hl' : l' ∈ J) (hkl' : k' ≠ l') {g g' : Ξ → Ξ → ℝ} (hg : Measurable (uncurry g)) {C : ℝ}
    (hgb : ∀ x y, |g x y| ≤ C) (hg' : Measurable (uncurry g')) {C' : ℝ}
    (hgb' : ∀ x y, |g' x y| ≤ C') :
    ∫ b : R → κ → Ξ, g (b r k) (b r l) * g' (b r' k') (b r' l')
        ∂(Measure.pi fun _ : R => (Measure.pi ν).tilted fun b => ∑ j ∈ J, e j (b j)) =
      (∫ x, ∫ y, g x y ∂((ν l).tilted (e l)) ∂((ν k).tilted (e k))) *
        ∫ x, ∫ y, g' x y ∂((ν l').tilted (e l')) ∂((ν k').tilted (e k')) := by
  have hexp : Integrable (fun b : κ → Ξ => Real.exp (∑ j ∈ J, e j (b j))) (Measure.pi ν) := by
    classical
    refine (Integrable.fintype_prod (f := fun j x => if j ∈ J then Real.exp (e j x) else 1)
      (μ := ν) fun j => ?_).congr (ae_of_all _ fun b => ?_)
    · split_ifs with hj
      exacts [he j hj, integrable_const _]
    · simp [Real.exp_sum, Finset.prod_ite_mem]
  have := isProbabilityMeasure_tilted hexp
  have hprob {j : κ} (hj : j ∈ J) := isProbabilityMeasure_tilted (he j hj)
  have := hprob hk; have := hprob hl; have := hprob hk'; have := hprob hl'
  rw [integral_pi_mul_of_ne
      (fun _ => (Measure.pi ν).tilted fun b => ∑ j ∈ J, e j (b j)) hr
      (fun a : κ → Ξ => g (a k) (a l)) (fun a : κ → Ξ => g' (a k') (a l')),
    integral_pi_tilted_sum_two_coordinates ν e he hk hl hkl
      (integrable_of_measurable_bound hg fun _ => hgb _ _),
    integral_pi_tilted_sum_two_coordinates ν e he hk' hl' hkl'
      (integrable_of_measurable_bound hg' fun _ => hgb' _ _)]

/-- **The two-cavity computation at a fixed disorder** `z`. The two replicas are independent, and
the two sites of one replica are independent, so the average is a product of two averages. -/
private theorem integral_pi_tilted_pi_two_cavity {Z Ξ T κ R : Type*} [MeasurableSpace Z]
    [MeasurableSpace Ξ] [MeasurableSpace T] [Fintype κ] [Fintype R]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {θ : Z × Ξ → T} (hθ : Measurable θ) {γ : T → ℝ} (hγ : Measurable γ) {B : ℝ}
    (hγb : ∀ x, |γ x| ≤ B) {w : T → T → ℝ} (hw : Measurable (uncurry w)) {C : ℝ}
    (hwb : ∀ x y, |w x y| ≤ C) {J : Finset κ} {k₀ k₁ k₂ : κ} (hk₀ : k₀ ∈ J) (hk₁ : k₁ ∈ J)
    (hk₂ : k₂ ∈ J) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) {r₁ r₂ : R} (hr : r₁ ≠ r₂) (z : κ → Z) :
    ∫ b : R → κ → Ξ,
        w (θ (z k₀, b r₁ k₀)) (θ (z k₁, b r₁ k₁)) * w (θ (z k₀, b r₂ k₀)) (θ (z k₂, b r₂ k₂))
      ∂(Measure.pi fun _ : R => (Measure.pi fun _ : κ => ν).tilted
        fun b => ∑ j ∈ J, γ (θ (z j, b j))) =
      (∫ ξ, ∫ ξ', w (θ (z k₀, ξ)) (θ (z k₁, ξ')) ∂(ν.tilted fun ξ' => γ (θ (z k₁, ξ')))
          ∂(ν.tilted fun ξ => γ (θ (z k₀, ξ)))) *
        ∫ ξ, ∫ ξ', w (θ (z k₀, ξ)) (θ (z k₂, ξ')) ∂(ν.tilted fun ξ' => γ (θ (z k₂, ξ')))
          ∂(ν.tilted fun ξ => γ (θ (z k₀, ξ))) := by
  have hW : Measurable fun p : (Z × Ξ) × (Z × Ξ) => w (θ p.1) (θ p.2) :=
    hw.comp ((hθ.comp measurable_fst).prodMk (hθ.comp measurable_snd))
  have he (z : Z) : Integrable (fun ξ => Real.exp (γ (θ (z, ξ)))) ν :=
    integrable_exp_of_ae_le ((hγ.comp hθ).comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun ξ => (le_abs_self _).trans (hγb _))
  let g (k : κ) (ξ ξ' : Ξ) : ℝ := w (θ (z k₀, ξ)) (θ (z k, ξ'))
  have hg (k : κ) : Measurable (uncurry (g k)) :=
    hW.comp (by fun_prop : Measurable fun p : Ξ × Ξ => ((z k₀, p.1), (z k, p.2)))
  exact integral_pi_tilted_sum_mul_two_coordinates (fun _ => ν) (fun j ξ => γ (θ (z j, ξ)))
    (fun j _ => he (z j)) hr hk₀ hk₁ h01 hk₀ hk₂ h02 (hg k₁) (fun _ _ => hwb _ _) (hg k₂)
    fun _ _ => hwb _ _

/-- **The two-cavity computation `E U₁ U₂ = E (E₁ U₁)²`, (5.74).** Let `z_k ∼ μ` (`k ∈ κ`), and for
each replica `r` let `ξ̂^r ∈ κ → Ξ` be drawn from `ν^κ` tilted by `exp ∑_{j ∈ J} γ(θ(z_j, ξ̂_j))`.
For distinct `k₀ k₁ k₂ ∈ J` and distinct replicas `r₁ ≠ r₂`,
`E[w(θ^{r₁}_{k₀}, θ^{r₁}_{k₁}) w(θ^{r₂}_{k₀}, θ^{r₂}_{k₂})]` equals
`∫ (∫ g(θ(z, ξ)) d(ν tilted by γ ∘ θ(z, ·))(ξ))² dμ(z)` with
`g(x) = ∫∫ w(x, θ(z', ξ')) d(ν tilted by γ ∘ θ(z', ·))(ξ') dμ(z')`. -/
theorem integral_integral_pi_tilted_pi_two_cavity {Z Ξ T κ R : Type*} [MeasurableSpace Z]
    [MeasurableSpace Ξ] [MeasurableSpace T] [Fintype κ] [Fintype R]
    {μ : Measure Z} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {θ : Z × Ξ → T} (hθ : Measurable θ) {γ : T → ℝ} (hγ : Measurable γ) {B : ℝ}
    (hγb : ∀ x, |γ x| ≤ B) {w : T → T → ℝ} (hw : Measurable (uncurry w)) {C : ℝ}
    (hwb : ∀ x y, |w x y| ≤ C) {J : Finset κ} {k₀ k₁ k₂ : κ} (hk₀ : k₀ ∈ J) (hk₁ : k₁ ∈ J)
    (hk₂ : k₂ ∈ J) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) {r₁ r₂ : R} (hr : r₁ ≠ r₂) :
    ∫ z : κ → Z, ∫ b : R → κ → Ξ,
        w (θ (z k₀, b r₁ k₀)) (θ (z k₁, b r₁ k₁)) * w (θ (z k₀, b r₂ k₀)) (θ (z k₂, b r₂ k₂))
      ∂(Measure.pi fun _ : R => (Measure.pi fun _ : κ => ν).tilted
          fun b => ∑ j ∈ J, γ (θ (z j, b j))) ∂(Measure.pi fun _ : κ => μ) =
      ∫ z, (∫ ξ, (∫ z', ∫ ξ', w (θ (z, ξ)) (θ (z', ξ'))
          ∂(ν.tilted fun ξ' => γ (θ (z', ξ'))) ∂μ) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) ^ 2 ∂μ := by
  have hγθ : Measurable fun p : Z × Ξ => γ (θ p) := hγ.comp hθ
  have hW : Measurable fun p : (Z × Ξ) × (Z × Ξ) => w (θ p.1) (θ p.2) :=
    hw.comp ((hθ.comp measurable_fst).prodMk (hθ.comp measurable_snd))
  have hρ (z : Z) : IsProbabilityMeasure (ν.tilted fun ξ => γ (θ (z, ξ))) :=
    isProbabilityMeasure_tilted_of_ae_le (hγθ.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun ξ => (le_abs_self _).trans (hγb _))
  -- the average of `w` at two sites whose disorders are `a` and `b`
  obtain ⟨Q, hQ⟩ : ∃ Q : Z → Z → ℝ, ∀ a b, Q a b = ∫ ξ, ∫ ξ', w (θ (a, ξ)) (θ (b, ξ'))
    ∂(ν.tilted fun ξ' => γ (θ (b, ξ'))) ∂(ν.tilted fun ξ => γ (θ (a, ξ))) := ⟨_, fun _ _ => rfl⟩
  have hYm : Measurable fun q : (Z × Z) × Ξ => ∫ ξ', w (θ (q.1.1, q.2)) (θ (q.1.2, ξ'))
      ∂(ν.tilted fun ξ' => γ (θ (q.1.2, ξ'))) :=
    measurable_integral_tilted_dep
      (hγθ.comp (by fun_prop : Measurable fun q : ((Z × Z) × Ξ) × Ξ => (q.1.1.2, q.2)))
      (hW.comp (by fun_prop :
        Measurable fun q : ((Z × Z) × Ξ) × Ξ => ((q.1.1.1, q.1.2), (q.1.1.2, q.2))))
  have hYb (a b : Z) (ξ : Ξ) : |∫ ξ', w (θ (a, ξ)) (θ (b, ξ'))
      ∂(ν.tilted fun ξ' => γ (θ (b, ξ')))| ≤ C :=
    abs_integral_le_of_forall_abs_le _ fun _ => hwb _ _
  have hQm : Measurable fun p : Z × Z => Q p.1 p.2 := by
    simp only [hQ]
    exact measurable_integral_tilted_dep
      (hγθ.comp (by fun_prop : Measurable fun q : (Z × Z) × Ξ => (q.1.1, q.2))) hYm
  have hQb (a b : Z) : |Q a b| ≤ C := by
    rw [hQ]
    exact abs_integral_le_of_forall_abs_le _ fun _ => hYb _ _ _
  have hstep (z : κ → Z) : ∫ b : R → κ → Ξ, w (θ (z k₀, b r₁ k₀)) (θ (z k₁, b r₁ k₁)) *
        w (θ (z k₀, b r₂ k₀)) (θ (z k₂, b r₂ k₂))
      ∂(Measure.pi fun _ : R => (Measure.pi fun _ : κ => ν).tilted
        fun b => ∑ j ∈ J, γ (θ (z j, b j))) = Q (z k₀) (z k₁) * Q (z k₀) (z k₂) := by
    rw [hQ, hQ]
    exact integral_pi_tilted_pi_two_cavity hθ hγ hγb hw hwb hk₀ hk₁ hk₂ h01 h02 hr z
  simp only [hstep]
  rw [integral_pi_three_coordinates (fun _ => μ) h01 h02 h12 (f := fun a b c => Q a b * Q a c)
    (integrable_of_measurable_bound
      ((hQm.comp (by fun_prop : Measurable fun p : Z × Z × Z => (p.1, p.2.1))).mul
        (hQm.comp (by fun_prop : Measurable fun p : Z × Z × Z => (p.1, p.2.2))))
      fun p => abs_mul_le_mul_of_abs_le (hQb _ _) (hQb _ _))]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [integral_const_mul, integral_mul_const, ← sq]
  simp only [hQ]
  congr 1
  refine integral_integral_swap (f := fun b ξ => ∫ ξ', w (θ (a, ξ)) (θ (b, ξ'))
    ∂(ν.tilted fun ξ' => γ (θ (b, ξ')))) (integrable_of_measurable_bound (M := C) ?_ fun p => ?_)
  · exact hYm.comp (f := fun p : Z × Ξ => ((a, p.1), p.2)) (by fun_prop)
  · exact hYb a p.1 p.2

end MeasureTheory

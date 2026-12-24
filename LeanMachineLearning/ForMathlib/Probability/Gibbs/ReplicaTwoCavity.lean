/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Two replicas of a cavity system: `E U₁ U₂ = E (E₁ U₁)²`

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.1, (5.73)--(5.74).

* `MeasureTheory.integral_integral_pi_tilted_pi_two_cavity`: let `z_k ∼ μ` (`k ∈ κ`) and, for each
  replica `r`, let `ξ̂^r ∈ κ → Ξ` be tilted jointly by `exp ∑_{j ∈ J} γ(θ(z_j, ξ̂_j))`. For
  distinct `k₀ k₁ k₂ ∈ J` and distinct replicas `r₁ ≠ r₂`, the average of
  `w(θ^{r₁}_{k₀}, θ^{r₁}_{k₁}) w(θ^{r₂}_{k₀}, θ^{r₂}_{k₂})` is
  `∫ (∫ g(θ(z, ξ)) d(tilted)(ξ))² dμ(z)`, `g(x) = ∫∫ w(x, θ(z', ξ')) d(tilted)(ξ') dμ(z')`.
  The proof turns the tilt of the product law into a product of one-dimensional tilts
  (`Measure.pi_tilted_eq_tilted_sum`), uses that distinct replicas and
  distinct coordinates are independent (`integral_pi_mul_of_ne`, `integral_pi_two_coordinates`,
  `integral_pi_three_coordinates`) and Fubini over the `z`-coordinates.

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

/-- Measurability of `a ↦ w (f a) (g a)` for a jointly measurable `w`. -/
private theorem measurable_pair_apply {α T : Type*} [MeasurableSpace α] [MeasurableSpace T]
    {w : T → T → ℝ} (hw : Measurable (uncurry w)) {f g : α → T} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => w (f a) (g a) :=
  hw.comp (hf.prodMk hg)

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
  classical
  have hθz : ∀ z : Z, Measurable fun ξ : Ξ => θ (z, ξ) := fun z =>
    hθ.comp (measurable_const.prodMk measurable_id)
  have hγθ : Measurable fun p : Z × Ξ => γ (θ p) := hγ.comp hθ
  have hρprob : ∀ z : Z, IsProbabilityMeasure (ν.tilted fun ξ => γ (θ (z, ξ))) := fun z =>
    isProbabilityMeasure_tilted_of_ae_le (C := B)
      ((hγ.comp (hθz z)).aemeasurable) (ae_of_all _ fun ξ => (le_abs_self _).trans (hγb _))
  -- the inner integral
  obtain ⟨Y, hY⟩ : ∃ Y : Z × Z × Ξ → ℝ, ∀ q, Y q =
      ∫ x₁, w (θ (q.1, q.2.2)) (θ (q.2.1, x₁)) ∂(ν.tilted fun ξ => γ (θ (q.2.1, ξ))) :=
    ⟨_, fun _ => rfl⟩
  have hYm : Measurable Y := by
    have := measurable_integral_tilted_dep (μ := ν)
      (e := fun (q : Z × Z × Ξ) (x₁ : Ξ) => γ (θ (q.2.1, x₁)))
      (Y := fun (q : Z × Z × Ξ) (x₁ : Ξ) => w (θ (q.1, q.2.2)) (θ (q.2.1, x₁)))
      (hγθ.comp (by fun_prop : Measurable fun q : (Z × Z × Ξ) × Ξ => (q.1.2.1, q.2)))
      (measurable_pair_apply hw (f := fun q : (Z × Z × Ξ) × Ξ => θ (q.1.1, q.1.2.2))
        (g := fun q : (Z × Z × Ξ) × Ξ => θ (q.1.2.1, q.2))
        (hθ.comp (by fun_prop)) (hθ.comp (by fun_prop)))
    simpa only [← hY] using this
  have hYb : ∀ q, |Y q| ≤ C := fun q => by
    have := hρprob q.2.1
    rw [hY]
    exact abs_integral_le_of_forall_abs_le _ fun x => hwb _ _
  obtain ⟨Q, hQ⟩ : ∃ Q : Z → Z → ℝ, ∀ a b, Q a b =
      ∫ x₀, Y (a, b, x₀) ∂(ν.tilted fun ξ => γ (θ (a, ξ))) := ⟨_, fun _ _ => rfl⟩
  have hQm : Measurable fun p : Z × Z => Q p.1 p.2 := by
    have := measurable_integral_tilted_dep (μ := ν)
      (e := fun (p : Z × Z) (x₀ : Ξ) => γ (θ (p.1, x₀)))
      (Y := fun (p : Z × Z) (x₀ : Ξ) => Y (p.1, p.2, x₀))
      (hγθ.comp (by fun_prop : Measurable fun q : (Z × Z) × Ξ => (q.1.1, q.2)))
      (hYm.comp (by fun_prop : Measurable fun q : (Z × Z) × Ξ => (q.1.1, q.1.2, q.2)))
    simpa only [← hQ] using this
  have hQb : ∀ a b, |Q a b| ≤ C := fun a b => by
    have := hρprob a
    rw [hQ]
    exact abs_integral_le_of_forall_abs_le _ fun x => hYb _
  -- the replica and coordinate integrals for fixed `z`
  have hstep : ∀ z : κ → Z,
      ∫ b : R → κ → Ξ, w (θ (z k₀, b r₁ k₀)) (θ (z k₁, b r₁ k₁)) *
          w (θ (z k₀, b r₂ k₀)) (θ (z k₂, b r₂ k₂))
        ∂(Measure.pi fun _ : R => (Measure.pi fun _ : κ => ν).tilted
          fun b => ∑ j ∈ J, γ (θ (z j, b j))) = Q (z k₀) (z k₁) * Q (z k₀) (z k₂) := by
    intro z
    obtain ⟨ε, hε⟩ : ∃ ε : κ → Ξ → ℝ, ∀ k ξ, ε k ξ = if k ∈ J then γ (θ (z k, ξ)) else 0 :=
      ⟨fun k ξ => if k ∈ J then γ (θ (z k, ξ)) else 0, fun _ _ => rfl⟩
    have hin : (Measure.pi fun _ : κ => ν).tilted (fun b => ∑ j ∈ J, γ (θ (z j, b j))) =
        Measure.pi fun k : κ => ν.tilted (ε k) := by
      rw [Measure.pi_tilted_eq_tilted_sum (fun _ : κ => ν) ε]
      congr 1
      funext b
      simp only [hε]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hεJ : ∀ k ∈ J, ν.tilted (ε k) = ν.tilted fun ξ => γ (θ (z k, ξ)) := fun k hk => by
      congr 1
      funext ξ
      simp [hε, hk]
    have hεprob : ∀ k, IsProbabilityMeasure (ν.tilted (ε k)) := fun k => by
      by_cases hk : k ∈ J
      · rw [hεJ k hk]; exact hρprob _
      · have : ε k = fun _ => 0 := funext fun ξ => by simp [hε, hk]
        rw [this]
        exact isProbabilityMeasure_tilted_of_ae_le (C := 0) aemeasurable_const
          (ae_of_all _ fun _ => le_rfl)
    have : IsProbabilityMeasure (Measure.pi fun k : κ => ν.tilted (ε k)) := inferInstance
    rw [hin]
    have hF : ∀ k k' : κ, Measurable fun a : κ → Ξ => w (θ (z k, a k)) (θ (z k', a k')) :=
      fun k k' => measurable_pair_apply hw (f := fun a : κ → Ξ => θ (z k, a k))
        (g := fun a : κ → Ξ => θ (z k', a k'))
        (hθ.comp (measurable_const.prodMk (measurable_pi_apply k)))
        (hθ.comp (measurable_const.prodMk (measurable_pi_apply k')))
    have hpair : ∀ k k' : κ, k ∈ J → k' ∈ J → k ≠ k' →
        ∫ a : κ → Ξ, w (θ (z k, a k)) (θ (z k', a k'))
          ∂(Measure.pi fun k : κ => ν.tilted (ε k)) = Q (z k) (z k') := by
      intro k k' hk hk' hkk'
      rw [integral_pi_two_coordinates (fun k : κ => ν.tilted (ε k)) hkk'
        (g := fun x y => w (θ (z k, x)) (θ (z k', y)))]
      · rw [hεJ k hk, hεJ k' hk', hQ]
        refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
        exact (hY (z k, z k', x₀)).symm
      · have := hεprob k
        have := hεprob k'
        refine Integrable.of_bound ?_ C (ae_of_all _ fun p => ?_)
        · exact (measurable_pair_apply hw (hθ.comp (measurable_const.prodMk measurable_fst))
            (hθ.comp (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
        · simpa [Real.norm_eq_abs] using hwb _ _
    rw [integral_pi_mul_of_ne (Measure.pi fun k : κ => ν.tilted (ε k)) hr (hF k₀ k₁)
      (hF k₀ k₂), hpair k₀ k₁ hk₀ hk₁ h01, hpair k₀ k₂ hk₀ hk₂ h02]
  refine (integral_congr_ae (ae_of_all _ hstep)).trans ?_
  have hQi : Integrable (fun p : Z × Z × Z => Q p.1 p.2.1 * Q p.1 p.2.2)
      (μ.prod (μ.prod μ)) := by
    refine Integrable.of_bound ?_ (C * C) (ae_of_all _ fun p => ?_)
    · exact ((hQm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hQm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hQb p.1 p.2.1) (hQb p.1 p.2.2) (abs_nonneg _)
        ((abs_nonneg _).trans (hQb p.1 p.2.1))
  rw [integral_pi_three_coordinates μ h01 h02 h12 (f := fun a b c => Q a b * Q a c) hQi]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  have := hρprob a
  have hG : ∫ b, Q a b ∂μ = ∫ ξ, (∫ z', ∫ ξ', w (θ (a, ξ)) (θ (z', ξ'))
      ∂(ν.tilted fun ξ' => γ (θ (z', ξ'))) ∂μ) ∂(ν.tilted fun ξ => γ (θ (a, ξ))) := by
    simp_rw [hQ]
    rw [integral_integral_swap]
    · refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
      refine integral_congr_ae (ae_of_all _ fun b => ?_)
      exact hY (a, b, x₀)
    · refine Integrable.of_bound ?_ C (ae_of_all _ fun p => ?_)
      · exact (hYm.comp (by fun_prop : Measurable fun p : Z × Ξ => (a, p.1, p.2)))
          |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact hYb (a, p.1, p.2)
  rw [← hG, sq]
  simp only [integral_const_mul, integral_mul_const]

end MeasureTheory

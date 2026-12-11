/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffStein

/-!
# Gaussian integration by parts for field-dependent replica observables

Let `⟨·⟩` be the replica average under `Measure.pi fun _ => μ.tilted E`, and let the energy `E`,
its speed `v₁` and an observable `F` of the replicas all depend on a field that a Gaussian
coordinate moves. Stein's lemma differentiates the Gibbs average in that coordinate. When the
observable itself is a first field derivative
`G = ∑_r (F'_r + F v₁(σ_r)) β(σ_r) − n F v₁(σ_*) β(σ_*)`, the result splits into two parts:

* `MeasureTheory.fieldSameTerm`: the terms in which both field shifts sit at the same replica;
  it is linear in the pointwise product `w` of the two shifts;
* `MeasureTheory.fieldCrossTerm`: the terms in which the two shifts sit at distinct replicas
  (fresh replicas included); it is linear in the two-point kernel `U` of the shifts.

## Main results

* `MeasureTheory.integral_fieldDeriv_add_replicaDiff_eq`: for a fixed measure,
  `⟨G'⟩ + replicaDiff G (b v₁) = fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)`.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_pi_tilted`: Stein's identity for a
  Gibbs average whose energy and observable both move along the coordinate lines.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_fieldDeriv_eq`: the quenched step,
  `𝔼[c ⟨G⟩] = 𝔼[fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)]`.
* `ProbabilityTheory.IsStdGaussianCoord.base_field_eq_fieldSameTerm`: the base step; a Gaussian
  coordinate of the one-replica law produces only the same-replica part.
* `ProbabilityTheory.integral_fieldFirstDeriv_eq_integral_fieldCrossTerm`: the assembly. If the
  field moves at a speed that is a combination of quenched and base Gaussian coordinates and is
  uncorrelated with the field at each point, the same-replica parts cancel and the expected first
  field derivative is the cross-replica part with the covariance kernel of field and speed.

These are the abstract steps behind the derivative of `ν_s(Φ)` along the cavity interpolation of
Talagrand's Section 5.3, for observables `Φ` that depend on the interpolated fields.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [Fintype R]

/-- **Same-replica part of a second field derivative of a Gibbs average.** For an observable `F`
of the replicas with partial derivatives `F' r` and diagonal second partials `F'' r` in the field
of the replica `r`, a one-replica energy speed `v₁` with derivative `v₂`, and a weight `w`, this is
`⟨∑_r (F''_r + 2 F'_r v₁(σ_r)) w(σ_r)⟩ + replicaDiff F ((v₂ + v₁²) w)`. It is linear in `w`. -/
noncomputable def fieldSameTerm (ν : Measure α) (F : (R → α) → ℝ) (F' F'' : R → (R → α) → ℝ)
    (v₁ v₂ w : α → ℝ) : ℝ :=
  (∫ σ, ∑ r, (F'' r σ + 2 * F' r σ * v₁ (σ r)) * w (σ r) ∂(Measure.pi fun _ : R => ν)) +
    replicaDiff ν F (fun a => (v₂ a + v₁ a * v₁ a) * w a)

/-- **Cross-replica part of a second field derivative of a Gibbs average.** The terms of the
second derivative in which the two field shifts sit at distinct replicas, written for a general
two-point kernel `U` (the product `g(a) h(b)` of the two shifts) over `n + 2` replicas: `σ_r`
observed, `σ_*` and `σ_{**}` fresh. It is linear in `U`. -/
noncomputable def fieldCrossTerm [DecidableEq R] (ν : Measure α) (F : (R → α) → ℝ)
    (F' : R → (R → α) → ℝ) (F'' : R → R → (R → α) → ℝ) (v₁ : α → ℝ) (U : α → α → ℝ) : ℝ :=
  ∫ τ : Option (Option R) → α,
    ((∑ r, ∑ r' ∈ Finset.univ.erase r,
        (F'' r r' (fun j => τ (some (some j))) +
          F' r' (fun j => τ (some (some j))) * v₁ (τ (some (some r))) +
          F' r (fun j => τ (some (some j))) * v₁ (τ (some (some r'))) +
          F (fun j => τ (some (some j))) * v₁ (τ (some (some r))) * v₁ (τ (some (some r')))) *
          U (τ (some (some r'))) (τ (some (some r)))) +
      (∑ r, (F' r (fun j => τ (some (some j))) +
          F (fun j => τ (some (some j))) * v₁ (τ (some (some r)))) * v₁ (τ (some none)) *
          (U (τ (some none)) (τ (some (some r))) -
            (Fintype.card R : ℝ) * U (τ (some (some r))) (τ (some none)))) -
      ((Fintype.card R : ℝ) + 1) * (∑ r, (F' r (fun j => τ (some (some j))) +
          F (fun j => τ (some (some j))) * v₁ (τ (some (some r)))) * v₁ (τ none) *
          U (τ none) (τ (some (some r)))) +
      (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
        (F (fun j => τ (some (some j))) * v₁ (τ (some none)) * v₁ (τ none) *
          U (τ none) (τ (some none))))
    ∂(Measure.pi fun _ => ν)


/-- The pointwise algebra behind the quenched step: `G' + G·M = S + Cr`. Replica positions:
`ss r` (observed), `*` (first fresh), `**` (second fresh). -/
private theorem fieldDeriv_pointwise_eq [DecidableEq R] (n : ℝ) (hn : n = Fintype.card R)
    (f : ℝ) (f' : R → ℝ) (f'' : R → R → ℝ) (V1 V2 Bf Bt : R → ℝ)
    (V1s V2s Bfs Bts V1ss Bfss : ℝ) :
    -- G'
    ((∑ r, (∑ r', Bf r' * f'' r r' + (∑ r', Bf r' * f' r') * V1 r + f * Bf r * V2 r) * Bt r) -
        n * (((∑ r', Bf r' * f' r') * V1s + f * Bfs * V2s) * Bts)) +
      -- G · M
      ((∑ r, (f' r + f * V1 r) * Bt r) - n * (f * V1s * Bts)) *
        ((∑ r', Bf r' * V1 r') + Bfs * V1s - (n + 1) * (Bfss * V1ss)) =
    -- S
    (∑ r, (f'' r r + 2 * f' r * V1 r) * (Bf r * Bt r)) +
      f * ((∑ r, (V2 r + V1 r * V1 r) * (Bf r * Bt r)) -
        n * ((V2s + V1s * V1s) * (Bfs * Bts))) +
    -- Cr
    ((∑ r, ∑ r' ∈ univ.erase r,
        (f'' r r' + f' r' * V1 r + f' r * V1 r' + f * V1 r * V1 r') * (Bf r' * Bt r)) +
      (∑ r, (f' r + f * V1 r) * V1s * (Bfs * Bt r - n * (Bf r * Bts))) -
      (n + 1) * (∑ r, (f' r + f * V1 r) * V1ss * (Bfss * Bt r)) +
      n * (n + 1) * (f * V1s * V1ss * (Bfss * Bts))) := by
  have hGM : ((∑ r, (f' r + f * V1 r) * Bt r) - n * (f * V1s * Bts)) *
        ((∑ r', Bf r' * V1 r') + Bfs * V1s - (n + 1) * (Bfss * V1ss)) =
      (∑ r, ∑ r', (f' r + f * V1 r) * Bt r * (Bf r' * V1 r')) +
        (∑ r, (f' r + f * V1 r) * Bt r) * (Bfs * V1s - (n + 1) * (Bfss * V1ss)) -
        n * (f * V1s * Bts) * ((∑ r', Bf r' * V1 r') + Bfs * V1s - (n + 1) * (Bfss * V1ss)) := by
    rw [← sum_mul_sum]; ring
  rw [hGM]
  subst hn
  simp only [sum_erase_eq_sub (mem_univ _), two_mul, mul_add, add_mul, mul_sub, mul_sum, sum_mul,
    sum_add_distrib, sum_sub_distrib]
  simp only [mul_comm, mul_assoc, mul_left_comm]
  ring


/-- **The second field derivative of a Gibbs average splits into same- and cross-replica
parts.** Let `G = ∑_r (F'_r + F v₁(σ_r)) β(σ_r) − n F v₁(σ_*) β(σ_*)` be the first derivative of
`⟨F⟩` in the direction `β` (over `n + 1` replicas), and `G'` its derivative in the direction `b`.
Then `⟨G'⟩ + replicaDiff G (b v₁) = fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)`. -/
theorem integral_fieldDeriv_add_replicaDiff_eq [DecidableEq R] (ν : Measure α)
    [IsProbabilityMeasure ν] {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ}
    {F'' : R → R → (R → α) → ℝ} {v₁ v₂ b β : α → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r r', Measurable (F'' r r')) (hv₁ : Measurable v₁)
    (hv₂ : Measurable v₂) (hb : Measurable b) (hβ : Measurable β) {C C' C'' D₁ D₂ Bb Bβ : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r r' σ, |F'' r r' σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hv₂b : ∀ a, |v₂ a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb)
    (hββ : ∀ a, |β a| ≤ Bβ) :
    (∫ σ : Option R → α,
        ((∑ r, (∑ r', b (σ (some r')) * F'' r r' (fun j => σ (some j)) +
            (∑ r', b (σ (some r')) * F' r' (fun j => σ (some j))) * v₁ (σ (some r)) +
            F (fun j => σ (some j)) * b (σ (some r)) * v₂ (σ (some r))) * β (σ (some r))) -
          (Fintype.card R : ℝ) * (((∑ r', b (σ (some r')) * F' r' (fun j => σ (some j))) *
            v₁ (σ none) + F (fun j => σ (some j)) * b (σ none) * v₂ (σ none)) * β (σ none)))
        ∂(Measure.pi fun _ => ν)) +
      replicaDiff ν (fun σ : Option R → α =>
          (∑ r, (F' r (fun j => σ (some j)) + F (fun j => σ (some j)) * v₁ (σ (some r))) *
            β (σ (some r))) -
          (Fintype.card R : ℝ) * (F (fun j => σ (some j)) * v₁ (σ none) * β (σ none)))
        (fun a => b a * v₁ a) =
    fieldSameTerm ν F F' (fun r => F'' r r) v₁ v₂ (fun a => b a * β a) +
      fieldCrossTerm ν F F' F'' v₁ (fun a a' => b a * β a') := by
  set ρ := Measure.pi fun _ : Option (Option R) => ν
  have hatom {g : (Option (Option R) → α) → ℝ} (hg : Measurable g) {M : ℝ}
      (hM : ∀ τ, |g τ| ≤ M) : MemLp g ⊤ ρ :=
    MemLp.of_bound hg.aestronglyMeasurable M (ae_of_all _ fun τ => by
      simpa only [Real.norm_eq_abs] using hM τ)
  have mm {f g : (Option (Option R) → α) → ℝ} (hf : MemLp f ⊤ ρ) (hg : MemLp g ⊤ ρ) :
      MemLp (fun τ => f τ * g τ) ⊤ ρ := hf.fun_mul hg
  have mF : MemLp (fun τ : Option (Option R) → α => F (fun j => τ (some (some j)))) ⊤ ρ :=
    hatom (hF.comp (by fun_prop)) fun τ => hFb _
  have mF' (r : R) :
      MemLp (fun τ : Option (Option R) → α => F' r (fun j => τ (some (some j)))) ⊤ ρ :=
    hatom ((hF' r).comp (by fun_prop)) fun τ => hF'b r _
  have mF'' (r r' : R) :
      MemLp (fun τ : Option (Option R) → α => F'' r r' (fun j => τ (some (some j)))) ⊤ ρ :=
    hatom ((hF'' r r').comp (by fun_prop)) fun τ => hF''b r r' _
  have mv₁ (p : Option (Option R)) : MemLp (fun τ : Option (Option R) → α => v₁ (τ p)) ⊤ ρ :=
    hatom (hv₁.comp (measurable_pi_apply p)) fun τ => hv₁b _
  have mv₂ (p : Option (Option R)) : MemLp (fun τ : Option (Option R) → α => v₂ (τ p)) ⊤ ρ :=
    hatom (hv₂.comp (measurable_pi_apply p)) fun τ => hv₂b _
  have mb (p : Option (Option R)) : MemLp (fun τ : Option (Option R) → α => b (τ p)) ⊤ ρ :=
    hatom (hb.comp (measurable_pi_apply p)) fun τ => hbb _
  have mβ (p : Option (Option R)) : MemLp (fun τ : Option (Option R) → α => β (τ p)) ⊤ ρ :=
    hatom (hβ.comp (measurable_pi_apply p)) fun τ => hββ _
  -- the first derivative `G`, on the replicas `some ·` of `Option (Option R)`
  have mG : MemLp (fun τ : Option (Option R) → α =>
      (∑ r, (F' r (fun j => τ (some (some j))) +
        F (fun j => τ (some (some j))) * v₁ (τ (some (some r)))) * β (τ (some (some r)))) -
      (Fintype.card R : ℝ) * (F (fun j => τ (some (some j))) * v₁ (τ (some none)) *
        β (τ (some none)))) ⊤ ρ :=
    (memLp_finsetSum _ fun r _ => mm ((mF' r).add (mm mF (mv₁ _))) (mβ _)).sub
      ((mm (mm mF (mv₁ _)) (mβ _)).const_mul _)
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have htr {H : (Option R → α) → ℝ} (hH : Measurable H) :
      ∫ σ, H σ ∂(Measure.pi fun _ : Option R => ν) = ∫ τ, H (fun p => τ (some p)) ∂ρ :=
    (integral_pi_comp_injective ν (Option.some_injective _) H hH.aestronglyMeasurable).symm
  have htr2 {H : (R → α) → ℝ} (hH : Measurable H) :
      ∫ σ, H σ ∂(Measure.pi fun _ : R => ν) = ∫ τ, H (fun r => τ (some (some r))) ∂ρ :=
    (integral_pi_comp_injective ν (ρ := fun r : R => some (some r))
      ((Option.some_injective _).comp (Option.some_injective _)) H hH.aestronglyMeasurable).symm
  have mA : MemLp (fun τ : Option (Option R) → α => ∑ r,
      (F'' r r (fun j => τ (some (some j))) + 2 * F' r (fun j => τ (some (some j))) *
        v₁ (τ (some (some r)))) * (b (τ (some (some r))) * β (τ (some (some r))))) ⊤ ρ :=
    memLp_finsetSum _ fun r _ => mm ((mF'' r r).add (mm ((mF' r).const_mul 2) (mv₁ _)))
      (mm (mb _) (mβ _))
  have mRD : MemLp (fun τ : Option (Option R) → α => F (fun j => τ (some (some j))) *
      ((∑ r, (v₂ (τ (some (some r))) + v₁ (τ (some (some r))) * v₁ (τ (some (some r)))) *
          (b (τ (some (some r))) * β (τ (some (some r))))) -
        (Fintype.card R : ℝ) * ((v₂ (τ (some none)) + v₁ (τ (some none)) * v₁ (τ (some none))) *
          (b (τ (some none)) * β (τ (some none)))))) ⊤ ρ :=
    mm mF ((memLp_finsetSum _ fun r _ => mm ((mv₂ _).add (mm (mv₁ _) (mv₁ _)))
      (mm (mb _) (mβ _))).sub
        ((mm ((mv₂ _).add (mm (mv₁ _) (mv₁ _))) (mm (mb _) (mβ _))).const_mul _))
  rw [htr, replicaDiff_eq_integral_of_integrable, fieldSameTerm, htr2,
    replicaDiff_eq_integral_of_integrable, htr, fieldCrossTerm, ← integral_add, ← integral_add,
    ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have h := fieldDeriv_pointwise_eq (Fintype.card R : ℝ) rfl (F (fun j => τ (some (some j))))
      (fun r => F' r (fun j => τ (some (some j))))
      (fun r r' => F'' r r' (fun j => τ (some (some j)))) (fun r => v₁ (τ (some (some r))))
      (fun r => v₂ (τ (some (some r)))) (fun r => b (τ (some (some r))))
      (fun r => β (τ (some (some r)))) (v₁ (τ (some none))) (v₂ (τ (some none)))
      (b (τ (some none))) (β (τ (some none))) (v₁ (τ none)) (b (τ none))
    beta_reduce at h ⊢
    simp only [Fintype.sum_option, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    linear_combination h
  all_goals try fun_prop
  · exact (mA.add mRD).integrable le_top
  · exact ((((memLp_finsetSum _ fun r _ => memLp_finsetSum _ fun r' _ =>
      mm ((((mF'' r r').add (mm (mF' r') (mv₁ _))).add (mm (mF' r) (mv₁ _))).add
        (mm (mm mF (mv₁ _)) (mv₁ _))) (mm (mb _) (mβ _))).add
      (memLp_finsetSum _ fun r _ => mm (mm ((mF' r).add (mm mF (mv₁ _))) (mv₁ _))
        ((mm (mb _) (mβ _)).sub ((mm (mb _) (mβ _)).const_mul _)))).sub
      ((memLp_finsetSum _ fun r _ => mm (mm ((mF' r).add (mm mF (mv₁ _))) (mv₁ _))
        (mm (mb _) (mβ _))).const_mul _)).add
      ((mm (mm (mm mF (mv₁ _)) (mv₁ _)) (mm (mb _) (mβ _))).const_mul _)).integrable le_top
  · exact mA.integrable le_top
  · exact mRD.integrable le_top
  · exact ((memLp_finsetSum _ fun r _ => mm (((memLp_finsetSum _ fun r' _ =>
      mm (mb _) (mF'' r r')).add (mm (memLp_finsetSum _ fun r' _ => mm (mb _) (mF' r'))
        (mv₁ _))).add (mm (mm mF (mb _)) (mv₂ _))) (mβ _)).sub
      ((mm ((mm (memLp_finsetSum _ fun r' _ => mm (mb _) (mF' r')) (mv₁ _)).add
        (mm (mm mF (mb _)) (mv₂ _))) (mβ _)).const_mul _)).integrable le_top
  · exact (mm mG ((memLp_finsetSum _ fun i _ => mm (mb _) (mv₁ _)).sub
      ((mm (mb _) (mv₁ _)).const_mul _))).integrable le_top
  · exact fun o => integrable_of_measurable_bound (by fun_prop) fun σ => hmul (hFb _)
      (hmul ((abs_add_le _ _).trans (add_le_add (hv₂b _) (hmul (hv₁b _) (hv₁b _))))
        (hmul (hbb _) (hββ _)))
  · exact fun o => (mm mG (mm (mb o) (mv₁ o))).integrable le_top


end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [Fintype R]

/-- **Stein's identity for a moving Gibbs average in a standard Gaussian coordinate of the
disorder.** Let `c` be a standard Gaussian coordinate of the disorder law `P` along the lines
`upd ω ·`, and let both the energy `E ω` and the replica observable `G ω` move along these lines,
with derivatives `E'` and `G'`. Then
`𝔼[c ⟨G⟩] = 𝔼[⟨G'⟩ + ⟨G ∑_i E'(σ_i)⟩ − ⟨G⟩ ⟨∑_i E'(σ_i)⟩]`. -/
theorem IsStdGaussianCoord.integral_mul_integral_pi_tilted {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {E E' : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hE' : Measurable fun p : Ω × α => E' p.1 p.2)
    (hEb : ∀ ω, ∃ B, ∀ r a, E (upd ω r) a ≤ B) {D : ℝ} (hE'b : ∀ ω a, |E' ω a| ≤ D)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (E' (upd ω r) a) r)
    {G G' : Ω → (R → α) → ℝ} (hG : Measurable fun p : Ω × (R → α) => G p.1 p.2)
    (hG' : Measurable fun p : Ω × (R → α) => G' p.1 p.2) {C C' : ℝ}
    (hGb : ∀ ω σ, |G ω σ| ≤ C) (hG'b : ∀ ω σ, |G' ω σ| ≤ C')
    (hGd : ∀ ω σ r, HasDerivAt (fun q => G (upd ω q) σ) (G' (upd ω r) σ) r) :
    ∫ ω, c ω * ∫ σ, G ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P =
      ∫ ω, ((∫ σ, G' ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))) +
        ((∫ σ, G ω σ * (∑ i, E' ω (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E ω))) -
          (∫ σ, G ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))) *
            ∫ σ, (∑ i, E' ω (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E ω)))) ∂P := by
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb ω
    refine isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => ?_) (C := B)
    simpa only [hupd] using hB (c ω) a
  have hS : Measurable fun p : Ω × (R → α) => ∑ i, E' p.1 (p.2 i) :=
    Finset.measurable_sum _ fun i _ => hE'.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hSb (ω : Ω) (σ : R → α) : |∑ i, E' ω (σ i)| ≤ Fintype.card R * D :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hE'b ω (σ i)).trans
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hGS (ω : Ω) (σ : R → α) : |G ω σ * ∑ i, E' ω (σ i)| ≤ C * (Fintype.card R * D) := by
    rw [abs_mul]
    exact mul_le_mul (hGb ω σ) (hSb ω σ) (abs_nonneg _) ((abs_nonneg _).trans (hGb ω σ))
  have hI := integrable_integral_pi_tilted (P := P) (μ := μ) hE hG hGb
  have hI' := integrable_integral_pi_tilted (P := P) (μ := μ) hE hG' hG'b
  have hIS := integrable_integral_pi_tilted (P := P) (μ := μ) hE hS hSb
  have hIGS := integrable_integral_pi_tilted (P := P) (μ := μ) hE (hG.mul hS) hGS
  have habs {F : Ω → (R → α) → ℝ} {K : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ K) (ω : Ω) :
      |∫ σ, F ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))| ≤ K :=
    (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ =>
      abs_nonneg _) (integrable_const K) (ae_of_all _ fun σ => hFb ω σ)).trans (by simp))
  refine hP _ _ ((hc.bdd_mul_of_abs_le hI.aestronglyMeasurable
    (ae_of_all _ fun ω => habs hGb ω)).congr (ae_of_all _ fun ω => mul_comm _ _))
    (hI'.add (hIGS.sub (hIS.bdd_mul_of_abs_le hI.aestronglyMeasurable
      (ae_of_all _ fun ω => habs hGb ω)))) fun ω => ?_
  obtain ⟨B, hB⟩ := hEb ω
  have hd := hasDerivAt_integral_pi_tilted_moving (μ := μ) (R := R)
    (E := fun r => E (upd ω r)) (E' := fun r => E' (upd ω r)) (t := c ω) (s := Set.univ)
    Filter.univ_mem (fun r _ => hE.of_uncurry_left) hE'.of_uncurry_left (fun r _ a => hB r a)
    (integrable_const D) (fun r _ a => hE'b _ a) (fun a r _ => hEd ω a r)
    (Ψ := fun r => G (upd ω r)) (Ψ' := fun r => G' (upd ω r)) (fun r _ => hG.of_uncurry_left)
    hG'.of_uncurry_left (fun r _ σ => hGb _ σ) (fun r _ σ => hG'b _ σ)
    (fun σ r _ => hGd ω σ r)
  simpa only [hupd] using hd


/-- **Gaussian integration by parts in a base coordinate, for a field-dependent observable.**
Let `c` be a standard Gaussian coordinate of the base law `μ` along the lines `upd a ·`, moving
the field with slope `b`: the energy `E` has derivative `b v₁`, the speed `v₁` has derivative
`b v₂`, and in the replica `r` the observable `F` has derivative `b(σ_r) F'_r`, whose derivative
is `b(σ_r) F''_r`. If `β` does not move along the lines, the base term
`⟨∑_r F'_r β c(σ_r)⟩ + replicaDiff F (v₁ β c)` equals `fieldSameTerm` with weight `b β`. -/
theorem IsStdGaussianCoord.base_field_eq_fieldSameTerm [DecidableEq R] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {c : α → ℝ} {upd : α → ℝ → α} (hμ : IsStdGaussianCoord μ c upd)
    (hc : Integrable c μ) (hupd : ∀ a, upd a (c a) = a)
    {E v₁ v₂ b β : α → ℝ} (hE : Measurable E) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (hb : Measurable b) (hβ : Measurable β) {B D₁ D₂ Bb Bβ : ℝ} (hEb : ∀ a, E a ≤ B)
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hv₂b : ∀ a, |v₂ a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb)
    (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (b a * v₁ a) (c a))
    (hv₁d : ∀ a, HasDerivAt (fun τ => v₁ (upd a τ)) (b a * v₂ a) (c a))
    (hβ_upd : ∀ a τ, β (upd a τ) = β a)
    {F : (R → α) → ℝ} {F' F'' : R → (R → α) → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r, Measurable (F'' r)) {C C' C'' : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r σ, |F'' r σ| ≤ C'')
    (hFd : ∀ σ r, HasDerivAt (fun τ => F (update σ r (upd (σ r) τ))) (b (σ r) * F' r σ)
      (c (σ r)))
    (hF'd : ∀ σ r, HasDerivAt (fun τ => F' r (update σ r (upd (σ r) τ))) (b (σ r) * F'' r σ)
      (c (σ r))) :
    (∫ σ, ∑ r, F' r σ * (β (σ r) * c (σ r)) ∂(Measure.pi fun _ : R => μ.tilted E)) +
        replicaDiff (μ.tilted E) F (fun a => v₁ a * (β a * c a)) =
      fieldSameTerm (μ.tilted E) F F' F'' v₁ v₂ (fun a => b a * β a) := by
  set ν := μ.tilted E
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted_of_ae_le hE.aemeasurable
    (ae_of_all _ hEb)
  have hE'm : Measurable fun a => b a * v₁ a := hb.mul hv₁
  have hE'b (a : α) : |b a * v₁ a| ≤ Bb * D₁ := by
    rw [abs_mul]
    exact mul_le_mul (hbb a) (hv₁b a) (abs_nonneg _) ((abs_nonneg _).trans (hbb a))
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  -- the observed replicas
  have h1 (r : R) : ∫ σ, c (σ r) * (F' r σ * β (σ r)) ∂(Measure.pi fun _ : R => ν) =
      ∫ σ, (b (σ r) * F'' r σ * β (σ r) + F' r σ * β (σ r) * (b (σ r) * v₁ (σ r)))
        ∂(Measure.pi fun _ : R => ν) :=
    hμ.integral_pi_tilted_mul_eq hc hupd hE hE'm hEb hE'b hEd r
      (Φ := fun σ => F' r σ * β (σ r)) (Φ' := fun σ => b (σ r) * F'' r σ * β (σ r))
      ((hF' r).mul (hβ.comp (measurable_pi_apply r)))
      (((hb.comp (measurable_pi_apply r)).mul (hF'' r)).mul (hβ.comp (measurable_pi_apply r)))
      (fun σ => hmul (hF'b r σ) (hββ _)) (fun σ => hmul (hmul (hbb _) (hF''b r σ)) (hββ _))
      (fun σ => by
        simp only [update_self, hβ_upd]
        exact (hF'd σ r).mul_const _)
  -- the replica difference
  have hso (σ : Option R → α) (r : R) (x : α) :
      (fun j => update σ (some r) x (some j)) = update (fun j => σ (some j)) r x :=
    update_comp_eq_of_injective σ (Option.some_injective R) r x
  have hFo : Measurable fun σ : Option R → α => F (fun j => σ (some j)) := hF.comp (by fun_prop)
  have h2 (r : R) : ∫ σ : Option R → α, c (σ (some r)) *
        (F (fun j => σ (some j)) * (v₁ (σ (some r)) * β (σ (some r))))
        ∂(Measure.pi fun _ : Option R => ν) =
      ∫ σ : Option R → α, (b (σ (some r)) * F' r (fun j => σ (some j)) *
          (v₁ (σ (some r)) * β (σ (some r))) +
        F (fun j => σ (some j)) * (b (σ (some r)) * v₂ (σ (some r)) * β (σ (some r))) +
        F (fun j => σ (some j)) * (v₁ (σ (some r)) * β (σ (some r))) *
          (b (σ (some r)) * v₁ (σ (some r)))) ∂(Measure.pi fun _ : Option R => ν) := by
    rw [hμ.integral_pi_tilted_mul_eq hc hupd hE hE'm hEb hE'b hEd (some r)
      (Φ := fun σ => F (fun j => σ (some j)) * (v₁ (σ (some r)) * β (σ (some r))))
      (Φ' := fun σ => b (σ (some r)) * F' r (fun j => σ (some j)) *
          (v₁ (σ (some r)) * β (σ (some r))) +
        F (fun j => σ (some j)) * (b (σ (some r)) * v₂ (σ (some r)) * β (σ (some r))))
      (hFo.mul ((hv₁.comp (measurable_pi_apply _)).mul (hβ.comp (measurable_pi_apply _))))
      ((((hb.comp (measurable_pi_apply _)).mul ((hF' r).comp (by fun_prop))).mul
        ((hv₁.comp (measurable_pi_apply _)).mul (hβ.comp (measurable_pi_apply _)))).add
        (hFo.mul (((hb.comp (measurable_pi_apply _)).mul (hv₂.comp (measurable_pi_apply _))).mul
          (hβ.comp (measurable_pi_apply _)))))
      (fun σ => hmul (hFb _) (hmul (hv₁b _) (hββ _)))
      (fun σ => (abs_add_le _ _).trans (add_le_add (hmul (hmul (hbb _) (hF'b r _))
        (hmul (hv₁b _) (hββ _))) (hmul (hFb _) (hmul (hmul (hbb _) (hv₂b _)) (hββ _)))))
      (fun σ => by
        simp only [update_self, hβ_upd, hso]
        have h := (hFd (fun j => σ (some j)) r).mul
          ((hv₁d (σ (some r))).mul_const (β (σ (some r))))
        beta_reduce at h
        exact h.congr_deriv (by simp only [hupd, update_eq_self]))]
  have h3 : ∫ σ : Option R → α, c (σ none) *
        (F (fun j => σ (some j)) * (v₁ (σ none) * β (σ none)))
        ∂(Measure.pi fun _ : Option R => ν) =
      ∫ σ : Option R → α, (F (fun j => σ (some j)) * (b (σ none) * v₂ (σ none) * β (σ none)) +
        F (fun j => σ (some j)) * (v₁ (σ none) * β (σ none)) * (b (σ none) * v₁ (σ none)))
        ∂(Measure.pi fun _ : Option R => ν) :=
    hμ.integral_pi_tilted_mul_eq hc hupd hE hE'm hEb hE'b hEd none
      (Φ := fun σ => F (fun j => σ (some j)) * (v₁ (σ none) * β (σ none)))
      (Φ' := fun σ => F (fun j => σ (some j)) * (b (σ none) * v₂ (σ none) * β (σ none)))
      (hFo.mul ((hv₁.comp (measurable_pi_apply _)).mul (hβ.comp (measurable_pi_apply _))))
      (hFo.mul (((hb.comp (measurable_pi_apply _)).mul (hv₂.comp (measurable_pi_apply _))).mul
          (hβ.comp (measurable_pi_apply _))))
      (fun σ => hmul (hFb _) (hmul (hv₁b _) (hββ _)))
      (fun σ => hmul (hFb _) (hmul (hmul (hbb _) (hv₂b _)) (hββ _)))
      (fun σ => by
        simp only [update_self, hβ_upd, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
        exact (((hv₁d (σ none)).mul_const (β (σ none))).const_mul _).congr_deriv (by ring))
  -- integrability
  have hcν : Integrable c ν := integrable_tilted_of_ae_le hE.aemeasurable (ae_of_all _ hEb) hc
  have hsome {G : (R → α) → ℝ} (hG : Measurable G) :
      ∫ σ : Option R → α, G (fun j => σ (some j)) ∂(Measure.pi fun _ : Option R => ν) =
        ∫ σ : R → α, G σ ∂(Measure.pi fun _ : R => ν) :=
    integral_pi_comp_injective ν (Option.some_injective R) G hG.aestronglyMeasurable
  -- one observed replica
  have eA (r : R) :
      (∫ σ, c (σ r) * (F' r σ * β (σ r)) ∂(Measure.pi fun _ : R => ν)) +
        ∫ σ : Option R → α, c (σ (some r)) *
          (F (fun j => σ (some j)) * (v₁ (σ (some r)) * β (σ (some r))))
          ∂(Measure.pi fun _ : Option R => ν) =
      (∫ σ, (F'' r σ + 2 * F' r σ * v₁ (σ r)) * (b (σ r) * β (σ r))
          ∂(Measure.pi fun _ : R => ν)) +
        ∫ σ : Option R → α, F (fun j => σ (some j)) *
          ((v₂ (σ (some r)) + v₁ (σ (some r)) * v₁ (σ (some r))) *
            (b (σ (some r)) * β (σ (some r)))) ∂(Measure.pi fun _ : Option R => ν) := by
    have hA : Measurable fun σ : R → α => b (σ r) * F' r σ * (v₁ (σ r) * β (σ r)) :=
      ((hb.comp (measurable_pi_apply r)).mul (hF' r)).mul
        ((hv₁.comp (measurable_pi_apply r)).mul (hβ.comp (measurable_pi_apply r)))
    have hBm : Measurable fun σ : Option R → α => F (fun j => σ (some j)) *
        ((v₂ (σ (some r)) + v₁ (σ (some r)) * v₁ (σ (some r))) *
          (b (σ (some r)) * β (σ (some r)))) :=
      hFo.mul (((hv₂.comp (measurable_pi_apply _)).add ((hv₁.comp (measurable_pi_apply _)).mul
        (hv₁.comp (measurable_pi_apply _)))).mul
        ((hb.comp (measurable_pi_apply _)).mul (hβ.comp (measurable_pi_apply _))))
    have hAb (σ : R → α) : |b (σ r) * F' r σ * (v₁ (σ r) * β (σ r))| ≤ Bb * C' * (D₁ * Bβ) :=
      hmul (hmul (hbb _) (hF'b r σ)) (hmul (hv₁b _) (hββ _))
    have hBb (σ : Option R → α) : |F (fun j => σ (some j)) *
        ((v₂ (σ (some r)) + v₁ (σ (some r)) * v₁ (σ (some r))) *
          (b (σ (some r)) * β (σ (some r))))| ≤ C * ((D₂ + D₁ * D₁) * (Bb * Bβ)) :=
      hmul (hFb _) (hmul ((abs_add_le _ _).trans (add_le_add (hv₂b _)
        (hmul (hv₁b _) (hv₁b _)))) (hmul (hbb _) (hββ _)))
    have hA1 : Measurable fun σ : R → α =>
        b (σ r) * F'' r σ * β (σ r) + F' r σ * β (σ r) * (b (σ r) * v₁ (σ r)) :=
      (((hb.comp (measurable_pi_apply r)).mul (hF'' r)).mul (hβ.comp (measurable_pi_apply r))).add
        (((hF' r).mul (hβ.comp (measurable_pi_apply r))).mul
          ((hb.comp (measurable_pi_apply r)).mul (hv₁.comp (measurable_pi_apply r))))
    have hA1b (σ : R → α) :
        |b (σ r) * F'' r σ * β (σ r) + F' r σ * β (σ r) * (b (σ r) * v₁ (σ r))| ≤
          Bb * C'' * Bβ + C' * Bβ * (Bb * D₁) :=
      (abs_add_le _ _).trans (add_le_add (hmul (hmul (hbb _) (hF''b r σ)) (hββ _))
        (hmul (hmul (hF'b r σ) (hββ _)) (hmul (hbb _) (hv₁b _))))
    have hsplit : ∫ σ : Option R → α, (b (σ (some r)) * F' r (fun j => σ (some j)) *
          (v₁ (σ (some r)) * β (σ (some r))) +
        F (fun j => σ (some j)) * (b (σ (some r)) * v₂ (σ (some r)) * β (σ (some r))) +
        F (fun j => σ (some j)) * (v₁ (σ (some r)) * β (σ (some r))) *
          (b (σ (some r)) * v₁ (σ (some r)))) ∂(Measure.pi fun _ : Option R => ν) =
        (∫ σ, b (σ r) * F' r σ * (v₁ (σ r) * β (σ r)) ∂(Measure.pi fun _ : R => ν)) +
        ∫ σ : Option R → α, F (fun j => σ (some j)) *
          ((v₂ (σ (some r)) + v₁ (σ (some r)) * v₁ (σ (some r))) *
            (b (σ (some r)) * β (σ (some r)))) ∂(Measure.pi fun _ : Option R => ν) := by
      rw [← hsome (G := fun σ => b (σ r) * F' r σ * (v₁ (σ r) * β (σ r))) hA]
      refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans (integral_add
        (integrable_of_measurable_bound (G := fun σ : Option R → α => b (σ (some r)) *
          F' r (fun j => σ (some j)) * (v₁ (σ (some r)) * β (σ (some r))))
          (hA.comp (f := fun σ : Option R → α => fun j => σ (some j)) (by fun_prop))
          fun σ => hAb (fun j => σ (some j))) (integrable_of_measurable_bound hBm hBb))
      dsimp only
      ring
    rw [h1, h2, hsplit, ← add_assoc, ← integral_add (integrable_of_measurable_bound hA1 hA1b)
      (integrable_of_measurable_bound hA hAb)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  have eB : ∫ σ : Option R → α, c (σ none) *
        (F (fun j => σ (some j)) * (v₁ (σ none) * β (σ none)))
        ∂(Measure.pi fun _ : Option R => ν) =
      ∫ σ : Option R → α, F (fun j => σ (some j)) *
        ((v₂ (σ none) + v₁ (σ none) * v₁ (σ none)) * (b (σ none) * β (σ none)))
        ∂(Measure.pi fun _ : Option R => ν) := by
    rw [h3]
    exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  have eL1 : ∫ σ, ∑ r, F' r σ * (β (σ r) * c (σ r)) ∂(Measure.pi fun _ : R => ν) =
      ∑ r, ∫ σ, c (σ r) * (F' r σ * β (σ r)) ∂(Measure.pi fun _ : R => ν) := by
    refine (integral_finsetSum _ fun r _ => ?_).trans (Finset.sum_congr rfl fun r _ =>
      integral_congr_ae (ae_of_all _ fun σ => by ring))
    exact ((integrable_comp_eval (μ := fun _ : R => ν) (i := r) hcν).bdd_mul_of_abs_le
      ((hF' r).mul (hβ.comp (measurable_pi_apply r))).aestronglyMeasurable
      (ae_of_all _ fun σ => hmul (hF'b r σ) (hββ _))).congr
      (ae_of_all _ fun σ => by simp only [Pi.mul_apply, Function.comp_apply]; ring)
  have eL2 : replicaDiff ν F (fun a => v₁ a * (β a * c a)) =
      (∑ r, ∫ σ : Option R → α, c (σ (some r)) *
          (F (fun j => σ (some j)) * (v₁ (σ (some r)) * β (σ (some r))))
          ∂(Measure.pi fun _ : Option R => ν)) -
        (Fintype.card R : ℝ) * ∫ σ : Option R → α, c (σ none) *
          (F (fun j => σ (some j)) * (v₁ (σ none) * β (σ none)))
          ∂(Measure.pi fun _ : Option R => ν) := by
    rw [replicaDiff_eq]
    congr 1
    · exact Finset.sum_congr rfl fun r _ => integral_congr_ae (ae_of_all _ fun σ => by ring)
    · congr 1
      exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  have hW (r : R) : Integrable (fun σ : R → α =>
      (F'' r σ + 2 * F' r σ * v₁ (σ r)) * (b (σ r) * β (σ r))) (Measure.pi fun _ : R => ν) :=
    integrable_of_measurable_bound (((hF'' r).add ((measurable_const.mul (hF' r)).mul
      (hv₁.comp (measurable_pi_apply r)))).mul ((hb.comp (measurable_pi_apply r)).mul
        (hβ.comp (measurable_pi_apply r))))
      (fun σ => hmul ((abs_add_le _ _).trans (add_le_add (hF''b r σ)
        (hmul (hmul (le_of_eq (abs_two)) (hF'b r σ)) (hv₁b _)))) (hmul (hbb _) (hββ _)))
  rw [eL1, eL2, fieldSameTerm, replicaDiff_eq, integral_finsetSum _ fun r _ => hW r, eB]
  have hsum := Finset.sum_congr rfl fun r (_ : r ∈ (Finset.univ : Finset R)) => eA r
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith


/-- **Gaussian integration by parts in a quenched coordinate, for a field-dependent observable.**
Let `c` be a standard Gaussian coordinate of the disorder law `P` along the lines `upd ω ·`, moving
the field with slope `b`: the energy `E ω` has derivative `b v₁ ω`, the speed `v₁ ω` has
derivative `b v₂ ω`, and the observable `F ω` has derivative `∑_r b(σ_r) F'_r ω`, whose
derivative in turn is `∑_{r'} b(σ_{r'}) F''_{r r'} ω`. Then for a fixed direction `β`, with
`G = ∑_r (F'_r + F v₁(σ_r)) β(σ_r) − n F v₁(σ_*) β(σ_*)` the derivative of `⟨F⟩` in the direction
`β`, `𝔼[c ⟨G⟩] = 𝔼[fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)]`. -/
theorem IsStdGaussianCoord.integral_mul_integral_fieldDeriv_eq {Ω α R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [DecidableEq R] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ}
    {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P)
    (hupd : ∀ ω, upd ω (c ω) = ω) {E : Ω → α → ℝ} (hE : Measurable (uncurry E))
    (hEb : ∀ ω, ∃ B, ∀ r a, E (upd ω r) a ≤ B) {F : Ω → (R → α) → ℝ}
    {F' : Ω → R → (R → α) → ℝ} {F'' : Ω → R → R → (R → α) → ℝ} {v₁ v₂ : Ω → α → ℝ}
    {b β : α → ℝ} (hF : Measurable (uncurry F)) (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r r', Measurable (uncurry fun ω => F'' ω r r')) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) (hb : Measurable b) (hβ : Measurable β)
    {C C' C'' D₁ D₂ Bb Bβ : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C) (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C')
    (hF''b : ∀ ω r r' σ, |F'' ω r r' σ| ≤ C'') (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁)
    (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb) (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (b a * v₁ (upd ω r) a) r)
    (hv₁d : ∀ ω a r, HasDerivAt (fun q => v₁ (upd ω q) a) (b a * v₂ (upd ω r) a) r)
    (hFd : ∀ ω σ r, HasDerivAt (fun q => F (upd ω q) σ) (∑ r', b (σ r') * F' (upd ω r) r' σ) r)
    (hF'd : ∀ ω σ r₀ r, HasDerivAt (fun q => F' (upd ω q) r₀ σ)
      (∑ r', b (σ r') * F'' (upd ω r) r₀ r' σ) r) :
    ∫ ω, c ω * ∫ σ : Option R → α,
        ((∑ r, (F' ω r (fun j => σ (some j)) + F ω (fun j => σ (some j)) * v₁ ω (σ (some r))) *
            β (σ (some r))) -
          (Fintype.card R : ℝ) * (F ω (fun j => σ (some j)) * v₁ ω (σ none) * β (σ none)))
        ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P =
      ∫ ω, (fieldSameTerm (μ.tilted (E ω)) (F ω) (F' ω) (fun r => F'' ω r r) (v₁ ω) (v₂ ω)
          (fun a => b a * β a) +
        fieldCrossTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω) (fun a a' => b a * β a'))
        ∂P := by
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb ω
    refine isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => ?_) (C := B)
    simpa only [hupd] using hB (c ω) a
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hadd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
    (abs_add_le _ _).trans (add_le_add hx hy)
  have hsub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y :=
    (abs_sub _ _).trans (add_le_add hx hy)
  have hsum {f : R → ℝ} {K : ℝ} (h : ∀ r, |f r| ≤ K) : |∑ r, f r| ≤ Fintype.card R * K :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => h r).trans
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hGb := fun (ω : Ω) (σ : Option R → α) => hsub (hsum fun r =>
    hmul (hadd (hF'b ω r (fun j => σ (some j))) (hmul (hFb ω (fun j => σ (some j)))
      (hv₁b ω (σ (some r))))) (hββ (σ (some r))))
    (hmul (le_refl |(Fintype.card R : ℝ)|) (hmul (hmul (hFb ω (fun j => σ (some j)))
      (hv₁b ω (σ none))) (hββ (σ none))))
  have hint (ω : Ω) : Integrable (fun a => b a * v₁ ω a) (μ.tilted (E ω)) := by
    have := hν ω
    exact integrable_of_measurable_bound (hb.mul hv₁.of_uncurry_left)
      fun a => hmul (hbb a) (hv₁b ω a)
  rw [hP.integral_mul_integral_pi_tilted hc hupd hE (E' := fun ω a => b a * v₁ ω a) (by fun_prop)
    hEb (fun ω a => hmul (hbb a) (hv₁b ω a)) hEd
    (G' := fun ω σ => (∑ r, ((∑ r', b (σ (some r')) * F'' ω r r' (fun j => σ (some j))) +
        (∑ r', b (σ (some r')) * F' ω r' (fun j => σ (some j))) * v₁ ω (σ (some r)) +
        F ω (fun j => σ (some j)) * b (σ (some r)) * v₂ ω (σ (some r))) * β (σ (some r))) -
      (Fintype.card R : ℝ) * (((∑ r', b (σ (some r')) * F' ω r' (fun j => σ (some j))) *
        v₁ ω (σ none) + F ω (fun j => σ (some j)) * b (σ none) * v₂ ω (σ none)) * β (σ none)))
    (by fun_prop) (by fun_prop)
    hGb (fun ω σ => hsub (hsum fun r => hmul (hadd (hadd
      (hsum fun r' => hmul (hbb _) (hF''b ω r r' _))
        (hmul (hsum fun r' => hmul (hbb _) (hF'b ω r' _)) (hv₁b ω _)))
          (hmul (hmul (hFb ω _) (hbb _)) (hv₂b ω _))) (hββ _))
      (hmul le_rfl (hmul (hadd (hmul (hsum fun r' => hmul (hbb _) (hF'b ω r' _)) (hv₁b ω _))
        (hmul (hmul (hFb ω _) (hbb _)) (hv₂b ω _))) (hββ _))))
    fun ω σ ρ => ?_]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := hν ω
    beta_reduce
    rw [integral_pi_cov_sum_eq_sum_sub_fresh _ _ _ (hGb ω) (fun a => b a * v₁ ω a) (hint ω)]
    · exact integral_fieldDeriv_add_replicaDiff_eq _ hF.of_uncurry_left
        (fun r => (hF' r).of_uncurry_left) (fun r r' => (hF'' r r').of_uncurry_left)
        hv₁.of_uncurry_left hv₂.of_uncurry_left hb hβ (hFb ω) (hF'b ω) (hF''b ω) (hv₁b ω)
        (hv₂b ω) hbb hββ
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine ((HasDerivAt.fun_sum fun r _ => ((hF'd ω _ r ρ).add ((hFd ω _ ρ).mul
      (hv₁d ω _ ρ))).mul_const (β (σ (some r)))).sub ((((hFd ω _ ρ).mul
        (hv₁d ω _ ρ)).mul_const (β (σ none))).const_mul (Fintype.card R : ℝ))).congr_deriv ?_
    congr 1
    · exact Finset.sum_congr rfl fun r _ => by ring
    · ring


end ProbabilityTheory

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [Fintype R]

theorem fieldSameTerm_zero (ν : Measure α) (F : (R → α) → ℝ) (F' F'' : R → (R → α) → ℝ)
    (v₁ v₂ : α → ℝ) : fieldSameTerm ν F F' F'' v₁ v₂ 0 = 0 := by
  simp only [fieldSameTerm, Pi.zero_apply, mul_zero, sum_const_zero, integral_zero, zero_add]
  exact replicaDiff_zero ν F

/-- The same-replica part is additive in the weight `w`. -/
theorem fieldSameTerm_add (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ}
    {F' F'' : R → (R → α) → ℝ} {v₁ v₂ w₁ w₂ : α → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r, Measurable (F'' r)) (hv₁ : Measurable v₁)
    (hv₂ : Measurable v₂) (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) {C C' C'' D₁ D₂ K₁ K₂ : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r σ, |F'' r σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hv₂b : ∀ a, |v₂ a| ≤ D₂) (hw₁b : ∀ a, |w₁ a| ≤ K₁)
    (hw₂b : ∀ a, |w₂ a| ≤ K₂) :
    fieldSameTerm ν F F' F'' v₁ v₂ (w₁ + w₂) =
      fieldSameTerm ν F F' F'' v₁ v₂ w₁ + fieldSameTerm ν F F' F'' v₁ v₂ w₂ := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hX (w : α → ℝ) (hw : Measurable w) {K : ℝ} (hwb : ∀ a, |w a| ≤ K) :
      Integrable (fun σ : R → α => ∑ r, (F'' r σ + 2 * F' r σ * v₁ (σ r)) * w (σ r))
        (Measure.pi fun _ : R => ν) :=
    integrable_of_measurable_bound (by fun_prop) fun σ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => hmul ((abs_add_le _ _).trans
        (add_le_add (hF''b r σ) (hmul (hmul (le_of_eq abs_two) (hF'b r σ)) (hv₁b _))))
          (hwb _))
  have hY (w : α → ℝ) (hw : Measurable w) {K : ℝ} (hwb : ∀ a, |w a| ≤ K) :
      Integrable (fun a => (v₂ a + v₁ a * v₁ a) * w a) ν :=
    integrable_of_measurable_bound (by fun_prop) fun a =>
      hmul ((abs_add_le _ _).trans (add_le_add (hv₂b a) (hmul (hv₁b a) (hv₁b a)))) (hwb a)
  have e1 : (fun σ : R → α => ∑ r, (F'' r σ + 2 * F' r σ * v₁ (σ r)) * (w₁ + w₂) (σ r)) =
      fun σ => (∑ r, (F'' r σ + 2 * F' r σ * v₁ (σ r)) * w₁ (σ r)) +
        ∑ r, (F'' r σ + 2 * F' r σ * v₁ (σ r)) * w₂ (σ r) := funext fun σ => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  have e2 : (fun a => (v₂ a + v₁ a * v₁ a) * (w₁ + w₂) a) =
      fun a => (v₂ a + v₁ a * v₁ a) * w₁ a + (v₂ a + v₁ a * v₁ a) * w₂ a :=
    funext fun a => by simp only [Pi.add_apply, mul_add]
  simp only [fieldSameTerm, e1, e2]
  rw [integral_add (hX w₁ hw₁ hw₁b) (hX w₂ hw₂ hw₂b), replicaDiff_add ν F hF.aestronglyMeasurable
    hFb (hY w₁ hw₁ hw₁b) (hY w₂ hw₂ hw₂b)]
  ring

/-- The same-replica part is additive in the weight: finite sums. -/
theorem fieldSameTerm_finset_sum {ι : Type*} (ν : Measure α) [IsProbabilityMeasure ν]
    {F : (R → α) → ℝ} {F' F'' : R → (R → α) → ℝ} {v₁ v₂ : α → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r, Measurable (F'' r)) (hv₁ : Measurable v₁)
    (hv₂ : Measurable v₂) {C C' C'' D₁ D₂ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r σ, |F'' r σ| ≤ C'') (hv₁b : ∀ a, |v₁ a| ≤ D₁)
    (hv₂b : ∀ a, |v₂ a| ≤ D₂) (s : Finset ι) {w : ι → α → ℝ} (hw : ∀ i ∈ s, Measurable (w i))
    {K : ℝ} (hwb : ∀ i ∈ s, ∀ a, |w i a| ≤ K) :
    fieldSameTerm ν F F' F'' v₁ v₂ (fun a => ∑ i ∈ s, w i a) =
      ∑ i ∈ s, fieldSameTerm ν F F' F'' v₁ v₂ (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fieldSameTerm_zero ν F F' F'' v₁ v₂
  | insert j s hj ih =>
    have e : (fun a => ∑ i ∈ insert j s, w i a) = w j + fun a => ∑ i ∈ s, w i a :=
      funext fun a => by simp only [sum_insert hj, Pi.add_apply]
    rw [e, fieldSameTerm_add ν hF hF' hF'' hv₁ hv₂ (hw j (mem_insert_self j s))
      (Finset.measurable_sum _ fun i hi => hw i (mem_insert_of_mem hi)) hFb hF'b hF''b hv₁b hv₂b
      (hwb j (mem_insert_self j s)) (K₂ := s.card * K) (fun a => (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum fun i hi => hwb i (mem_insert_of_mem hi) a).trans_eq
          (by rw [sum_const, nsmul_eq_mul]))), sum_insert hj,
      ih (fun i hi => hw i (mem_insert_of_mem hi)) (fun i hi => hwb i (mem_insert_of_mem hi))]


variable {α R : Type*} [MeasurableSpace α] [Fintype R]

theorem fieldCrossTerm_zero [DecidableEq R] (ν : Measure α) (F : (R → α) → ℝ)
    (F' : R → (R → α) → ℝ) (F'' : R → R → (R → α) → ℝ) (v₁ : α → ℝ) :
    fieldCrossTerm ν F F' F'' v₁ 0 = 0 := by
  simp only [fieldCrossTerm, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, add_zero,
    integral_zero]

/-- The cross-replica part is additive in the kernel `U`. -/
theorem fieldCrossTerm_add [DecidableEq R] (ν : Measure α) [IsProbabilityMeasure ν]
    {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ} {F'' : R → R → (R → α) → ℝ} {v₁ : α → ℝ}
    {U₁ U₂ : α → α → ℝ} (hF : Measurable F) (hF' : ∀ r, Measurable (F' r))
    (hF'' : ∀ r r', Measurable (F'' r r')) (hv₁ : Measurable v₁) (hU₁ : Measurable (uncurry U₁))
    (hU₂ : Measurable (uncurry U₂)) {C C' C'' D₁ K₁ K₂ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r r' σ, |F'' r r' σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hU₁b : ∀ a a', |U₁ a a'| ≤ K₁) (hU₂b : ∀ a a', |U₂ a a'| ≤ K₂) :
    fieldCrossTerm ν F F' F'' v₁ (U₁ + U₂) =
      fieldCrossTerm ν F F' F'' v₁ U₁ + fieldCrossTerm ν F F' F'' v₁ U₂ := by
  set ρ := Measure.pi fun _ : Option (Option R) => ν
  have hatom {g : (Option (Option R) → α) → ℝ} (hg : Measurable g) {M : ℝ}
      (hM : ∀ τ, |g τ| ≤ M) : MemLp g ⊤ ρ :=
    MemLp.of_bound hg.aestronglyMeasurable M (ae_of_all _ fun τ => by
      simpa only [Real.norm_eq_abs] using hM τ)
  have mm {f g : (Option (Option R) → α) → ℝ} (hf : MemLp f ⊤ ρ) (hg : MemLp g ⊤ ρ) :
      MemLp (fun τ => f τ * g τ) ⊤ ρ := hf.fun_mul hg
  have mF : MemLp (fun τ : Option (Option R) → α => F (fun j => τ (some (some j)))) ⊤ ρ :=
    hatom (hF.comp (by fun_prop)) fun τ => hFb _
  have mF' (r : R) :
      MemLp (fun τ : Option (Option R) → α => F' r (fun j => τ (some (some j)))) ⊤ ρ :=
    hatom ((hF' r).comp (by fun_prop)) fun τ => hF'b r _
  have mF'' (r r' : R) :
      MemLp (fun τ : Option (Option R) → α => F'' r r' (fun j => τ (some (some j)))) ⊤ ρ :=
    hatom ((hF'' r r').comp (by fun_prop)) fun τ => hF''b r r' _
  have mv₁ (p : Option (Option R)) : MemLp (fun τ : Option (Option R) → α => v₁ (τ p)) ⊤ ρ :=
    hatom (hv₁.comp (measurable_pi_apply p)) fun τ => hv₁b _
  have mU {U : α → α → ℝ} (hU : Measurable (uncurry U)) {K : ℝ} (hUb : ∀ a a', |U a a'| ≤ K)
      (p p' : Option (Option R)) :
      MemLp (fun τ : Option (Option R) → α => U (τ p) (τ p')) ⊤ ρ :=
    hatom (by fun_prop) fun τ => hUb _ _
  rw [fieldCrossTerm, fieldCrossTerm, fieldCrossTerm, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [Pi.add_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  · exact ((((memLp_finsetSum _ fun r _ => memLp_finsetSum _ fun r' _ =>
      mm ((((mF'' r r').add (mm (mF' r') (mv₁ _))).add (mm (mF' r) (mv₁ _))).add
        (mm (mm mF (mv₁ _)) (mv₁ _))) (mU hU₁ hU₁b _ _)).add
      (memLp_finsetSum _ fun r _ => mm (mm ((mF' r).add (mm mF (mv₁ _))) (mv₁ _))
        ((mU hU₁ hU₁b _ _).sub ((mU hU₁ hU₁b _ _).const_mul _)))).sub
      ((memLp_finsetSum _ fun r _ => mm (mm ((mF' r).add (mm mF (mv₁ _))) (mv₁ _))
        (mU hU₁ hU₁b _ _)).const_mul _)).add
      ((mm (mm (mm mF (mv₁ _)) (mv₁ _)) (mU hU₁ hU₁b _ _)).const_mul _)).integrable le_top
  · exact ((((memLp_finsetSum _ fun r _ => memLp_finsetSum _ fun r' _ =>
      mm ((((mF'' r r').add (mm (mF' r') (mv₁ _))).add (mm (mF' r) (mv₁ _))).add
        (mm (mm mF (mv₁ _)) (mv₁ _))) (mU hU₂ hU₂b _ _)).add
      (memLp_finsetSum _ fun r _ => mm (mm ((mF' r).add (mm mF (mv₁ _))) (mv₁ _))
        ((mU hU₂ hU₂b _ _).sub ((mU hU₂ hU₂b _ _).const_mul _)))).sub
      ((memLp_finsetSum _ fun r _ => mm (mm ((mF' r).add (mm mF (mv₁ _))) (mv₁ _))
        (mU hU₂ hU₂b _ _)).const_mul _)).add
      ((mm (mm (mm mF (mv₁ _)) (mv₁ _)) (mU hU₂ hU₂b _ _)).const_mul _)).integrable le_top

/-- The cross-replica part is additive in the kernel: finite sums. -/
theorem fieldCrossTerm_finset_sum [DecidableEq R] {ι : Type*} (ν : Measure α)
    [IsProbabilityMeasure ν] {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ}
    {F'' : R → R → (R → α) → ℝ} {v₁ : α → ℝ} (hF : Measurable F) (hF' : ∀ r, Measurable (F' r))
    (hF'' : ∀ r r', Measurable (F'' r r')) (hv₁ : Measurable v₁) {C C' C'' D₁ : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r r' σ, |F'' r r' σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (s : Finset ι) {U : ι → α → α → ℝ}
    (hU : ∀ i ∈ s, Measurable (uncurry (U i))) {K : ℝ} (hUb : ∀ i ∈ s, ∀ a a', |U i a a'| ≤ K) :
    fieldCrossTerm ν F F' F'' v₁ (fun a a' => ∑ i ∈ s, U i a a') =
      ∑ i ∈ s, fieldCrossTerm ν F F' F'' v₁ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fieldCrossTerm_zero ν F F' F'' v₁
  | insert j s hj ih =>
    have e : (fun a a' => ∑ i ∈ insert j s, U i a a') = U j + fun a a' => ∑ i ∈ s, U i a a' :=
      funext fun a => funext fun a' => by simp only [sum_insert hj, Pi.add_apply]
    rw [e, fieldCrossTerm_add ν hF hF' hF'' hv₁ (hU j (mem_insert_self j s))
      (by
        have := fun i (hi : i ∈ s) => hU i (mem_insert_of_mem hi)
        exact Finset.measurable_sum s fun i hi => this i hi)
      hFb hF'b hF''b hv₁b (hUb j (mem_insert_self j s)) (K₂ := s.card * K)
      (fun a a' => (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum fun i hi => hUb i (mem_insert_of_mem hi) a a').trans_eq
          (by rw [sum_const, nsmul_eq_mul]))), sum_insert hj,
      ih (fun i hi => hU i (mem_insert_of_mem hi)) (fun i hi => hUb i (mem_insert_of_mem hi))]


variable {α R : Type*} [MeasurableSpace α] [Fintype R]

/-- **The first field derivative of a Gibbs average, two forms.** Over `n + 1` replicas,
`⟨∑_r (F'_r + F v₁(σ_r)) h(σ_r) − n F v₁(σ_*) h(σ_*)⟩ = ⟨∑_r F'_r h(σ_r)⟩ +
replicaDiff F (v₁ h)`. -/
theorem integral_fieldFirstDeriv_eq (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ}
    {F' : R → (R → α) → ℝ} {v₁ h : α → ℝ} (hF : Measurable F) (hF' : ∀ r, Measurable (F' r))
    (hv₁ : Measurable v₁) (hh : Measurable h) {C C' D₁ K : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hhb : ∀ a, |h a| ≤ K) :
    ∫ σ : Option R → α, ((∑ r, (F' r (fun j => σ (some j)) +
        F (fun j => σ (some j)) * v₁ (σ (some r))) * h (σ (some r))) -
        (Fintype.card R : ℝ) * (F (fun j => σ (some j)) * v₁ (σ none) * h (σ none)))
        ∂(Measure.pi fun _ => ν) =
      (∫ σ, ∑ r, F' r σ * h (σ r) ∂(Measure.pi fun _ => ν)) +
        replicaDiff ν F (fun a => v₁ a * h a) := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [replicaDiff_eq_integral ν F hF hFb (fun a => v₁ a * h a) (hv₁.mul hh)
    (fun a => hmul (hv₁b a) (hhb a)),
    ← integral_pi_comp_injective ν (Option.some_injective R)
      (fun σ => ∑ r, F' r σ * h (σ r)) (by fun_prop),
    ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [add_mul, sum_add_distrib, mul_sub, mul_sum]
    ring_nf
  · exact integrable_of_measurable_bound (by fun_prop) fun σ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun r _ => hmul (hF'b r (fun j => σ (some j))) (hhb (σ (some r))))
  · exact integrable_of_measurable_bound (by fun_prop) fun σ =>
      hmul (hFb (fun j => σ (some j))) ((abs_sub _ _).trans (add_le_add
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
          hmul (hv₁b (σ (some i))) (hhb (σ (some i)))))
        (hmul (le_refl |(Fintype.card R : ℝ)|) (hmul (hv₁b (σ none)) (hhb (σ none))))))


variable {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R]

/-- The same-replica part of a moving Gibbs average is integrable in the environment. -/
theorem integrable_fieldSameTerm {μ : Measure α} [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : Measurable (uncurry E)) {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → (R → α) → ℝ}
    {F' F'' : Ω → R → (R → α) → ℝ}
    {v₁ v₂ : Ω → α → ℝ} {w : α → ℝ} (hF : Measurable (uncurry F))
    (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r, Measurable (uncurry fun ω => F'' ω r)) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) (hw : Measurable w) {C C' C'' D₁ D₂ K : ℝ}
    (hFb : ∀ ω σ, |F ω σ| ≤ C) (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C')
    (hF''b : ∀ ω r σ, |F'' ω r σ| ≤ C'') (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁)
    (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂) (hwb : ∀ a, |w a| ≤ K) :
    Integrable (fun ω => fieldSameTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω) (v₂ ω) w)
      P := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hsum {f : R → ℝ} {M : ℝ} (h : ∀ r, |f r| ≤ M) : |∑ r, f r| ≤ Fintype.card R * M :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => h r).trans
      (by rw [sum_const, card_univ, nsmul_eq_mul]))
  have hY (ω : Ω) (a : α) := hmul ((abs_add_le _ _).trans (add_le_add (hv₂b ω a)
    (hmul (hv₁b ω a) (hv₁b ω a)))) (hwb a)
  simp only [fieldSameTerm, replicaDiff_eq]
  refine (integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop)) fun ω σ => hsum fun r =>
    hmul ((abs_add_le _ _).trans (add_le_add (hF''b ω r σ) (hmul (hmul (le_of_eq abs_two)
      (hF'b ω r σ)) (hv₁b ω (σ r))))) (hwb (σ r))).add
    ((integrable_finsetSum _ fun i _ => integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop))
      fun ω σ => hmul (hFb ω (fun j => σ (some j))) (hY ω (σ (some i)))).sub
    ((integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop))
      fun ω σ => hmul (hFb ω (fun j => σ (some j))) (hY ω (σ none))).const_mul _))

/-- The cross-replica part of a moving Gibbs average is integrable in the environment. -/
theorem integrable_fieldCrossTerm [DecidableEq R] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable (uncurry E)) {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → (R → α) → ℝ} {F' : Ω → R → (R → α) → ℝ} {F'' : Ω → R → R → (R → α) → ℝ}
    {v₁ : Ω → α → ℝ} {U : α → α → ℝ} (hF : Measurable (uncurry F))
    (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r r', Measurable (uncurry fun ω => F'' ω r r')) (hv₁ : Measurable (uncurry v₁))
    (hU : Measurable (uncurry U)) {C C' C'' D₁ K : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C)
    (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C') (hF''b : ∀ ω r r' σ, |F'' ω r r' σ| ≤ C'')
    (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hUb : ∀ a a', |U a a'| ≤ K) :
    Integrable (fun ω => fieldCrossTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω) U) P := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hadd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
    (abs_add_le _ _).trans (add_le_add hx hy)
  have hsub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y :=
    (abs_sub _ _).trans (add_le_add hx hy)
  have hsum {s : Finset R} {f : R → ℝ} {M : ℝ} (h : ∀ r, |f r| ≤ M) :
      |∑ r ∈ s, f r| ≤ Fintype.card R * M :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun _ _ _ => abs_nonneg _).trans ((sum_le_sum fun r _ => h r).trans
        (by rw [sum_const, card_univ, nsmul_eq_mul])))
  have hG (ω : Ω) (τ : Option (Option R) → α) (r : R) := hadd
    (hF'b ω r (fun j => τ (some (some j))))
    (hmul (hFb ω (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r)))))
  simp only [fieldCrossTerm]
  exact integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop)) fun ω τ => hadd (hsub (hadd
    (hsum fun r => hsum fun r' => hmul (hadd (hadd (hadd
      (hF''b ω r r' (fun j => τ (some (some j))))
      (hmul (hF'b ω r' (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r))))))
      (hmul (hF'b ω r (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r'))))))
      (hmul (hmul (hFb ω (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r)))))
        (hv₁b ω (τ (some (some r')))))) (hUb (τ (some (some r'))) (τ (some (some r)))))
    (hsum fun r => hmul (hmul (hG ω τ r) (hv₁b ω (τ (some none))))
      (hsub (hUb (τ (some none)) (τ (some (some r))))
        (hmul (le_refl |(Fintype.card R : ℝ)|) (hUb (τ (some (some r))) (τ (some none)))))))
    (hmul (le_refl |(Fintype.card R : ℝ) + 1|) (hsum fun r => hmul (hmul (hG ω τ r)
      (hv₁b ω (τ none))) (hUb (τ none) (τ (some (some r)))))))
    (hmul (le_refl |(Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1)|)
      (hmul (hmul (hmul (hFb ω (fun j => τ (some (some j)))) (hv₁b ω (τ (some none))))
        (hv₁b ω (τ none))) (hUb (τ none) (τ (some none)))))

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- **Integration by parts of a first field derivative in Gaussian coordinates.** The field
moves at speed `h ω a = ∑_i β_i(a) c_i(ω) + ∑_l β'_l(a) d_l(a)`, a combination of standard Gaussian
coordinates `c_i` of the disorder and `d_l` of the one-replica law. Along the line of `c_i` the
field moves with slope `b_i`, along that of `d_l` with slope `b'_l`, and the covariance of the field
with its speed at one point vanishes: `∑_i b_i β_i + ∑_l b'_l β'_l = 0`. Then the expected first
field derivative of the Gibbs average of `F` in the direction `h` is the expected cross-replica
part with kernel `Γ(a, a') = ∑_i b_i(a) β_i(a')`. -/
theorem integral_fieldFirstDeriv_eq_integral_fieldCrossTerm {Ω α R I L : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [DecidableEq R] [Fintype I] [Fintype L]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P]
    {E : Ω → α → ℝ} (hE : Measurable (uncurry E)) (hEb : ∀ ω, ∃ B, ∀ a, E ω a ≤ B)
    {F : Ω → (R → α) → ℝ} {F' : Ω → R → (R → α) → ℝ} {F'' : Ω → R → R → (R → α) → ℝ}
    {v₁ v₂ : Ω → α → ℝ} (hF : Measurable (uncurry F))
    (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r r', Measurable (uncurry fun ω => F'' ω r r')) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) {C C' C'' D₁ D₂ Bb Bβ : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C)
    (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C') (hF''b : ∀ ω r r' σ, |F'' ω r r' σ| ≤ C'')
    (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂)
    -- the quenched coordinates
    {c : I → Ω → ℝ} {upd : I → Ω → ℝ → Ω} (hP : ∀ i, IsStdGaussianCoord P (c i) (upd i))
    (hc : ∀ i, Integrable (c i) P) (hupd : ∀ i ω, upd i ω (c i ω) = ω)
    (hEbl : ∀ i ω, ∃ B, ∀ r a, E (upd i ω r) a ≤ B) {b β : I → α → ℝ}
    (hb : ∀ i, Measurable (b i)) (hβ : ∀ i, Measurable (β i)) (hbb : ∀ i a, |b i a| ≤ Bb)
    (hββ : ∀ i a, |β i a| ≤ Bβ)
    (hEd : ∀ i ω a r, HasDerivAt (fun q => E (upd i ω q) a) (b i a * v₁ (upd i ω r) a) r)
    (hv₁d : ∀ i ω a r, HasDerivAt (fun q => v₁ (upd i ω q) a) (b i a * v₂ (upd i ω r) a) r)
    (hFd : ∀ i ω σ r, HasDerivAt (fun q => F (upd i ω q) σ)
      (∑ r', b i (σ r') * F' (upd i ω r) r' σ) r)
    (hF'd : ∀ i ω σ r₀ r, HasDerivAt (fun q => F' (upd i ω q) r₀ σ)
      (∑ r', b i (σ r') * F'' (upd i ω r) r₀ r' σ) r)
    -- the base coordinates
    {d : L → α → ℝ} {updb : L → α → ℝ → α} (hμ : ∀ l, IsStdGaussianCoord μ (d l) (updb l))
    (hd : ∀ l, Integrable (d l) μ) (hupdb : ∀ l a, updb l a (d l a) = a) {b' β' : L → α → ℝ}
    (hb' : ∀ l, Measurable (b' l)) (hβ' : ∀ l, Measurable (β' l)) (hbb' : ∀ l a, |b' l a| ≤ Bb)
    (hββ' : ∀ l a, |β' l a| ≤ Bβ)
    (hEd' : ∀ l ω a, HasDerivAt (fun τ => E ω (updb l a τ)) (b' l a * v₁ ω a) (d l a))
    (hv₁d' : ∀ l ω a, HasDerivAt (fun τ => v₁ ω (updb l a τ)) (b' l a * v₂ ω a) (d l a))
    (hβ'_upd : ∀ l a τ, β' l (updb l a τ) = β' l a)
    (hFd' : ∀ l ω σ r, HasDerivAt (fun τ => F ω (update σ r (updb l (σ r) τ)))
      (b' l (σ r) * F' ω r σ) (d l (σ r)))
    (hF'd' : ∀ l ω σ r, HasDerivAt (fun τ => F' ω r (update σ r (updb l (σ r) τ)))
      (b' l (σ r) * F'' ω r r σ) (d l (σ r)))
    -- the field and its speed are uncorrelated at one point
    (hcancel : ∀ a, ∑ i, b i a * β i a + ∑ l, b' l a * β' l a = 0) :
    Integrable (fun ω => (∫ σ, ∑ r, F' ω r σ *
          (∑ i, β i (σ r) * c i ω + ∑ l, β' l (σ r) * d l (σ r))
          ∂(Measure.pi fun _ => μ.tilted (E ω))) +
        replicaDiff (μ.tilted (E ω)) (F ω)
          (fun a => v₁ ω a * (∑ i, β i a * c i ω + ∑ l, β' l a * d l a))) P ∧
    ∫ ω, ((∫ σ, ∑ r, F' ω r σ * (∑ i, β i (σ r) * c i ω + ∑ l, β' l (σ r) * d l (σ r))
        ∂(Measure.pi fun _ => μ.tilted (E ω))) +
      replicaDiff (μ.tilted (E ω)) (F ω)
        (fun a => v₁ ω a * (∑ i, β i a * c i ω + ∑ l, β' l a * d l a))) ∂P =
      ∫ ω, fieldCrossTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω)
        (fun a a' => ∑ i, b i a * β i a') ∂P := by
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) :=
    isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ (hEb ω).choose_spec)
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hadd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
    (abs_add_le _ _).trans (add_le_add hx hy)
  have hsub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y :=
    (abs_sub _ _).trans (add_le_add hx hy)
  have hsum {f : R → ℝ} {M : ℝ} (h : ∀ r, |f r| ≤ M) : |∑ r, f r| ≤ Fintype.card R * M :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => h r).trans
      (by rw [sum_const, card_univ, nsmul_eq_mul]))
  have hsumI {f : I → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) : |∑ i, f i| ≤ Fintype.card I * M :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans
      (by rw [sum_const, card_univ, nsmul_eq_mul]))
  have hsumL {f : L → ℝ} {M : ℝ} (h : ∀ l, |f l| ≤ M) : |∑ l, f l| ≤ Fintype.card L * M :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => h l).trans
      (by rw [sum_const, card_univ, nsmul_eq_mul]))
  -- step 1: split the speed into its coordinates, for each disorder
  have hsplit (ω : Ω) :
      (∫ σ, ∑ r, F' ω r σ * (∑ i, β i (σ r) * c i ω + ∑ l, β' l (σ r) * d l (σ r))
          ∂(Measure.pi fun _ => μ.tilted (E ω))) +
        replicaDiff (μ.tilted (E ω)) (F ω)
          (fun a => v₁ ω a * (∑ i, β i a * c i ω + ∑ l, β' l a * d l a)) =
      ∑ i, c i ω * ((∫ σ, ∑ r, F' ω r σ * β i (σ r) ∂(Measure.pi fun _ => μ.tilted (E ω))) +
          replicaDiff (μ.tilted (E ω)) (F ω) (fun a => v₁ ω a * β i a)) +
        ∑ l, ((∫ σ, ∑ r, F' ω r σ * (β' l (σ r) * d l (σ r))
            ∂(Measure.pi fun _ => μ.tilted (E ω))) +
          replicaDiff (μ.tilted (E ω)) (F ω) (fun a => v₁ ω a * (β' l a * d l a))) := by
    have := hν ω
    have hdν (l : L) : Integrable (d l) (μ.tilted (E ω)) :=
      integrable_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
        (ae_of_all _ (hEb ω).choose_spec) (hd l)
    have hFm : Measurable (F ω) := hF.of_uncurry_left
    have hF'm (r : R) : Measurable (F' ω r) := (hF' r).of_uncurry_left
    have hv₁m : Measurable (v₁ ω) := hv₁.of_uncurry_left
    have hIq (i : I) : Integrable (fun σ : R → α => ∑ r, F' ω r σ * β i (σ r))
        (Measure.pi fun _ => μ.tilted (E ω)) :=
      integrable_of_measurable_bound (by fun_prop) fun σ =>
        hsum fun r => hmul (hF'b ω r σ) (hββ i (σ r))
    have hIb (l : L) : Integrable (fun σ : R → α => ∑ r, F' ω r σ * (β' l (σ r) * d l (σ r)))
        (Measure.pi fun _ => μ.tilted (E ω)) :=
      integrable_finsetSum _ fun r _ => (((integrable_comp_eval (i := r)
        (μ := fun _ : R => μ.tilted (E ω)) (hdν l)).bdd_mul_of_abs_le
          ((hβ' l).comp (measurable_pi_apply r)).aestronglyMeasurable
          (ae_of_all _ fun σ => hββ' l (σ r))).bdd_mul_of_abs_le
        (hF'm r).aestronglyMeasurable (ae_of_all _ fun σ => hF'b ω r σ))
    have e1 : (fun σ : R → α =>
        ∑ r, F' ω r σ * (∑ i, β i (σ r) * c i ω + ∑ l, β' l (σ r) * d l (σ r))) =
        fun σ => (∑ i, c i ω * ∑ r, F' ω r σ * β i (σ r)) +
          ∑ l, ∑ r, F' ω r σ * (β' l (σ r) * d l (σ r)) := by
      funext σ
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1 <;>
        exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    have e2 : (fun a => v₁ ω a * (∑ i, β i a * c i ω + ∑ l, β' l a * d l a)) =
        fun a => (∑ i, c i ω * (v₁ ω a * β i a)) + ∑ l, v₁ ω a * (β' l a * d l a) := by
      funext a
      rw [mul_add, mul_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [e1, e2, integral_add (integrable_finsetSum _ fun i _ => (hIq i).const_mul _)
      (integrable_finsetSum _ fun l _ => hIb l), integral_finsetSum _ fun i _ =>
      (hIq i).const_mul _, integral_finsetSum _ fun l _ => hIb l,
      replicaDiff_add _ _ hFm.aestronglyMeasurable (hFb ω)
        (h₁ := fun a => ∑ i, c i ω * (v₁ ω a * β i a))
        (h₂ := fun a => ∑ l, v₁ ω a * (β' l a * d l a))
        (integrable_finsetSum _ fun i _ => (integrable_of_measurable_bound
          (hv₁m.mul (hβ i)) fun a => hmul (hv₁b ω a) (hββ i a)).const_mul _)
        (integrable_finsetSum _ fun l _ => ((hdν l).bdd_mul_of_abs_le
          (hβ' l).aestronglyMeasurable (ae_of_all _ (hββ' l))).bdd_mul_of_abs_le
            hv₁m.aestronglyMeasurable (ae_of_all _ (hv₁b ω))),
      replicaDiff_finset_sum _ _ hFm.aestronglyMeasurable (hFb ω) _
        (fun i a => c i ω * (v₁ ω a * β i a)) fun i _ =>
        (integrable_of_measurable_bound (hv₁m.mul (hβ i)) fun a =>
          hmul (hv₁b ω a) (hββ i a)).const_mul _,
      replicaDiff_finset_sum _ _ hFm.aestronglyMeasurable (hFb ω) _
        (fun l a => v₁ ω a * (β' l a * d l a)) fun l _ =>
        ((hdν l).bdd_mul_of_abs_le (hβ' l).aestronglyMeasurable
          (ae_of_all _ (hββ' l))).bdd_mul_of_abs_le hv₁m.aestronglyMeasurable
            (ae_of_all _ (hv₁b ω))]
    simp only [integral_const_mul, replicaDiff_const_mul, mul_add, sum_add_distrib]
    ring
  -- step 2: the quenched terms in the one-integral form of Stein's lemma
  have hX (i : I) (ω : Ω) :
      (∫ σ, ∑ r, F' ω r σ * β i (σ r) ∂(Measure.pi fun _ => μ.tilted (E ω))) +
        replicaDiff (μ.tilted (E ω)) (F ω) (fun a => v₁ ω a * β i a) =
      ∫ σ : Option R → α, ((∑ r, (F' ω r (fun j => σ (some j)) +
          F ω (fun j => σ (some j)) * v₁ ω (σ (some r))) *
            β i (σ (some r))) -
          (Fintype.card R : ℝ) * (F ω (fun j => σ (some j)) * v₁ ω (σ none) * β i (σ none)))
        ∂(Measure.pi fun _ => μ.tilted (E ω)) := by
    have := hν ω
    exact (integral_fieldFirstDeriv_eq _ hF.of_uncurry_left (fun r => (hF' r).of_uncurry_left)
      hv₁.of_uncurry_left (hβ i) (hFb ω) (hF'b ω) (hv₁b ω) (hββ i)).symm
  have hQ (i : I) := (hP i).integral_mul_integral_fieldDeriv_eq (μ := μ) (hc i) (hupd i) hE
    (hEbl i) hF hF' hF'' hv₁ hv₂ (hb i) (hβ i) hFb hF'b hF''b hv₁b
    hv₂b (hbb i) (hββ i) (hEd i) (hv₁d i) (hFd i) (hF'd i)
  -- step 3: the base terms
  have hY (l : L) (ω : Ω) :
      (∫ σ, ∑ r, F' ω r σ * (β' l (σ r) * d l (σ r)) ∂(Measure.pi fun _ => μ.tilted (E ω))) +
        replicaDiff (μ.tilted (E ω)) (F ω) (fun a => v₁ ω a * (β' l a * d l a)) =
      fieldSameTerm (μ.tilted (E ω)) (F ω) (F' ω) (fun r => F'' ω r r) (v₁ ω) (v₂ ω)
        (fun a => b' l a * β' l a) :=
    (hμ l).base_field_eq_fieldSameTerm (hd l) (hupdb l) hE.of_uncurry_left hv₁.of_uncurry_left
      hv₂.of_uncurry_left (hb' l) (hβ' l) (hEb ω).choose_spec (hv₁b ω) (hv₂b ω) (hbb' l)
      (hββ' l)
      (hEd' l ω) (hv₁d' l ω) (hβ'_upd l) hF.of_uncurry_left (fun r => (hF' r).of_uncurry_left)
      (fun r => (hF'' r r).of_uncurry_left) (hFb ω) (hF'b ω) (fun r => hF''b ω r r)
      (hFd' l ω) (hF'd' l ω)
  -- integrability in the disorder
  have hGb (i : I) (ω : Ω) (σ : Option R → α) := hsub (hsum fun r =>
    hmul (hadd (hF'b ω r (fun j => σ (some j))) (hmul (hFb ω (fun j => σ (some j)))
      (hv₁b ω (σ (some r))))) (hββ i (σ (some r))))
    (hmul (le_refl |(Fintype.card R : ℝ)|) (hmul (hmul (hFb ω (fun j => σ (some j)))
      (hv₁b ω (σ none))) (hββ i (σ none))))
  have habs (ω : Ω) {G : (Option R → α) → ℝ} {M : ℝ} (h : ∀ σ, |G σ| ≤ M) :
      |∫ σ, G σ ∂(Measure.pi fun _ => μ.tilted (E ω))| ≤ M := by
    have := hν ω
    exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (integrable_const M) (ae_of_all _ h)).trans (by simp))
  have hcX (i : I) : Integrable (fun ω => c i ω * ∫ σ : Option R → α,
      ((∑ r, (F' ω r (fun j => σ (some j)) +
          F ω (fun j => σ (some j)) * v₁ ω (σ (some r))) *
            β i (σ (some r))) -
          (Fintype.card R : ℝ) * (F ω (fun j => σ (some j)) * v₁ ω (σ none) * β i (σ none)))
      ∂(Measure.pi fun _ => μ.tilted (E ω))) P := by
    exact ((hc i).bdd_mul_of_abs_le (integrable_integral_pi_tilted hE (by fun_prop)
      (hGb i)).aestronglyMeasurable (ae_of_all _ fun ω => habs ω (hGb i ω))).congr
      (ae_of_all _ fun ω => mul_comm _ _)
  have hS {w : α → ℝ} (hw : Measurable w) {K : ℝ} (hwb : ∀ a, |w a| ≤ K) :=
    integrable_fieldSameTerm (μ := μ) (P := P) hE hF hF' (fun r => hF'' r r) hv₁ hv₂ hw hFb hF'b
      (fun ω r σ => hF''b ω r r σ) hv₁b hv₂b hwb
  have hCr {U : α → α → ℝ} (hU : Measurable (uncurry U)) {K : ℝ} (hUb : ∀ a a', |U a a'| ≤ K) :=
    integrable_fieldCrossTerm (μ := μ) (P := P) hE hF hF' hF'' hv₁ hU hFb hF'b hF''b hv₁b hUb
  have hSC (i : I) := (hS ((hb i).mul (hβ i)) fun a => hmul (hbb i a) (hββ i a)).add
    (hCr (U := fun a a' => b i a * β i a') (by have := hb i; have := hβ i; fun_prop)
      fun a a' => hmul (hbb i a) (hββ i a'))
  have hS' (l : L) := hS ((hb' l).mul (hβ' l)) fun a => hmul (hbb' l a) (hββ' l a)
  refine ⟨((integrable_finsetSum _ fun i _ => (hcX i).congr (ae_of_all _ fun ω =>
    congrArg (c i ω * ·) (hX i ω).symm)).add (integrable_finsetSum _ fun l _ =>
      (hS' l).congr (ae_of_all _ fun ω => (hY l ω).symm))).congr
        (ae_of_all _ fun ω => (hsplit ω).symm), ?_⟩
  -- step 4: assemble
  refine (integral_congr_ae (ae_of_all _ hsplit)).trans ?_
  simp only [hX, hY]
  rw [integral_add, integral_finsetSum, integral_finsetSum]
  rotate_left
  · exact fun l _ => hS' l
  · exact fun i _ => hcX i
  · exact integrable_finsetSum _ fun i _ => hcX i
  · exact integrable_finsetSum _ fun l _ => hS' l
  simp only [hQ]
  rw [← integral_finsetSum, ← integral_finsetSum, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := hν ω
    have hFm : Measurable (F ω) := hF.of_uncurry_left
    have hF'm (r : R) : Measurable (F' ω r) := (hF' r).of_uncurry_left
    have hF''m (r r' : R) : Measurable (F'' ω r r') := (hF'' r r').of_uncurry_left
    have hv₁m : Measurable (v₁ ω) := hv₁.of_uncurry_left
    have hv₂m : Measurable (v₂ ω) := hv₂.of_uncurry_left
    have e1 := fieldSameTerm_finset_sum (μ.tilted (E ω)) hFm hF'm (fun r => hF''m r r) hv₁m hv₂m
      (hFb ω) (hF'b ω) (fun r => hF''b ω r r) (hv₁b ω) (hv₂b ω) univ
      (w := fun i a => b i a * β i a) (fun i _ => (hb i).mul (hβ i))
      (fun i _ a => hmul (hbb i a) (hββ i a))
    have e2 := fieldSameTerm_finset_sum (μ.tilted (E ω)) hFm hF'm (fun r => hF''m r r) hv₁m hv₂m
      (hFb ω) (hF'b ω) (fun r => hF''b ω r r) (hv₁b ω) (hv₂b ω) univ
      (w := fun l a => b' l a * β' l a) (fun l _ => (hb' l).mul (hβ' l))
      (fun l _ a => hmul (hbb' l a) (hββ' l a))
    have e3 := fieldSameTerm_add (μ.tilted (E ω)) hFm hF'm (fun r => hF''m r r) hv₁m hv₂m
      (w₁ := fun a => ∑ i, b i a * β i a) (w₂ := fun a => ∑ l, b' l a * β' l a) (by fun_prop)
      (by fun_prop) (hFb ω) (hF'b ω) (fun r => hF''b ω r r) (hv₁b ω) (hv₂b ω)
      (fun a => hsumI fun i => hmul (hbb i a) (hββ i a))
      (fun a => hsumL fun l => hmul (hbb' l a) (hββ' l a))
    have e4 : ((fun a => ∑ i, b i a * β i a) + fun a => ∑ l, b' l a * β' l a) = 0 :=
      funext hcancel
    rw [e4, fieldSameTerm_zero] at e3
    have e5 := fieldCrossTerm_finset_sum (μ.tilted (E ω)) hFm hF'm hF''m hv₁m (hFb ω) (hF'b ω)
      (hF''b ω) (hv₁b ω) univ (U := fun i a a' => b i a * β i a')
      (fun i _ => by have := hb i; have := hβ i; fun_prop)
      (fun i _ a a' => hmul (hbb i a) (hββ i a'))
    beta_reduce at e1 e2 e3 e5 ⊢
    rw [sum_add_distrib]
    linear_combination -e1 - e2 - e5 - e3
  all_goals first
    | exact fun i _ => hSC i
    | exact fun l _ => hS' l
    | exact integrable_finsetSum _ fun i _ => hSC i
    | exact integrable_finsetSum _ fun l _ => hS' l

end ProbabilityTheory

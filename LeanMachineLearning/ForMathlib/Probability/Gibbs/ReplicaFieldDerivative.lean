/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldPairBridge

/-!
# The derivative of an expected Gibbs average along a path of fields

Let `S_r(ω, a)` be a family of field vectors, indexed by a finite type `K`, that moves with the
parameter `r`, and let `μ.tilted (E_r ω)` be Gibbs measures whose energies move with `r` too. For
an observable `Φ(σ, S(σ₁), …, S(σₙ))` of the replicas and of their field vectors this file computes
the derivative of `r ↦ 𝔼⟨Φ⟩_r`, splits it into the contributions of the single fields, and sums the
cross-replica terms that an integration by parts leaves when `Φ` does not depend on the fields.

## Main statements

* `MeasureTheory.hasDerivAt_integral_integral_pi_tilted_comp_field`: the derivative of the expected
  replica average is the average of the field derivative of `Φ` plus the replica difference of the
  energy speed.
* `MeasureTheory.integral_sum_mul_add_replicaDiff_sum`: that derivative, at one disorder, is the
  sum of the derivatives in which a single field moves.
* `MeasureTheory.sum_integral_fieldCrossTerm_zero_partials_eq`: the sum over the fields of the
  expected cross-replica terms of a field-independent observable is one expected pair average.
-/

@[expose] public section

open MeasureTheory Function Finset
open scoped Topology

namespace MeasureTheory

variable {Ω α R K : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R]

/-- **The derivative of an expected Gibbs average along a path of fields.** The fields `S_r` move
with the speed `S'_r`, which vanishes off `J` and is dominated by `B(ω) b₁(a)` on `J`; the energies
`|E_r| ≤ A(ω)` move with the speed `E'_r`, dominated by `B(ω) b(a)`. For a bounded observable
`Φ(σ, Y)` of the replicas and of their field vectors, differentiable in `Y` with bounded partials
`Φ'_{k,r}`, the derivative of `𝔼⟨Φ(σ, S(σ))⟩` is the expected sum of
`⟨∑_r ∑_{k ∈ J} Φ'_{k,r} S'_k(σ_r)⟩` and of the replica difference of the energy speed. -/
theorem hasDerivAt_integral_integral_pi_tilted_comp_field [Fintype K]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → Ω → α → ℝ} {S S' : ℝ → Ω → α → K → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (uncurry (E r))) (hE' : ∀ r ∈ s, Measurable (uncurry (E' r)))
    (hS : ∀ r ∈ s, Measurable (uncurry (S r))) (J : Finset K)
    (hS' : ∀ r ∈ s, ∀ k ∈ J, Measurable (uncurry fun ω a => S' r ω a k))
    {A B : Ω → ℝ} {b b₁ : α → ℝ} (hEb : ∀ r ∈ s, ∀ ω a, |E r ω a| ≤ A ω)
    (hb : Integrable b μ) (hb₁ : Integrable b₁ μ)
    (hE'b : ∀ r ∈ s, ∀ ω a, |E' r ω a| ≤ B ω * b a)
    (hS'b : ∀ r ∈ s, ∀ k ∈ J, ∀ ω a, |S' r ω a k| ≤ B ω * b₁ a)
    (hS'0 : ∀ r ∈ s, ∀ k ∉ J, ∀ ω a, S' r ω a k = 0)
    (hEd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    (hSd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => S q ω a) (S' r ω a) r)
    {Φ : (R → α) → (R → K → ℝ) → ℝ} {Φ' : K → R → (R → α) → (R → K → ℝ) → ℝ}
    (hΦ : Measurable (uncurry Φ)) (hΦ' : ∀ k ∈ J, ∀ r, Measurable (uncurry (Φ' k r))) {C C' : ℝ}
    (hΦb : ∀ σ Y, |Φ σ Y| ≤ C) (hΦ'b : ∀ k ∈ J, ∀ r σ Y, |Φ' k r σ Y| ≤ C')
    (hΦd : ∀ σ Y, HasFDerivAt (Φ σ) (∑ r, ∑ k, Φ' k r σ Y •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => K → ℝ) r)) Y)
    (houter : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) * A ω)) * B ω) P) :
    HasDerivAt (fun r => ∫ ω, ∫ σ, Φ σ (fun i => S r ω (σ i))
        ∂(Measure.pi fun _ : R => μ.tilted (E r ω)) ∂P)
      (∫ ω, ((∫ σ, ∑ i, ∑ k ∈ J, Φ' k i σ (fun i => S t ω (σ i)) * S' t ω (σ i) k
          ∂(Measure.pi fun _ : R => μ.tilted (E t ω))) +
        replicaDiff (μ.tilted (E t ω)) (fun σ => Φ σ fun i => S t ω (σ i)) (E' t ω)) ∂P) t := by
  have ht := mem_of_mem_nhds hs
  have hSm (r : ℝ) (hr : r ∈ s) :
      Measurable fun p : Ω × (R → α) => (p.2, fun i => S r p.1 (p.2 i)) :=
    measurable_snd.prodMk (measurable_pi_iff.2 fun i =>
      (hS r hr).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hterm (r : ℝ) (hr : r ∈ s) (ω : Ω) (σ : R → α) :
      |∑ i, ∑ k ∈ J, Φ' k i σ (fun i => S r ω (σ i)) * S' r ω (σ i) k| ≤
        B ω * ∑ i, #J * (|C'| * b₁ (σ i)) := by
    rw [Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul J _ (|C'| * (B ω * b₁ (σ i))) fun k hk => ?_).trans_eq ?_))
    · exact abs_mul_le_mul_of_abs_le ((hΦ'b k hk i σ _).trans (le_abs_self _))
        (hS'b r hr k hk ω (σ i))
    · rw [nsmul_eq_mul]
      ring
  have h := hasDerivAt_integral_integral_pi_tilted_moving_of_dominated (P := P) (μ := μ) hs hE hE'
    hEb hb hE'b hEd (Ψ := fun r ω σ => Φ σ fun i => S r ω (σ i))
    (Ψ' := fun r ω σ => ∑ i, ∑ k ∈ J, Φ' k i σ (fun i => S r ω (σ i)) * S' r ω (σ i) k)
    (fun r hr => hΦ.comp (hSm r hr))
    (fun r hr => measurable_sum _ fun i _ => measurable_sum _ fun k hk =>
      ((hΦ' k hk i).comp (hSm r hr)).mul ((hS' r hr k hk).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
    (fun r _ ω σ => hΦb _ _)
    (integrable_sum_comp_eval fun _ => (hb₁.const_mul |C'|).const_mul (#J : ℝ)) hterm
    (fun ω σ r hr => by
      refine ((hΦd σ _).comp_hasDerivAt r
        (hasDerivAt_pi.2 fun i => hSd ω (σ i) r hr)).congr_deriv ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      exact sum_congr rfl fun i _ => (sum_subset (subset_univ J) fun k _ hk => by
        rw [hS'0 r hr k hk, mul_zero]).symm) houter
  refine h.congr_deriv (integral_congr_ae (ae_of_all _ fun ω => congrArg₂ (· + ·) rfl ?_))
  have hEω : Measurable (E t ω) := (hE t ht).of_uncurry_left
  have hE'ω : Integrable (E' t ω) (μ.tilted (E t ω)) :=
    integrable_tilted_of_ae_le hEω.aemeasurable
      (ae_of_all _ fun a => (le_abs_self _).trans (hEb t ht ω a))
      ((hb.const_mul (B ω)).mono' (hE' t ht).of_uncurry_left.aestronglyMeasurable
        (ae_of_all _ (hE'b t ht ω)))
  exact integral_pi_cov_sum_eq_sum_sub_fresh (μ.tilted (E t ω))
    (fun σ => Φ σ fun i => S t ω (σ i))
    ((hΦ.comp (hSm t ht)).comp measurable_prodMk_left).aestronglyMeasurable (fun _ => hΦb _ _)
    (E' t ω) hE'ω

/-- **Splitting the derivative into single fields.** For integrable one-replica speeds `d k` of the
fields `k ∈ J`, bounded measurable partials `F' k i` of the observable and `v k` of the energy, the
sum of `⟨∑_i ∑_k F'_{k,i} d_k(σ_i)⟩` and of the replica difference of `∑_k v_k d_k` is the sum over
`k ∈ J` of the same expressions for the single field `k`. -/
theorem integral_sum_mul_add_replicaDiff_sum (ν : Measure α) [IsZeroOrProbabilityMeasure ν]
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) (J : Finset K)
    {F' : K → R → (R → α) → ℝ} (hF' : ∀ k ∈ J, ∀ i, Measurable (F' k i)) {C' : ℝ}
    (hF'b : ∀ k ∈ J, ∀ i σ, |F' k i σ| ≤ C') {v d : K → α → ℝ} (hv : ∀ k ∈ J, Measurable (v k))
    {D : ℝ} (hvb : ∀ k ∈ J, ∀ a, |v k a| ≤ D) (hd : ∀ k ∈ J, Integrable (d k) ν) :
    (∫ σ, ∑ i, ∑ k ∈ J, F' k i σ * d k (σ i) ∂(Measure.pi fun _ : R => ν)) +
        replicaDiff ν F (fun a => ∑ k ∈ J, v k a * d k a) =
      ∑ k ∈ J, ((∫ σ, ∑ i, F' k i σ * d k (σ i) ∂(Measure.pi fun _ : R => ν)) +
        replicaDiff ν F fun a => v k a * d k a) := by
  rw [replicaDiff_finset_sum ν F hF.aestronglyMeasurable hFb J (fun k a => v k a * d k a)
      fun k hk => (hd k hk).bdd_mul (hv k hk).aestronglyMeasurable (ae_of_all _ (hvb k hk)),
    sum_add_distrib, ← integral_finsetSum _ fun k hk => integrable_finsetSum _ fun i _ =>
      (integrable_comp_eval (i := i) (hd k hk)).bdd_mul (hF' k hk i).aestronglyMeasurable
        (ae_of_all _ (hF'b k hk i))]
  exact congrArg₂ (· + ·) (integral_congr_ae (ae_of_all _ fun σ => sum_comm)) rfl

/-- **The cross-replica terms of a field-independent observable, summed over the fields.** For a
bounded measurable observable `F` of the replicas, bounded measurable speeds `v k` of the fields
`k ∈ J` and a bounded symmetric kernel `U`, the sum over `k ∈ J` of the expected cross-replica terms
with the kernel `c U` is `2 c` times the expected pair average of `U · ∑_k v_k ⊗ v_k`. -/
theorem sum_integral_fieldCrossTerm_zero_partials_eq [LinearOrder R] {μ : Measure α}
    [IsFiniteMeasure μ] {P : Measure Ω} [IsFiniteMeasure P] {E : Ω → α → ℝ}
    (hE : Measurable (uncurry E))
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) (J : Finset K)
    {v : K → Ω → α → ℝ} (hv : ∀ k ∈ J, Measurable (uncurry (v k))) {D : ℝ}
    (hvb : ∀ k ∈ J, ∀ ω a, |v k ω a| ≤ D) {U : α → α → ℝ} (hU : Measurable (uncurry U)) {L : ℝ}
    (hUb : ∀ a b, |U a b| ≤ L) (hsymm : ∀ a b, U a b = U b a) (c : ℝ) :
    ∑ k ∈ J, ∫ ω, fieldCrossTerm (μ.tilted (E ω)) F (fun _ _ => 0) (fun _ _ _ => 0) (v k ω)
        (fun a b => c * U a b) ∂P =
      2 * c * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F
        (fun a b => U a b * ∑ k ∈ J, v k ω a * v k ω b) ∂P := by
  have hvm (k : K) (hk : k ∈ J) (ω : Ω) : Measurable (v k ω) := (hv k hk).of_uncurry_left
  have hWb (k : K) (hk : k ∈ J) (ω : Ω) (a b : α) :
      |U a b * (v k ω a * v k ω b)| ≤ L * (D * D) :=
    abs_mul_le_mul_of_abs_le (hUb a b) (abs_mul_le_mul_of_abs_le (hvb k hk ω a) (hvb k hk ω b))
  have hWm (k : K) (hk : k ∈ J) : Measurable fun p : Ω × (α × α) =>
      U p.2.1 p.2.2 * (v k p.1 p.2.1 * v k p.1 p.2.2) :=
    (hU.comp measurable_snd).mul
      (((hv k hk).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((hv k hk).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hone (k : K) (hk : k ∈ J) (ω : Ω) :
      fieldCrossTerm (μ.tilted (E ω)) F (fun _ _ => 0) (fun _ _ _ => 0) (v k ω)
        (fun a b => c * U a b) =
      2 * c * replicaPairAverage (μ.tilted (E ω)) F fun a b => U a b * (v k ω a * v k ω b) := by
    rcases eq_zero_or_isProbabilityMeasure (μ.tilted (E ω)) with h0 | _
    · have : Nonempty (Option (Option R)) := ⟨none⟩
      simp only [fieldCrossTerm, replicaPairAverage_eq, h0, pi_const_zero_eq_zero,
        integral_zero_measure, mul_zero]
    rw [fieldCrossTerm_zero_partials_eq_two_mul_replicaPairAverage _ hF hFb (hvm k hk ω)
      (hvb k hk ω) (U := fun a b => c * U a b) (hU.const_mul c) (K := |c| * L)
      (fun a b => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hUb a b) (abs_nonneg c)))
      fun a b => by rw [hsymm], mul_assoc,
      ← replicaPairAverage_const_mul _ F c fun a b => U a b * (v k ω a * v k ω b)]
    exact congrArg (fun W => 2 * replicaPairAverage _ F W)
      (funext fun a => funext fun b => by ring)
  rw [sum_congr rfl fun k hk => (integral_congr_ae (ae_of_all _ (hone k hk))).trans
    (integral_const_mul _ _), ← Finset.mul_sum, ← integral_finsetSum _ fun k hk =>
      integrable_replicaPairAverage_tilted_of_bound hE (hWm k hk) (hWb k hk) hF hFb]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun ω => ?_))
  dsimp only
  rw [← replicaPairAverage_finset_sum _ hF hFb J
    (U := fun k a b => U a b * (v k ω a * v k ω b))
    (fun k hk => (hWm k hk).comp (measurable_prodMk_left (x := ω))) fun k hk => hWb k hk ω]
  simp only [Finset.mul_sum]

end MeasureTheory

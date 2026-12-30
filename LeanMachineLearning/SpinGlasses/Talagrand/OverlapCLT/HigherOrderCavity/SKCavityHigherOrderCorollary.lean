/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderPair
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKTBasisAlgebra
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# Higher-order rectangular and third-replica expansions

Talagrand's Corollary 1.10.3, Eqs. (1.301)-(1.302). Lemma 1.10.2 writes the average of
`f⁻ (ε_x ε_y - q)` as a signed sum over the three families of replica pairs. This sum is evaluated
by `sk_cavity_coincidence_sum`: it is a multiple of the pair `(x, y)`, a multiple of the rows of `x`
and of `y`, and a term that does not depend on the pair
(`sk_cavity_pair_lincomb_expansion_rows_uniform`). For a combination of pairs with total weight zero
the last term disappears (`sk_cavity_contrast_expansion_uniform`). Both equations of the corollary
are the cases of two particular combinations. The replicas are indexed by any finite type, and `f⁻`
is a product of finite linear combinations of truncated centered overlaps. Constants precede `N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Lemma 1.10.2 with the sum over the replica pairs evaluated.** For `x ≠ y` the average of
`f⁻ (ε_x ε_y - q)` is `β²` times
`(1 - 2q + q̂) J(x, y) + (q - q̂) (row x + row y) + (q̂ - q²) S`, up to `O(k + 2)`. Here
`J(u, v) = ν(f⁻ (R⁻_{uv} - q))`, with two extra replicas, `row r` is the sum of `J(r, l)` over the
other replicas `l` minus the number of replicas times `J(r, ·)` at an extra replica, and `S` is the
signed sum of `J` alone, which does not depend on `x` and `y`. -/
theorem sk_cavity_pair_lincomb_expansion_rows_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {Q κ : Type*} [Fintype Q] [Fintype κ] {x y : Q} (hxy : x ≠ y)
    {ι : κ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, ι j → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh →
      ∀ (N : ℕ) (a b : ∀ j, ι j → Q), (∀ j i, a j i ≠ b j i) →
      ∀ F : (Q → Fin N → ℤˣ) → ℝ, (∀ ρ, F ρ = ∏ j : κ, ∑ i : ι j,
        c j i * ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (a j i) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (b j i) v : ℝ)) - q)) →
      ∀ J : Option (Option Q) → Option (Option Q) → ℝ, (∀ u v, J u v =
        ∫ g, ∫ σ : Option (Option Q) → Fin (N + 1) → ℤˣ,
        F (fun r i => σ (some (some r)) i.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ v i.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option Q) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |(∫ g, ∫ σ : Q → Fin (N + 1) → ℤˣ, F (fun r i => σ r i.castSucc) *
          ((σ x (Fin.last N) : ℝ) * (σ y (Fin.last N) : ℝ) - q)
        ∂(Measure.pi fun _ : Q => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      β ^ 2 * ((1 - 2 * q + qh) * J (some (some x)) (some (some y)) +
        (q - qh) * (∑ l, (J (some (some x)) (some (some l)) + J (some (some y)) (some (some l))) -
          (J (some (some x)) (some (some x)) + J (some (some y)) (some (some y))) -
          Fintype.card Q * (J (some (some x)) (some none) + J (some (some y)) (some none))) +
        (qh - q ^ 2) *
          ((∑ r, ∑ s, J (some (some r)) (some (some s)) -
              ∑ r, J (some (some r)) (some (some r))) / 2 -
            Fintype.card Q * ∑ r, J (some (some r)) (some none) +
            Fintype.card Q * (Fintype.card Q + 1) / 2 * J (some none) none))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card κ + 2 : ℕ) : ℝ) / 2) := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let ee : Option (Option Q) ≃ Option (Option (Fin (Fintype.card Q))) := e.optionCongr.optionCongr
  obtain ⟨C, hC0, hC⟩ := sk_cavity_pair_lincomb_expansion_uniform hΘ (Fintype.card Q)
    (e.injective.ne hxy) c
  refine ⟨C, hC0, fun β h q qh hx hqh N a b hab F hF J hJ => ?_⟩
  have ht := hC β h q qh hx hqh N (fun k i => e (a k i)) (fun k i => e (b k i))
    (fun k i => e.injective.ne (hab k i)) (fun ρ => F fun r => ρ (e r)) fun ρ => hF _
  have hJe (u v : Option (Option (Fin (Fintype.card Q)))) : J (ee.symm u) (ee.symm v) = _ :=
    (hJ _ _).trans (integral_congr_ae (ae_of_all _ fun g => integral_pi_comp_equiv ee _))
  have hsym (u v : Option (Option Q)) : J u v = J v u := by simp only [hJ, dotProduct_comm]
  have hsum := sk_cavity_coincidence_sum (skCavityBCoef β q qh) (e.injective.ne hxy)
    (fun u v => J (ee.symm u) (ee.symm v)) fun r s => hsym _ _
  rw [sk_cavity_replica_pair_sum_eq (fun u v => J (ee.symm u) (ee.symm v)) fun r s => hsym _ _]
    at hsum
  have hrow (u : Option (Option Q)) := e.symm.sum_comp fun l => J u (some (some l))
  refine (congrArg abs (congrArg₂ _ ((integral_congr_ae (ae_of_all _ fun g =>
    integral_pi_comp_equiv e _)).trans ?_)
    (Eq.trans ?_ (hsum.symm.trans ?_)))).trans_le ht
  · rfl
  · have h₂ (r : Fin (Fintype.card Q)) : ee.symm (some (some r)) = some (some (e.symm r)) := rfl
    have h₁ : ee.symm (some none) = some none := rfl
    have h₀ : ee.symm none = none := rfl
    simp only [h₂, h₁, h₀, Equiv.symm_apply_apply, hrow,
      e.symm.sum_comp fun l => J (some (some l)) (some (some l)),
      e.symm.sum_comp fun l => J (some (some l)) (some none),
      e.symm.sum_comp fun l => ∑ s, J (some (some l)) (some (some s)),
      skCavityBCoef_def, skCavityBUnscaled_def, sum_add_distrib]
    simp
    ring
  · refine sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) rfl ((hJe _ _).trans ?_))
    simp only [Equiv.apply_symm_apply]
    rfl

/-- Weights with sum zero remove a common term `S` from a family of approximations. -/
private theorem abs_contrast_sub_le {M : Type*} [Fintype M] {w : M → ℝ} (hw : ∑ m, w m = 0)
    {A B D C : M → ℝ} {r s t d S K : ℝ}
    (h : ∀ m, |A m - r * (s * B m + t * D m + d * S)| ≤ C m / K) :
    |∑ m, w m * A m - r * (s * ∑ m, w m * B m + t * ∑ m, w m * D m)| ≤ (∑ m, |w m| * C m) / K := by
  have hS : ∑ m, w m * (r * (d * S)) = 0 := by rw [← sum_mul, hw, zero_mul]
  have he : ∑ m, w m * A m - r * (s * ∑ m, w m * B m + t * ∑ m, w m * D m) =
      ∑ m, w m * (A m - r * (s * B m + t * D m + d * S)) := by
    rw [← sub_zero (_ - _), ← hS]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [he, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h m) (abs_nonneg _)

section Contrast

variable {Ω₀ Q M α : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] [Fintype Q]
  [Fintype M] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (E : Ω₀ → α → ℝ)
  (hE : ∀ a, AEMeasurable (fun η => E η a) P₀) {w : M → ℝ} (hw : ∑ m, w m = 0)

include hE hw

/-- A combination with total weight zero may be centered inside a disorder-averaged Gibbs
average. -/
theorem integral_gibbs_mul_contrast (H : (Q → α) → ℝ) (t : M → (Q → α) → ℝ) (q : ℝ) :
    ∫ η, ∫ σ, H σ * ∑ m, w m * t m σ ∂(Measure.pi fun _ : Q => Measure.count.tilted (E η)) ∂P₀ =
      ∑ m, w m * ∫ η, ∫ σ, H σ * (t m σ - q)
        ∂(Measure.pi fun _ : Q => Measure.count.tilted (E η)) ∂P₀ := by
  rw [← integral_gibbs_finset_sum P₀ E hE]
  refine integral_congr_ae (ae_of_all _ fun η => integral_congr_ae (ae_of_all _ fun σ => ?_))
  have h : ∑ m, w m * (H σ * q) = 0 := by rw [← sum_mul, hw, zero_mul]
  dsimp only
  rw [← sub_zero (H σ * _), ← h, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

variable [Nonempty α]

/-- A combination with total weight zero of functions `K` of two replicas, averaged against a
function `H` of the replicas, in terms of averages with two additional replicas. -/
theorem integral_gibbs_mul_contrast_eq_extra (x y : M → Q) (H : (Q → α) → ℝ) (K : α → α → ℝ)
    (q : ℝ) :
    ∫ η, ∫ σ, H σ * ∑ m, w m * K (σ (x m)) (σ (y m))
        ∂(Measure.pi fun _ : Q => Measure.count.tilted (E η)) ∂P₀ =
      ∑ m, w m * ∫ η, ∫ τ : Option (Option Q) → α, H (fun r => τ (some (some r))) *
        (K (τ (some (some (x m)))) (τ (some (some (y m)))) - q)
        ∂(Measure.pi fun _ : Option (Option Q) => Measure.count.tilted (E η)) ∂P₀ := by
  rw [integral_gibbs_mul_contrast P₀ E hE hw H (fun m σ => K (σ (x m)) (σ (y m))) q]
  refine sum_congr rfl fun m _ => congrArg₂ (· * ·) rfl
    (integral_congr_ae (ae_of_all _ fun η => ?_))
  exact (integral_pi_comp_injective _ ((Option.some_injective _).comp (Option.some_injective _))
    (fun σ : Q → α => H σ * (K (σ (x m)) (σ (y m)) - q))
    (measurable_of_finite _).aestronglyMeasurable).symm

end Contrast

/-- **Lemma 1.10.2 for a combination of pairs with total weight zero.** The term of
`sk_cavity_pair_lincomb_expansion_rows_uniform` that does not depend on the pair cancels, and so
does the centering `q`. -/
theorem sk_cavity_contrast_expansion_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {Q κ M : Type*} [Fintype Q] [Fintype κ] [Fintype M] {w : M → ℝ} (hw : ∑ m, w m = 0)
    {x y : M → Q} (hxy : ∀ m, x m ≠ y m) {ι : κ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, ι j → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh →
      ∀ (N : ℕ) (a b : ∀ j, ι j → Q), (∀ j i, a j i ≠ b j i) →
      ∀ F : (Q → Fin N → ℤˣ) → ℝ, (∀ ρ, F ρ = ∏ j : κ, ∑ i : ι j,
        c j i * ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (a j i) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (b j i) v : ℝ)) - q)) →
      ∀ ν : ((Q → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : Q => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ J : Option (Option Q) → Option (Option Q) → ℝ, (∀ u v, J u v =
        ∫ g, ∫ σ : Option (Option Q) → Fin (N + 1) → ℤˣ,
        F (fun r i => σ (some (some r)) i.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ v i.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option Q) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |ν (fun σ => F (fun r i => σ r i.castSucc) *
        ∑ m, w m * ((σ (x m) (Fin.last N) : ℝ) * (σ (y m) (Fin.last N) : ℝ))) -
      β ^ 2 * ((1 - 2 * q + qh) * ν (fun σ => F (fun r i => σ r i.castSucc) *
          ∑ m, w m * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (x m) i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ (y m) i.castSucc : ℝ)))) +
        (q - qh) * ∑ m, w m *
          (∑ l, (J (some (some (x m))) (some (some l)) + J (some (some (y m))) (some (some l))) -
            (J (some (some (x m))) (some (some (x m))) +
              J (some (some (y m))) (some (some (y m)))) -
            Fintype.card Q *
              (J (some (some (x m))) (some none) + J (some (some (y m))) (some none))))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card κ + 2 : ℕ) : ℝ) / 2) := by
  choose C hC0 hC using fun m => sk_cavity_pair_lincomb_expansion_rows_uniform hΘ (hxy m) c
  refine ⟨∑ m, |w m| * C m + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun m _ =>
    mul_nonneg (abs_nonneg _) (hC0 m).le) one_pos,
    fun β h q qh hx hqh N a b hab F hF ν hν J hJ => ?_⟩
  have hE := fun s => (measurable_sk_energy_disorder N β h s).aemeasurable
    (μ := Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have h₁ := (hν _).trans (integral_gibbs_mul_contrast _ _ hE hw
    (fun σ => F fun r i => σ r i.castSucc)
    (fun m σ => (σ (x m) (Fin.last N) : ℝ) * (σ (y m) (Fin.last N) : ℝ)) q)
  have h₂ := (hν _).trans ((integral_gibbs_mul_contrast_eq_extra _ _ hE hw x y
    (fun σ => F fun r i => σ r i.castSucc) (fun s s' => (N + 1 : ℝ)⁻¹ *
      ((fun i : Fin N => (s i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (s' i.castSucc : ℝ))) q).trans
    (sum_congr rfl fun m _ => congrArg (w m * ·) (hJ _ _).symm))
  rw [h₁, h₂]
  exact (abs_contrast_sub_le hw fun m => hC m β h q qh hx hqh N a b hab F hF J hJ).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- **Corollary 1.10.3, Eq. (1.301).** For a product `f⁻` of `k` truncated factors, the average of
`f⁻ (ε_{i₁} - ε_{i₂}) (ε_{j₁} - ε_{j₂})` is `β² (1 - 2q + q̂)` times the average of `f⁻` times the
same rectangular combination of the truncated overlaps, up to `O(k + 2)`. -/
theorem sk_cavity_rect_lincomb_expansion_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {Q κ : Type*} [Fintype Q] [Fintype κ] {i₁ i₂ j₁ j₂ : Q}
    (h13 : i₁ ≠ j₁) (h14 : i₁ ≠ j₂) (h23 : i₂ ≠ j₁) (h24 : i₂ ≠ j₂)
    {ι : κ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, ι j → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh →
      ∀ (N : ℕ) (a b : ∀ j, ι j → Q), (∀ j i, a j i ≠ b j i) →
      ∀ F : (Q → Fin N → ℤˣ) → ℝ, (∀ ρ, F ρ = ∏ j : κ, ∑ i : ι j,
        c j i * ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (a j i) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (b j i) v : ℝ)) - q)) →
      ∀ ν : ((Q → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : Q => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |ν (fun σ => F (fun r i => σ r i.castSucc) *
        (((σ i₁ (Fin.last N) : ℝ) - (σ i₂ (Fin.last N) : ℝ)) *
          ((σ j₁ (Fin.last N) : ℝ) - (σ j₂ (Fin.last N) : ℝ)))) -
      β ^ 2 * (1 - 2 * q + qh) * ν (fun σ => F (fun r i => σ r i.castSucc) *
        ((N + 1 : ℝ)⁻¹ * ∑ i : Fin N, ((σ i₁ i.castSucc : ℝ) - (σ i₂ i.castSucc : ℝ)) *
          ((σ j₁ i.castSucc : ℝ) - (σ j₂ i.castSucc : ℝ))))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card κ + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_cavity_contrast_expansion_uniform hΘ (M := Bool × Bool)
    (w := fun m => (if m.1 then 1 else -1) * if m.2 then 1 else -1)
    (by simp [Fintype.sum_prod_type]) (x := fun m => if m.1 then i₁ else i₂)
    (y := fun m => if m.2 then j₁ else j₂) (fun m => by split_ifs <;> assumption) c
  refine ⟨C, hC0, fun β h q qh hx hqh N a b hab F hF ν hν => ?_⟩
  refine (congrArg abs (congrArg₂ _ (congrArg ν (funext fun σ => ?_)) ?_)).trans_le
    (hC β h q qh hx hqh N a b hab F hF ν hν _ fun _ _ => rfl)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring
  · refine (mul_assoc _ _ _).trans (congrArg₂ (· * ·) rfl ((add_zero _).symm.trans
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (congrArg ν (funext fun σ =>
        congrArg₂ (· * ·) rfl ?_))) ?_)))
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
        dotProduct, sub_mul, mul_sub, sum_sub_distrib]
      ring
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
        sum_add_distrib]
      ring

/-- **Corollary 1.10.3, Eq. (1.302).** Suppose that `f⁻` does not depend on the replica `r`. The
average of `f⁻ (ε_{i₁} - ε_{i₂}) ε_r` is `β² (1 - 4q + 3q̂)` times the average of
`f⁻ (R⁻_{i₁ r} - R⁻_{i₂ r})` plus `β² (q - q̂)` times a sum over the other replicas `l` of
`J(i₁, l) - J(i₂, l) - (J(i₁, ·) - J(i₂, ·))`, where the dot is an extra replica and
`J(u, v) = ν(f⁻ (R⁻_{uv} - q))`. The error is `O(k + 2)`. -/
theorem sk_cavity_sub_third_lincomb_expansion_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {Q κ : Type*} [Fintype Q] [DecidableEq Q] [Fintype κ]
    {i₁ i₂ r : Q} (h12 : i₁ ≠ i₂) (h1r : i₁ ≠ r) (h2r : i₂ ≠ r)
    {ι : κ → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, ι j → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh →
      ∀ (N : ℕ) (a b : ∀ j, ι j → Q), (∀ j i, a j i ≠ b j i) →
      ∀ F : (Q → Fin N → ℤˣ) → ℝ, (∀ ρ, F ρ = ∏ j : κ, ∑ i : ι j,
        c j i * ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (a j i) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (b j i) v : ℝ)) - q)) →
      (∀ ρ z, F (Function.update ρ r z) = F ρ) →
      ∀ ν : ((Q → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : Q => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ J : Option (Option Q) → Option (Option Q) → ℝ, (∀ u v, J u v =
        ∫ g, ∫ σ : Option (Option Q) → Fin (N + 1) → ℤˣ,
        F (fun r i => σ (some (some r)) i.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ v i.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option Q) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |ν (fun σ => F (fun l i => σ l i.castSucc) *
        (((σ i₁ (Fin.last N) : ℝ) - (σ i₂ (Fin.last N) : ℝ)) * (σ r (Fin.last N) : ℝ))) -
      (β ^ 2 * (1 - 4 * q + 3 * qh) * ν (fun σ => F (fun l i => σ l i.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ∑ i : Fin N, ((σ i₁ i.castSucc : ℝ) - (σ i₂ i.castSucc : ℝ)) *
            (σ r i.castSucc : ℝ))) +
      β ^ 2 * (q - qh) *
        ∑ l ∈ univ.filter (fun l => l ≠ i₁ ∧ l ≠ i₂ ∧ l ≠ r),
          (J (some (some i₁)) (some (some l)) - J (some (some i₂)) (some (some l)) -
            (J (some (some i₁)) (some none) - J (some (some i₂)) (some none))))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card κ + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_cavity_contrast_expansion_uniform hΘ (M := Bool)
    (w := fun m => if m then 1 else -1) (by simp) (x := fun m => if m then i₁ else i₂)
    (y := fun _ => r) (fun m => by split_ifs <;> assumption) c
  refine ⟨C, hC0, fun β h q qh hx hqh N a b hab F hFe hF ν hν J hJ => ?_⟩
  have hsym (u v : Option (Option Q)) : J u v = J v u := by simp only [hJ, dotProduct_comm]
  have hFu (σ : Q → Fin (N + 1) → ℤˣ) (z : Fin (N + 1) → ℤˣ) :
      F (fun l i => Function.update σ r z l i.castSucc) = F (fun l i => σ l i.castSucc) :=
    (congrArg F (Function.comp_update (fun s : Fin (N + 1) → ℤˣ => fun i : Fin N => s i.castSucc)
      σ r z)).trans (hF _ _)
  have hswap (i : Q) (hir : i ≠ r) :
      J (some (some i)) (some (some r)) = J (some (some i)) (some none) :=
    (hJ _ _).trans <| (integral_congr_ae <| ae_of_all _ fun g =>
      integral_pi_replace_replica _
      (e := fun l : Q => some (some l)) (fun l l' h => Option.some.inj (Option.some.inj h))
      (x₀ := some none) (fun l => by simp) hir
      (fun σ : Q → Fin (N + 1) → ℤˣ => F (fun l i => σ l i.castSucc)) hFu
      (fun x y => (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (x i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (y i.castSucc : ℝ)) - q)
      (measurable_of_finite _).aestronglyMeasurable).trans (hJ _ _).symm
  have hE := fun s => (measurable_sk_energy_disorder N β h s).aemeasurable
    (μ := Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have hJr : ν (fun σ => F (fun l i => σ l i.castSucc) * _) =
      ∑ m : Bool, (if m then 1 else -1) * J (some (some (if m then i₁ else i₂))) (some (some r)) :=
    (hν _).trans <| (integral_gibbs_mul_contrast_eq_extra _ _ hE
      (w := fun m : Bool => if m then 1 else -1) (by simp) (fun m => if m then i₁ else i₂)
      (fun _ => r) (fun σ => F fun r i => σ r i.castSucc) (fun s s' => (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (s i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (s' i.castSucc : ℝ))) q).trans
      (sum_congr rfl fun _ _ => congrArg _ (hJ _ _).symm)
  have hR : ν (fun σ => F (fun l i => σ l i.castSucc) * ((N + 1 : ℝ)⁻¹ * ∑ i : Fin N,
      ((σ i₁ i.castSucc : ℝ) - (σ i₂ i.castSucc : ℝ)) * (σ r i.castSucc : ℝ))) =
      J (some (some i₁)) (some (some r)) - J (some (some i₂)) (some (some r)) := by
    refine (congrArg ν (funext fun σ => congrArg₂ (· * ·) rfl ?_)).trans (hJr.trans ?_)
    · simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, dotProduct, sub_mul,
        sum_sub_distrib]
      ring
    · simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      ring
  have h₁ := sum_eq_three_add_sum_filter h12 h1r h2r fun l => J (some (some i₁)) (some (some l))
  have h₂ := sum_eq_three_add_sum_filter h12 h1r h2r fun l => J (some (some i₂)) (some (some l))
  refine (congrArg abs (congrArg₂ _ (congrArg ν (funext fun σ => ?_)) ?_)).trans_le
    (hC β h q qh hx hqh N a b hab F hFe ν hν J hJ)
  · simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring
  · rw [hR]
    refine Eq.trans ?_ (congrArg (fun z => β ^ 2 * ((1 - 2 * q + qh) * z + _)) hJr.symm)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib, h₁, h₂,
      sum_sub_distrib, sum_const, hsym (some (some i₂)) (some (some i₁)), hswap i₁ h1r,
      hswap i₂ h2r, ← card_filter_ne_three h12 h1r h2r]
    push_cast
    ring

end SpinGlasses

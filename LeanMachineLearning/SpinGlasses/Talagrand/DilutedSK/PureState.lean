/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Cavity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSwap
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The diluted SK model: the pure-state lemmas of Section 6.2

The proof of Theorem 6.2.2 removes a set `A` of sites (the book takes `A = {N}`) and works with the
cavity average `Av (f ℰ)(ρ) = ∫ f(ρ, τ) ℰ(ρ, τ) dτ` over the spins `τ` of `A`, as in
`integral_mul_exp_dilutedEnergy_eq_cavity`. Swapping two replicas at sites outside `A` acts on `ρ`
only; swapping them at every site of `A` acts on `τ` only and preserves its law.

## Main declarations

* `SpinGlasses.integral_piecewise_swap_eq_neg`: the measure-theoretic core of Lemma 6.2.4.
* `SpinGlasses.integral_mul_exp_dilutedEnergy_piecewise_swap_eq_neg`: Lemma 6.2.4 (6.28).
* `SpinGlasses.abs_integral_mul_exp_dilutedEnergy_piecewise_swap_sub_le`: Lemma 6.2.5 (6.34), for
  any number of replicas.

Both lemmas hold for an arbitrary energy `dilutedEnergy p θ r t`; in Section 6.2 they are applied to
the cavity energy, with the counts `if Disjoint I A then 0 else r I`. The decomposition
(6.31)–(6.33) is `eq_sum_piecewise_swap_sub_div_two` and `piecewise_swap_filter_sub_update`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2,
  Lemmas 6.2.4 and 6.2.5.
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

variable {ι κ X T E : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The energy is measurable when each random function `θ t` is. -/
theorem measurable_dilutedEnergy (p : ℕ) {θ : T → (Fin p → X) → ℝ} (hθ : ∀ t, Measurable (θ t))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) :
    Measurable (dilutedEnergy p θ r t) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    (hθ _).comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

omit [DecidableEq κ] in
/-- The replica Boltzmann factor `exp (∑_ℓ -H(σ^ℓ))` is measurable. -/
theorem measurable_exp_sum_dilutedEnergy (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθ : ∀ t, Measurable (θ t))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) :
    Measurable fun σ : ι → κ → X => exp (∑ l, dilutedEnergy p θ r t fun i => σ i l) :=
  measurable_exp.comp (Finset.measurable_sum _ fun l _ => (measurable_dilutedEnergy p hθ r t).comp
    (measurable_pi_iff.2 fun i => (measurable_pi_apply l).comp (measurable_pi_apply i)))

omit [Fintype ι] [Fintype κ] in
/-- Swapping replicas at sites outside `A` before gluing the spins of `A`. -/
theorem piEquivPiSubtypeProd_symm_piecewise_swap_fst (A : Finset ι) (J : Finset {j // j ∉ A})
    (a b : κ) (ρ : {j // j ∉ A} → κ → X) (τ : {j // ¬ j ∉ A} → κ → X) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
        (J.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ) =
      (J.map (Function.Embedding.subtype _)).piecewise
        (fun i => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
          (ρ, τ) i ∘ Equiv.swap a b)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ)) := by
  funext i
  by_cases hi : i ∉ A
  · by_cases hJ : (⟨i, hi⟩ : {j // j ∉ A}) ∈ J
    · have hJ' : i ∈ J.map (Function.Embedding.subtype _) := mem_map.2 ⟨_, hJ, rfl⟩
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi,
        Finset.piecewise_eq_of_mem _ _ _ hJ, Finset.piecewise_eq_of_mem _ _ _ hJ']
    · have hJ' : i ∉ J.map (Function.Embedding.subtype _) := by
        simp only [mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
        rintro x hx rfl; exact hJ hx
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi,
        Finset.piecewise_eq_of_notMem _ _ _ hJ, Finset.piecewise_eq_of_notMem _ _ _ hJ']
  · have hJ' : i ∉ J.map (Function.Embedding.subtype _) := by
      simp only [mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      rintro x - rfl; exact hi x.2
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, not_not.1 hi]

omit [Fintype ι] [Fintype κ] in
/-- Swapping replicas at all the sites of `A` before gluing them to the other spins. -/
theorem piEquivPiSubtypeProd_symm_swap_snd (A : Finset ι) (a b : κ)
    (ρ : {j // j ∉ A} → κ → X) (τ : {j // ¬ j ∉ A} → κ → X) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
        (ρ, fun i => τ i ∘ Equiv.swap a b) =
      A.piecewise
        (fun i => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
          (ρ, τ) i ∘ Equiv.swap a b)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ)) := by
  funext i
  by_cases hi : i ∈ A
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]

/-- **Lemma 6.2.4, abstract form.** If swapping two replicas at the sites `J` outside `A` changes
`G` into minus `G` with the replicas swapped at the sites of `A`, then the cavity average of `G`
changes sign when the replicas are swapped at `J`. -/
theorem integral_piecewise_swap_eq_neg (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η]
    (J : Finset {j // j ∉ A}) (a b : κ) {G : (ι → κ → X) → E}
    (hG : ∀ σ, G ((J.map (Function.Embedding.subtype _)).piecewise
      (fun i => σ i ∘ Equiv.swap a b) σ) = -G (A.piecewise (fun i => σ i ∘ Equiv.swap a b) σ))
    (ρ : {j // j ∉ A} → κ → X) :
    ∫ τ, G ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
        (J.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η) =
      -∫ τ, G ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η) := by
  simp_rw [piEquivPiSubtypeProd_symm_piecewise_swap_fst, hG, ← piEquivPiSubtypeProd_symm_swap_snd,
    integral_neg]
  congr 1
  have hmp := measurePreserving_pi_pi_comp_perm (fun _ : {j // ¬ j ∉ A} => η) (Equiv.swap a b)
  let e : ({j // ¬ j ∉ A} → κ → X) ≃ᵐ ({j // ¬ j ∉ A} → κ → X) :=
    { toEquiv := Function.Involutive.toPerm (fun (g : {j // ¬ j ∉ A} → κ → X) k l =>
          g k (Equiv.swap a b l)) fun g => by funext k l; simp
      measurable_toFun := hmp.measurable
      measurable_invFun := hmp.measurable }
  exact hmp.integral_comp' (f := e)
    (fun τ => G ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ)))

/-- **Lemma 6.2.4** (Talagrand (6.28)). Let `f'` change sign when two replicas are swapped at the
sites of `A`, and be unchanged when they are swapped at the sites `J` outside `A`. If every clause
that carries a term of the energy lies inside `J ∪ A`, then the cavity average of `ℰ • f'` changes
sign when the two replicas are swapped at `J`. For the cavity energy of Section 6.2 the counts are
`if Disjoint I A then 0 else r I`. The function `f'` takes values in a real normed space (`ℝ` for
the book): the vector-valued case is needed for Theorem 6.6.3. -/
theorem integral_mul_exp_dilutedEnergy_piecewise_swap_eq_neg (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η] (J : Finset {j // j ∉ A}) (a b : κ)
    {f' : (ι → κ → X) → E}
    (hJ : ∀ σ, f' ((J.map (Function.Embedding.subtype _)).piecewise
      (fun i => σ i ∘ Equiv.swap a b) σ) = f' σ)
    (hA : ∀ σ, f' (A.piecewise (fun i => σ i ∘ Equiv.swap a b) σ) = -f' σ)
    (hact : ∀ I, r I ≠ 0 → I.1 ⊆ J.map (Function.Embedding.subtype _) ∪ A)
    (ρ : {j // j ∉ A} → κ → X) :
    ∫ τ, exp (∑ l, dilutedEnergy p θ r t fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            (J.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ) i l) •
        f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
          (J.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η) =
      -∫ τ, exp (∑ l, dilutedEnergy p θ r t fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ) i l) •
        f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η) := by
  refine integral_piecewise_swap_eq_neg A η J a b (G := fun σ =>
    exp (∑ l, dilutedEnergy p θ r t fun i => σ i l) • f' σ) (fun σ => ?_) ρ
  have hdisj : Disjoint (J.map (Function.Embedding.subtype _)) A := by
    refine disjoint_left.2 fun i hi hiA => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.1 hi
    exact x.2 hiA
  rw [hJ, ← piecewise_swap_union hdisj, sum_dilutedEnergy_piecewise_swap p θ r t hact, hA,
    smul_neg, neg_neg]

omit [DecidableEq κ] [MeasurableSpace X] in
/-- The replica Boltzmann factor is at most `exp (|κ| S)`, where `S` is the sum of the bounds of
the terms of the energy. -/
theorem exp_sum_dilutedEnergy_le (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (y : ι → κ → X) :
    exp (∑ l, dilutedEnergy p θ r t fun j => y j l) ≤
      exp (Fintype.card κ * ∑ I, ∑ k ∈ range (r I), Sθ (t I k)) :=
  exp_le_exp.2 <| (sum_le_sum fun l _ =>
    le_of_abs_le (abs_dilutedEnergy_le p θ r t hθ univ _)).trans (by simp)

omit [DecidableEq κ] in
/-- A function of the configuration of norm at most `c g`, with `g` integrable, times the replica
Boltzmann factor is integrable: the energy of a fixed disorder is bounded. -/
theorem integrable_smul_exp_sum_dilutedEnergy (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → E} {g : α → ℝ} {c : ℝ}
    {y : α → ι → κ → X} (hg : Integrable g μ) (hG : AEStronglyMeasurable G μ) (hy : Measurable y)
    (hGb : ∀ x, ‖G x‖ ≤ c * g x) :
    Integrable (fun x => exp (∑ l, dilutedEnergy p θ r t fun j => y x j l) • G x) μ := by
  set s := ∑ I, ∑ k ∈ range (r I), Sθ (t I k)
  refine (hg.const_mul (c * exp (Fintype.card κ * s))).mono'
    (((measurable_exp_sum_dilutedEnergy p hθm r t).comp hy).aestronglyMeasurable.smul hG)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  calc exp (∑ l, dilutedEnergy p θ r t fun j => y x j l) * ‖G x‖
      ≤ exp (Fintype.card κ * s) * (c * g x) := by
        exact mul_le_mul (exp_sum_dilutedEnergy_le p θ r t hθ _) (hGb x) (norm_nonneg _)
          (exp_pos _).le
    _ = _ := by ring

/-- **Lemma 6.2.5** (Talagrand (6.34)). Let `‖f'‖ ≤ Q f`, and let `f'` be unchanged when two
replicas are swapped at the sites `S` or `S ∪ {j}` outside `A`. Swapping the replicas at one more
site `j` changes the cavity average of `ℰ • f'` by at most `4 Q S_j e^{4S}` times the cavity average
of `ℰ • f`, where `S` bounds the energy and `S_j` the part coming from the clauses through `j`. The
bound does not depend on the number of replicas. The function `f'` takes values in a real normed
space (`ℝ` for the book): every step of the argument is linear in `f'`. -/
theorem abs_integral_mul_exp_dilutedEnergy_piecewise_swap_sub_le (p : ℕ)
    {θ : T → (Fin p → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X)
    [IsProbabilityMeasure η] {S : Finset {j // j ∉ A}} {j : {j // j ∉ A}} (hj : j ∉ S)
    (a b : κ) {f' : (ι → κ → X) → E} {f : (ι → κ → X) → ℝ} {Q : ℝ}
    (hf'm : StronglyMeasurable f')
    (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ)
    (hS : ∀ σ, f' ((S.map (Function.Embedding.subtype _)).piecewise
      (fun i => σ i ∘ Equiv.swap a b) σ) = f' σ)
    (hSj : ∀ σ, f' (((insert j S).map (Function.Embedding.subtype _)).piecewise
      (fun i => σ i ∘ Equiv.swap a b) σ) = f' σ)
    (ρ : {j // j ∉ A} → κ → X)
    (hf : Integrable (fun τ => f ((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ)))
      (Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η)) :
    ‖(∫ τ, exp (∑ l, dilutedEnergy p θ r t fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            (S.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ) i l) •
        f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
          (S.piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η)) -
      ∫ τ, exp (∑ l, dilutedEnergy p θ r t fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            ((insert j S).piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ) i l) •
        f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
          ((insert j S).piecewise (fun i => ρ i ∘ Equiv.swap a b) ρ, τ))
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η)‖ ≤
      4 * Q * (∑ I with j.1 ∈ I.1, ∑ k ∈ range (r I), Sθ (t I k)) *
        exp (4 * ∑ I, ∑ k ∈ range (r I), Sθ (t I k)) *
        ∫ τ, exp (∑ l, dilutedEnergy p θ r t fun i =>
            (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
              (ρ, τ) i l) •
          f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ => η) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  simp_rw [piEquivPiSubtypeProd_symm_piecewise_swap_fst, hS, hSj]
  rw [map_insert]
  set μ := Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η
  set x := fun τ : {j // ¬ j ∉ A} → κ → X =>
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ)
  have hx : Measurable x :=
    (MeasurableEquiv.piEquivPiSubtypeProd _ _).symm.measurable.comp measurable_prodMk_left
  set E : (ι → κ → X) → ℝ := fun y => exp (∑ l, dilutedEnergy p θ r t fun i => y i l)
  set s := ∑ I, ∑ k ∈ range (r I), Sθ (t I k)
  set S' := S.map (Function.Embedding.subtype (· ∉ A))
  have hf'b : ∀ y, ‖f' y‖ ≤ |Q| * |f y| := fun y => (hf' y).trans
    ((le_abs_self _).trans (abs_mul _ _).le)
  have hint : ∀ g : (ι → κ → X) → (ι → κ → X), Measurable g →
      Integrable (fun τ => E (g (x τ)) • f' (x τ)) μ := fun g hg =>
    integrable_smul_exp_sum_dilutedEnergy p hθm hθ r t (c := |Q|) hf.abs
      (hf'm.aestronglyMeasurable.comp_measurable hx) (hg.comp hx) fun τ => hf'b _
  rw [← integral_sub (hint _ (measurable_piecewise_swap _ _ _))
    (hint _ (measurable_piecewise_swap _ _ _)), ← integral_const_mul]
  have hj' : j.1 ∉ S' := by
    simp only [S', mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
    rintro y hy hyj; exact hj (Subtype.ext hyj ▸ hy)
  have hfE : Integrable (fun τ => E (x τ) • f (x τ)) μ :=
    integrable_smul_exp_sum_dilutedEnergy p hθm hθ r t (c := 1) (G := fun τ => f (x τ))
      (g := fun τ => |f (x τ)|) hf.abs hf.aestronglyMeasurable hx fun τ => by simp
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    norm_nonneg _) (hfE.const_mul _) (ae_of_all _ fun τ => ?_))
  have hQf : 0 ≤ Q * f (x τ) := (norm_nonneg _).trans (hf' _)
  simp only
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  have hΔ := abs_exp_sum_dilutedEnergy_piecewise_swap_sub_le p θ r t hθ hj' a b (x τ)
  calc |E (S'.piecewise (fun i => x τ i ∘ Equiv.swap a b) (x τ)) -
        E ((insert j.1 S').piecewise (fun i => x τ i ∘ Equiv.swap a b) (x τ))| * ‖f' (x τ)‖
      ≤ (4 * (∑ I with j.1 ∈ I.1, ∑ k ∈ range (r I), Sθ (t I k)) *
          exp (4 * s) * E (x τ)) * (Q * f (x τ)) :=
        mul_le_mul hΔ (hf' _) (norm_nonneg _) ((abs_nonneg _).trans hΔ)
    _ = _ := by ring

end SpinGlasses

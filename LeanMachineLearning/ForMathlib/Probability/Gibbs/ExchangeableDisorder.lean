/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiSnoc
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Gibbs averages with exchangeable disorder coordinates

The disorder is a pair `(y, q)`, where `y : ι → Y` has i.i.d. coordinates and `q` is independent,
and the energy is invariant under permutations of the coordinates of `y`. This is the situation of
the patterns of a perceptron, whose energy `∑ a, u(b_a(σ)) + H(q, σ)` is symmetric in the
patterns. Then expected replica averages are invariant under permuting `y`, so an observable of
`k` distinct coordinates has an expected average that does not depend on which coordinates.

## Main declarations

* `MeasureTheory.integral_integral_pi_tilted_comp_perm`: invariance under a permutation.
* `MeasureTheory.integral_integral_pi_tilted_comp_injective`: any two injective choices of
  coordinates give the same expected average.
* `MeasureTheory.sum_integral_integral_pi_tilted_eq_card_smul`,
  `MeasureTheory.sum_sum_integral_integral_pi_tilted_eq`: sums over one or two coordinates.
* `MeasureTheory.integral_integral_sum_pi_count_tilted_eq_card_mul`,
  `MeasureTheory.integral_integral_sum_sum_pi_count_tilted_eq`: the averages of such sums, on a
  finite configuration space and for an energy `∑ b, u s (y b) + H q s`.
* `MeasureTheory.integral_integral_sum_pi_count_tilted_eq_mul_fresh`: the average of a sum over all
  coordinates, for the energy `∑ b, u s (y b)`, by means of one fresh coordinate.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2
  ("pattern exchangeability in the full system").
-/

@[expose] public section

namespace MeasureTheory

variable {ι Y Ω α R V : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Ω]
  [MeasurableSpace α] [Fintype R] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ν : Measure Y} [SigmaFinite ν] {Q : Measure Ω} [SFinite Q] {μ : Measure α}
  {E : (ι → Y) × Ω → α → ℝ}

/-- **Permuting exchangeable disorder coordinates.** If the disorder is `(y, q)` with
`y : ι → Y` i.i.d. of law `ν` and `q` independent of law `Q`, and the energy is invariant under
every permutation `π` of the coordinates of `y`, then the expected replica average of any `Φ` is
unchanged when `y` is replaced by `y ∘ π`. -/
theorem integral_integral_pi_tilted_comp_perm (π : Equiv.Perm ι)
    (hE : ∀ y q a, E (fun i => y (π i), q) a = E (y, q) a) (Φ : (ι → Y) × Ω → (R → α) → V) :
    ∫ ω, ∫ σ, Φ (fun i => ω.1 (π i), ω.2) σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))
        ∂((Measure.pi fun _ : ι => ν).prod Q) =
      ∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))
        ∂((Measure.pi fun _ : ι => ν).prod Q) := by
  obtain ⟨c, hc, hcp⟩ := exists_measurePreserving_comp_perm_pi ν π
  have hcf : ⇑c = fun y i => y (π i) := funext fun y => funext (hc y)
  have h := integral_integral_pi_tilted_comp_equiv (μ := μ) (E := E)
    (c.prodCongr (MeasurableEquiv.refl Ω)) (MeasurableEquiv.refl α)
    (hcp.prod (MeasurePreserving.id Q)) (MeasurePreserving.id μ)
    (fun ω a => by simp [MeasurableEquiv.prodCongr, hcf, Prod.map, hE])
    (H := Φ) (H' := fun ω σ => Φ (fun i => ω.1 (π i), ω.2) σ)
    (fun ω σ => by simp [MeasurableEquiv.prodCongr, hcf, Prod.map])
  exact h.symm

/-- **Expected replica averages see only the number of disorder coordinates used.** Under the
hypotheses of `integral_integral_pi_tilted_comp_perm` for all permutations, an observable of the
coordinates `y (f k)`, `k : κ`, has the same expected replica average for any two injective
`f, g : κ → ι`. For the perceptron, `ι` indexes the patterns: `𝔼⟨Φ(x_a)⟩` does not depend on `a`,
and `𝔼⟨Φ(x_a, x_b)⟩` does not depend on the pair `a ≠ b` (OpenAI, proof of Proposition 6.2). -/
theorem integral_integral_pi_tilted_comp_injective {κ : Type*} [Finite κ]
    (hE : ∀ (π : Equiv.Perm ι) y q a, E (fun i => y (π i), q) a = E (y, q) a)
    {f g : κ → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    (Φ : (κ → Y) × Ω → (R → α) → V) :
    ∫ ω, ∫ σ, Φ (fun k => ω.1 (f k), ω.2) σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))
        ∂((Measure.pi fun _ : ι => ν).prod Q) =
      ∫ ω, ∫ σ, Φ (fun k => ω.1 (g k), ω.2) σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))
        ∂((Measure.pi fun _ : ι => ν).prod Q) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have h := integral_integral_pi_tilted_comp_perm (ν := ν) (Q := Q) (μ := μ) (R := R) π (hE π)
    fun ω σ => Φ (fun k => ω.1 (f k), ω.2) σ
  simp only [hπ] at h
  exact h.symm

/-- **A sum over exchangeable coordinates is a multiple of one term.** Under the hypotheses of
`integral_integral_pi_tilted_comp_injective`, `∑ a, 𝔼⟨G(y_a, q)⟩ = |ι| 𝔼⟨G(y_{a₀}, q)⟩`. For the
perceptron this is `𝔼⟨D(R₁₂) B_N(σ¹, σ²)⟩ = (M / N) 𝔼⟨D(R₁₂) u'(b_a(σ¹)) u'(b_a(σ²))⟩` once the
sum is taken out of the averages. -/
theorem sum_integral_integral_pi_tilted_eq_card_smul
    (hE : ∀ (π : Equiv.Perm ι) y q a, E (fun i => y (π i), q) a = E (y, q) a)
    (G : Y × Ω → (R → α) → V) (a₀ : ι) :
    ∑ a, ∫ ω, ∫ σ, G (ω.1 a, ω.2) σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))
        ∂((Measure.pi fun _ : ι => ν).prod Q) =
      Fintype.card ι • ∫ ω, ∫ σ, G (ω.1 a₀, ω.2) σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))
        ∂((Measure.pi fun _ : ι => ν).prod Q) := by
  rw [← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun a _ => integral_integral_pi_tilted_comp_injective (κ := Unit)
    hE (f := fun _ => a) (g := fun _ => a₀) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun ω σ => G (ω.1 (), ω.2) σ

/-- **A double sum over exchangeable coordinates.** Under the hypotheses of
`integral_integral_pi_tilted_comp_injective`, for `a₀ ≠ a₁`,
`∑ a, ∑ b, 𝔼⟨G(y_a, y_b, q)⟩ = |ι| (|ι| - 1) 𝔼⟨G(y_{a₀}, y_{a₁}, q)⟩ + |ι| 𝔼⟨G(y_{a₀}, y_{a₀}, q)⟩`.
For the perceptron this is the second moment
`𝔼⟨B_N(σ¹, σ²)²⟩ = M (M - 1) / N² 𝔼⟨A_{a₀} A_{a₁}⟩ + M / N² 𝔼⟨A_{a₀}²⟩` with
`A_a = u'(b_a(σ¹)) u'(b_a(σ²))`, whose last term is `O(N⁻¹)` (OpenAI, proof of
Proposition 6.2). -/
theorem sum_sum_integral_integral_pi_tilted_eq
    (hE : ∀ (π : Equiv.Perm ι) y q a, E (fun i => y (π i), q) a = E (y, q) a)
    (G : Y × Y × Ω → (R → α) → V) {a₀ a₁ : ι} (h01 : a₀ ≠ a₁) :
    ∑ a, ∑ b, ∫ ω, ∫ σ, G (ω.1 a, ω.1 b, ω.2) σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))
        ∂((Measure.pi fun _ : ι => ν).prod Q) =
      (Fintype.card ι * (Fintype.card ι - 1)) • ∫ ω, ∫ σ, G (ω.1 a₀, ω.1 a₁, ω.2) σ
          ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂((Measure.pi fun _ : ι => ν).prod Q) +
        Fintype.card ι • ∫ ω, ∫ σ, G (ω.1 a₀, ω.1 a₀, ω.2) σ
          ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂((Measure.pi fun _ : ι => ν).prod Q) := by
  classical
  have hoff (a b : ι) (hab : a ≠ b) := integral_integral_pi_tilted_comp_injective (κ := Fin 2)
    (ν := ν) (Q := Q) (μ := μ) (R := R) hE (f := ![a, b]) (g := ![a₀, a₁])
    (Matrix.injective_pair_iff_ne.2 hab) (Matrix.injective_pair_iff_ne.2 h01)
    fun ω σ => G (ω.1 0, ω.1 1, ω.2) σ
  have hdiag (a : ι) := integral_integral_pi_tilted_comp_injective (κ := Unit)
    (ν := ν) (Q := Q) (μ := μ) (R := R) hE (f := fun _ => a) (g := fun _ => a₀)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun ω σ => G (ω.1 (), ω.1 (), ω.2) σ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hoff hdiag
  have hrow (a : ι) : ∑ b, ∫ ω, ∫ σ, G (ω.1 a, ω.1 b, ω.2) σ
      ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂((Measure.pi fun _ : ι => ν).prod Q) =
      (Fintype.card ι - 1) • ∫ ω, ∫ σ, G (ω.1 a₀, ω.1 a₁, ω.2) σ
          ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂((Measure.pi fun _ : ι => ν).prod Q) +
        ∫ ω, ∫ σ, G (ω.1 a₀, ω.1 a₀, ω.2) σ
          ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂((Measure.pi fun _ : ι => ν).prod Q) := by
    have h := Finset.sum_eq_card_nsmul (s := Finset.univ.erase a) fun b hb =>
      hoff a b (Finset.ne_of_mem_erase hb).symm
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, h, add_comm]
  rw [Finset.sum_eq_card_nsmul fun a _ => hrow a, Finset.card_univ, smul_add, mul_smul]

section FiniteConfigurations

variable {S : Type*} [Finite S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] {u : S → Y → ℝ} {H : Ω → S → ℝ}

/-- **The average of a sum over i.i.d. terms of the energy.** The energy of a configuration `s` of a
finite set is `∑ b, u s (y b) + H q s`, where the coordinates `y b` are i.i.d. and `q` is
independent of them. The expected replica average of a sum over the coordinates of a bounded
observable `Φ(τ, y_a)` is the number of coordinates times the term of any one coordinate `a₀`. -/
theorem integral_integral_sum_pi_count_tilted_eq_card_mul (hH : ∀ s, Measurable fun q => H q s)
    (hu : ∀ s, Measurable (u s)) {Φ : (R → S) → Y → ℝ} (hΦ : ∀ τ, Measurable (Φ τ)) {K : ℝ}
    (hΦb : ∀ τ x, |Φ τ x| ≤ K) (a₀ : ι) :
    ∫ ω, ∫ τ, ∑ a, Φ τ (ω.1 a) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun s => ∑ b, u s (ω.1 b) + H ω.2 s))
        ∂((Measure.pi fun _ : ι => ν).prod Q) =
      Fintype.card ι * ∫ ω, ∫ τ, Φ τ (ω.1 a₀) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun s => ∑ b, u s (ω.1 b) + H ω.2 s))
        ∂((Measure.pi fun _ : ι => ν).prod Q) := by
  rw [integral_integral_pi_count_tilted_finset_sum (μ := (Measure.pi fun _ : ι => ν).prod Q)
    (fun ω s => ∑ b, u s (ω.1 b) + H ω.2 s) (fun s => by fun_prop) _
    (fun a (ω : (ι → Y) × Ω) τ => Φ τ (ω.1 a)) (fun a τ => by fun_prop) K
    fun a ω τ => hΦb _ _]
  have h := sum_integral_integral_pi_tilted_eq_card_smul (μ := Measure.count) (R := R)
    (ν := ν) (Q := Q) (E := fun ω s => ∑ b, u s (ω.1 b) + H ω.2 s)
    (fun π y q s => congrArg (· + H q s) (Equiv.sum_comp π fun b => u s (y b)))
    (fun z τ => Φ τ z.1) a₀
  simpa [nsmul_eq_mul] using h

/-- **The average of a double sum over i.i.d. terms of the energy.** In the setting of
`integral_integral_sum_pi_count_tilted_eq_card_mul` with `M` coordinates, the expected replica
average of a double sum of a bounded observable `Ψ(τ, y_a, y_b)` is `M (M - 1)` times the term of
two distinct coordinates `a₀ ≠ a₁` plus `M` times the diagonal term. -/
theorem integral_integral_sum_sum_pi_count_tilted_eq (hH : ∀ s, Measurable fun q => H q s)
    (hu : ∀ s, Measurable (u s)) {Ψ : (R → S) → Y → Y → ℝ}
    (hΨ : ∀ τ, Measurable (Function.uncurry (Ψ τ))) {K : ℝ} (hΨb : ∀ τ x y, |Ψ τ x y| ≤ K)
    {a₀ a₁ : ι} (h01 : a₀ ≠ a₁) :
    ∫ ω, ∫ τ, ∑ a, ∑ b, Ψ τ (ω.1 a) (ω.1 b) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun s => ∑ b, u s (ω.1 b) + H ω.2 s))
        ∂((Measure.pi fun _ : ι => ν).prod Q) =
      ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) *
        ∫ ω, ∫ τ, Ψ τ (ω.1 a₀) (ω.1 a₁) ∂(Measure.pi fun _ : R =>
          Measure.count.tilted (fun s => ∑ b, u s (ω.1 b) + H ω.2 s))
          ∂((Measure.pi fun _ : ι => ν).prod Q) +
      Fintype.card ι * ∫ ω, ∫ τ, Ψ τ (ω.1 a₀) (ω.1 a₀) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun s => ∑ b, u s (ω.1 b) + H ω.2 s))
        ∂((Measure.pi fun _ : ι => ν).prod Q) := by
  simp_rw [← Fintype.sum_prod_type']
  rw [integral_integral_pi_count_tilted_finset_sum (μ := (Measure.pi fun _ : ι => ν).prod Q)
    (fun ω s => ∑ b, u s (ω.1 b) + H ω.2 s) (fun s => by fun_prop) _
    (fun (p : ι × ι) (ω : (ι → Y) × Ω) τ => Ψ τ (ω.1 p.1) (ω.1 p.2))
    (fun p τ => (hΨ τ).comp (f := fun ω : (ι → Y) × Ω => (ω.1 p.1, ω.1 p.2)) (by fun_prop)) K
    fun p ω τ => hΨb _ _ _, Fintype.sum_prod_type]
  have h := sum_sum_integral_integral_pi_tilted_eq (μ := Measure.count) (R := R)
    (ν := ν) (Q := Q) (E := fun ω s => ∑ b, u s (ω.1 b) + H ω.2 s)
    (fun π y q s => congrArg (· + H q s) (Equiv.sum_comp π fun b => u s (y b)))
    (fun z τ => Ψ τ z.1 z.2.1) h01
  simpa [nsmul_eq_mul] using h

end FiniteConfigurations

/-- **The average of a sum over i.i.d. terms and one fresh term.** The energy of a configuration `s`
of a finite set is `∑ b, u s (x b)` for `M + 1` independent points `x b` with the law `μ`. The
expected replica average of `∑ a, Φ(τ, x a)` is `M + 1` times the mean of `Φ(τ, y)` for a fresh
point `y` and the Gibbs measure of the `M` other points, tilted by the energy `u s y`. -/
theorem integral_integral_sum_pi_count_tilted_eq_mul_fresh {S X R : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace X] [Fintype R]
    {μ : Measure X} [IsProbabilityMeasure μ] {u : S → X → ℝ} (hu : ∀ s, Measurable (u s))
    {Φ : (R → S) → X → ℝ} (hΦ : ∀ τ, Measurable (Φ τ)) {B : ℝ} (hB : ∀ τ x, |Φ τ x| ≤ B) (M : ℕ) :
    ∫ x, ∫ τ, ∑ a, Φ τ (x a) ∂(Measure.pi fun _ : R =>
        (Measure.count : Measure S).tilted fun s => ∑ a, u s (x a))
          ∂(Measure.pi fun _ : Fin (M + 1) => μ) =
      (M + 1 : ℝ) * ∫ x, ∫ y, ∫ τ, Φ τ y ∂(Measure.pi fun _ : R =>
        ((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)).tilted fun s => u s y)
          ∂μ ∂(Measure.pi fun _ : Fin M => μ) := by
  -- the energy without a further independent part
  have h := integral_integral_sum_pi_count_tilted_eq_card_mul (ν := μ) (Q := Measure.dirac ())
    (H := fun _ _ => 0) (fun _ => measurable_const) hu hΦ hB (Fin.last M)
  simp only [add_zero, Fintype.card_fin, Nat.cast_add_one] at h
  rw [integral_fun_fst (μ := Measure.pi fun _ : Fin (M + 1) => μ) (ν := Measure.dirac ())
    (fun x : Fin (M + 1) → X => ∫ τ, ∑ a, Φ τ (x a) ∂(Measure.pi fun _ : R =>
        (Measure.count : Measure S).tilted fun s => ∑ a, u s (x a))),
    integral_fun_fst (μ := Measure.pi fun _ : Fin (M + 1) => μ) (ν := Measure.dirac ())
    (fun x : Fin (M + 1) → X => ∫ τ, Φ τ (x (Fin.last M)) ∂(Measure.pi fun _ : R =>
        (Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)))] at h
  simp only [probReal_univ, one_smul] at h
  rw [h, integral_pi_snoc]
  congr 1
  have hsn : Measurable fun p : X × (Fin M → X) =>
      (Fin.snoc (α := fun _ : Fin (M + 1) => X) p.2 p.1 : Fin (M + 1) → X) :=
    measurable_fin_snoc_pair.comp measurable_swap
  simp only [Fin.snoc_last]
  have hi : Integrable (fun p : X × (Fin M → X) => ∫ τ, Φ τ p.1 ∂(Measure.pi fun _ : R =>
      (Measure.count : Measure S).tilted fun s => ∑ a : Fin (M + 1),
        u s (Fin.snoc (α := fun _ : Fin (M + 1) => X) p.2 p.1 a)))
          (μ.prod (Measure.pi fun _ : Fin M => μ)) :=
    .of_bound (measurable_integral_pi_count_tilted (fun s => Finset.measurable_fun_sum _ fun a _ =>
      (hu s).comp ((measurable_pi_apply a).comp hsn))
        fun τ => (hΦ τ).comp measurable_fst).aestronglyMeasurable B
          (ae_of_all _ fun p => abs_integral_le_of_forall_abs_le _ fun τ => hB τ _)
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [tilted_tilted .of_finite]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

end MeasureTheory

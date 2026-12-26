/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic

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

end MeasureTheory

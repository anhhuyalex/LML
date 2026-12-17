/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedGibbsMeasures

/-!
# Functionals of the overlap law of large perturbed systems

A property of the exact Ghirlanda–Guerra identities gives an asymptotic property of perturbed finite
systems. If a continuous functional of the law of the overlap array is at least `m` on all laws that
satisfy the identities, then its values for the perturbed systems are at least `m - o(1)`, on
average over the parameters of the perturbation.

## Main declarations

* `ProbabilityTheory.eventually_le_integral_of_forall_isGhirlandaGuerraOverlapLaw`: this principle.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.3 and 3.6.
-/

@[expose] public section

open MeasureTheory Finset Function Filter Topology
open scoped Matrix

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι} {Ω₀ : ι → Type*} [∀ i, MeasurableSpace (Ω₀ i)]
  {P₀ : ∀ i, Measure (Ω₀ i)} {ρ : ι → ℕ → Type*} [∀ i p, Fintype (ρ i p)]

/-- The disorder law of the system `i`: independent vectors with i.i.d. standard Gaussian
coordinates. -/
local notation "gaussianField[" i "]" =>
  Measure.infinitePi fun p => Measure.pi fun _ : ρ i p => gaussianReal 0 1

/-- **Lower bounds for functionals of the overlap law of large perturbed systems.** Consider finite
systems with the Gibbs measures `G i y` of the energies `X i + h i + ∑' q, s i 2^{-(q + 1)} y q (c i
a q ⬝ᵥ ω q)`, where `X i` is a Gaussian field with second moments at most `V i` and `h i` is
deterministic. Let `K i` be kernels with `K i a a = 1` such that `K i ^ (p + 1)` is the kernel of
the scalar products of the vectors `c i a p`; for instance, the overlaps. Suppose that `s i → ∞` and
`V i / (s i)⁴ → 0`.

Let `Φ` be a continuous function of the law of an infinite array, with `m ≤ Φ Γ` for all laws `Γ` of
overlap arrays that satisfy the Ghirlanda–Guerra identities. Let `A i y` be numbers that are at
least the value of `Φ` at the law of the array `K i (σᵏ, σᵏ')`, up to an error that tends to `0`
uniformly in the parameters `y q ∈ [1, 2]`. Then the mean of `A i` over independent uniform
parameters is eventually at least `m - ε`, for every `ε > 0`.

The positivity principle (Panchenko, Theorem 3.4) is the case where `Φ` is minus the mean of the
negative part of the overlap. The lower bound in the Parisi formula (Section 3.6) is the case where
`Φ` is the functional in the Aizenman–Sims–Starr representation. For the proof, assume that the
statement fails along a sequence. By `exists_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw`
there are parameters for which `A i` is at most its mean plus `o(1)` and for which all limits of the
overlap laws satisfy the identities. The value of `Φ` at such a limit is less than `m`, which is a
contradiction. -/
theorem eventually_le_integral_of_forall_isGhirlandaGuerraOverlapLaw [l.IsCountablyGenerated]
    {α : ι → Type*} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {c : ∀ i, α i → ∀ p, ρ i p → ℝ} {K : ∀ i, α i → α i → ℝ}
    {X : ∀ i, Ω₀ i → α i → ℝ} (hX : ∀ i, HasGaussianLaw (X i) (P₀ i))
    (hXm : ∀ i a, Measurable fun ω => X i ω a) {V s : ι → ℝ}
    (hV : ∀ i a, ∫ ω, X i ω a ^ 2 ∂P₀ i ≤ V i) (h : ∀ i, α i → ℝ) (hst : Tendsto s l atTop)
    (hVs : Tendsto (fun i => V i / s i ^ 4) l (𝓝 0))
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ᶠ i in l, ∀ a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a =>
      X i ω.1 a + h i a + ∑' q, ((s i * (1 / 2) ^ (q + 1) * y q) • c i a q) ⬝ᵥ ω.2 q)
    {ν : Measure ℝ} (hν : ν = volume.restrict (Set.Icc 1 2))
    {Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)} {m : ℝ}
    (hΦ : ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) → m ≤ Φ Γ)
    {A : ι → (ℕ → ℝ) → ℝ} (hA : ∀ᶠ i in l, Integrable (A i) (Measure.infinitePi fun _ : ℕ => ν))
    (hAΦ : ∀ ε > 0, ∀ᶠ i in l, ∀ y : ℕ → ℝ, (∀ q, y q ∈ Set.Icc 1 2) →
      ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        (Λ : Measure (ℕ → ℕ → ℝ)) = (((P₀ i).prod gaussianField[i]).bind fun ω =>
          Measure.infinitePi fun _ : ℕ => G i y ω).map (fun σ k k' => K i (σ k) (σ k')) →
        Φ Λ - ε ≤ A i y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, m - ε ≤ ∫ y, A i y ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  by_contra hcon
  obtain ⟨n, hn, hev⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually
    ((hst.eventually_gt_atTop 0).and (hK.and (hA.and (hAΦ (ε / 2) (half_pos hε))))))
  have hlt := fun j => not_le.1 (hev j).1
  have hK1 := fun j => (hev j).2.2.1
  have hlow := fun j => (hev j).2.2.2.2
  have := fun i => (hX i).isProbabilityMeasure
  have hνp : IsProbabilityMeasure ν := hν ▸ ⟨by norm_num⟩
  have hGp : ∀ i y ω, IsProbabilityMeasure (G i y ω) := fun i y ω =>
    hG i y ω ▸ isProbabilityMeasure_tilted .of_finite
  have hGm : ∀ i y, Measurable (G i y) := fun i y => by
    rw [funext (hG i y)]
    exact measurable_count_tilted _ fun a => ((hXm i a).comp measurable_fst).add_const _ |>.add
      ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hgram := fun j y => annealed_gram_array (P := (P₀ (n j)).prod gaussianField[n j])
    (hGm (n j) y) (c := K (n j)) (measurable_of_finite _) (by
      simpa [hc] using Matrix.posSemidef_of_const_mul_dotProduct (fun a => c (n j) a 0) zero_le_one)
    (measurableSet_singleton 1) (hK1 j) (T := ℕ) rfl
  let Λ : ℕ → (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ) := fun j y => ⟨_, (hgram j y).1⟩
  have hD := Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => {1})
    fun _ => isCompact_singleton
  -- the functional is bounded below on the laws of arrays of scalar products of unit vectors
  obtain ⟨m₀, hm₀⟩ := (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) tendsto_const_nhds (fun _ => hD) (.inr monotone_const)).bddBelow_image
      Φ.continuous.continuousOn
  have hΛ₀ : ∀ j y, m₀ ≤ Φ (Λ j y) := fun j y => hm₀ ⟨Λ j y, fun _ =>
    ((ProbabilityMeasure.null_iff_toMeasure_null _ _).2 (mem_ae_iff.1 (hgram j y).2.1)).le, rfl⟩
  have hy : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => ν), ∀ q, y q ∈ Set.Icc (1 : ℝ) 2 :=
    ae_all_iff.2 fun q => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν)
      q).quasiMeasurePreserving.ae (hν ▸ ae_restrict_mem measurableSet_Icc)
  obtain ⟨x, δ, hδ, hx, hGG⟩ := exists_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw
    (l := atTop) (P₀ := fun j => P₀ (n j)) (X := fun j => X (n j)) (V := fun j => V (n j))
    (s := fun j => s (n j)) (A := fun j => A (n j)) (m := m₀ - ε / 2) (M := m - ε)
    (fun j => hX (n j)) (fun j => hXm (n j)) (fun j => hV (n j)) (fun j => h (n j))
    (fun j => (hev j).2.1) (hst.comp hn) (hVs.comp hn) (fun j => hc (n j)) hK1
    (G := fun j => G (n j)) (fun j => hG (n j)) hν (fun j => (hev j).2.2.2.1)
    (fun j => hy.mono fun y hy => by linarith [hlow j y hy (Λ j y) rfl, hΛ₀ j y])
    fun j => (hlt j).le
  obtain ⟨φ, Λ', hφ, hlim, hΛ'K, hΛ'e⟩ := exists_tendsto_exchangeable_arrays hD
    (fun j => Λ j (x j)) (fun j => (hgram j (x j)).2.1)
    fun j e _ => (hgram j (x j)).2.2 e e.injective
  have hgg := hGG (l' := map φ atTop) (Λ := fun j => Λ j (x j)) hφ.tendsto_atTop
    (tendsto_map'_iff.2 hlim) fun _ => rfl
  have h1 := hΦ Λ' ⟨hgg, fun e _ => hΛ'e e e.injective, hΛ'K.mono fun _ hR => hR.1,
    hΛ'K.mono fun _ hR => hR.2⟩
  have h2 : Tendsto (fun j => m - ε / 2 + δ (φ j)) atTop (𝓝 (m - ε / 2)) := by
    simpa using (hδ.comp hφ.tendsto_atTop).const_add (m - ε / 2)
  have h3 := le_of_tendsto_of_tendsto' ((Φ.continuous.tendsto Λ').comp hlim) h2 fun j => by
    have := hlow (φ j) (x (φ j)) (hx (φ j)).1 (Λ (φ j) (x (φ j))) rfl
    simp only [comp_apply]
    linarith [(hx (φ j)).2, hlt (φ j)]
  linarith

end ProbabilityTheory

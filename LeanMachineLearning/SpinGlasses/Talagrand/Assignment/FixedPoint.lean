/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalConcentration
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity

/-!
# Fixed point and convergence of cavity laws (Talagrand, Section 7.6 and Theorem 7.1.2)

We formalize the main result of Chapter 7, Theorem 7.1.2, of Talagrand's *Mean Field Models for
Spin Glasses* (Volume I), together with the steps of Propositions 7.6.4 and 7.6.6 that its proof
uses:

1. **Step of Proposition 7.6.4 (`tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq`):** along a
   subsequence with `Δ(μ'_N, μ) → 0`, and given Theorem 7.5.1, `Δ(ν'_N, A(μ)) → 0`, via
   coupling (without Jensen's inequality for random measures). The printed (7.85), with
   `A(μ'_N)` in place of `A(μ)`, is not formalized.
2. **Step of Proposition 7.6.6 (`tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq`):**
   the same for `Δ(μ'_N, B(ν)) → 0`; the printed (7.89) is not formalized.
3. **Theorem 7.1.2 (`existsUnique_assignment_fixedPoint_and_tendsto`):**
   For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, there is a pair
   `(μ, ν)` of probability measures with `μ([0, 1]) = 1`, `∫ x dμ = α / (1 + α)`,
   `ν([0, ∞)) = 1`, `ν = A(μ)` and `μ = B(ν)` (characterized by the sampling-operator limits
   (7.82) and (7.87), gate G4), and every solution of these equations (7.11) is equal to `(μ, ν)`.
   Moreover `ν` has a finite second moment, and:
   * `Δ(μ'_N, μ) → 0` and `Δ(ν'_N, ν) → 0`,
   * `Δ(L(u_{N, M_N}(j)), μ) → 0` and `Δ(L(w_{N, M_N}(i)), ν) → 0` (7.12, in `Δ`, stronger than
     weak convergence).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.4 and 7.6.6, and Theorem 7.1.2.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

/-! ### Section 2: Propositions 7.6.4 and 7.6.6 and Theorem 7.1.2 -/

section MainTheorem

/-- The mean `α / (1 + α)` of the limit law `μ` is above the threshold `α₀ / 4` of
Proposition 7.6.2, with `α₀ = min α 1`. -/
theorem min_one_div_four_lt_div_one_add {α : ℝ} (hα : 0 < α) : min α 1 / 4 < α / (1 + α) := by
  rw [div_lt_div_iff₀ four_pos (by positivity)]
  rcases le_total α 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- On any probability space, given an a.e. property `P` and a nonnegative measurable function `f`,
there exists a point `a` satisfying `P a` with `f a ≤ ∫⁻ f + δ` for any `δ > 0`. -/
private lemma exists_of_ae_and_le_lintegral_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → Prop} (hP : ∀ᵐ a ∂μ, P a)
    (f : Ω → ℝ≥0∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ a, P a ∧ f a ≤ (∫⁻ b, f b ∂μ) + δ := by
  by_contra! hall
  set I := ∫⁻ b, f b ∂μ
  rcases eq_or_ne I ⊤ with htop | hfin
  · obtain ⟨a, ha⟩ := hP.exists
    have hlt := hall a ha; rw [htop, top_add] at hlt; exact not_top_lt hlt
  · have hge : I + δ ≤ I := calc
      I + δ = ∫⁻ _ : Ω, (I + δ) ∂μ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ I := lintegral_mono_ae (hP.mono fun a ha => (hall a ha).le)
    exact (ENNReal.lt_add_right hfin hδ.ne').not_ge hge

/-- With `M = ⌊N(1+α)⌋`, the mean `(M - N) / M` of the column ratios tends to `α / (1 + α)`. -/
private lemma tendsto_natCast_floor_sub_div_floor {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => ((⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) : ℝ) / (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ))
      atTop (𝓝 (α / (1 + α))) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_natFloor_natCast_mul_div (by positivity : 0 ≤ 1 + α)).inv₀ (by positivity))
  rw [show (1 : ℝ) - (1 + α)⁻¹ = α / (1 + α) by field_simp; ring] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hM : N ≤ ⌊(N : ℝ) * (1 + α)⌋₊ := Nat.le_floor (by nlinarith)
  have hM0 : (0 : ℝ) < ⌊(N : ℝ) * (1 + α)⌋₊ := Nat.cast_pos.2 (hN.trans hM)
  beta_reduce
  rw [Nat.cast_sub hM]; field_simp

/-- Subsequence principle: if every strictly increasing subsequence of `f` has a further subsequence
converging to `x`, then `f` converges to `x`. -/
private lemma tendsto_of_forall_subseq_exists_subseq {X : Type*} [TopologicalSpace X] {f : ℕ → X}
    {x : X} (h : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => f (ψ (φ k))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) :=
  tendsto_of_subseq_tendsto fun ns hns => by
    obtain ⟨χ, -, hχ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨φ, -, hφ⟩ := h _ hχ
    exact ⟨χ ∘ φ, hφ⟩

/-- **Transfer through an empirical measure** (the common part of the proofs of Propositions 7.6.4
and 7.6.6). The random measures `emp k` are close in mean to the laws `θ k`, and `θ k → m`. The law
`η k` is close to the random law `bar k a` as soon as `emp k a` is close to its independent copies,
and `bar k a` is close to `T` as soon as `emp k a` is close to `m`. Then `η k → T`. All distances
are quadratic transport costs, and `G k` is an almost sure property that the last bound needs. -/
private lemma tendsto_transportCost_of_empirical_coupling {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {emp bar : ∀ k, Ω k → Measure X} {G : ∀ k, Ω k → Prop}
    {θ η : ℕ → Measure X} {m T : Measure X} [∀ k, IsProbabilityMeasure (θ k)]
    [∀ k a, IsProbabilityMeasure (bar k a)] {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hC₂ : C₂ ≠ ⊤)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hemp : Tendsto (fun k => ∫⁻ a, transportCost (fun x y : X => edist x y ^ 2)
      (emp k a) (θ k) ∂P k) atTop (𝓝 0))
    (hθ : Tendsto (fun k => transportCost (fun x y : X => edist x y ^ 2) (θ k) m) atTop (𝓝 0))
    (hbar : ∀ᶠ k in atTop, ∀ᵐ a ∂P k, G k a ∧
      transportCost (fun x y : X => edist x y ^ 2) (bar k a) (η k) ≤
        C₁ * ∫⁻ a', transportCost (fun x y : X => edist x y ^ 2) (emp k a) (emp k a') ∂P k)
    (hT : ∀ᶠ k in atTop, ∀ a, G k a →
      transportCost (fun x y : X => edist x y ^ 2) m (emp k a) ≤ 1 →
      transportCost (fun x y : X => edist x y ^ 2) T (bar k a) ≤
        r k + C₂ * transportCost (fun x y : X => edist x y ^ 2) m (emp k a)) :
    Tendsto (fun k => transportCost (fun x y : X => edist x y ^ 2) (η k) T) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (θ 0)
  let Δ : Measure X → Measure X → ℝ≥0∞ := transportCost fun x y : X => edist x y ^ 2
  let I : ℕ → ℝ≥0∞ := fun k => ∫⁻ a, Δ (emp k a) (θ k) ∂P k
  let e : ℕ → ℝ≥0∞ := fun k => I k + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hmul : ∀ {C : ℝ≥0∞} {f : ℕ → ℝ≥0∞}, C ≠ ⊤ → Tendsto f atTop (𝓝 0) →
      Tendsto (fun k => C * f k) atTop (𝓝 0) := fun hC hf => by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr hC)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := hemp.add (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at h
    exact h
  have hs : Tendsto (fun k => 2 * (Δ (θ k) m + e k)) atTop (𝓝 0) :=
    hmul ENNReal.ofNat_ne_top (by simpa only [add_zero] using hθ.add he)
  have hlim : Tendsto (fun k => 2 * (C₁ * (2 * (e k + I k)) +
      (r k + C₂ * (2 * (Δ (θ k) m + e k))))) atTop (𝓝 0) := by
    refine hmul ENNReal.ofNat_ne_top ?_
    have h1 : Tendsto (fun k => C₁ * (2 * (e k + I k))) atTop (𝓝 0) :=
      hmul hC₁ (hmul ENNReal.ofNat_ne_top (by simpa only [add_zero] using he.add hemp))
    simpa only [add_zero] using h1.add (hr.add (hmul hC₂ hs))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hbar, hT, ENNReal.tendsto_nhds_zero.1 hs 1 one_pos] with k hbar hT hs1
  obtain ⟨a, ⟨hG, ha⟩, hae⟩ := exists_of_ae_and_le_lintegral_add hbar (fun b => Δ (emp k b) (θ k))
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top (k + 1)))
  have hm : Δ m (emp k a) ≤ 2 * (Δ (θ k) m + e k) := by
    refine (transportCost_edist_sq_le_two_mul_add m (θ k) (emp k a)).trans ?_
    rw [transportCost_edist_sq_comm m, transportCost_edist_sq_comm (θ k) (emp k a)]
    exact mul_le_mul_right (add_le_add le_rfl hae) 2
  have hcopies : ∫⁻ a', Δ (emp k a) (emp k a') ∂P k ≤ 2 * (e k + I k) := by
    have hpt : ∀ a', Δ (emp k a) (emp k a') ≤ 2 * e k + 2 * Δ (emp k a') (θ k) := fun a' => by
      refine (transportCost_edist_sq_le_two_mul_add _ (θ k) _).trans ?_
      rw [transportCost_edist_sq_comm (θ k) (emp k a'), mul_add]
      exact add_le_add (mul_le_mul_right hae 2) le_rfl
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact (mul_add _ _ _).symm
  refine (transportCost_edist_sq_le_two_mul_add (η k) (bar k a) T).trans
    (mul_le_mul_right (add_le_add ?_ ?_) 2)
  · rw [transportCost_edist_sq_comm]
    exact ha.trans (mul_le_mul_right hcopies C₁)
  · rw [transportCost_edist_sq_comm]
    exact (hT a hG (hm.trans hs1)).trans (add_le_add le_rfl (mul_le_mul_right hm C₂))

/-- Shared `Δ`-convergence transfer through an intermediate sequence of probability measures:
if `Δ(μ_N, θ_N) → 0` (on `hN`), `Δ(θ_N, λ) → 0`, and `θ_N` is eventually a probability measure,
then `Δ(μ_N, λ) → 0` (on `hN`). -/
private lemma tendsto_transportCost_dite_of_tendsto_mid {P : ℕ → Prop} [DecidablePred P]
    {μ : ∀ N, P N → Measure ℝ} {θ : ℕ → Measure ℝ} {η : Measure ℝ}
    (hθp : ∀ᶠ N in atTop, IsProbabilityMeasure (θ N))
    (h1 : Tendsto (fun N => if h : P N then
      transportCost (fun x y : ℝ => edist x y ^ 2) (μ N h) (θ N) else 0) atTop (𝓝 0))
    (h2 : Tendsto (fun N =>
      transportCost (fun x y : ℝ => edist x y ^ 2) (θ N) η) atTop (𝓝 0)) :
    Tendsto (fun N => if h : P N then
      transportCost (fun x y : ℝ => edist x y ^ 2) (μ N h) η else 0) atTop (𝓝 0) := by
  have hrhs : Tendsto (fun N =>
      2 * ((if h : P N then
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ N h) (θ N) else 0) +
        transportCost (fun x y : ℝ => edist x y ^ 2) (θ N) η)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (h1.add h2)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    rwa [zero_add, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hθp] with N _
  by_cases h : P N
  · rw [dite_eq_left h, dite_eq_left h]
    exact transportCost_edist_sq_le_two_mul_add _ (θ N) _
  · rw [dite_eq_right h]; exact zero_le

/-- Pointwise a.e. permutation-coupling bound (Lemma 7.5.12) for the row-ratio auxiliary law
`ν'`. -/
private lemma ae_transportCost_edist_sq_nuBar_nuPrime_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    {N M : ℕ} (hN1 : 1 ≤ N) (hMN : N ≤ M) (hMle : (M : ℝ) ≤ (1 + α) * N)
    (hγ : 1 ≤ β * (N : ℝ)) (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ))
    (hγs : 24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2) :
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let μ_emp (a : Fin N → Fin M → ℝ) : Measure ℝ :=
      empiricalMeasure (fun j : Fin M => colRatio[a](Finset.univ, Finset.univ, j))
    let ν' : Measure ℝ := (P.prod Qw).map (fun p =>
      (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    let Cν : ℝ :=
      2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
      80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6
    ∀ᵐ a ∂P, (∀ x y, 0 < a x y) ∧
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (Qw.map (fun r => (∑ j : Fin M, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹)) ν' ≤
      ENNReal.ofReal Cν *
        ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp a) (μ_emp a') ∂P := by
  intro P Qw μ_emp ν' Cν
  have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hPpos : ∀ᵐ a ∂P, ∀ x y, 0 < a x y := ae_forall_forall_pos_weightMatrixLaw hγ0.le
  refine hPpos.and ?_
  let X : (Fin N → Fin M → ℝ) → Fin M → ℝ :=
    fun a j => colRatio[a](Finset.univ, Finset.univ, j)
  let F : (Fin M → ℝ) → (Fin M → ℝ) → ℝ := fun r u => (∑ j : Fin M, r j * u j)⁻¹
  have hX : Measurable X := measurable_pi_iff.2 fun j =>
    (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  have hF : Measurable (Function.uncurry F) :=
    (Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd)).inv
  have hperm : ∀ (τ : Equiv.Perm (Fin M)) (r u : Fin M → ℝ),
      F (r ∘ τ) u = F r (u ∘ τ.symm) := fun τ r u => by
    dsimp only [F]; congr 1; exact Fintype.sum_equiv τ _ _ fun j => by simp
  let A : Set (Fin M → ℝ) := {u | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ j, u j = (M - N : ℕ)}
  have hAperm : ∀ (τ : Equiv.Perm (Fin M)) {u : Fin M → ℝ}, u ∈ A → u ∘ τ ∈ A :=
    fun τ u ⟨hu01, husum⟩ => ⟨fun j => hu01 (τ j),
      (Fintype.sum_equiv τ _ _ fun _ => rfl).trans husum⟩
  have hXA : ∀ᵐ a ∂P, X a ∈ A := hPpos.mono fun a ha => by
    have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) ≠ 0 :=
      (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
    exact ⟨fun j => ⟨embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le,
        embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le⟩,
      by simpa [X, Finset.card_univ, Fintype.card_fin] using sum_embeddingSum_erase_div a hZ⟩
  have hC : ∀ u ∈ A, ∀ u' ∈ A,
      ∫⁻ r, edist (F r u) (F r u') ^ 2 ∂Qw ≤
        ENNReal.ofReal Cν *
          ((Fintype.card (Fin M) : ℝ≥0∞)⁻¹ * ∑ j : Fin M, edist (u j) (u' j) ^ 2) := by
    intro u ⟨hu01, husum⟩ u' ⟨hu'01, hu'sum⟩
    have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
    have hlin := lintegral_edist_sq_inv_sum_le_uniformCost (κ := Fin M) hγ hγs
      hu01 hu'01 (husum.trans hu'sum.symm) (by rw [husum]; exact hs)
    refine hlin.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [Fintype.card_fin]
    have h1 : 2 * (2 * exp 1) ^ 4 * (M : ℝ) * (β * (N : ℝ)) ^ 3 / (α * (N : ℝ) / 2) ^ 4 ≤
        2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by
      have heq : 2 * (2 * exp 1) ^ 4 * ((1 + α) * (N : ℝ)) * (β * (N : ℝ)) ^ 3 /
          (α * (N : ℝ) / 2) ^ 4 =
          2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by field_simp
      rw [← heq]; gcongr
    have h2 : 80 * (2 * exp 1) ^ 6 * (M : ℝ) ^ 2 * (β * (N : ℝ)) ^ 4 / (α * (N : ℝ) / 2) ^ 6 ≤
        80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by
      have heq : 80 * (2 * exp 1) ^ 6 * ((1 + α) * (N : ℝ)) ^ 2 * (β * (N : ℝ)) ^ 4 /
          (α * (N : ℝ) / 2) ^ 6 =
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by field_simp
      rw [← heq]; gcongr
    exact add_le_add h1 h2
  exact ae_transportCost_edist_sq_map_le_of_perm_invariant P weightLaw[β * (N : ℝ)]
    X hX F hF hperm hAperm hXA hC

/-- Pointwise a.e. permutation-coupling bound (Lemma 7.5.7) for the column-ratio auxiliary law
`μ'`. -/
private lemma ae_transportCost_edist_sq_muBar_muPrime_le {β : ℝ} (hβ0 : 0 < β)
    {N M : ℕ} (hN1 : 1 ≤ N) (hγ : 1 ≤ β * (N : ℝ)) :
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let ν_emp (a : Fin N → Fin M → ℝ) : Measure ℝ :=
      empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))
    let μ' : Measure ℝ := (P.prod Qu).map (fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
    ∀ᵐ a ∂P, (∀ x y, 0 < a x y) ∧
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (Qu.map (fun c => (1 + ∑ i : Fin N, c i * rowRatio[a](Finset.univ, Finset.univ, i))⁻¹))
        μ' ≤
      ENNReal.ofReal (1 / (2 * β) + 1 / β ^ 2) *
        ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp a) (ν_emp a') ∂P := by
  intro P Qu ν_emp μ'
  have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
  have hNpos : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hPpos : ∀ᵐ a ∂P, ∀ x y, 0 < a x y := ae_forall_forall_pos_weightMatrixLaw hγ0.le
  refine hPpos.and ?_
  let X : (Fin N → Fin M → ℝ) → Fin N → ℝ :=
    fun a i => rowRatio[a](Finset.univ, Finset.univ, i)
  let F : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun c w => (1 + ∑ i : Fin N, c i * w i)⁻¹
  have hX : Measurable X := measurable_pi_iff.2 fun i =>
    (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd))).inv
  have hperm : ∀ (τ : Equiv.Perm (Fin N)) (c w : Fin N → ℝ),
      F (c ∘ τ) w = F c (w ∘ τ.symm) := fun τ c w => by
    dsimp only [F]; congr 2; exact Fintype.sum_equiv τ _ _ fun i => by simp
  let A : Set (Fin N → ℝ) := {w | 0 ≤ w}
  have hAperm : ∀ (τ : Equiv.Perm (Fin N)) {w : Fin N → ℝ}, w ∈ A → w ∘ τ ∈ A :=
    fun τ w hw i => hw (τ i)
  have hXA : ∀ᵐ a ∂P, X a ∈ A := hPpos.mono fun a ha i =>
    div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
  have hC : ∀ w ∈ A, ∀ w' ∈ A,
      ∫⁻ c, edist (F c w) (F c w') ^ 2 ∂Qu ≤
        ENNReal.ofReal (1 / (2 * β) + 1 / β ^ 2) *
          ((Fintype.card (Fin N) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (w i) (w' i) ^ 2) := by
    intro w hw w' hw'
    refine (lintegral_edist_sq_inv_one_add_uniformCost_le hγ0 hw hw').trans_eq ?_
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hNpos.ne'
    rw [Fintype.card_fin]; congr 2; field_simp
  exact ae_transportCost_edist_sq_map_le_of_perm_invariant P weightLaw[β * (N : ℝ)]
    X hX F hF hperm hAperm hXA hC

/-! ### The laws of one column ratio and of one row ratio -/

/-- Two functions of the same pair of independent variables couple their laws. -/
private lemma transportCost_map_prod_le {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Λ} [SFinite Q] {X Y : Ω × Λ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) :
    transportCost (fun x y : ℝ => edist x y ^ 2) ((P.prod Q).map X) ((P.prod Q).map Y) ≤
      ∫⁻ a, ∫⁻ c, edist (X (a, c)) (Y (a, c)) ^ 2 ∂Q ∂P := by
  refine (transportCost_le_lintegral ⟨hX.aemeasurable, rfl⟩ ⟨hY.aemeasurable, rfl⟩
    (measurable_edist.pow_const 2)).trans_eq ?_
  exact lintegral_prod _ ((measurable_edist.comp (hX.prodMk hY)).pow_const 2).aemeasurable

/-- The mean of an average of nonnegative functions is at most a common bound of their means. -/
private lemma lintegral_mul_inv_card_mul_sum_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {C δ : ℝ≥0∞} (hC : C ≠ ⊤) {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ k, Measurable (F k)) (hδ : ∀ k, ∫⁻ a, F k a ∂P ≤ δ) :
    ∫⁻ a, C * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k, F k a) ∂P ≤ C * δ := by
  have hn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [lintegral_const_mul' _ _ hC, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hn),
    lintegral_finsetSum _ fun k _ => hF k]
  gcongr
  refine (mul_le_mul_right (sum_le_sum fun k _ => hδ k) _).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]

/-- A quantity that is eventually at most `C / N` tends to `0`. -/
private lemma tendsto_zero_of_eventually_le_ofReal_div {f : ℕ → ℝ≥0∞} {C : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, f N ≤ ENNReal.ofReal (C / N)) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => zero_le) h
  simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

section SingleRatio

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {γ s : ℝ}

/-- **The law of one column ratio and the law `μ'`**, for all sizes. The column ratio `u(j₀)` is
`(1 + ∑ₖ a(k, j₀) w(k))⁻¹`, where the row ratios `w(k)` are those of the matrix without the column
`j₀`. Lemma 7.5.3 compares it with the same expression for the full matrix, and (7.48) bounds
the mean square of the change of `w(k)`. -/
theorem transportCost_map_colRatio_muPrime_le [Nonempty ι] (hγ : 1 ≤ γ)
    (hs : s + 2 ≤ (Fintype.card κ - Fintype.card ι : ℕ)) (hγs : 24 * γ ≤ s) (j₀ : κ) :
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (weightMatrixLaw[ι, κ, γ].map fun a => colRatio[a](Finset.univ, Finset.univ, j₀))
        ((weightMatrixLaw[ι, κ, γ].prod (Measure.pi fun _ : ι => weightLaw[γ])).map fun p =>
          (1 + ∑ k, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹) ≤
      ENNReal.ofReal (((Fintype.card ι : ℝ) / (2 * γ) + ((Fintype.card ι : ℝ) / γ) ^ 2) *
        ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hgap : 0 < Fintype.card κ - Fintype.card ι := Nat.cast_pos.1 (by linarith : (0 : ℝ) < _)
  have hcard : #((Finset.univ : Finset κ).erase j₀) = Fintype.card κ - 1 := by
    rw [card_erase_of_mem (Finset.mem_univ j₀), card_univ]
  have hST : #(Finset.univ : Finset ι) ≤ #((Finset.univ : Finset κ).erase j₀) := by
    rw [hcard, card_univ]; omega
  have hlaw := map_cavityU_insert_eq_map_inv_one_add (ι := ι) (ρ := weightLaw[γ])
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => ht.1) (notMem_erase j₀ Finset.univ) hST
  rw [insert_erase (Finset.mem_univ j₀)] at hlaw
  rw [hlaw]
  refine (transportCost_map_prod_le (by fun_prop) (by fun_prop)).trans ?_
  refine (lintegral_mono_ae ((ae_forall_forall_pos_weightMatrixLaw hγ0.le).mono fun a ha =>
    lintegral_edist_sq_inv_one_add_uniformCost_le hγ0 (rowRatio_nonneg ha _ _)
      (rowRatio_nonneg ha _ _))).trans ((lintegral_mul_inv_card_mul_sum_le
        ENNReal.ofReal_ne_top (fun k => by fun_prop) fun k => ?_).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm)
  have hint := integrable_sq_sub_rowRatio_uniformCost hγ0.le (Finset.mem_univ k) (Finset.mem_univ k)
    (hST.trans (Finset.card_le_card (erase_subset j₀ _))) hST
  refine (lintegral_congr fun _ => congrArg (· ^ 2) (edist_comm _ _)).trans_le ?_
  rw [lintegral_edist_sq_eq_ofReal_integral hint]
  refine ENNReal.ofReal_le_ofReal (integral_sq_sub_cavityW_erase_le_uniformCost hγ
    (Finset.mem_univ k) (Finset.mem_univ j₀) (hs.trans_eq ?_) hγs)
  have := Fintype.card_pos (α := ι)
  rw [hcard, card_erase_of_mem (Finset.mem_univ k), card_univ]
  congr 1; omega

/-- **The law of one row ratio and the law `ν'`**, for all sizes. The row ratio `w(i₀)` is
`(∑ⱼ a(i₀, j) u(j))⁻¹`, where the column ratios `u(j)` are those of the matrix without the row
`i₀`. Adding the row decreases every `u(j)`, and `∑ⱼ u(j)` by exactly `1`, so Proposition 7.4.5
applies for almost every matrix. -/
theorem transportCost_map_rowRatio_nuPrime_le (hγ : 1 ≤ γ)
    (hs : s + 2 ≤ (Fintype.card κ - Fintype.card ι : ℕ)) (hγs : 24 * γ ≤ s) (i₀ : ι) :
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (weightMatrixLaw[ι, κ, γ].map fun a => rowRatio[a](Finset.univ, Finset.univ, i₀))
        ((weightMatrixLaw[ι, κ, γ].prod (Measure.pi fun _ : κ => weightLaw[γ])).map fun p =>
          (∑ j, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) ≤
      ENNReal.ofReal ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hgap : 0 < Fintype.card κ - Fintype.card ι := Nat.cast_pos.1 (by linarith : (0 : ℝ) < _)
  have hAT : #(Finset.univ : Finset ι) ≤ #(Finset.univ : Finset κ) := by
    rw [card_univ, card_univ]; omega
  have hle := Finset.card_le_card (erase_subset i₀ (Finset.univ : Finset ι))
  have hlaw := map_cavityW_insert_eq_map_inv_sum (κ := κ) (ρ := weightLaw[γ])
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => ht.1) (notMem_erase i₀ Finset.univ)
    (hle.trans hAT)
  rw [insert_erase (Finset.mem_univ i₀)] at hlaw
  rw [hlaw]
  refine (transportCost_map_prod_le (by fun_prop) (by fun_prop)).trans ?_
  refine (lintegral_mono_ae ((ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0.le).mono fun a ha =>
    ?_)).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hs' : s + 2 ≤ (#(Finset.univ : Finset κ) - #(Finset.univ : Finset ι) : ℕ) := by
    simpa only [card_univ] using hs
  refine (lintegral_congr fun _ => congrArg (· ^ 2) (edist_comm _ _)).trans_le ?_
  rw [lintegral_edist_sq_eq_ofReal_integral (integrable_sq_inv_sum_colRatio_sub_uniformCost hγ0.le
    (by linarith : 0 < s) hAT (hle.trans hAT) (by linarith)
    (by linarith [(Nat.cast_le (α := ℝ)).2 (Nat.sub_le_sub_left hle #(Finset.univ : Finset κ))])
    ha)]
  exact ENNReal.ofReal_le_ofReal (integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost hγ
    (Finset.mem_univ i₀) hAT hs' hγs ha)

end SingleRatio

/-- **Coupling the law of a single column ratio `u_{N, M}(j)` to `μ'_N`** (for the last step of
Theorem 7.1.2, avoiding Jensen's inequality for random measures).
For `0 < β ≤ α / 80`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, and `j : Fin M`,
`Δ(L(u_{N, M}(j)), μ'_N) → 0` as `N → ∞`.
Proof: `u_{N, M}(j) = (1 + ∑_k a(k, j) w_{N, M-1}(k))⁻¹`, while `μ'_N` is the law of
`(1 + ∑_k c(k) w_{N, M}(k))⁻¹` with `c` independent of `a`. Couple `c` with column `j` of `a`,
apply Lemma 7.5.3 (`lintegral_edist_sq_inv_one_add_uniformCost_le`), and bound
`E (w_{N, M}(k) - w_{N, M-1}(k))² ≤ K / N` by Theorem 7.4.7 (7.48). -/
theorem tendsto_transportCost_law_u_muPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Qu N)).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
    ∀ (j : ∀ N, 0 < M N → Fin (M N)),
      Tendsto (fun N =>
        if hM : 0 < M N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) (μ' N)
        else 0) atTop (𝓝 0) := by
  intro M P Qu μ' j
  let C : ℝ := (1 / (2 * β) + 1 / β ^ 2) *
    ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / (α / 2))
  refine tendsto_zero_of_eventually_le_ofReal_div (C := C) ?_
  filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, hMN, _, hgap, _⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hM : 0 < M N := (Nat.succ_pos _).trans_le hMN
  rw [dite_eq_left hM]
  refine (transportCost_map_colRatio_muPrime_le (s := α * N / 2) hγ ?_ (by nlinarith)
    (j N hM)).trans_eq ?_
  · rw [Fintype.card_fin, Fintype.card_fin]; linarith
  · rw [Fintype.card_fin]; congr 1; simp only [C]; field_simp

/-- **Coupling the law of a single row ratio `w_{N, M}(i)` to `ν'_N`** (for the last step of
Theorem 7.1.2, avoiding Jensen's inequality for random measures).
For `0 < β ≤ α / 80`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, and `i : Fin N`,
`Δ(L(w_{N, M}(i)), ν'_N) → 0` as `N → ∞`.
Proof: `w_{N, M}(i) = (∑_l a(i, l) u_{N-1, M}(l))⁻¹`, so by `map_cavityW_insert_eq_map_inv_sum`
its law equals the law of `(∑_l r(l) u_{N-1, M}(l))⁻¹` with `r` independent of `a`. Coupling on
`(P N).prod (Qw N)` with `ν'_N = L((∑_l r(l) u_{N, M}(l))⁻¹)` and applying Proposition 7.4.5
(`integral_sq_inv_sub_inv_le_of_sum_sub_eq_one`, since `u_{N-1, M} ≥ u_{N, M}` and
`∑ (u_{N-1, M} - u_{N, M}) = 1`) gives `Δ(L(w_{N, M}(i)), ν'_N) ≤ C / (α N / 2) → 0`. -/
theorem tendsto_transportCost_law_w_nuPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let ν' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Qw N)).map (fun p =>
        (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    ∀ (i : ∀ N, 0 < N → Fin N),
      Tendsto (fun N =>
        if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) (ν' N)
        else 0) atTop (𝓝 0) := by
  intro M P Qw ν' i
  refine tendsto_zero_of_eventually_le_ofReal_div
    (C := (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / (α / 2)) ?_
  filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, _, _, hgap, _⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN : 0 < N := by omega
  rw [dite_eq_left hN]
  refine (transportCost_map_rowRatio_nuPrime_le (s := α * N / 2) hγ ?_ (by nlinarith)
    (i N hN)).trans_eq ?_
  · rw [Fintype.card_fin, Fintype.card_fin]; linarith
  · congr 1; field_simp

/-- Every function on the points is integrable for an empirical measure. -/
private lemma integrable_empiricalMeasure {ι α : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : ι → α) (f : α → ℝ) :
    Integrable f (empiricalMeasure x) :=
  (integrable_finsetSum_measure.2 fun _ _ => integrable_dirac (by simp)).smul_measure (by simp)

/-- **The mean of a limit of random measures with a fixed mean.** If the random measure `emp a` has
the mean `c` almost surely, then the mean of `μ` differs from `c` by at most the distances
`E Δ(emp, θ)` and `Δ(θ, μ)`. -/
private lemma ofReal_sq_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {emp : Ω → Measure ℝ} {θ μ : Measure ℝ} [IsProbabilityMeasure θ]
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x) μ) {c : ℝ}
    (h : ∀ᵐ a ∂P, IsProbabilityMeasure (emp a) ∧ Integrable (fun x : ℝ => x) (emp a) ∧
      ∫ x, x ∂emp a = c) :
    ENNReal.ofReal ((c - ∫ x, x ∂μ) ^ 2) ≤
      2 * (∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (emp a) θ ∂P +
        transportCost (fun x y : ℝ => edist x y ^ 2) θ μ) := by
  calc ENNReal.ofReal ((c - ∫ x, x ∂μ) ^ 2)
      = ∫⁻ _, ENNReal.ofReal ((c - ∫ x, x ∂μ) ^ 2) ∂P := by simp
    _ ≤ ∫⁻ a, 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (emp a) θ +
          transportCost (fun x y : ℝ => edist x y ^ 2) θ μ) ∂P := by
        refine lintegral_mono_ae (h.mono fun a ⟨_, hint, hmean⟩ => ?_)
        have hsq := ofReal_sq_integral_sub_le_transportCost LipschitzWith.id hint hμ
        simp only [ENNReal.coe_one, one_pow, one_mul] at hsq
        exact hmean ▸ hsq.trans (transportCost_edist_sq_le_two_mul_add _ θ _)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_right _ measurable_const,
          lintegral_const, measure_univ, mul_one]

/-- The mean of the column ratios of a positive `N × M` matrix is `(M - N) / M`. -/
private lemma inv_mul_sum_colRatio_eq {N M : ℕ} (hMN : N ≤ M) {a : Fin N → Fin M → ℝ}
    (ha : ∀ x y, 0 < a x y) :
    (M : ℝ)⁻¹ * ∑ j, colRatio[a](Finset.univ, Finset.univ, j) = ((M - N : ℕ) : ℝ) / M := by
  have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) ≠ 0 :=
    (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
  have hsum := sum_embeddingSum_erase_div (S := Finset.univ) (T := Finset.univ) a hZ
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  rw [hsum, div_eq_inv_mul]

/-- The deterministic error of (7.82) for the column ratios of the `N × ⌊N(1 + α)⌋` matrix
tends to `0` when the limit law has the mean `α / (1 + α)`. -/
private lemma tendsto_rowRatio_error {α : ℝ} (hα : 0 < α) (K C : ℝ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal
      (K * (1 / (N : ℝ) + |(⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) / N - (1 + α)|) +
        C * (α / (1 + α) - ((⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) : ℝ) / ⌊(N : ℝ) * (1 + α)⌋₊) ^ 2))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_natFloor_natCast_mul_div (by positivity : 0 ≤ 1 + α)).sub_const (1 + α)).abs
  have h3 := ((tendsto_natCast_floor_sub_div_floor hα).const_sub (α / (1 + α))).pow 2
  simpa using ENNReal.tendsto_ofReal (((h1.add h2).const_mul K).add (h3.const_mul C))

/-- **Step of Talagrand, Proposition 7.6.4 (subsequence form, not the printed (7.85)):**
along any subsequence `(ψ k)` along which `μ' (ψ k) → μ` in `Δ` and
`E Δ(μ_emp (ψ k), μ' (ψ k)) → 0`, if `Aμ` satisfies (7.82) for `μ` (with
`∫ x dμ = α / (1 + α)`), then `Δ(ν' (ψ k), Aμ) → 0`. -/
theorem tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq
    {α β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    {μ Aμ : Measure ℝ}
    (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hAμ : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ Aμ)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_u : Tendsto (fun N : ℕ =>
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun j : Fin M => colRatio[a](Finset.univ, Finset.univ, j))) μ' ∂P)
      atTop (𝓝 0))
    (hμ_lim : Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ) atTop (𝓝 0)) :
    Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
      let ν' := (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) ν' Aμ) atTop (𝓝 0) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
  let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
  let μ_emp (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
  let μ' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qu N)).map (fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
  let ν' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qw N)).map (fun p =>
      (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
  let Cν : ℝ :=
    2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
    80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6
  let νbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    (Qw N).map fun r => (∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹
  have hsizes := hψ.tendsto_atTop.eventually (eventually_natFloor_mul_one_add_sizes hα hβ0)
  have hμ'p : ∀ k, IsProbabilityMeasure (μ' (ψ k)) := fun k => inferInstance
  have hνp : ∀ k a, IsProbabilityMeasure (νbar (ψ k) a) := fun k a => inferInstance
  refine tendsto_transportCost_of_empirical_coupling (P := fun k => P (ψ k))
    (emp := fun k => μ_emp (ψ k)) (bar := fun k => νbar (ψ k)) (θ := fun k => μ' (ψ k))
    (G := fun _ a => ∀ x y, 0 < a x y) (C₁ := ENNReal.ofReal Cν) (C₂ := ENNReal.ofReal (L₂ * β ^ 3))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ((tendsto_rowRatio_error hα K₁ (L₁ * β ^ 2)).comp hψ.tendsto_atTop)
    (h751_u.comp hψ.tendsto_atTop) hμ_lim
    (hsizes.mono fun k ⟨hγ, hN2, hMN, hMle, hs, _⟩ =>
      ae_transportCost_edist_sq_nuBar_nuPrime_le hα hβ0 (by omega)
        ((Nat.le_add_right _ 2).trans hMN) hMle hγ
        (by linarith) (by nlinarith))
    (hsizes.mono fun k ⟨hγ, _, hMN, hMle, _, hmean_lb⟩ a ha_pos _ => ?_)
  have hmean_eq := inv_mul_sum_colRatio_eq ((Nat.le_add_right _ 2).trans hMN) ha_pos
  have h782 := hAμ hγ ((Nat.le_add_right _ 2).trans hMN) hMle
    (u := fun j : Fin (M (ψ k)) => colRatio[a](Finset.univ, Finset.univ, j))
    (fun j => embeddingSum_erase_div_nonneg fun x _ y _ => (ha_pos x y).le)
    (fun j => embeddingSum_erase_div_le_one fun x _ y _ => (ha_pos x y).le)
    (hmean_eq ▸ hmean_lb)
  rwa [hmean_eq, hμ_mean] at h782

/-- **Step of Talagrand, Proposition 7.6.6 (subsequence form, not the printed (7.89)):**
along any subsequence `(ψ k)` along which `ν' (ψ k) → ν` in `Δ` and
`E Δ(ν_emp (ψ k), ν' (ψ k)) → 0`, if `Bν` satisfies (7.87) for `ν` (with finite second
moment), then `Δ(μ' (ψ k), Bν) → 0`. -/
theorem tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq
    {α β : ℝ} (hβ0 : 0 < β)
    {ν Bν : Measure ℝ} (hν_mom : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤)
    (hBν : IsColumnRatioLimitLaw β ν Bν)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_w : Tendsto (fun N : ℕ =>
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
      let ν' := (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))) ν' ∂P)
      atTop (𝓝 0))
    (hν_lim : Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
      let ν' := (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν) atTop (𝓝 0)) :
    Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) μ' Bν) atTop (𝓝 0) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
  let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
  let ν_emp (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))
  let μ' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qu N)).map (fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
  let ν' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qw N)).map (fun p =>
      (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
  let μbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    (Qu N).map fun c => (1 + ∑ i : Fin N, c i * rowRatio[a](Finset.univ, Finset.univ, i))⁻¹
  let M₂ : ℝ := 2 + 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν).toReal
  have hN_top : Tendsto (fun k => (ψ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have hN_ev : ∀ᶠ k : ℕ in atTop, 1 ≤ β * (ψ k : ℝ) ∧ 1 ≤ ψ k :=
    ((hN_top.const_mul_atTop hβ0).eventually_ge_atTop 1).and
      (hψ.tendsto_atTop.eventually_ge_atTop 1)
  have hcoef : Tendsto (fun k =>
      (18 / (β ^ 2 * (ψ k : ℝ)) + 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) * M₂) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 18 / (β ^ 2 * (ψ k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hN_top.const_mul_atTop (sq_pos_of_pos hβ0))
    have h2 : Tendsto (fun k => 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero |>.comp hN_top).const_mul_atTop (by positivity : 0 < β ^ 4))
    simpa using (h1.add h2).mul_const M₂
  have hν'p : ∀ k, IsProbabilityMeasure (ν' (ψ k)) := fun k => inferInstance
  have hμp : ∀ k a, IsProbabilityMeasure (μbar (ψ k) a) := fun k a => inferInstance
  refine tendsto_transportCost_of_empirical_coupling (P := fun k => P (ψ k))
    (emp := fun k => ν_emp (ψ k)) (bar := fun k => μbar (ψ k)) (θ := fun k => ν' (ψ k))
    (G := fun _ a => ∀ x y, 0 < a x y) (C₁ := ENNReal.ofReal (1 / (2 * β) + 1 / β ^ 2))
    (C₂ := ENNReal.ofReal (16 * (1 / (2 * β) + 1 / β ^ 2))) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top
    (by simpa using ENNReal.tendsto_ofReal hcoef) (h751_w.comp hψ.tendsto_atTop) hν_lim
    (hN_ev.mono fun k ⟨hγ, hN1⟩ => ae_transportCost_edist_sq_muBar_muPrime_le hβ0 hN1 hγ)
    (hN_ev.mono fun k ⟨hγ, hN1⟩ a ha_pos hΔ1 => ?_)
  have : Nonempty (Fin (ψ k)) := ⟨⟨0, hN1⟩⟩
  -- The second moment of the empirical measure is at most `M₂`, because `Δ(ν, ν_emp a) ≤ 1`.
  have hw2_le : (ψ k : ℝ)⁻¹ * ∑ i : Fin (ψ k), rowRatio[a](Finset.univ, Finset.univ, i) ^ 2 ≤
      M₂ := by
    simpa only [Fintype.card_fin] using inv_card_mul_sum_sq_le_of_transportCost_le_one hν_mom
      ((transportCost_edist_sq_comm _ _).trans_le hΔ1)
  refine (hBν hγ (w := fun i : Fin (ψ k) => rowRatio[a](Finset.univ, Finset.univ, i))
    (fun i => div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha_pos x y).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => (ha_pos x y).le))).trans
    (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_left hw2_le (by positivity)

/-- **Uniqueness of fixed points** of the cavity operator pair `(A, B)` when
`128 L₂ β (β + 2) < 1` (Step 1 of Theorem 7.1.2). -/
private theorem eq_of_isRowRatioLimitLaw_and_isColumnRatioLimitLaw
    {α α₀ β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ_contr : 128 * L₂ * β * (β + 2) < 1) (hα₀_mean : α₀ / 4 ≤ α / (1 + α))
    {p₁ p₂ : Measure ℝ × Measure ℝ}
    [IsProbabilityMeasure p₁.1] [IsProbabilityMeasure p₁.2]
    [IsProbabilityMeasure p₂.1] [IsProbabilityMeasure p₂.2]
    (hμ1s : p₁.1 (Icc (0 : ℝ) 1) = 1) (hμ1m : ∫ x, x ∂p₁.1 = α / (1 + α))
    (hν1s : p₁.2 (Ici (0 : ℝ)) = 1) (hν12 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂p₁.2 < ⊤)
    (hA1 : IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ p₁.1 p₁.2)
    (hB1 : IsColumnRatioLimitLaw β p₁.2 p₁.1)
    (hμ2s : p₂.1 (Icc (0 : ℝ) 1) = 1) (hμ2m : ∫ x, x ∂p₂.1 = α / (1 + α))
    (hA2 : IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ p₂.1 p₂.2)
    (hB2 : IsColumnRatioLimitLaw β p₂.2 p₂.1) :
    p₁ = p₂ := by
  rcases p₁ with ⟨μ₁, ν₁⟩
  rcases p₂ with ⟨μ₂, ν₂⟩
  have hΔν : transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ ν₂ ≤
      ENNReal.ofReal (4 * L₂ * β ^ 3) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ := by
    have h := transportCost_edist_sq_le_of_isRowRatioLimitLaw hα le_rfl hβ0 hμ1s
      (hμ1m ▸ hα₀_mean) hA1 hA2
    simpa only [hμ1m, hμ2m, sub_self, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero,
      zero_add] using h
  have hΔμ : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ ≤
      ENNReal.ofReal (64 * (1 / (2 * β) + 1 / β ^ 2)) *
        transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ ν₂ :=
    transportCost_edist_sq_le_of_isColumnRatioLimitLaw hβ0 hν1s hν12.ne hB1 hB2
  have hcontr : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ ≤
      ENNReal.ofReal (128 * L₂ * β * (β + 2)) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ := by
    refine hΔμ.trans ((mul_le_mul_right hΔν _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp; ring
  have hfin : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ ≠ ⊤ := by
    have hmom (θ : Measure ℝ) [IsProbabilityMeasure θ] (hθ : θ (Icc (0 : ℝ) 1) = 1) :
        ∫⁻ x, edist x 0 ^ 2 ∂θ < ⊤ := by
      simpa only [edist_zero_right, ENNReal.rpow_two] using
        (lintegral_enorm_rpow_le_one_of_measure_Icc hθ zero_le_two).trans_lt ENNReal.one_lt_top
    exact ((transportCost_edist_sq_le_two_mul_lintegral_add μ₁ μ₂ 0).trans_lt
      (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hmom μ₁ hμ1s, hmom μ₂ hμ2s⟩))).ne
  have hμ0 : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ = 0 :=
    eq_zero_of_le_mul_self hfin (ENNReal.ofReal_lt_one.2 hβ_contr) hcontr
  have hν0 : transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ ν₂ = 0 := by
    rw [hμ0, mul_zero] at hΔν; exact le_antisymm hΔν zero_le
  exact Prod.ext (eq_of_transportCost_edist_sq_eq_zero hμ0)
    (eq_of_transportCost_edist_sq_eq_zero hν0)

/-- Support and probability properties of the auxiliary column-ratio law `μ'_N`. -/
theorem isProbabilityMeasure_and_support_muPrime {α β : ℝ} (hβ0 : 0 < β) (N : ℕ) :
    let M := ⌊(N : ℝ) * (1 + α)⌋₊
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ' : Measure ℝ :=
      (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
    IsProbabilityMeasure μ' ∧ μ' (Icc (0 : ℝ) 1) = 1 := by
  intro M P Qu μ'
  have hS : Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin N → ℝ) =>
      ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k)) := by fun_prop
  have hprob : IsProbabilityMeasure μ' := inferInstance
  have hγ0 : 0 ≤ β * (N : ℝ) := by positivity
  have hprod : ∀ᵐ p ∂(P.prod Qu), (∀ x y, 0 < p.1 x y) ∧ (∀ k, 0 < p.2 k) :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_forall_forall_pos_weightMatrixLaw hγ0)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_forall_pos_pi_weightLaw hγ0))
  have hsupp : μ' (Icc (0 : ℝ) 1) = 1 :=
    measure_map_inv_one_add_Icc hS.aemeasurable (hprod.mono fun p ⟨h1, h2⟩ =>
        sum_nonneg fun k _ => mul_nonneg (h2 k).le (div_nonneg
          (Finset.embeddingSum_nonneg fun x _ y _ => (h1 x y).le)
          (Finset.embeddingSum_nonneg fun x _ y _ => (h1 x y).le)))
  exact ⟨hprob, hsupp⟩

/-- Support and uniform fourth-moment bound for the auxiliary row-ratio law `ν'_N`. -/
theorem isProbabilityMeasure_and_moment_nuPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) {N : ℕ} (hγ : 1 ≤ β * (N : ℝ)) (hMN : N ≤ ⌊(N : ℝ) * (1 + α)⌋₊)
    (hs : α * (N : ℝ) / 2 + 2 ≤ ((⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) : ℝ)) :
    let M := ⌊(N : ℝ) * (1 + α)⌋₊
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let ν' : Measure ℝ :=
      (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    IsProbabilityMeasure ν' ∧ ν' (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν' ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
  intro M P Qw ν'
  have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
  have hN0 : 0 < (N : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 hγ0
  have hfm : Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) =>
      (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) := by fun_prop
  have hprob : IsProbabilityMeasure ν' := inferInstance
  have hPpos : ∀ᵐ a ∂P, ∀ x y, 0 < a x y := ae_forall_forall_pos_weightMatrixLaw hγ0.le
  have hprod : ∀ᵐ p ∂(P.prod Qw), (∀ x y, 0 < p.1 x y) ∧ (∀ j, 0 < p.2 j) :=
    (Measure.quasiMeasurePreserving_fst.ae hPpos).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_forall_pos_pi_weightLaw hγ0.le))
  have hsupp : ν' (Ici (0 : ℝ)) = 1 := by
    rw [Measure.map_apply hfm measurableSet_Ici, ← measure_univ (μ := P.prod Qw)]
    refine measure_congr (hprod.mono fun p ⟨h1, h2⟩ => ?_)
    simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
    exact inv_nonneg.2 (sum_nonneg fun j _ => mul_nonneg (h2 j).le (div_nonneg
      (Finset.embeddingSum_nonneg fun x _ y _ => (h1 x y).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => (h1 x y).le)))
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν' ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
    rw [lintegral_map (continuous_enorm.measurable.pow_const 4) hfm,
      lintegral_prod (f := fun p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) =>
        ‖(∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹‖ₑ ^ (4 : ℝ))
        (((continuous_enorm.measurable.pow_const 4).comp hfm)).aemeasurable]
    have hinner : ∀ᵐ a ∂P,
        ∫⁻ r, ‖(∑ j : Fin M, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹‖ₑ ^ (4 : ℝ) ∂Qw ≤
          ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
      filter_upwards [hPpos] with a ha
      have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
      let u : Fin M → ℝ := fun j => colRatio[a](Finset.univ, Finset.univ, j)
      have hu0 : 0 ≤ u := fun j => embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le
      have hu1 : u ≤ 1 := fun j => embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le
      have husum : α * (N : ℝ) / 2 ≤ ∑ j : Fin M, u j := by
        have := sum_embeddingSum_erase_div (S := Finset.univ) (T := Finset.univ) a hZ
        simp only [Finset.card_univ, Fintype.card_fin] at this
        rw [this]; linarith
      refine (lintegral_enorm_inv_sum_pow_four_le hγ hu0 hu1 husum (by nlinarith)).trans_eq ?_
      congr 3
      field_simp; ring
    calc ∫⁻ a, ∫⁻ r, ‖(∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹‖ₑ ^ (4 : ℝ) ∂Qw ∂P
        ≤ ∫⁻ _ : Fin N → Fin M → ℝ, ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) ∂P :=
          lintegral_mono_ae hinner
      _ = ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by simp
  exact ⟨hprob, hsupp, hmom⟩

/-- Mean identification for any `Δ`-limit `μ` of a subsequence `μ' (ψ k)`:
by Theorem 7.5.1 and (7.26), `∫ x d(μ_emp N) = (M N - N) / M N → α / (1 + α)`, so
`∫ x dμ = α / (1 + α)`. -/
private lemma integral_eq_div_one_add_of_tendsto_muPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμs : μ (Icc (0 : ℝ) 1) = 1)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_u : Tendsto (fun N : ℕ =>
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun j : Fin M => colRatio[a](Finset.univ, Finset.univ, j))) μ' ∂P)
      atTop (𝓝 0))
    (hμ_lim : Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ) atTop (𝓝 0)) :
    ∫ x, x ∂μ = α / (1 + α) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
  let μ_emp (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
  let μ' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qu N)).map (fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
  have hμ'p : ∀ N, IsProbabilityMeasure (μ' N) := fun N => inferInstance
  have hlim := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
    ((h751_u.comp hψ.tendsto_atTop).add hμ_lim) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rw [add_zero, mul_zero] at hlim
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
    (f := fun k => ENNReal.ofReal
      ((((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ) - ∫ x, x ∂μ) ^ 2)) (by
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_natFloor_mul_one_add_sizes hα hβ0)]
      with k ⟨hγ, hN2, hMN, _⟩
    refine ofReal_sq_sub_integral_le (θ := μ' (ψ k)) (emp := μ_emp (ψ k)) (P := P (ψ k))
      (integrable_id_of_measure_Icc hμs)
      ((ae_forall_forall_pos_weightMatrixLaw (zero_le_one.trans hγ)).mono fun a ha => ?_)
    have : Nonempty (Fin (M (ψ k))) := ⟨⟨0, (Nat.succ_pos _).trans_le hMN⟩⟩
    refine ⟨inferInstance, integrable_empiricalMeasure _ _, ?_⟩
    rw [integral_empiricalMeasure _ fun x => x, Fintype.card_fin, smul_eq_mul]
    exact inv_mul_sum_colRatio_eq ((Nat.le_add_right _ 2).trans hMN) ha)
  have h1 := ENNReal.tendsto_ofReal ((((tendsto_natCast_floor_sub_div_floor hα).comp
    hψ.tendsto_atTop).sub_const (∫ x, x ∂μ)).pow 2)
  have h2 := ENNReal.ofReal_eq_zero.1 (tendsto_nhds_unique h1 h0)
  exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))).symm

/-- Subsequence compactness and fixed-point identification for Theorem 7.1.2:
every strictly increasing subsequence `ψ` admits a further subsequence `ψ ∘ φ` along which
`μ'` and `ν'` converge in `Δ` to a fixed point `(μ, ν)` of `(A, B)`. -/
private lemma exists_subseq_fixedPoint_of_strictMono
    {α β K₁ L₁ L₂ C₄ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    (hOpA_ex : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      μ (Icc (0 : ℝ) 1) = 1 → min α 1 / 4 ≤ ∫ x, x ∂μ →
      ∃ Aμ : Measure ℝ, IsProbabilityMeasure Aμ ∧ Aμ (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂Aμ ≤ ENNReal.ofReal C₄ ∧
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ Aμ)
    (hOpB_ex : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ν (Ici (0 : ℝ)) = 1 → ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ →
      ∃ Bν : Measure ℝ, IsProbabilityMeasure Bν ∧ Bν (Icc (0 : ℝ) 1) = 1 ∧
        IsColumnRatioLimitLaw β ν Bν)
    (h751_u : Tendsto (fun N : ℕ =>
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun j : Fin M => colRatio[a](Finset.univ, Finset.univ, j))) μ' ∂P)
      atTop (𝓝 0))
    (h751_w : Tendsto (fun N : ℕ =>
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
      let ν' := (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))) ν' ∂P)
      atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let μ' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Qu N)).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
    let ν' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Qw N)).map (fun p =>
        (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    ∃ (φ : ℕ → ℕ) (μ ν : Measure ℝ), StrictMono φ ∧
      IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) ∧
      IsProbabilityMeasure ν ∧ ν (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) ∧
      IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν ∧
      IsColumnRatioLimitLaw β ν μ ∧
      Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' (ψ (φ k))) μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ (φ k))) ν)
        atTop (𝓝 0) := by
  intro M P Qu Qw μ' ν'
  have hα₀_mean := min_one_div_four_lt_div_one_add hα
  have hμ'_props : ∀ N, IsProbabilityMeasure (μ' N) ∧ (μ' N) (Icc (0 : ℝ) 1) = 1 := fun N =>
    isProbabilityMeasure_and_support_muPrime hβ0 N
  have hν'_props : ∀ᶠ N in atTop,
      IsProbabilityMeasure (ν' N) ∧ (ν' N) (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(ν' N) ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) :=
    (eventually_natFloor_mul_one_add_sizes hα hβ0).mono fun N ⟨hγ, _, hMN1, _, hs, _⟩ =>
      isProbabilityMeasure_and_moment_nuPrime hα hβ0 hβ80 hγ
        ((Nat.le_add_right N 2).trans hMN1) (by linarith)
  obtain ⟨k₀, hk₀'⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually hν'_props)
  let ψ' : ℕ → ℕ := fun k => ψ (k + k₀)
  have hψ' : StrictMono ψ' := hψ.comp (strictMono_id.add_const k₀)
  have hk₀ : ∀ k, IsProbabilityMeasure (ν' (ψ' k)) ∧ (ν' (ψ' k)) (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(ν' (ψ' k)) ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) :=
    fun k => hk₀' (k + k₀) (Nat.le_add_left k₀ k)
  have hμ'_prob : ∀ k, IsProbabilityMeasure (μ' (ψ' k)) := fun k => (hμ'_props (ψ' k)).1
  have hν'_prob : ∀ k, IsProbabilityMeasure (ν' (ψ' k)) := fun k => (hk₀ k).1
  have hμ'_mom : ∀ k, ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(μ' (ψ' k)) ≤ 1 := fun k =>
    lintegral_enorm_rpow_le_one_of_measure_Icc (hμ'_props (ψ' k)).2 (by norm_num)
  obtain ⟨φ₁, μ, hφ₁, hμp, -, hμ_cl, hμ_lim⟩ :=
    exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.one_ne_top
      (fun k => μ' (ψ' k)) hμ'_mom
  obtain ⟨φ₂, ν, hφ₂, hνp, hν_mom, hν_cl, hν_lim⟩ :=
    exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.ofReal_ne_top
      (fun k => ν' (ψ' (φ₁ k))) (fun k => (hk₀ (φ₁ k)).2.2)
  let φ : ℕ → ℕ := fun k => φ₁ (φ₂ k) + k₀
  have hφ : StrictMono φ := (hφ₁.comp hφ₂).add_const k₀
  have hμ_lim' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
      (μ' (ψ (φ k))) μ) atTop (𝓝 0) := hμ_lim.comp hφ₂.tendsto_atTop
  have hν_lim' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
      (ν' (ψ (φ k))) ν) atTop (𝓝 0) := hν_lim
  have hμs : μ (Icc (0 : ℝ) 1) = 1 := hμ_cl (Icc 0 1) isClosed_Icc fun k => (hμ'_props (ψ' k)).2
  have hνs : ν (Ici (0 : ℝ)) = 1 := hν_cl (Ici 0) isClosed_Ici fun k => (hk₀ (φ₁ k)).2.1
  have hμ_mean : ∫ x, x ∂μ = α / (1 + α) :=
    integral_eq_div_one_add_of_tendsto_muPrime hα hβ0 hμs (hψ.comp hφ) h751_u hμ_lim'
  have hIsA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν := by
    obtain ⟨Aμ, hAμp, _, _, hAμ⟩ := hOpA_ex hμs (hμ_mean ▸ hα₀_mean.le)
    have hν'_Aμ := tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq hα hβ0 hβ80
      hμ_mean hAμ (hψ.comp hφ) h751_u hμ_lim'
    rw [eq_of_tendsto_transportCost_edist_sq hν_lim' hν'_Aμ]
    intro N m hN hNm hm u hu0 hu1 hmean
    exact hAμ hN hNm hm hu0 hu1 hmean
  have hν_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ :=
    lintegral_rpow_lt_top_of_exponent_le zero_le_two (by norm_num)
      (hν_mom.trans_lt ENNReal.ofReal_lt_top)
  have hIsB : IsColumnRatioLimitLaw β ν μ := by
    obtain ⟨Bν, hBνp, _, hBν⟩ := hOpB_ex hνs hν_mom2.ne
    have hμ'_Bν := tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq hβ0
      hν_mom2.ne hBν (hψ.comp hφ) h751_w hν_lim'
    rw [eq_of_tendsto_transportCost_edist_sq hμ_lim' hμ'_Bν]
    intro N hN w hw0
    exact hBν hN hw0
  exact ⟨φ, μ, ν, hφ, hμp, hμs, hμ_mean, hνp, hνs, hν_mom, hIsA, hIsB, hμ_lim', hν_lim'⟩

/-- The range of `β` for Theorem 7.1.2: below the threshold `β₁` of Theorem 7.5.1 and the
threshold of Proposition 7.6.2, and small enough for the contraction `128 L₂ β (β + 2) < 1`. -/
private lemma exists_threshold_fixedPoint {α β₁ L₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁)
    (hL₂ : 0 ≤ L₂) :
    ∃ β₀ > 0, ∀ β ≤ β₀, 0 < β → β ≤ β₁ ∧ β ≤ min α 1 / 160 ∧ β ≤ α / 80 ∧
      128 * L₂ * β * (β + 2) < 1 := by
  have hα₀ : 0 < min α 1 := lt_min hα one_pos
  refine ⟨min β₁ (min (min α 1 / 160) (1 / (512 * L₂ + 1))), by positivity, fun β hβ hβ0 => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 hβ
  obtain ⟨h2, h3⟩ := le_min_iff.1 h2
  have h4 : β * (512 * L₂ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h3
  refine ⟨h1, h2, by linarith [min_le_left α 1], ?_⟩
  have h5 : 128 * L₂ * β * (β + 2) ≤ 128 * L₂ * β * 4 := by
    gcongr; linarith [min_le_right α 1]
  linarith

/-- **Talagrand, Theorem 7.1.2 (existence, uniqueness, and `Δ`-convergence of the cavity laws).**
For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, with
`M(N) = ⌊N(1 + α)⌋` and weights `a(i, j) = exp (-β N c(i, j))`:

1. There is a pair `(μ, ν)` of probability measures on `ℝ` that solves (7.11):
   * `μ` is supported on `[0, 1]` with mean `∫ x dμ = α / (1 + α)`, and `ν` on `[0, ∞)`;
   * `ν = A(μ)` (satisfying the sampling-operator approximation (7.82) of Proposition 7.6.2);
   * `μ = B(ν)` (satisfying the sampling-operator approximation (7.87) of Proposition 7.6.5).

   Moreover `ν` has a finite second moment. This follows from `ν = A(μ)`
   (`lintegral_enorm_sq_lt_top_of_isRowRatioLimitLaw`).
2. The solution of (7.11) is unique: if `μ₂` is a probability measure on `[0, 1]` with mean
   `α / (1 + α)` and `ν₂` a probability measure with `ν₂ = A(μ₂)` and `μ₂ = B(ν₂)`, then
   `(μ₂, ν₂) = (μ, ν)`. The relation `ν₂ = A(μ₂)` may hold with any constants in (7.82), and
   nothing is assumed about the support or the moments of `ν₂`.
3. The auxiliary laws converge in `Δ`: `Δ(μ'_N, μ) → 0` and `Δ(ν'_N, ν) → 0`.
4. The laws of the cavity ratios converge in `Δ` (stronger than weak convergence, (7.12)):
   * for any column selection `j N`, `Δ(L(u_{N, M(N)}(j N)), μ) → 0`;
   * for any row selection `i N`, `Δ(L(w_{N, M(N)}(i N)), ν) → 0`.

This formalizes Theorem 7.1.2 in the sampling-operator form of gate G4. The proof uses
Propositions 7.6.2 and 7.6.5 and the versions of Propositions 7.6.4 and 7.6.6 along subsequences.
It holds for all `α > 0` (removing the book's `α ≤ 1` restriction, gate G3). -/
theorem existsUnique_assignment_fixedPoint_and_tendsto {α : ℝ} (hα : 0 < α) :
    ∃ (K₁ L₁ L₂ : ℝ), 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀,
      let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
      let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
      let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
      let μ' (N : ℕ) : Measure ℝ :=
        ((P N).prod (Qu N)).map (fun p =>
          (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      let ν' (N : ℕ) : Measure ℝ :=
        ((P N).prod (Qw N)).map (fun p =>
          (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      ∃ μ ν : Measure ℝ,
        IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) ∧
        IsProbabilityMeasure ν ∧ ν (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ ∧
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν ∧
        IsColumnRatioLimitLaw β ν μ ∧
        (∀ (K L L' : ℝ) (μ₂ ν₂ : Measure ℝ), IsProbabilityMeasure μ₂ →
          μ₂ (Icc (0 : ℝ) 1) = 1 → ∫ x, x ∂μ₂ = α / (1 + α) → IsProbabilityMeasure ν₂ →
          IsRowRatioLimitLaw α (min α 1) (1 + α) β K L L' μ₂ ν₂ →
          IsColumnRatioLimitLaw β ν₂ μ₂ → μ₂ = μ ∧ ν₂ = ν) ∧
        Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μ) atTop (𝓝 0) ∧
        Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν) atTop (𝓝 0) ∧
        (∀ (j : ∀ N, 0 < M N → Fin (M N)),
          Tendsto (fun N =>
            if hM : 0 < M N then
              transportCost (fun x y : ℝ => edist x y ^ 2)
                ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
            else 0) atTop (𝓝 0)) ∧
        (∀ (i : ∀ N, 0 < N → Fin N),
          Tendsto (fun N =>
            if hN : 0 < N then
              transportCost (fun x y : ℝ => edist x y ^ 2)
                ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
            else 0) atTop (𝓝 0)) := by
  have hα₀_mean := (min_one_div_four_lt_div_one_add hα).le
  obtain ⟨K₁, L₁, L₂, C₄, hK₁, hL₁, hL₂, -, hOpA⟩ :=
    exists_isRowRatioLimitLaw α (min α 1) (1 + α) hα (lt_min hα one_pos) le_rfl
  obtain ⟨β₁, hβ₁, h751⟩ := tendsto_lintegral_transportCost_empirical_u_and_w hα
  obtain ⟨β₀, hβ₀, hβ_le⟩ := exists_threshold_fixedPoint hα hβ₁ hL₂
  refine ⟨K₁, L₁, L₂, hK₁, hL₁, hL₂, β₀, hβ₀, fun β ⟨hβ0, hβ⟩ => ?_⟩
  obtain ⟨hβ_751, hβ_160, hβ_80, hβ_contr⟩ := hβ_le β hβ hβ0
  intro M P Qu Qw μ' ν'
  obtain ⟨hOpA_ex, -⟩ := hOpA hβ0 hβ_160
  obtain ⟨h751_u, h751_w⟩ := h751 β ⟨hβ0, hβ_751⟩
  have hμ'p : ∀ N, IsProbabilityMeasure (μ' N) := fun N => inferInstance
  have hν'p : ∀ N, IsProbabilityMeasure (ν' N) := fun N => inferInstance
  -- Every subsequence of `(μ', ν')` has a further subsequence that converges to a fixed point.
  have hsubseq := fun (ψ : ℕ → ℕ) (hψ : StrictMono ψ) =>
    exists_subseq_fixedPoint_of_strictMono hα hβ0 hβ_80 hOpA_ex
      (exists_isColumnRatioLimitLaw hβ0).1 h751_u h751_w hψ
  obtain ⟨_, μ, ν, -, hμp, hμs, hμm, hνp, hνs, -, hA, hB, -, -⟩ := hsubseq id strictMono_id
  have hν2 := lintegral_enorm_sq_lt_top_of_isRowRatioLimitLaw (lt_min hα one_pos)
    ((min_le_right α 1).trans (by norm_num)) (by linarith) hβ0 hβ_160 hμs hA
  -- The fixed point is unique, so all these subsequences have the same limit.
  have huniq : ∀ {μ₂ ν₂ : Measure ℝ}, IsProbabilityMeasure μ₂ → μ₂ (Icc (0 : ℝ) 1) = 1 →
      ∫ x, x ∂μ₂ = α / (1 + α) → IsProbabilityMeasure ν₂ →
      IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ₂ ν₂ →
      IsColumnRatioLimitLaw β ν₂ μ₂ → μ₂ = μ ∧ ν₂ = ν := fun {μ₂ ν₂} _ hs hm _ hA₂ hB₂ =>
    Prod.ext_iff.1 (eq_of_isRowRatioLimitLaw_and_isColumnRatioLimitLaw (p₁ := (μ, ν))
      (p₂ := (μ₂, ν₂)) hα hβ0 hβ_contr hα₀_mean hμs hμm hνs hν2 hA hB hs hm hA₂ hB₂).symm
  have hfull : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' (ψ (φ k))) μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ (φ k))) ν)
        atTop (𝓝 0) := fun ψ hψ => by
    obtain ⟨φ, μ₁, ν₁, hφ, hp, hs, hm, hp', -, -, hA₁, hB₁, h⟩ := hsubseq ψ hψ
    obtain ⟨rfl, rfl⟩ := huniq hp hs hm hp' hA₁ hB₁
    exact ⟨φ, hφ, h⟩
  have hμ'_lim : Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μ)
      atTop (𝓝 0) := tendsto_of_forall_subseq_exists_subseq fun ψ hψ =>
    (hfull ψ hψ).imp fun _ h => ⟨h.1, h.2.1⟩
  have hν'_lim : Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν)
      atTop (𝓝 0) := tendsto_of_forall_subseq_exists_subseq fun ψ hψ =>
    (hfull ψ hψ).imp fun _ h => ⟨h.1, h.2.2⟩
  refine ⟨μ, ν, hμp, hμs, hμm, hνp, hνs, hν2, hA, hB, ?_, hμ'_lim, hν'_lim,
    fun j => tendsto_transportCost_dite_of_tendsto_mid (Eventually.of_forall hμ'p)
      (tendsto_transportCost_law_u_muPrime hα hβ0 hβ_80 j) hμ'_lim,
    fun i => tendsto_transportCost_dite_of_tendsto_mid (Eventually.of_forall hν'p)
      (tendsto_transportCost_law_w_nuPrime hα hβ0 hβ_80 i) hν'_lim⟩
  intro K L L' μ₂ ν₂ hμ₂p hμ₂s hμ₂m hν₂p hA₂ hB₂
  -- The relation `ν₂ = A(μ₂)` does not depend on the constants.
  obtain ⟨ρ, hρp, -, -, hρ⟩ := hOpA_ex hμ₂s (hμ₂m ▸ hα₀_mean)
  obtain rfl := hA₂.eq hα le_rfl hβ0 hμ₂s (hμ₂m ▸ hα₀_mean) hρ
  exact huniq hμ₂p hμ₂s hμ₂m hν₂p hρ hB₂

end MainTheorem

end SpinGlasses

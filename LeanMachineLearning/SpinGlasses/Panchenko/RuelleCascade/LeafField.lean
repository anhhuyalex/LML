/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianIBPRandomWeights
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafLabel

/-!
# The Gaussian field on the leaves of a tree

Let the children of every vertex of a tree have independent standard Gaussian labels `η`. The field
`g α = ∑ i, δ i * leafLabel η α i` on the leaves `α` is a centred Gaussian process with covariance
`E g α g β = ∑ i, 1{i < α ∧ β} δ i ^ 2`, where `α ∧ β` is the number of common vertices: the labels
of two leaves at level `i` are the same variable if and only if the leaves agree up to and including
level `i`. Gaussian integration by parts with random weights
(`SpinGlasses.integral_prod_gibbs_ibp`) therefore applies to the Gibbs measure with the weights
`W α * exp (g α)`, if the random weights `W` are independent of the labels
(`SpinGlasses.integral_gibbs_leafField_ibp`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Fin
open scoped ENNReal NNReal

namespace SpinGlasses

variable {V : Type*} [DecidableEq V] {r : ℕ}

/-- The labels of the leaves `α` at level `i` and `β` at level `j` are the same coordinate of the
family of labels if and only if `i = j` and the leaves agree up to and including level `i`. -/
theorem leafCoordinate_eq_iff (α β : Fin r → V) (i j : Fin r) :
    ((⟨i, Fin.take i i.isLt.le α⟩ : Σ p : ℕ, Fin p → V), α i) =
      ((⟨j, Fin.take j j.isLt.le β⟩ : Σ p : ℕ, Fin p → V), β j) ↔
      i = j ∧ i.val < (prefixOverlap α β).val := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : i = j := Fin.ext (congrArg Sigma.fst h1)
    have htake : Fin.take i i.isLt.le α = Fin.take i i.isLt.le β := eq_of_heq (Sigma.mk.inj h1).2
    refine ⟨rfl, Nat.lt_of_succ_le (le_prefixOverlap α β (i.val + 1) i.isLt fun k hk => ?_)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · exact congrFun htake ⟨k, hk⟩
    · obtain rfl : k = i := Fin.ext hk
      exact h2
  · rintro ⟨rfl, hi⟩
    have htake : Fin.take i i.isLt.le α = Fin.take i i.isLt.le β :=
      (take_eq_take_iff_le_prefixOverlap i.isLt.le α β).2 hi.le
    rw [htake, prefixOverlap_agree α β i hi]

/-- The law of independent standard Gaussian labels of the children of all vertices. -/
local notation "μΛ" => Measure.infinitePi fun _ : Σ p : ℕ, Fin p → V =>
  Measure.infinitePi fun _ : V => gaussianReal 0 1

omit [DecidableEq V] in
/-- The labels of the children of all vertices are independent. -/
private theorem iIndepFun_label :
    iIndepFun (fun (c : (Σ p : ℕ, Fin p → V) × V) (ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ) =>
      ℓ c.1 c.2) μΛ :=
  iIndepFun_uncurry_infinitePi' (μ := fun _ : Σ p : ℕ, Fin p → V => fun _ : V => gaussianReal 0 1)
    (X := fun _ _ x => x) (by fun_prop)

omit [DecidableEq V] in
/-- Every label is a standard Gaussian variable. -/
private theorem hasLaw_label (c : (Σ p : ℕ, Fin p → V) × V) :
    HasLaw (fun ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ => ℓ c.1 c.2) (gaussianReal 0 1) μΛ :=
  hasLaw_eval_infinitePi_infinitePi (fun _ _ => gaussianReal 0 1) c.1 c.2

variable (δ : ℕ → ℝ)

omit [DecidableEq V] in
/-- The field `g α = ∑ i, δ i * leafLabel η α i` is a Gaussian process. -/
theorem isGaussianProcess_leafField : IsGaussianProcess (fun (α : Fin r → V)
    (ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ) => ∑ i : Fin r, δ i * leafLabel ℓ α i) μΛ := by
  classical
  refine (isGaussianProcess_of_iIndepFun_gaussianReal iIndepFun_label
    hasLaw_label).of_isGaussianProcess fun α => ?_
  refine ⟨Finset.univ.image fun i : Fin r => (⟨i, Fin.take i i.isLt.le α⟩, α i),
    ∑ i : Fin r, δ i • ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ => ℝ) ⟨(⟨i, Fin.take i i.isLt.le α⟩, α i),
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, fun ℓ => ?_⟩
  simp [leafLabel_def, Finset.restrict_def]

omit [DecidableEq V] in
/-- The field `g` is centred. -/
theorem integral_leafField (α : Fin r → V) :
    ∫ ℓ, ∑ i : Fin r, δ i * leafLabel ℓ α i ∂μΛ = 0 := by
  have hint (i : Fin r) : Integrable (fun ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ =>
      δ i * leafLabel ℓ α i) μΛ :=
    ((hasLaw_label (⟨i, Fin.take i i.isLt.le α⟩, α i)).hasGaussianLaw.memLp_two.integrable
      one_le_two).const_mul _
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (integral_gaussianReal_coordinate hasLaw_label
    (⟨i, Fin.take i i.isLt.le α⟩, α i))

/-- **The covariance of the field**: `E g α g β = ∑ i, 1{i < α ∧ β} δ i ^ 2`. -/
theorem integral_leafField_mul (α β : Fin r → V) :
    ∫ ℓ, (∑ i : Fin r, δ i * leafLabel ℓ α i) * ∑ i : Fin r, δ i * leafLabel ℓ β i ∂μΛ =
      ∑ i : Fin r, if i.val < (prefixOverlap α β).val then δ i ^ 2 else 0 := by
  have hI (i j : Fin r) : Integrable (fun ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ =>
      δ i * leafLabel ℓ α i * (δ j * leafLabel ℓ β j)) μΛ :=
    ((hasLaw_label (⟨i, Fin.take i i.isLt.le α⟩, α i)).hasGaussianLaw.memLp_two.const_mul
      (δ i)).integrable_mul ((hasLaw_label
        (⟨j, Fin.take j j.isLt.le β⟩, β j)).hasGaussianLaw.memLp_two.const_mul (δ j))
  have hc (i j : Fin r) : ∫ ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ,
      δ i * leafLabel ℓ α i * (δ j * leafLabel ℓ β j) ∂μΛ =
        δ i * δ j * (if i = j ∧ i.val < (prefixOverlap α β).val then 1 else 0) := by
    have h := integral_gaussianReal_coordinate_scaled_mul_scaled iIndepFun_label hasLaw_label
      (⟨⟨i, Fin.take i i.isLt.le α⟩, α i⟩ : (Σ p : ℕ, Fin p → V) × V)
      ⟨⟨j, Fin.take j j.isLt.le β⟩, β j⟩ (δ i) (δ j)
    simp only [leafCoordinate_eq_iff] at h
    exact h
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j]
  simp_rw [hc]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i.val < (prefixOverlap α β).val <;> simp [hi, sq]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- **Gaussian integration by parts for the Gibbs measure on the leaves.** Let the random weights
`W z` on the leaves be nonnegative, summable and independent of the labels. For the Gibbs weights
`W z α * exp (g α)`, where the field `g` has the covariance `Q (α ∧ β)`, and a bounded function `Φ`
of the replicas,
`E ⟨Φ g(σ^{k₀})⟩ = E ⟨Φ (∑ k, Q (σ^{k₀} ∧ σ^k) - n Q (σ^{k₀} ∧ σ^{n+1}))⟩`,
where `n` is the number of the replicas. -/
theorem integral_gibbs_leafField_ibp [Countable V] {K E : Type*} [Fintype K] [MeasurableSpace E]
    {ρ : Measure E} [IsFiniteMeasure ρ] (Q : Fin (r + 1) → ℝ)
    (hQ : ∀ m, Q m = ∑ i : Fin r, if i.val < m.val then δ i ^ 2 else 0)
    {W : E → (Fin r → V) → ℝ} (hWm : ∀ a, Measurable fun z => W z a)
    (hW : ∀ᵐ z ∂ρ, (∀ a, 0 ≤ W z a) ∧ Summable (W z)) (k₀ : K)
    {Φ : (K → Fin r → V) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    ∫ p, ∑' σ : K → Fin r → V,
        (∏ k, W p.1 (σ k) * Real.exp (∑ i : Fin r, δ i * leafLabel p.2 (σ k) i) /
          ∑' b, W p.1 b * Real.exp (∑ i : Fin r, δ i * leafLabel p.2 b i)) *
          (Φ σ * ∑ i : Fin r, δ i * leafLabel p.2 (σ k₀) i) ∂(ρ.prod μΛ) =
      ∫ p, ∑' σ : Option K → Fin r → V,
        (∏ o, W p.1 (σ o) * Real.exp (∑ i : Fin r, δ i * leafLabel p.2 (σ o) i) /
          ∑' b, W p.1 b * Real.exp (∑ i : Fin r, δ i * leafLabel p.2 b i)) *
          (Φ (fun k => σ (some k)) * (∑ k, Q (prefixOverlap (σ (some k₀)) (σ (some k))) -
            Fintype.card K * Q (prefixOverlap (σ (some k₀)) (σ none)))) ∂(ρ.prod μΛ) := by
  have hcov (a b : Fin r → V) : Q (prefixOverlap a b) =
      ∫ ℓ, (∑ i : Fin r, δ i * leafLabel ℓ a i) * ∑ i : Fin r, δ i * leafLabel ℓ b i ∂μΛ := by
    rw [integral_leafField_mul, hQ]
  have hvar (a : Fin r → V) :
      ∫ ℓ, (∑ i : Fin r, δ i * leafLabel ℓ a i) ^ 2 ∂μΛ ≤ ∑ i : Fin r, δ i ^ 2 := by
    simp_rw [sq (∑ i : Fin r, δ i * leafLabel _ a i), ← hcov, hQ]
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; positivity]
  have hgm (a : Fin r → V) : Measurable fun ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ =>
      ∑ i : Fin r, δ i * leafLabel ℓ a i := by
    simp only [leafLabel_def]
    fun_prop
  have hgp := isGaussianProcess_leafField (V := V) (r := r) δ
  have hgp2 := hgp.comp_right (fun s : (Fin r → V) ⊕ (Fin r → V) => Sum.elim id id s)
  refine integral_prod_gibbs_ibp ?_ hgm hgm
      (integral_leafField δ) (integral_leafField δ) hvar hvar _ hcov hWm hW k₀ hΦ
  convert hgp2 using 1
  ext s ℓ
  cases s <;> rfl

end SpinGlasses

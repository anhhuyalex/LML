/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByPartsRandomWeights
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafLabel
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# The Gaussian field on the leaves of a tree

Let the children of every vertex of a tree have independent standard Gaussian labels `η`. The field
`g α = ∑ i, δ i * leafLabel η α i` on the leaves `α` is a centred Gaussian process with covariance
`E g α g β = ∑ i, 1{i < α ∧ β} δ i ^ 2`, where `α ∧ β` is the number of common vertices: the labels
of two leaves at level `i` are the same variable if and only if the leaves agree up to and including
level `i`. With vector labels, the fields of the different coordinates are independent copies of
`g` (`SpinGlasses.isGaussianProcess_leafField_pi`, `SpinGlasses.integral_leafField_pi_mul`).
Gaussian integration by parts with random weights
(`ProbabilityTheory.integral_prod_gibbs_ibp`) therefore applies to the Gibbs measure with the
weights `W α * exp (g α)`, if the random weights `W` are independent of the labels
(`SpinGlasses.integral_gibbs_leafField_ibp`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Fin
open scoped ENNReal NNReal Matrix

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

section General

/-! ### Labels with any law -/

variable {T : Type*} [MeasurableSpace T] (τ : ℕ → Measure T) [∀ p, IsProbabilityMeasure (τ p)]

/-- The law of independent labels of the children of all vertices. The labels of the children of a
vertex of level `p` have the law `τ p`. -/
local notation "labels" => Measure.infinitePi fun v : Σ p : ℕ, Fin p → V =>
  Measure.infinitePi fun _ : V => τ (Sigma.fst v)

omit [DecidableEq V] in
/-- The labels of the children of all vertices are independent. -/
theorem iIndepFun_label :
    iIndepFun (fun (c : (Σ p : ℕ, Fin p → V) × V) (ℓ : (Σ p : ℕ, Fin p → V) → V → T) =>
      ℓ c.1 c.2) labels :=
  iIndepFun_uncurry_infinitePi' (μ := fun (v : Σ p : ℕ, Fin p → V) (_ : V) => τ v.1)
    (X := fun _ _ x => x) (by fun_prop)

omit [DecidableEq V] in
/-- The law of one label. -/
theorem hasLaw_label (c : (Σ p : ℕ, Fin p → V) × V) :
    HasLaw (fun ℓ : (Σ p : ℕ, Fin p → V) → V → T => ℓ c.1 c.2) (τ c.1.1) labels :=
  hasLaw_eval_infinitePi_infinitePi (fun (v : Σ p : ℕ, Fin p → V) (_ : V) => τ v.1) c.1 c.2

omit [DecidableEq V] in
/-- A sum of centred functions of the labels on the path to a leaf is centred. -/
theorem integral_sum_comp_leafLabel {f : Fin r → T → ℝ} (hf : ∀ i : Fin r, Integrable (f i) (τ i))
    (h0 : ∀ i : Fin r, ∫ x, f i x ∂τ i = 0) (α : Fin r → V) :
    ∫ ℓ, ∑ i, f i (leafLabel ℓ α i) ∂labels = 0 := by
  have hlaw (i : Fin r) :
      HasLaw (fun ℓ : (Σ p : ℕ, Fin p → V) → V → T => leafLabel ℓ α i) (τ i) labels :=
    hasLaw_label τ ((⟨i, Fin.take i i.isLt.le α⟩, α i) : (Σ p : ℕ, Fin p → V) × V)
  rw [integral_finsetSum _ fun i _ => (hlaw i).integrable_fun_comp (hf i)]
  exact Finset.sum_eq_zero fun i _ =>
    ((hlaw i).integral_comp (hf i).aestronglyMeasurable).trans (h0 i)

/-- **The covariance of two fields on the leaves.**  Let `f i` and `g i` be centred square
integrable functions of the labels. The sums of their values along the paths to the leaves `α` and
`β` have the covariance `∑ i, 1{i < α ∧ β} ∫ f i * g i dτ i`: only the labels on the common part of
the two paths contribute. -/
theorem integral_sum_comp_leafLabel_mul {f g : Fin r → T → ℝ}
    (hf : ∀ i : Fin r, MemLp (f i) 2 (τ i)) (hg : ∀ i : Fin r, MemLp (g i) 2 (τ i))
    (h0 : ∀ i : Fin r, ∫ x, f i x ∂τ i = 0) (α β : Fin r → V) :
    ∫ ℓ, (∑ i, f i (leafLabel ℓ α i)) * ∑ i, g i (leafLabel ℓ β i) ∂labels =
      ∑ i : Fin r, if i.val < (prefixOverlap α β).val then ∫ x, f i x * g i x ∂τ i else 0 := by
  refine (integral_sum_comp_mul_sum_comp_of_iIndepFun (iIndepFun_label τ) (hasLaw_label τ)
    (fun i : Fin r => ((⟨i, Fin.take i i.isLt.le α⟩, α i) : (Σ p : ℕ, Fin p → V) × V))
    (fun j : Fin r => (⟨j, Fin.take j j.isLt.le β⟩, β j)) hf hg h0).trans ?_
  simp only [leafCoordinate_eq_iff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj h.1.symm) (by simp)]
  simp

end General

/-- The law of independent standard Gaussian labels of the children of all vertices. -/
local notation "μΛ" => Measure.infinitePi fun _ : Σ p : ℕ, Fin p → V =>
  Measure.infinitePi fun _ : V => gaussianReal 0 1

omit [DecidableEq V] in
/-- **Linear fields of Gaussian labels form a Gaussian process.**  The labels have Gaussian laws in
a finite-dimensional space `E`, and the field is `∑ i, L s i (label i of α)` with continuous linear
maps `L s i`, for all `s` and all leaves `α`. -/
theorem isGaussianProcess_sum_clm_leafLabel {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    (τ : ℕ → Measure E) [∀ p, IsGaussian (τ p)] (L : S → Fin r → E →L[ℝ] ℝ) :
    IsGaussianProcess (fun (x : S × (Fin r → V)) (ℓ : (Σ p : ℕ, Fin p → V) → V → E) =>
      ∑ i, L x.1 i (leafLabel ℓ x.2 i)) (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V =>
        Measure.infinitePi fun _ : V => τ (Sigma.fst v)) :=
  (iIndepFun.isGaussianProcess_of_hasGaussianLaw (fun c => (hasLaw_label τ c).hasGaussianLaw)
    (iIndepFun_label τ)).sum_clm_comp (fun x : S × (Fin r → V) => L x.1)
      fun x i => (⟨i, Fin.take i i.isLt.le x.2⟩, x.2 i)

section Vector

/-! ### Vectors of independent Gaussian labels -/

variable {ι : Type*} [Fintype ι]

/-- The law of independent labels of the children of all vertices, where every label is a vector of
independent standard Gaussian variables. -/
local notation "μV" => Measure.infinitePi fun _ : Σ p : ℕ, Fin p → V =>
  Measure.infinitePi fun _ : V => Measure.pi fun _ : ι => gaussianReal 0 1

omit [DecidableEq V] in
/-- The fields `∑ i, a s i ⬝ᵥ (label i of α)`, for all `s` and all leaves `α`, form a Gaussian
process. -/
theorem isGaussianProcess_sum_dotProduct_leafLabel {S : Type*} (a : S → Fin r → ι → ℝ) :
    IsGaussianProcess (fun (x : S × (Fin r → V)) (ℓ : (Σ p : ℕ, Fin p → V) → V → ι → ℝ) =>
      ∑ i, a x.1 i ⬝ᵥ leafLabel ℓ x.2 i) μV := by
  convert isGaussianProcess_sum_clm_leafLabel (V := V)
    (fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) (fun s i =>
      ∑ k, a s i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k) using 4
  simp [dotProduct]

omit [DecidableEq V] in
/-- The field `∑ i, a i ⬝ᵥ (label i of α)` is centred. -/
theorem integral_sum_dotProduct_leafLabel (a : Fin r → ι → ℝ) (α : Fin r → V) :
    ∫ ℓ, ∑ i, a i ⬝ᵥ leafLabel ℓ α i ∂μV = 0 :=
  integral_sum_comp_leafLabel (fun _ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (f := fun i x => a i ⬝ᵥ x) (fun i => (memLp_dotProduct_pi_gaussianReal (a i)).integrable
      one_le_two) (fun i => integral_dotProduct_pi_gaussianReal (a i)) α

/-- The covariance of two fields with vector labels: only the labels on the common part of the two
paths contribute. -/
theorem integral_sum_dotProduct_leafLabel_mul (a b : Fin r → ι → ℝ) (α β : Fin r → V) :
    ∫ ℓ, (∑ i, a i ⬝ᵥ leafLabel ℓ α i) * ∑ i, b i ⬝ᵥ leafLabel ℓ β i ∂μV =
      ∑ i : Fin r, if i.val < (prefixOverlap α β).val then a i ⬝ᵥ b i else 0 := by
  simpa only [integral_dotProduct_mul_dotProduct_pi_gaussianReal] using
    integral_sum_comp_leafLabel_mul (fun _ => Measure.pi fun _ : ι => gaussianReal 0 1)
      (f := fun i x => a i ⬝ᵥ x) (g := fun i x => b i ⬝ᵥ x)
      (fun i => memLp_dotProduct_pi_gaussianReal (a i))
      (fun i => memLp_dotProduct_pi_gaussianReal (b i))
      (fun i => integral_dotProduct_pi_gaussianReal (a i)) α β

omit [DecidableEq V] in
/-- **Independent copies of the leaf field.** The fields `∑ p, δ p * (label p of α) i`, one for
each coordinate `i` of vector labels, form a Gaussian process indexed by the leaf and the copy. -/
theorem isGaussianProcess_leafField_pi (δ : ℕ → ℝ) :
    IsGaussianProcess (fun (x : (Fin r → V) × ι) (ℓ : (Σ p : ℕ, Fin p → V) → V → ι → ℝ) =>
      ∑ p : Fin r, δ p * leafLabel ℓ x.1 p x.2) μV := by
  classical
  convert (isGaussianProcess_sum_dotProduct_leafLabel (V := V)
    fun (j : ι) (p : Fin r) => δ p • Pi.single j (1 : ℝ)).comp_right Prod.swap using 3
  simp

omit [DecidableEq V] in
/-- Each copy of the leaf field is centred. -/
theorem integral_leafField_pi (δ : ℕ → ℝ) (x : (Fin r → V) × ι) :
    ∫ ℓ, ∑ p : Fin r, δ p * leafLabel ℓ x.1 p x.2 ∂μV = 0 := by
  classical
  refine (integral_congr_ae (.of_forall fun ℓ => Finset.sum_congr rfl fun p _ => ?_)).trans
    (integral_sum_dotProduct_leafLabel (fun p => δ p • Pi.single x.2 (1 : ℝ)) x.1)
  simp [smul_dotProduct, single_dotProduct]

/-- **The covariance of independent copies of the leaf field.** Two different copies are
uncorrelated, and each copy has the covariance of `integral_leafField_mul`. -/
theorem integral_leafField_pi_mul [DecidableEq ι] (δ : ℕ → ℝ) (α β : Fin r → V) (i j : ι) :
    ∫ ℓ, (∑ p : Fin r, δ p * leafLabel ℓ α p i) * ∑ p : Fin r, δ p * leafLabel ℓ β p j ∂μV =
      if i = j then ∑ p : Fin r, if p.val < (prefixOverlap α β).val then δ p ^ 2 else 0
        else 0 := by
  have h := integral_sum_dotProduct_leafLabel_mul (fun p => δ p • Pi.single i (1 : ℝ))
    (fun p => δ p • Pi.single j (1 : ℝ)) α β
  simp only [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, Pi.smul_apply,
    Pi.single_apply] at h
  refine h.trans ?_
  split_ifs with hij
  · subst hij
    simp [sq]
  · simp

end Vector

variable (δ : ℕ → ℝ)

omit [DecidableEq V] in
/-- The field `g α = ∑ i, δ i * leafLabel η α i` is a Gaussian process. -/
theorem isGaussianProcess_leafField : IsGaussianProcess (fun (α : Fin r → V)
    (ℓ : (Σ p : ℕ, Fin p → V) → V → ℝ) => ∑ i : Fin r, δ i * leafLabel ℓ α i) μΛ :=
  (isGaussianProcess_sum_clm_leafLabel (fun _ => gaussianReal 0 1)
    fun (_ : Unit) (i : Fin r) => δ i • ContinuousLinearMap.id ℝ ℝ).comp_right fun α => ((), α)

omit [DecidableEq V] in
/-- The field `g` is centred. -/
theorem integral_leafField (α : Fin r → V) :
    ∫ ℓ, ∑ i : Fin r, δ i * leafLabel ℓ α i ∂μΛ = 0 :=
  integral_sum_comp_leafLabel (fun _ => gaussianReal 0 1) (f := fun i x => δ i * x)
    (fun i => ((memLp_id_gaussianReal 1).integrable le_rfl).const_mul _)
    (fun i => by rw [integral_const_mul, integral_id_gaussianReal, mul_zero]) α

/-- **The covariance of the field**: `E g α g β = ∑ i, 1{i < α ∧ β} δ i ^ 2`. -/
theorem integral_leafField_mul (α β : Fin r → V) :
    ∫ ℓ, (∑ i : Fin r, δ i * leafLabel ℓ α i) * ∑ i : Fin r, δ i * leafLabel ℓ β i ∂μΛ =
      ∑ i : Fin r, if i.val < (prefixOverlap α β).val then δ i ^ 2 else 0 := by
  have hL (i : Fin r) : MemLp (fun x => δ i * x) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).const_mul _
  have hsq (i : Fin r) : ∫ x, δ i * x * (δ i * x) ∂gaussianReal 0 1 = δ i ^ 2 := by
    simp_rw [show ∀ x, δ i * x * (δ i * x) = δ i ^ 2 * x ^ 2 from fun x => by ring]
    rw [integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one]
  simpa only [hsq] using integral_sum_comp_leafLabel_mul (fun _ => gaussianReal 0 1) hL hL
    (fun i => by rw [integral_const_mul, integral_id_gaussianReal, mul_zero]) α β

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

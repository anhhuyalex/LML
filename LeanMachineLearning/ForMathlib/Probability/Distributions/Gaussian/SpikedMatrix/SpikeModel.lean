/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Posteriors
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalChannel
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Kernel.Posterior
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# The spike-Wigner and spike-Wishart models, posteriors, and replica algebra

This file formalizes Sections 8.1, 8.2, the Problem A dictionary of Section 8.4, and the exact
algebraic steps of Section 8.3 of Krzakala--Zdeborová, *Statistical physics of inference*.

* **General additive Gaussian channel posterior (`ae_eq_posterior_gaussianSignal`):** for any
  nonempty standard Borel space `α`, any finite observation index type `κ`, any probability prior
  `ν` on `α`, and any measurable signal map `g : α → κ → ℝ`, the posterior of `x ∼ ν` given
  independent observations `Y k ∼ N(g x k, 1)` is
  `ν.tilted (fun x => ∑ k, (y k * g x k - g x k ^ 2 / 2))`.
  Both the spike-Wigner posterior (Section 8.2), the spike-Wishart posterior (Section 8.1), and
  the parallel scalar denoising problem (Eq. (8.5)) are instances of this single theorem.
* **Dictionary with Chapter 7 (Problem A):** the partition function of `N` parallel scalar
  denoising channels factors as a product over sites, so its expected log-partition function per
  site equals `scalarChannelFreeEntropy μ (lam * m)`.
* **Exact parts of Section 8.3 (replica method):**
  - the upper-triangular pair sum identity (step (b)), derived from `TauCeti.sum_symmetric_pairs`
    for any finite linear order;
  - the integer-`n` moment identity `𝔼_{x*, ξ}[Z_B^n]` (step (a)), proved by Tonelli and the
    Gaussian MGF (`TauCeti.Probability.integral_exp_mul_sub_gaussianReal`);
  - the real replica-symmetric potential
    `spikeRSFreeEntropy μ lam m = Φ_den(lam * m) - lam * m² / 4` and its derivation from the
    Nishimori potential at `m̂ = lam * m` (noting the real sign convention).

## Main definitions

* `ProbabilityTheory.SymPairs`
* `ProbabilityTheory.spikeWignerZ`
* `ProbabilityTheory.spikeScalarZ`
* `ProbabilityTheory.spikeRSFreeEntropy`
* `ProbabilityTheory.spikeNishiFreeEntropy`

## Main results

* `ProbabilityTheory.ae_eq_posterior_gaussianSignal`
* `ProbabilityTheory.posterior_spikeWigner`
* `ProbabilityTheory.posterior_spikeWishart`
* `ProbabilityTheory.integral_log_spikeScalarZ_div_eq`
* `ProbabilityTheory.sum_symPairs_mul_eq`
* `ProbabilityTheory.integral_pow_spikeWignerZ`
* `ProbabilityTheory.hasDerivAt_spikeNishiFreeEntropy_quad`
* `ProbabilityTheory.spikeNishiFreeEntropy_eq_spikeRSFreeEntropy`

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Sections 8.1--8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Upper-triangular pairs and symmetric sum identities -/

/-- Upper-triangular pairs `(i, j)` with `i ≤ j` in a linear order `ι`. -/
abbrev SymPairs (ι : Type*) [LinearOrder ι] : Type _ :=
  {p : ι × ι // p.1 ≤ p.2}

/-- Splitting a sum over `i ≤ j` into diagonal pairs `i = j` and strictly increasing pairs
`i < j`. -/
theorem sum_symPairs_eq_diag_add_lt {ι G : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid G]
    (f : ι → ι → G) :
    ∑ p : SymPairs ι, f p.val.1 p.val.2 =
      (∑ i : ι, f i i) + ∑ p : {p : ι × ι // p.1 < p.2}, f p.val.1 p.val.2 := by
  classical
  have h1 : ∑ p : SymPairs ι, f p.val.1 p.val.2 =
      ∑ p : ι × ι with p.1 ≤ p.2, f p.1 p.2 :=
    (Finset.sum_subtype _ (by simp) fun p : ι × ι => f p.1 p.2).symm
  have h2 : ∑ p : {p : ι × ι // p.1 < p.2}, f p.val.1 p.val.2 =
      ∑ p : ι × ι with p.1 < p.2, f p.1 p.2 :=
    (Finset.sum_subtype _ (by simp) fun p : ι × ι => f p.1 p.2).symm
  have hdiag : ∑ i : ι, f i i = ∑ p : ι × ι with p.1 = p.2, f p.1 p.2 := by
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp
  rw [h1, h2, hdiag]
  have hdisj : Disjoint (Finset.univ.filter fun p : ι × ι => p.1 = p.2)
      (Finset.univ.filter fun p : ι × ι => p.1 < p.2) :=
    Finset.disjoint_left.2 fun p hp1 hp2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp2.ne hp1
  have hunion : (Finset.univ.filter fun p : ι × ι => p.1 ≤ p.2) =
      (Finset.univ.filter fun p : ι × ι => p.1 = p.2) ∪
        (Finset.univ.filter fun p : ι × ι => p.1 < p.2) := by
    ext p
    simp [le_iff_eq_or_lt]
  rw [hunion, Finset.sum_union hdisj]

/-- **Pair sum identity (Section 8.3, step (b)):** for any finite linear order `ι` and symmetric
kernel `f`, twice the sum over `i ≤ j` equals the full double sum plus the diagonal. -/
theorem two_mul_sum_symPairs_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ι → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ p : SymPairs ι, f p.val.1 p.val.2 = (∑ i, ∑ j, f i j) + ∑ i, f i i := by
  have hsym := TauCeti.sum_symmetric_pairs f hf
  have hsplit := sum_symPairs_eq_diag_add_lt f
  rw [two_nsmul] at hsym
  linarith

/-- **Quadratic pair sum identity (Section 8.3, step (b)):**
`∑_{i ≤ j} a_i a_j = ((∑_i a_i)² + ∑_i a_i²) / 2` on any finite linear order `ι`. -/
theorem sum_symPairs_mul_eq {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι → ℝ) :
    ∑ p : SymPairs ι, a p.val.1 * a p.val.2 = ((∑ i, a i) ^ 2 + ∑ i, a i ^ 2) / 2 := by
  have h := two_mul_sum_symPairs_eq (fun i j => a i * a j) (fun i j => mul_comm _ _)
  simp only [← Finset.sum_mul_sum, ← sq] at h
  linarith

/-- Real cardinality of `SymPairs ι` is `N (N + 1) / 2`. -/
theorem two_mul_card_symPairs {ι : Type*} [Fintype ι] [LinearOrder ι] :
    2 * (Fintype.card (SymPairs ι) : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) := by
  have h := two_mul_sum_symPairs_eq (ι := ι) (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

/-- Upper bound `card (SymPairs ι) ≤ card ι ^ 2`. -/
theorem card_symPairs_le_sq {ι : Type*} [Fintype ι] [LinearOrder ι] :
    (Fintype.card (SymPairs ι) : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
  have h := two_mul_card_symPairs (ι := ι)
  have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ∨ Fintype.card ι = 0 := by
    by_cases h0 : Fintype.card ι = 0
    · exact Or.inr h0
    · exact Or.inl (by exact_mod_cast Nat.pos_of_ne_zero h0)
  rcases h1 with hpos | h0
  · linarith [mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι)]
  · simp [h0] at h ⊢; linarith

/-! ### Spike-Wigner and spike-Wishart models (Sections 8.1 and 8.2) -/

section Models

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The spike-Wigner signal map `x ↦ (√(lam / N) x_i x_j)_{i ≤ j}`. -/
def spikeWignerSignal (lam : ℝ) (x : ι → ℝ) (p : SymPairs ι) : ℝ :=
  √(lam / (Fintype.card ι : ℝ)) * x p.val.1 * x p.val.2

/-- Unfolding lemma for `spikeWignerSignal`. -/
theorem spikeWignerSignal_def (lam : ℝ) (x : ι → ℝ) (p : SymPairs ι) :
    spikeWignerSignal lam x p = √(lam / (Fintype.card ι : ℝ)) * x p.val.1 * x p.val.2 :=
  (rfl)

/-- The spike-Wigner log-likelihood energy `∑ k, (y k * g x k - g x k ^ 2 / 2)` with signal
`g = spikeWignerSignal lam` expands as Eq. (8.2):
`∑_{i ≤ j} [-lam / (2 N) * x_i² x_j² + √(lam / N) * y_{ij} * x_i x_j]`. -/
theorem spikeWignerEnergy_eq {lam : ℝ} (hlam : 0 ≤ lam) (y : SymPairs ι → ℝ) (x : ι → ℝ) :
    (∑ k, (y k * spikeWignerSignal lam x k - spikeWignerSignal lam x k ^ 2 / 2)) =
      ∑ p : SymPairs ι,
        (-lam / (2 * (Fintype.card ι : ℝ)) * x p.val.1 ^ 2 * x p.val.2 ^ 2 +
          √(lam / (Fintype.card ι : ℝ)) * y p * x p.val.1 * x p.val.2) := by
  have hsq : √(lam / (Fintype.card ι : ℝ)) ^ 2 = lam / (Fintype.card ι : ℝ) :=
    sq_sqrt (by positivity)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [spikeWignerSignal_def]
  have h1 : (√(lam / (Fintype.card ι : ℝ)) * x p.val.1 * x p.val.2) ^ 2 =
      lam / (Fintype.card ι : ℝ) * x p.val.1 ^ 2 * x p.val.2 ^ 2 := by
    calc (√(lam / (Fintype.card ι : ℝ)) * x p.val.1 * x p.val.2) ^ 2
        = √(lam / (Fintype.card ι : ℝ)) ^ 2 * x p.val.1 ^ 2 * x p.val.2 ^ 2 := by ring
      _ = lam / (Fintype.card ι : ℝ) * x p.val.1 ^ 2 * x p.val.2 ^ 2 := by rw [hsq]
  rw [h1]; ring

/-- The spike-Wigner partition function `Z_B(lam, x*, ξ)` of Section 8.4 (Eq. (8.10)). -/
def spikeWignerZ (μ : Measure ℝ) (lam : ℝ) (x₀ : ι → ℝ) (ξ : SymPairs ι → ℝ) : ℝ :=
  ∫ x, exp (∑ k, ((spikeWignerSignal lam x₀ k + ξ k) * spikeWignerSignal lam x k -
      spikeWignerSignal lam x k ^ 2 / 2))
    ∂Measure.pi fun _ : ι => μ

/-- Unfolding lemma for `spikeWignerZ`. -/
theorem spikeWignerZ_def (μ : Measure ℝ) (lam : ℝ) (x₀ : ι → ℝ) (ξ : SymPairs ι → ℝ) :
    spikeWignerZ μ lam x₀ ξ =
      ∫ x, exp (∑ k, ((spikeWignerSignal lam x₀ k + ξ k) * spikeWignerSignal lam x k -
          spikeWignerSignal lam x k ^ 2 / 2))
        ∂Measure.pi fun _ : ι => μ :=
  (rfl)

/-- **Spike-Wigner posterior (Section 8.2):** given `Y_{ij} = √(lam/N) x*_i x*_j + ξ_{ij}`
(`i ≤ j`), the posterior of `x` is `(μ^ι).tilted (fun x => ∑ k, (Y k * g x k - g x k ^ 2 / 2))` with
`g = spikeWignerSignal lam`. -/
theorem posterior_spikeWigner (μ : Measure ℝ) [IsProbabilityMeasure μ] (lam : ℝ)
    {κ_ch : Kernel (ι → ℝ) (SymPairs ι → ℝ)} [IsMarkovKernel κ_ch]
    (hκ : ∀ x, κ_ch x =
      Measure.pi fun p : SymPairs ι => gaussianReal (spikeWignerSignal lam x p) 1)
    {η : Kernel (SymPairs ι → ℝ) (ι → ℝ)} [IsMarkovKernel η]
    (hη : ∀ y, η y = (Measure.pi fun _ : ι => μ).tilted ((fun x => ∑ k, (y k * spikeWignerSignal
        lam x k - spikeWignerSignal lam x k ^ 2 / 2)))) :
    η =ᵐ[κ_ch ∘ₘ Measure.pi fun _ : ι => μ] κ_ch†(Measure.pi fun _ : ι => μ) :=
  ae_eq_posterior_gaussianSignal
    (g := spikeWignerSignal lam) (Measurable.of_eval fun p => by
      change Measurable fun x : ι → ℝ =>
        √(lam / (Fintype.card ι : ℝ)) * x p.val.1 * x p.val.2
      fun_prop)
    hκ hη

/-- The spike-Wishart signal map `(u, v) ↦ (√(lam / N) u_i v_j)_{i, j}` on `ι₁ × ι₂`. -/
def spikeWishartSignal {ι₁ ι₂ : Type*} [Fintype ι₂] (lam : ℝ)
    (uv : (ι₁ → ℝ) × (ι₂ → ℝ)) (p : ι₁ × ι₂) : ℝ :=
  √(lam / (Fintype.card ι₂ : ℝ)) * uv.1 p.1 * uv.2 p.2

/-- Unfolding lemma for `spikeWishartSignal`. -/
theorem spikeWishartSignal_def {ι₁ ι₂ : Type*} [Fintype ι₂] (lam : ℝ)
    (uv : (ι₁ → ℝ) × (ι₂ → ℝ)) (p : ι₁ × ι₂) :
    spikeWishartSignal lam uv p = √(lam / (Fintype.card ι₂ : ℝ)) * uv.1 p.1 * uv.2 p.2 :=
  (rfl)

/-- **Spike-Wishart posterior (Section 8.1):** for rectangular observations
`Y_{ij} = √(lam/N) u*_i v*_j + ξ_{ij}`, the posterior of `(u, v)` is
`(μ₁^{ι₁} × μ₂^{ι₂}).tilted (fun uv => ∑ k, (Y k * g uv k - g uv k ^ 2 / 2))` with
`g = spikeWishartSignal lam`. -/
theorem posterior_spikeWishart {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (lam : ℝ)
    {κ_ch : Kernel ((ι₁ → ℝ) × (ι₂ → ℝ)) (ι₁ × ι₂ → ℝ)} [IsMarkovKernel κ_ch]
    (hκ : ∀ uv, κ_ch uv =
      Measure.pi fun p : ι₁ × ι₂ => gaussianReal (spikeWishartSignal lam uv p) 1)
    {η : Kernel (ι₁ × ι₂ → ℝ) ((ι₁ → ℝ) × (ι₂ → ℝ))} [IsMarkovKernel η]
    (hη : ∀ y, η y = ((Measure.pi fun _ : ι₁ => μ₁).prod
      (Measure.pi fun _ : ι₂ => μ₂)).tilted ((fun uv => ∑ k, (y k * spikeWishartSignal lam uv k -
          spikeWishartSignal lam uv k ^ 2 / 2)))) :
    η =ᵐ[κ_ch ∘ₘ ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂))]
      κ_ch†((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) :=
  ae_eq_posterior_gaussianSignal
    (g := spikeWishartSignal lam) (Measurable.of_eval fun p => by
      change Measurable fun uv : (ι₁ → ℝ) × (ι₂ → ℝ) =>
        √(lam / (Fintype.card ι₂ : ℝ)) * uv.1 p.1 * uv.2 p.2
      fun_prop)
    hκ hη

/-! ### Dictionary with Chapter 7 (Problem A, Eqs. (8.5)--(8.8)) -/

/-- The partition function `Z_A` of `N` parallel scalar denoising problems (Eq. (8.6)), with
energy `∑ i, [-s / 2 * x_i² + s * x*_i * x_i + √s * ω_i * x_i]` (Problem A, Eq. (8.6)). -/
def spikeScalarZ (μ : Measure ℝ) (s : ℝ) (x₀ ω : ι → ℝ) : ℝ :=
  ∫ x, exp (∑ k, (√s * x k * (√s * x₀ k + ω k) - s * x k ^ 2 / 2)) ∂Measure.pi fun _ : ι => μ

omit [LinearOrder ι] in
/-- Unfolding lemma for `spikeScalarZ`. -/
theorem spikeScalarZ_def (μ : Measure ℝ) (s : ℝ) (x₀ ω : ι → ℝ) :
    spikeScalarZ μ s x₀ ω =
      ∫ x, exp (∑ k, (√s * x k * (√s * x₀ k + ω k) - s * x k ^ 2 / 2)) ∂Measure.pi fun _ : ι => μ :=
  (rfl)

omit [LinearOrder ι] in
/-- Factorization of `Z_A` as a product of `N` scalar channel partition functions. -/
theorem spikeScalarZ_eq_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (x₀ ω : ι → ℝ) :
    spikeScalarZ μ s x₀ ω = ∏ i : ι, Z[μ, s, (√s * x₀ i + ω i)] := by
  rw [spikeScalarZ_def]
  simp only [Real.exp_sum]
  exact integral_fintype_prod_eq_prod (f := fun i x => exp (√s * x * (√s * x₀ i + ω i) - s * x ^ 2
      / 2))

omit [LinearOrder ι] in
/-- The log of the partition function of `N` parallel scalar denoising channels splits as the sum
over sites of the log of the scalar partition functions. -/
theorem log_spikeScalarZ_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) (x₀ ω : ι → ℝ) :
    log (spikeScalarZ μ s x₀ ω) = ∑ i : ι, log (Z[μ, s, (√s * x₀ i + ω i)]) := by
  rw [spikeScalarZ_eq_prod, Real.log_prod fun i _ => (scalarChannelZ_pos hμ hs _).ne']

/-- At a fixed hidden value `a`, the log-partition function of the scalar channel is integrable
in the Gaussian noise. -/
theorem integrable_log_scalarChannelZ_gaussian (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) (a : ℝ) :
    Integrable (fun ω => log (Z[μ, s, (√s * a + ω)])) (gaussianReal 0 1) := by
  obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_log_Z hμ hs
  refine ((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) c).const_mul
    (C * exp (c * |√s * a|))).mono'
    ((continuous_log_scalarChannelZ hμ hs).comp (continuous_const.add continuous_id)
      |>.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  have h := hb s ⟨hs, le_rfl⟩ (√s * a + ω)
  calc ‖log (Z[μ, s, (√s * a + ω)])‖ ≤ C * exp (c * |√s * a + ω|) := by
        simpa [Real.norm_eq_abs] using h
    _ ≤ C * exp (c * |√s * a|) * exp (c * |ω|) := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          linarith [mul_le_mul_of_nonneg_left (abs_add_le (√s * a) ω) hc])) hC

omit [LinearOrder ι] in
/-- Each site of the parallel scalar problem sees `(x*_i, ω_i)` with law `μ ⊗ N(0, 1)`. -/
theorem measurePreserving_spikeScalar_coord (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i, p.2 i))
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1))
      (μ.prod (gaussianReal 0 1)) :=
  (measurePreserving_eval (fun _ : ι => μ) i).prod
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

omit [LinearOrder ι] in
/-- The log-partition function of the parallel scalar problem is integrable. -/
theorem integrable_log_spikeScalarZ (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => log (spikeScalarZ μ s p.1 p.2))
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  have hfi := integrable_log_scalarChannelZ hμ hμ hs
  simp_rw [log_spikeScalarZ_eq_sum μ hμ hs]
  exact integrable_finsetSum _ fun i _ =>
    (measurePreserving_spikeScalar_coord μ i).integrable_comp_of_integrable
      (g := fun q : ℝ × ℝ => log (Z[μ, s, (√s * q.1 + q.2)])) hfi

omit [LinearOrder ι] in
/-- **Dictionary with Chapter 7 (Problem A, Eq. (8.8)):** the mean log-partition function per
site of `N` parallel scalar denoising channels at SNR `s` equals `scalarChannelFreeEntropy μ s`. -/
theorem integral_log_spikeScalarZ_div_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R s : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) [Nonempty ι] :
    (∫ p : (ι → ℝ) × (ι → ℝ), log (spikeScalarZ μ s p.1 p.2)
      ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) /
        (Fintype.card ι : ℝ) = scalarChannelFreeEntropy μ s := by
  have hfi := integrable_log_scalarChannelZ hμ hμ hs
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hterm (i : ι) :
      ∫ p : (ι → ℝ) × (ι → ℝ), log (Z[μ, s, (√s * p.1 i + p.2 i)])
        ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1) =
        scalarChannelFreeEntropy μ s :=
    (measurePreserving_spikeScalar_coord μ i).integral_comp_of_aestronglyMeasurable
      (g := fun q : ℝ × ℝ => log (Z[μ, s, (√s * q.1 + q.2)]))
      hfi.aestronglyMeasurable
  have hint (i : ι) :
      Integrable (fun p : (ι → ℝ) × (ι → ℝ) => log (Z[μ, s, (√s * p.1 i + p.2 i)]))
        ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) :=
    (measurePreserving_spikeScalar_coord μ i).integrable_comp_of_integrable hfi
  simp_rw [log_spikeScalarZ_eq_sum μ hμ hs]
  rw [integral_finsetSum Finset.univ fun i _ => hint i]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-! ### Exact parts of the replica computation (Section 8.3) -/

/-- The replica-symmetric free entropy potential of the spike-Wigner model:
`Φ_RS(m) = Φ_den(lam * m) - lam * m² / 4`. -/
def spikeRSFreeEntropy (μ : Measure ℝ) (lam m : ℝ) : ℝ :=
  scalarChannelFreeEntropy μ (lam * m) - lam * m ^ 2 / 4

/-- Unfolding lemma for `spikeRSFreeEntropy`. -/
theorem spikeRSFreeEntropy_def (μ : Measure ℝ) (lam m : ℝ) :
    spikeRSFreeEntropy μ lam m = scalarChannelFreeEntropy μ (lam * m) - lam * m ^ 2 / 4 :=
  (rfl)

/-- The Nishimori-symmetric replica potential in the real sign convention (`m̂ ≥ 0` replacing the
book's imaginary `i √m̂`):
`Φ_Nishi(m, m̂) = (lam / 4) * m² - (1 / 2) * m * m̂ + Φ_den(m̂)`. -/
def spikeNishiFreeEntropy (μ : Measure ℝ) (lam m mhat : ℝ) : ℝ :=
  lam / 4 * m ^ 2 - m * mhat / 2 + scalarChannelFreeEntropy μ mhat

/-- Unfolding lemma for `spikeNishiFreeEntropy`. -/
theorem spikeNishiFreeEntropy_def (μ : Measure ℝ) (lam m mhat : ℝ) :
    spikeNishiFreeEntropy μ lam m mhat =
      lam / 4 * m ^ 2 - m * mhat / 2 + scalarChannelFreeEntropy μ mhat :=
  (rfl)

/-- Stationarity of the quadratic part of `Φ_Nishi(m, m̂)` with respect to `m`:
`∂_m Φ_Nishi(m, m̂) = (lam * m - m̂) / 2`, which vanishes at `m̂ = lam * m`. -/
theorem hasDerivAt_spikeNishiFreeEntropy_m (μ : Measure ℝ) (lam m mhat : ℝ) :
    HasDerivAt (fun t => spikeNishiFreeEntropy μ lam t mhat) ((lam * m - mhat) / 2) m := by
  have h : HasDerivAt (fun t : ℝ => lam / 4 * t ^ 2 - t * mhat / 2 +
      scalarChannelFreeEntropy μ mhat) ((lam * m - mhat) / 2) m := by
    refine (((hasDerivAt_pow 2 m).const_mul (lam / 4)).sub
      (((hasDerivAt_id m).mul_const mhat).div_const 2) |>.add_const _).congr_deriv ?_
    ring
  simpa only [spikeNishiFreeEntropy_def] using h

/-- Substituting the stationary value `m̂ = lam * m` into `Φ_Nishi` yields `Φ_RS(m)`. -/
theorem spikeNishiFreeEntropy_eq_spikeRSFreeEntropy (μ : Measure ℝ) (lam m : ℝ) :
    spikeNishiFreeEntropy μ lam m (lam * m) = spikeRSFreeEntropy μ lam m := by
  rw [spikeNishiFreeEntropy_def, spikeRSFreeEntropy_def]
  ring

/-- The integrand of the `n`-replica representation of `Z_B ^ n`, with `s² = lam / N`. -/
local notation "𝐰[" s ", " x₀ ", " xs ", " ξ "]" =>
  exp (∑ p : SymPairs ι,
    (s * ξ p * (∑ α, xs α (Prod.fst (Subtype.val p)) * xs α (Prod.snd (Subtype.val p))) -
      s ^ 2 / 2 * (∑ α, xs α (Prod.fst (Subtype.val p)) ^ 2 *
        xs α (Prod.snd (Subtype.val p)) ^ 2) +
      s ^ 2 * (∑ α, xs α (Prod.fst (Subtype.val p)) * xs α (Prod.snd (Subtype.val p))) *
        x₀ (Prod.fst (Subtype.val p)) * x₀ (Prod.snd (Subtype.val p))))

private theorem spikeWignerZ_pow_eq_integral_replicaWeight (μ : Measure ℝ) [SigmaFinite μ]
    (lam : ℝ) (n : ℕ) (x₀ : ι → ℝ) (ξ : SymPairs ι → ℝ) :
    spikeWignerZ μ lam x₀ ξ ^ n =
      ∫ xs : Fin n → ι → ℝ, 𝐰[√(lam / (Fintype.card ι : ℝ)), x₀, xs, ξ]
        ∂Measure.pi fun _ : Fin n => Measure.pi fun _ : ι => μ := by
  set s := √(lam / (Fintype.card ι : ℝ)) with hs
  rw [spikeWignerZ_def]
  have h1 := integral_fintype_prod_eq_pow (μ := Measure.pi fun _ : ι => μ) (ι := Fin n)
    (f := fun x => exp (∑ k, ((spikeWignerSignal lam x₀ k + ξ k) * spikeWignerSignal lam x k -
        spikeWignerSignal lam x k ^ 2 / 2)))
  simp only [Fintype.card_fin] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun xs => ?_)
  dsimp only
  rw [← Real.exp_sum]
  simp only [spikeWignerSignal_def, ← hs]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc ∑ α : Fin n,
          ((s * x₀ p.val.1 * x₀ p.val.2 + ξ p) * (s * xs α p.val.1 * xs α p.val.2) -
            (s * xs α p.val.1 * xs α p.val.2) ^ 2 / 2)
      = ∑ α : Fin n, (s * ξ p * (xs α p.val.1 * xs α p.val.2) -
          s ^ 2 / 2 * (xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
          s ^ 2 * (xs α p.val.1 * xs α p.val.2) * (x₀ p.val.1 * x₀ p.val.2)) :=
        Finset.sum_congr rfl fun α _ => by ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        ring

/-- For replicas bounded by `R`, the replica weight grows at most exponentially in the noise. -/
private theorem replicaWeight_le {n : ℕ} {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R) (x₀ : ι → ℝ)
    {xs : Fin n → ι → ℝ} (hxs : ∀ α i, |xs α i| ≤ R) (ξ : SymPairs ι → ℝ) :
    𝐰[s, x₀, xs, ξ] ≤
      exp (∑ p : SymPairs ι, s ^ 2 * (n : ℝ) * R ^ 2 * |x₀ p.val.1 * x₀ p.val.2|) *
        ∏ p : SymPairs ι, exp (s * (n : ℝ) * R ^ 2 * |ξ p|) := by
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
  refine exp_le_exp.2 (Finset.sum_le_sum fun p _ => ?_)
  set c := ∑ α : Fin n, xs α p.val.1 * xs α p.val.2 with hc
  have hsum_bd : |c| ≤ (n : ℝ) * R ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (α : Fin n) : |xs α p.val.1 * xs α p.val.2| ≤ R ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hxs α p.val.1) (hxs α p.val.2) (abs_nonneg _) hR
    exact (Finset.sum_le_sum fun α _ => hb α).trans_eq (by simp)
  have hsq_nn : 0 ≤ s ^ 2 / 2 * ∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 : s * ξ p * c ≤ s * (n : ℝ) * R ^ 2 * |ξ p| := by
    calc s * ξ p * c ≤ |s * ξ p * c| := le_abs_self _
      _ = s * |ξ p| * |c| := by rw [abs_mul, abs_mul, abs_of_nonneg hs]
      _ ≤ s * |ξ p| * ((n : ℝ) * R ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : s ^ 2 * c * x₀ p.val.1 * x₀ p.val.2 ≤
      s ^ 2 * (n : ℝ) * R ^ 2 * |x₀ p.val.1 * x₀ p.val.2| := by
    calc _ = s ^ 2 * c * (x₀ p.val.1 * x₀ p.val.2) := by ring
      _ ≤ |s ^ 2 * c * (x₀ p.val.1 * x₀ p.val.2)| := le_abs_self _
      _ = s ^ 2 * |c| * |x₀ p.val.1 * x₀ p.val.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
      _ ≤ s ^ 2 * ((n : ℝ) * R ^ 2) * |x₀ p.val.1 * x₀ p.val.2| := by gcongr
      _ = _ := by ring
  linarith

private theorem integrable_replicaWeight_prod (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} {s R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) (x₀ : ι → ℝ) :
    Integrable (fun q : (SymPairs ι → ℝ) × (Fin n → ι → ℝ) => 𝐰[s, x₀, q.2, q.1])
      ((Measure.pi fun _ : SymPairs ι => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : ι => μ)) := by
  have hR : 0 ≤ R := TauCeti.nonneg_of_ae_abs_le hμ
  have hae : ∀ᵐ xs ∂Measure.pi fun _ : Fin n => Measure.pi fun _ : ι => μ,
      ∀ α : Fin n, ∀ i : ι, |xs α i| ≤ R :=
    Measure.ae_forall_pi_of_ae _ (Measure.ae_forall_pi_of_ae μ hμ)
  have hxi : Integrable (fun ξ : SymPairs ι → ℝ =>
      ∏ p : SymPairs ι, exp (s * (n : ℝ) * R ^ 2 * |ξ p|))
      (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1) :=
    Integrable.fintype_prod (μ := fun _ : SymPairs ι => gaussianReal 0 1)
      (f := fun _ z => exp (s * (n : ℝ) * R ^ 2 * |z|)) fun _ =>
      integrable_exp_mul_abs (X := fun z : ℝ => z) (integrable_exp_mul_gaussianReal _)
        (integrable_exp_mul_gaussianReal _)
  refine ((hxi.const_mul (exp (∑ p : SymPairs ι,
      s ^ 2 * (n : ℝ) * R ^ 2 * |x₀ p.val.1 * x₀ p.val.2|))).comp_fst _).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae] with q hq
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact replicaWeight_le hs hR x₀ hq q.1

/-- The Gaussian integral of the replica weight over the noise. -/
private theorem integral_replicaWeight {n : ℕ} (s : ℝ) (x₀ : ι → ℝ) (xs : Fin n → ι → ℝ) :
    ∫ ξ, 𝐰[s, x₀, xs, ξ] ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1) =
      exp (∑ p : SymPairs ι,
        (s ^ 2 / 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) ^ 2 -
          s ^ 2 / 2 * (∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
          s ^ 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) * x₀ p.val.1 * x₀ p.val.2)) := by
  set c : SymPairs ι → ℝ := fun p => ∑ α : Fin n, xs α p.val.1 * xs α p.val.2 with hc
  set d : SymPairs ι → ℝ := fun p =>
    -(s ^ 2 / 2) * (∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
      s ^ 2 * c p * x₀ p.val.1 * x₀ p.val.2 with hd
  have hfac (ξ : SymPairs ι → ℝ) : 𝐰[s, x₀, xs, ξ] =
      exp (∑ p : SymPairs ι, d p) * ∏ p : SymPairs ι, exp (s * c p * ξ p) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
    exact congrArg Real.exp (Finset.sum_congr rfl fun p _ => by simp only [hd, hc]; ring)
  have hmgf (p : SymPairs ι) :
      ∫ z, exp (s * c p * z) ∂gaussianReal 0 1 = exp (s ^ 2 / 2 * c p ^ 2) := by
    refine (congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * c p)).trans ?_
    rw [NNReal.coe_one]; ring_nf
  simp_rw [hfac, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : SymPairs ι => gaussianReal 0 1)
    (f := fun p z => Real.exp (s * c p * z))]
  simp_rw [hmgf]
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun p _ => by simp only [hd, hc]; ring)

/-- **Exact integer-`n` moment identity (Section 8.3, step (a)):** for a bounded prior `μ`,
any `n : ℕ`, and fixed ground truth `x₀`, the Gaussian expectation of `Z_B(lam, x₀, ξ)^n` equals
`∫ ∏_{α < n} μ^ι(dx^α) exp (∑_{i ≤ j} [(lam / (2 N)) (∑_α x^α_i x^α_j)²
  - (lam / (2 N)) ∑_α (x^α_i)² (x^α_j)² + (lam / N) ∑_α x^α_i x^α_j x₀_i x₀_j])`. -/
theorem integral_pow_spikeWignerZ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R lam : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (n : ℕ) (x₀ : ι → ℝ) :
    ∫ ξ, spikeWignerZ μ lam x₀ ξ ^ n ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1) =
      ∫ xs : Fin n → ι → ℝ,
        exp (∑ p : SymPairs ι,
          (lam / (2 * (Fintype.card ι : ℝ)) *
              (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) ^ 2 -
            lam / (2 * (Fintype.card ι : ℝ)) *
              (∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
            lam / (Fintype.card ι : ℝ) *
              (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) * x₀ p.val.1 * x₀ p.val.2))
        ∂Measure.pi fun _ : Fin n => Measure.pi fun _ : ι => μ := by
  have hs_sq : √(lam / (Fintype.card ι : ℝ)) ^ 2 = lam / (Fintype.card ι : ℝ) :=
    sq_sqrt (by positivity)
  simp_rw [spikeWignerZ_pow_eq_integral_replicaWeight]
  rw [integral_integral_swap (integrable_replicaWeight_prod μ hμ (sqrt_nonneg _) x₀)]
  refine integral_congr_ae (.of_forall fun xs => ?_)
  dsimp only
  rw [integral_replicaWeight, hs_sq]
  exact congrArg Real.exp (Finset.sum_congr rfl fun p _ => by ring)

end Models

end ProbabilityTheory

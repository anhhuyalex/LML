/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IMMSE
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Posteriors
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Kernel.Posterior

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
* `ProbabilityTheory.spikeWignerEnergy`
* `ProbabilityTheory.spikeWignerZ`
* `ProbabilityTheory.spikeWishartEnergy`
* `ProbabilityTheory.spikeScalarEnergy`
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

/-! ### General posterior for additive unit-variance Gaussian channels -/

section GaussianSignalPosterior

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]

/-- Joint log-likelihood energy `∑ k, (y k * g x k - g x k ^ 2 / 2)` for observations
`Y k ∼ N(g x k, 1)`. -/
def gaussianSignalEnergy (g : α → κ → ℝ) (y : κ → ℝ) (x : α) : ℝ :=
  ∑ k : κ, (y k * g x k - g x k ^ 2 / 2)

omit [MeasurableSpace α] in
omit [MeasurableSpace α] in
/-- Unfolding lemma for `gaussianSignalEnergy`. -/
theorem gaussianSignalEnergy_def (g : α → κ → ℝ) (y : κ → ℝ) (x : α) :
    gaussianSignalEnergy g y x = ∑ k : κ, (y k * g x k - g x k ^ 2 / 2) :=
  (rfl)

omit [MeasurableSpace α] in
/-- Factorization of the unit-variance product Gaussian density `∏ k, N(g x k, 1)(y k)`. -/
theorem prod_gaussianPDFReal_signal_eq (g : α → κ → ℝ) (x : α) (y : κ → ℝ) :
    (∏ k : κ, gaussianPDFReal (g x k) 1 (y k)) =
      (√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2) *
        exp (gaussianSignalEnergy g y x) := by
  have hpt (k : κ) : gaussianPDFReal (g x k) 1 (y k) =
      (√(2 * π))⁻¹ * exp (-(y k ^ 2) / 2) * exp (y k * g x k - g x k ^ 2 / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc]
    rw [← exp_add]
    congr 2
    ring
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [gaussianSignalEnergy_def]

/-- **General posterior for an additive unit-variance Gaussian channel:** let `ν` be a
probability prior on a standard Borel space `α`, `g : α → κ → ℝ` measurable, and
`κ_ch x = ∏ k, N(g x k, 1)`. If a Markov kernel `η` satisfies
`η y = ν.tilted (gaussianSignalEnergy g y)` for every `y`, then `η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν`. -/
theorem ae_eq_posterior_gaussianSignal [StandardBorelSpace α] [Nonempty α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → κ → ℝ} (hg : Measurable g)
    {κ_ch : Kernel α (κ → ℝ)} [IsMarkovKernel κ_ch]
    (hκ : ∀ x, κ_ch x = Measure.pi fun k : κ => gaussianReal (g x k) 1)
    {η : Kernel (κ → ℝ) α} [IsMarkovKernel η]
    (hη : ∀ y, η y = ν.tilted (gaussianSignalEnergy g y)) :
    η =ᵐ[κ_ch ∘ₘ ν] κ_ch†ν := by
  let L : α → (κ → ℝ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (∏ k : κ, gaussianPDFReal (g x k) 1 (y k))
  let pre : (κ → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2))
  let Z : (κ → ℝ) → ℝ := fun y => ∫ x, exp (gaussianSignalEnergy g y x) ∂ν
  have hgk (k : κ) : Measurable fun x => g x k := (measurable_pi_apply k).comp hg
  have hEm (y : κ → ℝ) : Measurable (gaussianSignalEnergy g y) :=
    Finset.measurable_sum Finset.univ fun k _ =>
      (measurable_const.mul (hgk k)).sub (((hgk k).pow_const 2).div_const 2)
  have hL_meas : Measurable (Function.uncurry L) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun k _ => ?_)
    have h1 : Measurable fun p : α × (κ → ℝ) => g p.1 k := (hgk k).comp measurable_fst
    have h2 : Measurable fun p : α × (κ → ℝ) => p.2 k :=
      (measurable_pi_apply k).comp measurable_snd
    exact measurable_const.mul (Measurable.exp
      ((((h2.sub h1).pow_const 2).neg).div_const (2 * (1 : ℝ≥0))))
  have hκ_dens (x : α) : κ_ch x = volume.withDensity (L x) := by
    have hpi : Measure.pi (fun k : κ => gaussianReal (g x k) 1) =
        volume.withDensity fun y : κ → ℝ => ∏ k : κ, gaussianPDF (g x k) 1 (y k) := by
      have hsf (k : κ) : SigmaFinite ((volume : Measure ℝ).withDensity
          (gaussianPDF (g x k) 1)) := by
        rw [← gaussianReal_of_var_ne_zero (g x k) one_ne_zero]; infer_instance
      rw [show (fun k : κ => gaussianReal (g x k) 1) =
          fun k : κ => volume.withDensity (gaussianPDF (g x k) 1)
          from funext fun k => gaussianReal_of_var_ne_zero (g x k) one_ne_zero]
      exact TauCeti.pi_withDensity (fun _ : κ => (volume : Measure ℝ))
        (fun k : κ => measurable_gaussianPDF (g x k) 1)
    rw [hκ x, hpi]
    refine congrArg (volume.withDensity ·) (funext fun y => ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun k _ => gaussianPDFReal_nonneg (g x k) 1 (y k)).symm
  have hf_meas (y : κ → ℝ) :
      Measurable fun x => ENNReal.ofReal (exp (gaussianSignalEnergy g y x) / Z y) :=
    ((hEm y).exp.div_const _).ennreal_ofReal
  have hZ_pos (y : κ → ℝ) : 0 < Z y := by
    have hle (x : α) : gaussianSignalEnergy g y x ≤ ∑ k : κ, y k ^ 2 / 2 :=
      Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (g x k - y k)]
    have hint : Integrable (fun x => exp (gaussianSignalEnergy g y x)) ν :=
      (integrable_const (exp (∑ k : κ, y k ^ 2 / 2))).mono' (hEm y).exp.aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.2 (hle x))
    rw [show Z y = ∫ x, exp (gaussianSignalEnergy g y x) ∂ν from rfl,
      integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hint]
    have hsupp : Function.support (fun x => exp (gaussianSignalEnergy g y x)) = Set.univ := by
      ext x; simp [(exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hη_dens (y : κ → ℝ) :
      η y = ν.withDensity fun x => ENNReal.ofReal (exp (gaussianSignalEnergy g y x) / Z y) := by
    ext s hs
    have hle (x : α) : gaussianSignalEnergy g y x ≤ ∑ k : κ, y k ^ 2 / 2 :=
      Finset.sum_le_sum fun k _ => by linarith [sq_nonneg (g x k - y k)]
    have hint : Integrable (fun x => exp (gaussianSignalEnergy g y x)) ν :=
      (integrable_const (exp (∑ k : κ, y k ^ 2 / 2))).mono' (hEm y).exp.aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.2 (hle x))
    rw [hη y, tilted_apply' ν (gaussianSignalEnergy g y) hs, withDensity_apply _ hs]
  refine ae_eq_posterior_of_mul_eq_mul (μ := ν) (ν := ν) (ρ := volume)
    (p := fun _ => 1) (L := L)
    (f := fun y x => ENNReal.ofReal (exp (gaussianSignalEnergy g y x) / Z y))
    (q := fun y => pre y * ENNReal.ofReal (Z y))
    measurable_const hL_meas hf_meas (by simp) hκ_dens hη_dens fun y => .of_forall fun x => ?_
  have hpre : 0 ≤ (√(2 * π))⁻¹ ^ Fintype.card κ * exp (-(∑ k : κ, y k ^ 2) / 2) := by
    positivity
  simp only [one_mul, L, prod_gaussianPDFReal_signal_eq g x y, pre]
  rw [ENNReal.ofReal_mul hpre, mul_assoc, ← ENNReal.ofReal_mul (hZ_pos y).le,
    mul_div_cancel₀ _ (hZ_pos y).ne']

end GaussianSignalPosterior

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

/-- The spike-Wigner log-likelihood energy (Eq. (8.2)):
`∑_{i ≤ j} [-lam / (2 N) * x_i² x_j² + √(lam / N) * y_{ij} * x_i x_j]`. -/
def spikeWignerEnergy (lam : ℝ) (y : SymPairs ι → ℝ) (x : ι → ℝ) : ℝ :=
  gaussianSignalEnergy (spikeWignerSignal lam) y x

/-- Unfolding lemma for `spikeWignerEnergy`. -/
theorem spikeWignerEnergy_def (lam : ℝ) (y : SymPairs ι → ℝ) (x : ι → ℝ) :
    spikeWignerEnergy lam y x = gaussianSignalEnergy (spikeWignerSignal lam) y x :=
  (rfl)

/-- Explicit expansion of `spikeWignerEnergy` matching Eq. (8.2). -/
theorem spikeWignerEnergy_eq {lam : ℝ} (hlam : 0 ≤ lam) (y : SymPairs ι → ℝ) (x : ι → ℝ) :
    spikeWignerEnergy lam y x =
      ∑ p : SymPairs ι,
        (-lam / (2 * (Fintype.card ι : ℝ)) * x p.val.1 ^ 2 * x p.val.2 ^ 2 +
          √(lam / (Fintype.card ι : ℝ)) * y p * x p.val.1 * x p.val.2) := by
  have hsq : √(lam / (Fintype.card ι : ℝ)) ^ 2 = lam / (Fintype.card ι : ℝ) :=
    sq_sqrt (by positivity)
  rw [spikeWignerEnergy_def, gaussianSignalEnergy_def]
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
  ∫ x, exp (spikeWignerEnergy lam (fun p => spikeWignerSignal lam x₀ p + ξ p) x)
    ∂Measure.pi fun _ : ι => μ

/-- Unfolding lemma for `spikeWignerZ`. -/
theorem spikeWignerZ_def (μ : Measure ℝ) (lam : ℝ) (x₀ : ι → ℝ) (ξ : SymPairs ι → ℝ) :
    spikeWignerZ μ lam x₀ ξ =
      ∫ x, exp (spikeWignerEnergy lam (fun p => spikeWignerSignal lam x₀ p + ξ p) x)
        ∂Measure.pi fun _ : ι => μ :=
  (rfl)

/-- **Spike-Wigner posterior (Section 8.2):** given `Y_{ij} = √(lam/N) x*_i x*_j + ξ_{ij}`
(`i ≤ j`), the posterior of `x` is `(μ^ι).tilted (spikeWignerEnergy lam Y)`. -/
theorem posterior_spikeWigner (μ : Measure ℝ) [IsProbabilityMeasure μ] (lam : ℝ)
    {κ_ch : Kernel (ι → ℝ) (SymPairs ι → ℝ)} [IsMarkovKernel κ_ch]
    (hκ : ∀ x, κ_ch x =
      Measure.pi fun p : SymPairs ι => gaussianReal (spikeWignerSignal lam x p) 1)
    {η : Kernel (SymPairs ι → ℝ) (ι → ℝ)} [IsMarkovKernel η]
    (hη : ∀ y, η y = (Measure.pi fun _ : ι => μ).tilted (spikeWignerEnergy lam y)) :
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

/-- The spike-Wishart log-likelihood energy on `ι₁ × ι₂` (Section 8.1). -/
def spikeWishartEnergy {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (lam : ℝ)
    (y : ι₁ × ι₂ → ℝ) (uv : (ι₁ → ℝ) × (ι₂ → ℝ)) : ℝ :=
  gaussianSignalEnergy (spikeWishartSignal lam) y uv

/-- Unfolding lemma for `spikeWishartEnergy`. -/
theorem spikeWishartEnergy_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (lam : ℝ)
    (y : ι₁ × ι₂ → ℝ) (uv : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    spikeWishartEnergy lam y uv = gaussianSignalEnergy (spikeWishartSignal lam) y uv :=
  (rfl)

/-- **Spike-Wishart posterior (Section 8.1):** for rectangular observations
`Y_{ij} = √(lam/N) u*_i v*_j + ξ_{ij}`, the posterior of `(u, v)` is
`(μ₁^{ι₁} × μ₂^{ι₂}).tilted (spikeWishartEnergy lam Y)`. -/
theorem posterior_spikeWishart {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (lam : ℝ)
    {κ_ch : Kernel ((ι₁ → ℝ) × (ι₂ → ℝ)) (ι₁ × ι₂ → ℝ)} [IsMarkovKernel κ_ch]
    (hκ : ∀ uv, κ_ch uv =
      Measure.pi fun p : ι₁ × ι₂ => gaussianReal (spikeWishartSignal lam uv p) 1)
    {η : Kernel (ι₁ × ι₂ → ℝ) ((ι₁ → ℝ) × (ι₂ → ℝ))} [IsMarkovKernel η]
    (hη : ∀ y, η y = ((Measure.pi fun _ : ι₁ => μ₁).prod
      (Measure.pi fun _ : ι₂ => μ₂)).tilted (spikeWishartEnergy lam y)) :
    η =ᵐ[κ_ch ∘ₘ ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂))]
      κ_ch†((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) :=
  ae_eq_posterior_gaussianSignal
    (g := spikeWishartSignal lam) (Measurable.of_eval fun p => by
      change Measurable fun uv : (ι₁ → ℝ) × (ι₂ → ℝ) =>
        √(lam / (Fintype.card ι₂ : ℝ)) * uv.1 p.1 * uv.2 p.2
      fun_prop)
    hκ hη

/-! ### Dictionary with Chapter 7 (Problem A, Eqs. (8.5)--(8.8)) -/

/-- The parallel scalar denoising energy (Problem A, Eq. (8.6)) with SNR `s = lam * m`:
`∑ i, [-s / 2 * x_i² + s * x*_i * x_i + √s * ω_i * x_i]`. -/
def spikeScalarEnergy (s : ℝ) (x₀ ω x : ι → ℝ) : ℝ :=
  ∑ i : ι, scalarChannelEnergy s (√s * x₀ i + ω i) (x i)

omit [LinearOrder ι] in
/-- Unfolding lemma for `spikeScalarEnergy`. -/
theorem spikeScalarEnergy_def (s : ℝ) (x₀ ω x : ι → ℝ) :
    spikeScalarEnergy s x₀ ω x = ∑ i : ι, scalarChannelEnergy s (√s * x₀ i + ω i) (x i) :=
  (rfl)

/-- The partition function `Z_A` of `N` parallel scalar denoising problems (Eq. (8.6)). -/
def spikeScalarZ (μ : Measure ℝ) (s : ℝ) (x₀ ω : ι → ℝ) : ℝ :=
  ∫ x, exp (spikeScalarEnergy s x₀ ω x) ∂Measure.pi fun _ : ι => μ

omit [LinearOrder ι] in
/-- Unfolding lemma for `spikeScalarZ`. -/
theorem spikeScalarZ_def (μ : Measure ℝ) (s : ℝ) (x₀ ω : ι → ℝ) :
    spikeScalarZ μ s x₀ ω =
      ∫ x, exp (spikeScalarEnergy s x₀ ω x) ∂Measure.pi fun _ : ι => μ :=
  (rfl)

omit [LinearOrder ι] in
/-- Factorization of `Z_A` as a product of `N` scalar channel partition functions. -/
theorem spikeScalarZ_eq_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (x₀ ω : ι → ℝ) :
    spikeScalarZ μ s x₀ ω = ∏ i : ι, scalarChannelZ μ s (√s * x₀ i + ω i) := by
  rw [spikeScalarZ_def]
  simp only [spikeScalarEnergy_def, Real.exp_sum, scalarChannelZ_def]
  exact integral_fintype_prod_eq_prod (f := fun i x => exp (scalarChannelEnergy s
    (√s * x₀ i + ω i) x))

omit [LinearOrder ι] in
/-- **Dictionary with Chapter 7 (Problem A, Eq. (8.8)):** the mean log-partition function per
site of `N` parallel scalar denoising channels at SNR `s` equals `scalarChannelFreeEntropy μ s`. -/
theorem integral_log_spikeScalarZ_div_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R s : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) [Nonempty ι] :
    (∫ p : (ι → ℝ) × (ι → ℝ), log (spikeScalarZ μ s p.1 p.2)
      ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) /
        (Fintype.card ι : ℝ) = scalarChannelFreeEntropy μ s := by
  set P := (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1)
  have hlog (p : (ι → ℝ) × (ι → ℝ)) :
      log (spikeScalarZ μ s p.1 p.2) =
        ∑ i : ι, log (scalarChannelZ μ s (√s * p.1 i + p.2 i)) := by
    rw [spikeScalarZ_eq_prod, Real.log_prod fun i _ => (scalarChannelZ_pos hμ hs _).ne']
  have hcoord (i : ι) :
      MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i, p.2 i)) P
        (μ.prod (gaussianReal 0 1)) :=
    (measurePreserving_eval (fun _ : ι => μ) i).prod
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  have hfi : Integrable (fun q : ℝ × ℝ => log (scalarChannelZ μ s (√s * q.1 + q.2)))
      (μ.prod (gaussianReal 0 1)) := by
    obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_log_Z hμ hs
    simpa only [one_mul] using (integrable_prod_scalarChannel hμ hs (φ := fun _ => 1)
      continuous_const (continuous_log_scalarChannelZ hμ hs) hc (fun y => hb s ⟨hs, le_rfl⟩ y)).1
  have hint (i : ι) :
      Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        log (scalarChannelZ μ s (√s * p.1 i + p.2 i))) P :=
    (hcoord i).integrable_comp_of_integrable hfi
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp_rw [hlog]
  rw [integral_finsetSum Finset.univ fun i _ => hint i]
  have hterm (i : ι) :
      ∫ p : (ι → ℝ) × (ι → ℝ), log (scalarChannelZ μ s (√s * p.1 i + p.2 i)) ∂P =
        scalarChannelFreeEntropy μ s := by
    rw [scalarChannelFreeEntropy_def]
    have hmap := (hcoord i).map_eq
    have h1 := integral_map (hcoord i).measurable.aemeasurable
      (f := fun q : ℝ × ℝ => log (scalarChannelZ μ s (√s * q.1 + q.2)))
      (by rw [hmap]; exact hfi.aestronglyMeasurable)
    rw [hmap] at h1
    exact h1.symm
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
  set ν := Measure.pi fun _ : ι => μ
  set νn := Measure.pi fun _ : Fin n => ν
  set Pξ := Measure.pi fun _ : SymPairs ι => gaussianReal 0 1
  set s := √(lam / (Fintype.card ι : ℝ))
  have hs_sq : s ^ 2 = lam / (Fintype.card ι : ℝ) := sq_sqrt (by positivity)
  have hR : 0 ≤ R := nonneg_of_ae_abs_le hμ
  -- Rewrite Z^n as an n-replica integral.
  let F : (Fin n → ι → ℝ) → (SymPairs ι → ℝ) → ℝ := fun xs ξ =>
    exp (∑ p : SymPairs ι,
      (s * ξ p * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) -
        s ^ 2 / 2 * (∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
        s ^ 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) * x₀ p.val.1 * x₀ p.val.2))
  have hpow (ξ : SymPairs ι → ℝ) : spikeWignerZ μ lam x₀ ξ ^ n = ∫ xs, F xs ξ ∂νn := by
    rw [spikeWignerZ_def]
    have h1 := integral_fintype_prod_eq_pow (μ := ν) (ι := Fin n)
      (f := fun x => exp (spikeWignerEnergy lam (fun p => spikeWignerSignal lam x₀ p + ξ p) x))
    simp only [Fintype.card_fin] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun xs => ?_)
    dsimp only
    rw [← Real.exp_sum]
    simp only [F, spikeWignerEnergy_def, gaussianSignalEnergy_def, spikeWignerSignal_def]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc ∑ α : Fin n,
            ((s * x₀ p.val.1 * x₀ p.val.2 + ξ p) * (s * xs α p.val.1 * xs α p.val.2) -
              (s * xs α p.val.1 * xs α p.val.2) ^ 2 / 2)
        = ∑ α : Fin n, (s * ξ p * (xs α p.val.1 * xs α p.val.2) -
            s ^ 2 / 2 * (xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
            s ^ 2 * (xs α p.val.1 * xs α p.val.2) * (x₀ p.val.1 * x₀ p.val.2)) :=
          Finset.sum_congr rfl fun α _ => by ring
      _ = s * ξ p * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) -
            s ^ 2 / 2 * (∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
            s ^ 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) * x₀ p.val.1 * x₀ p.val.2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
  simp_rw [hpow]
  -- Swap integrals via Tonelli/Fubini (bounded in xs, exponential-linear in ξ).
  have hα : ∀ᵐ x ∂ν, ∀ i : ι, |x i| ≤ R := by
    have : Countable ι := Finite.to_countable
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hμ
  have hνn_ae : ∀ᵐ xs ∂νn, ∀ α : Fin n, ∀ i : ι, |xs α i| ≤ R := by
    rw [ae_all_iff]; intro α
    exact (measurePreserving_eval (fun _ : Fin n => ν) α).quasiMeasurePreserving.ae hα
  set C₀ : ℝ := ∑ p : SymPairs ι, s ^ 2 * (n : ℝ) * R ^ 2 * |x₀ p.val.1 * x₀ p.val.2|
  set A : ℝ := s * (n : ℝ) * R ^ 2
  have hF_le (xs : Fin n → ι → ℝ) (hxs : ∀ α i, |xs α i| ≤ R) (ξ : SymPairs ι → ℝ) :
      F xs ξ ≤ exp C₀ * ∏ p : SymPairs ι, exp (A * |ξ p|) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    refine exp_le_exp.2 ?_
    calc ∑ p : SymPairs ι,
          (s * ξ p * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) -
            s ^ 2 / 2 * (∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
            s ^ 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) * x₀ p.val.1 * x₀ p.val.2)
        ≤ ∑ p : SymPairs ι,
            (s ^ 2 * (n : ℝ) * R ^ 2 * |x₀ p.val.1 * x₀ p.val.2| + A * |ξ p|) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hsum_bd : |∑ α : Fin n, xs α p.val.1 * xs α p.val.2| ≤ (n : ℝ) * R ^ 2 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hb (α : Fin n) : |xs α p.val.1 * xs α p.val.2| ≤ R ^ 2 := by
              rw [abs_mul, sq]
              exact mul_le_mul (hxs α p.val.1) (hxs α p.val.2) (abs_nonneg _) hR
            exact (Finset.sum_le_sum fun α _ => hb α).trans_eq (by simp)
          have hsq_nn : 0 ≤ s ^ 2 / 2 * ∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
          have h1 : s * ξ p * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) ≤ A * |ξ p| := by
            calc s * ξ p * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2)
                ≤ |s * ξ p * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2)| := le_abs_self _
              _ = s * |ξ p| * |∑ α : Fin n, xs α p.val.1 * xs α p.val.2| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
              _ ≤ s * |ξ p| * ((n : ℝ) * R ^ 2) := by gcongr
              _ = A * |ξ p| := by ring
          have h2 : s ^ 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) *
                x₀ p.val.1 * x₀ p.val.2 ≤
              s ^ 2 * (n : ℝ) * R ^ 2 * |x₀ p.val.1 * x₀ p.val.2| := by
            calc _ = s ^ 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) *
                    (x₀ p.val.1 * x₀ p.val.2) := by ring
              _ ≤ |s ^ 2 * (∑ α : Fin n, xs α p.val.1 * xs α p.val.2) *
                    (x₀ p.val.1 * x₀ p.val.2)| := le_abs_self _
              _ = s ^ 2 * |∑ α : Fin n, xs α p.val.1 * xs α p.val.2| *
                    |x₀ p.val.1 * x₀ p.val.2| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
              _ ≤ s ^ 2 * ((n : ℝ) * R ^ 2) * |x₀ p.val.1 * x₀ p.val.2| := by gcongr
              _ = _ := by ring
          linarith
      _ = C₀ + ∑ p : SymPairs ι, A * |ξ p| := Finset.sum_add_distrib
  have hint_prod : Integrable (fun q : (SymPairs ι → ℝ) × (Fin n → ι → ℝ) => F q.2 q.1)
      (Pξ.prod νn) := by
    have hgauss_exp (c : ℝ) : Integrable (fun z : ℝ => exp (c * z)) (gaussianReal 0 1) := by
      have h := TauCeti.Probability.integral_exp_mul_sub_gaussianReal 0 c 1
      have h1 : Integrable (fun z => exp (c * z - (0 * c + (1 : ℝ≥0) * c ^ 2 / 2)))
          (gaussianReal 0 1) :=
        integrable_of_integral_eq_one h
      refine (h1.const_mul (exp (0 * c + (1 : ℝ≥0) * c ^ 2 / 2))).congr (.of_forall fun z => ?_)
      dsimp only
      rw [← exp_add]; congr 1; ring
    have hxi_int : Integrable (fun ξ : SymPairs ι → ℝ => ∏ p : SymPairs ι, exp (A * |ξ p|)) Pξ :=
      Integrable.fintype_prod (μ := fun _ : SymPairs ι => gaussianReal 0 1)
        (f := fun _ z => exp (A * |z|)) fun _ =>
        ((hgauss_exp A).add (hgauss_exp (-A))).mono' (by fun_prop) (.of_forall fun z => by
          rw [Real.norm_of_nonneg (exp_pos _).le]
          dsimp only [Pi.add_apply]
          rcases le_or_gt 0 z with hz | hz
          · rw [abs_of_nonneg hz]; linarith [exp_pos (-A * z)]
          · rw [abs_of_neg hz, show A * -z = -A * z by ring]; linarith [exp_pos (A * z)])
    have hFm : Measurable fun q : (SymPairs ι → ℝ) × (Fin n → ι → ℝ) => F q.2 q.1 := by
      refine Measurable.exp (Finset.measurable_sum Finset.univ fun p _ => ?_)
      have hcoord (α : Fin n) (i : ι) :
          Measurable fun q : (SymPairs ι → ℝ) × (Fin n → ι → ℝ) => q.2 α i :=
        (measurable_pi_apply i).comp ((measurable_pi_apply α).comp measurable_snd)
      have hsum : Measurable fun q : (SymPairs ι → ℝ) × (Fin n → ι → ℝ) =>
          ∑ α : Fin n, q.2 α p.val.1 * q.2 α p.val.2 :=
        Finset.measurable_sum Finset.univ fun α _ =>
          (hcoord α p.val.1).mul (hcoord α p.val.2)
      have hsq : Measurable fun q : (SymPairs ι → ℝ) × (Fin n → ι → ℝ) =>
          ∑ α : Fin n, q.2 α p.val.1 ^ 2 * q.2 α p.val.2 ^ 2 :=
        Finset.measurable_sum Finset.univ fun α _ =>
          ((hcoord α p.val.1).pow_const 2).mul ((hcoord α p.val.2).pow_const 2)
      have hξp : Measurable fun q : (SymPairs ι → ℝ) × (Fin n → ι → ℝ) => q.1 p :=
        (measurable_pi_apply p).comp measurable_fst
      exact (((measurable_const.mul hξp).mul hsum).sub (measurable_const.mul hsq)).add
        (((measurable_const.mul hsum).mul measurable_const).mul measurable_const)
    refine ((hxi_int.const_mul (exp C₀)).comp_fst νn).mono' hFm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hνn_ae] with q hq
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact hF_le q.2 hq q.1
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (.of_forall fun xs => ?_)
  set c_xs : SymPairs ι → ℝ := fun p => ∑ α : Fin n, xs α p.val.1 * xs α p.val.2
  set d_xs : SymPairs ι → ℝ := fun p =>
    -(s ^ 2 / 2) * (∑ α : Fin n, xs α p.val.1 ^ 2 * xs α p.val.2 ^ 2) +
      s ^ 2 * c_xs p * x₀ p.val.1 * x₀ p.val.2
  have hfac (ξ : SymPairs ι → ℝ) :
      F xs ξ = exp (∑ p : SymPairs ι, d_xs p) *
        ∏ p : SymPairs ι, exp (s * c_xs p * ξ p) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
    exact congrArg Real.exp (Finset.sum_congr rfl fun p _ => by simp only [d_xs, c_xs]; ring)
  simp_rw [hfac, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : SymPairs ι => gaussianReal 0 1)
    (f := fun p z => Real.exp (s * c_xs p * z))]
  have hmgf (p : SymPairs ι) :
      ∫ z, exp (s * c_xs p * z) ∂gaussianReal 0 1 = exp (s ^ 2 / 2 * c_xs p ^ 2) := by
    have h := TauCeti.Probability.integral_exp_mul_sub_gaussianReal 0 (s * c_xs p) 1
    simp only [NNReal.coe_one, zero_mul, one_mul, zero_add, mul_pow] at h
    calc ∫ z, exp (s * c_xs p * z) ∂gaussianReal 0 1
        = ∫ z, exp (s ^ 2 * c_xs p ^ 2 / 2) *
            exp (s * c_xs p * z - s ^ 2 * c_xs p ^ 2 / 2) ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun z => by dsimp only; rw [← exp_add]; congr 1; ring)
      _ = exp (s ^ 2 * c_xs p ^ 2 / 2) * 1 := by rw [integral_const_mul, h]
      _ = exp (s ^ 2 / 2 * c_xs p ^ 2) := by rw [mul_one]; congr 1; ring
  simp_rw [hmgf]
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun p _ => by
    simp only [d_xs, c_xs, hs_sq]; ring)

end Models

end ProbabilityTheory

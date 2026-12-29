/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Reflection positivity of the Gaussian kernel and Gaussian domination

The Gaussian kernel `exp (-‖u - v - h‖² / 2)` is the average of the product of two complex
exponentials, so a double integral against it obeys a Cauchy–Schwarz inequality: the two sides of
a reflection can be doubled separately, and the shift `h` disappears.

For a spin model on a finite graph with weight `exp (-∑_bonds ‖φ (σ x) - φ (σ y) - h b‖² / 2)`
this gives **Gaussian domination**: if every bond is cut by some reflection of the graph, then the
partition function with the shifts `h` is at most the one without.

## Main results

* `MeasureTheory.sq_integral_integral_mul_exp_neg_norm_sq_le`: the Cauchy–Schwarz inequality.
* `SimpleGraph.BondReflection`: a reflection of a set of bonds.
* `SimpleGraph.integral_exp_neg_sum_norm_sq_le_of_bondReflection`: Gaussian domination.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79-95.
* F. J. Dyson, E. H. Lieb, B. Simon, *Phase transitions in quantum spin systems with isotropic and
  nonisotropic interactions*, J. Stat. Phys. 18 (1978), 335-383.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Chapter 10.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ComplexConjugate

namespace MeasureTheory

variable {α α' E : Type*} {mα : MeasurableSpace α} {mα' : MeasurableSpace α'} {μ : Measure α}
  {ν : Measure α'} [SFinite μ] [SFinite ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Fourier transform of the weight `F` pushed forward by `f`. -/
local notation "Φ[" F ", " f ", " μ ", " t "]" =>
  (∫ x, (F x : ℂ) * Complex.exp (⟪f x, t⟫_ℝ * Complex.I) ∂μ)

/-- **The Gaussian kernel as a Fourier integral**: the double integral against the kernel is the
Gaussian average of the product of the two Fourier transforms. -/
private lemma integral_integral_mul_exp_eq {F : α → ℝ} {G : α' → ℝ} (hF : Integrable F μ)
    (hG : Integrable G ν) {f : α → E} {g : α' → E} (hf : Measurable f) (hg : Measurable g)
    (h : E) :
    ((∫ x, ∫ y, F x * G y * exp (-‖f x - g y - h‖ ^ 2 / 2) ∂ν ∂μ : ℝ) : ℂ) =
      ∫ t, Φ[F, f, μ, t] * conj (Φ[G, g, ν, t]) * Complex.exp (-(⟪h, t⟫_ℝ * Complex.I))
        ∂stdGaussian E := by
  have hker (x : α) (y : α') : ((exp (-‖f x - g y - h‖ ^ 2 / 2) : ℝ) : ℂ) =
      ∫ t, Complex.exp (⟪t, f x - g y - h⟫_ℝ * Complex.I) ∂stdGaussian E := by
    rw [← charFun_apply, charFun_stdGaussian]
    push_cast
    ring_nf
  set K : (α × α') × E → ℂ := fun p ↦ (F p.1.1 : ℂ) * (G p.1.2 : ℂ) *
    Complex.exp (⟪p.2, f p.1.1 - g p.1.2 - h⟫_ℝ * Complex.I) with hK
  have hint : Integrable K ((μ.prod ν).prod (stdGaussian E)) := by
    refine ((hF.ofReal (𝕜 := ℂ)).mul_prod (hG.ofReal (𝕜 := ℂ))).comp_fst (stdGaussian E)
      |>.mul_bdd (c := 1) ?_ (.of_forall fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    exact (by fun_prop : Measurable fun p : (α × α') × E ↦
      Complex.exp (⟪p.2, f p.1.1 - g p.1.2 - h⟫_ℝ * Complex.I)).aestronglyMeasurable
  have hL : ((∫ x, ∫ y, F x * G y * exp (-‖f x - g y - h‖ ^ 2 / 2) ∂ν ∂μ : ℝ) : ℂ) =
      ∫ p, ∫ t, K (p, t) ∂stdGaussian E ∂μ.prod ν := by
    rw [integral_prod _ hint.integral_prod_left, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [hK, integral_const_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hker]
  rw [hL, integral_integral_swap (f := fun p t ↦ K (p, t)) hint]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← integral_conj, ← integral_prod_mul, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [hK, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  rw [show (⟪t, f p.1 - g p.2 - h⟫_ℝ : ℂ) * Complex.I = ⟪f p.1, t⟫_ℝ * Complex.I +
      ⟪g p.2, t⟫_ℝ * -Complex.I + -(⟪h, t⟫_ℝ * Complex.I) by
    rw [real_inner_comm, inner_sub_left, inner_sub_left]
    push_cast
    ring, Complex.exp_add, Complex.exp_add]
  ring

/-- The doubled integral is the second moment of the Fourier transform. -/
private lemma integral_integral_mul_exp_self {F : α → ℝ} (hF : Integrable F μ) {f : α → E}
    (hf : Measurable f) :
    (∫ x, ∫ y, F x * F y * exp (-‖f x - f y‖ ^ 2 / 2) ∂μ ∂μ) =
      ∫ t, ‖Φ[F, f, μ, t]‖ ^ 2 ∂stdGaussian E := by
  have h0 := integral_integral_mul_exp_eq hF hF hf hf 0
  simp only [sub_zero, inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one, Complex.mul_conj'] at h0
  exact_mod_cast h0

omit [SFinite μ] in
private lemma memLp_norm_fourier {F : α → ℝ} (hF : Integrable F μ) {f : α → E}
    (hf : Measurable f) (p : ENNReal) : MemLp (fun t ↦ ‖Φ[F, f, μ, t]‖) p (stdGaussian E) := by
  refine MemLp.of_bound (Continuous.aestronglyMeasurable ?_) (∫ x, ‖F x‖ ∂μ)
    (.of_forall fun t ↦ ?_)
  · refine (continuous_of_dominated (fun t ↦ ?_)
      (fun t ↦ .of_forall fun x ↦ le_of_eq ?_) hF.norm
      (.of_forall fun x ↦ by fun_prop)).norm
    · exact (hF.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        (by fun_prop : Measurable fun x ↦ Complex.exp (⟪f x, t⟫_ℝ * Complex.I)).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_norm]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Reflection positivity of the Gaussian kernel** (Fröhlich–Simon–Spencer,
Dyson–Lieb–Simon): a double integral against `exp (-‖f x - g y - h‖² / 2)` is bounded by the
geometric mean of the two doubled integrals, without the shift `h`. -/
theorem sq_integral_integral_mul_exp_neg_norm_sq_le {F : α → ℝ} {G : α' → ℝ}
    (hF : Integrable F μ) (hG : Integrable G ν) {f : α → E} {g : α' → E} (hf : Measurable f)
    (hg : Measurable g) (h : E) :
    (∫ x, ∫ y, F x * G y * exp (-‖f x - g y - h‖ ^ 2 / 2) ∂ν ∂μ) ^ 2 ≤
      (∫ x, ∫ y, F x * F y * exp (-‖f x - f y‖ ^ 2 / 2) ∂μ ∂μ) *
        ∫ x, ∫ y, G x * G y * exp (-‖g x - g y‖ ^ 2 / 2) ∂ν ∂ν := by
  set a : E → ℝ := fun t ↦ ‖Φ[F, f, μ, t]‖ with ha
  set b : E → ℝ := fun t ↦ ‖Φ[G, g, ν, t]‖ with hb
  have hle : |∫ x, ∫ y, F x * G y * exp (-‖f x - g y - h‖ ^ 2 / 2) ∂ν ∂μ| ≤
      ∫ t, a t * b t ∂stdGaussian E := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, integral_integral_mul_exp_eq hF hG hf hg h]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
    simp only [ha, hb, norm_mul, RCLike.norm_conj, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := stdGaussian E)
    Real.HolderConjugate.two_two (.of_forall fun t ↦ norm_nonneg _)
    (.of_forall fun t ↦ norm_nonneg _) (memLp_norm_fourier hF hf _) (memLp_norm_fourier hG hg _)
  simp only [rpow_two, ← sqrt_eq_rpow] at hcs
  rw [integral_integral_mul_exp_self hF hf, integral_integral_mul_exp_self hG hg, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hle.trans hcs) 2).trans_eq ?_
  rw [mul_pow, sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

end MeasureTheory

namespace SimpleGraph

variable {V K S E : Type*}

/-- A **reflection** of a finite set of bonds, the bond `k` joining the two sites `b k`. The sites
split into two copies `W ⊕ W`, and the bonds into a set `M` of bonds inside one copy, its mirror
image inside the other, and a set `N` of bonds joining a site to its mirror image. The sign
`sign k` records whether the bond `k` has to be read backwards. -/
structure BondReflection (b : K → V × V) where
  /-- The sites of one half. -/
  W : Type*
  /-- The bonds inside one half. -/
  M : Type*
  /-- The bonds cut by the reflection. -/
  N : Type*
  /-- The two halves of the sites. -/
  site : V ≃ W ⊕ W
  /-- The bonds of the two halves and the cut bonds. -/
  bond : K ≃ (M ⊕ M) ⊕ N
  /-- The orientation of a bond. -/
  sign : K → ℤˣ
  /-- The ends of a bond inside one half. -/
  ends : M → W × W
  /-- The site of one half which a cut bond joins to its mirror image. -/
  cut : N → W
  site_left (m : M) (k : K) (hk : k = bond.symm (.inl (.inl m))) :
    Prod.map site site (if sign k = 1 then b k else (b k).swap) =
      (.inl (ends m).1, .inl (ends m).2)
  site_right (m : M) (k : K) (hk : k = bond.symm (.inl (.inr m))) :
    Prod.map site site (if sign k = 1 then b k else (b k).swap) =
      (.inr (ends m).1, .inr (ends m).2)
  site_cut (n : N) (k : K) (hk : k = bond.symm (.inr n)) :
    Prod.map site site (if sign k = 1 then b k else (b k).swap) = (.inl (cut n), .inr (cut n))

namespace BondReflection

variable {b : K → V × V} (r : BondReflection b) [NormedAddCommGroup E]

/-- The shift of the `j`-th bond of the decomposition, read in the orientation of `r`. -/
local notation "τ[" h ", " j "]" => r.sign (r.bond.symm j) • h (r.bond.symm j)

/-- The shift obtained by copying the first half to the second and erasing the cut bonds. -/
local notation "left[" h "]" => fun k ↦ r.sign k •
  Sum.elim (Sum.elim (fun m ↦ τ[h, Sum.inl (Sum.inl m)]) fun m ↦ τ[h, Sum.inl (Sum.inl m)])
    (fun _ ↦ 0)
    (r.bond k)

/-- The shift obtained by copying the second half to the first and erasing the cut bonds. -/
local notation "right[" h "]" => fun k ↦ r.sign k •
  Sum.elim (Sum.elim (fun m ↦ τ[h, Sum.inl (Sum.inr m)]) fun m ↦ τ[h, Sum.inl (Sum.inr m)])
    (fun _ ↦ 0)
    (r.bond k)

private lemma sign_smul_smul (s : ℤˣ) (v : E) : s • s • v = v := by
  rw [smul_smul, Int.units_mul_self, one_smul]

private lemma norm_bond_eq (k : K) (x : V → E) (v : E) :
    ‖x (b k).1 - x (b k).2 - v‖ =
      ‖x (if r.sign k = 1 then b k else (b k).swap).1 -
        x (if r.sign k = 1 then b k else (b k).swap).2 - r.sign k • v‖ := by
  obtain hs | hs := Int.units_eq_one_or (r.sign k)
  · simp [hs]
  · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hs, h1, ite_false, Prod.fst_swap, Prod.snd_swap, Units.neg_smul, one_smul]
    rw [← norm_neg]
    congr 1
    abel

/-- **The energy splits** into the two halves and the cut bonds. -/
private lemma sum_norm_sq_eq [Fintype K] [Fintype r.M] [Fintype r.N] (h : K → E)
    (x y : r.W → E) :
    ∑ k, ‖Sum.elim x y (r.site (b k).1) - Sum.elim x y (r.site (b k).2) - h k‖ ^ 2 =
      ∑ m, ‖x (r.ends m).1 - x (r.ends m).2 - τ[h, .inl (.inl m)]‖ ^ 2 +
        ∑ m, ‖y (r.ends m).1 - y (r.ends m).2 - τ[h, .inl (.inr m)]‖ ^ 2 +
        ∑ n, ‖x (r.cut n) - y (r.cut n) - τ[h, .inr n]‖ ^ 2 := by
  rw [← r.bond.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_
    · have hs := r.site_left m _ rfl
      simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hs
      rw [r.norm_bond_eq (x := fun v ↦ Sum.elim x y (r.site v)), hs.1, hs.2, Sum.elim_inl,
        Sum.elim_inl]
    · have hs := r.site_right m _ rfl
      simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hs
      rw [r.norm_bond_eq (x := fun v ↦ Sum.elim x y (r.site v)), hs.1, hs.2, Sum.elim_inr,
        Sum.elim_inr]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hs := r.site_cut n _ rfl
    simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hs
    rw [r.norm_bond_eq (x := fun v ↦ Sum.elim x y (r.site v)), hs.1, hs.2, Sum.elim_inl,
      Sum.elim_inr]

/-- If the shift of a cut bond does not vanish, one of the two doubled shifts vanishes on more
bonds. -/
private lemma card_zero_lt_or_card_zero_lt [Fintype K] [DecidableEq E] (h : K → E) {n : r.N}
    (hn : h (r.bond.symm (.inr n)) ≠ 0) :
    (Finset.univ.filter fun k ↦ h k = 0).card <
        (Finset.univ.filter fun k ↦ (left[h]) k = 0).card ∨
      (Finset.univ.filter fun k ↦ h k = 0).card <
        (Finset.univ.filter fun k ↦ (right[h]) k = 0).card := by
  classical
  have : Finite ((r.M ⊕ r.M) ⊕ r.N) := .of_equiv K r.bond
  have : Finite r.M := .of_injective (fun m ↦ (.inl (.inl m) : (r.M ⊕ r.M) ⊕ r.N))
    (Sum.inl_injective.comp Sum.inl_injective)
  have : Finite r.N := .of_injective (Sum.inr : r.N → (r.M ⊕ r.M) ⊕ r.N) Sum.inr_injective
  have := Fintype.ofFinite r.M
  have := Fintype.ofFinite r.N
  have hz (g : K → E) : (Finset.univ.filter fun k ↦ g k = 0).card =
      (∑ m, if g (r.bond.symm (.inl (.inl m))) = 0 then 1 else 0) +
        (∑ m, if g (r.bond.symm (.inl (.inr m))) = 0 then 1 else 0) +
        ∑ n, if g (r.bond.symm (.inr n)) = 0 then 1 else 0 := by
    rw [Finset.card_filter, ← r.bond.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hN : (∑ n, if h (r.bond.symm (.inr n)) = 0 then 1 else 0) < Fintype.card r.N := by
    rw [Fintype.card_eq_sum_ones]
    exact Finset.sum_lt_sum (fun _ _ ↦ by split_ifs <;> omega)
      ⟨n, Finset.mem_univ _, by simp [hn]⟩
  rw [hz h, hz, hz]
  simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, smul_zero, ite_true,
    smul_eq_zero_iff_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

end BondReflection

section GaussianDomination

variable [Fintype V] [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S]
  (ν : Measure S) [IsFiniteMeasure ν] {φ : S → E} (b : K → V × V)

/-- The partition function with the shifts `h` on the bonds. -/
local notation "Z[" h "]" => (∫ σ : V → S,
  exp (-(∑ k, ‖φ (σ (Prod.fst (b k))) - φ (σ (Prod.snd (b k))) - h k‖ ^ 2) / 2)
    ∂Measure.pi fun _ ↦ ν)

variable {b}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure ν] in
/-- The partition function is a double integral over the two halves of a reflection. -/
private lemma integral_eq_integral_integral [IsFiniteMeasure ν] (hφ : Measurable φ)
    [MeasurableSub₂ E] [OpensMeasurableSpace E] (r : BondReflection b) [Fintype r.W] [Fintype r.M]
    [Fintype r.N] (h : K → E) :
    Z[h] = ∫ x : r.W → S, ∫ y : r.W → S,
      exp (-(∑ m, ‖φ (x (r.ends m).1) - φ (x (r.ends m).2) -
          r.sign (r.bond.symm (.inl (.inl m))) • h (r.bond.symm (.inl (.inl m)))‖ ^ 2) / 2) *
        exp (-(∑ m, ‖φ (y (r.ends m).1) - φ (y (r.ends m).2) -
          r.sign (r.bond.symm (.inl (.inr m))) • h (r.bond.symm (.inl (.inr m)))‖ ^ 2) / 2) *
        exp (-(∑ n, ‖φ (x (r.cut n)) - φ (y (r.cut n)) -
          r.sign (r.bond.symm (.inr n)) • h (r.bond.symm (.inr n))‖ ^ 2) / 2)
        ∂(Measure.pi fun _ ↦ ν) ∂Measure.pi fun _ ↦ ν := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : V ↦ ν) r.site.symm).comp
    (measurePreserving_sumPiEquivProdPi_symm fun _ : r.W ⊕ r.W ↦ ν)
  have he := h1.integral_comp ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ S).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ S) r.site.symm)).measurableEmbedding
    fun σ ↦ exp (-(∑ k, ‖φ (σ (b k).1) - φ (σ (b k).2) - h k‖ ^ 2) / 2)
  have happ (p : (r.W → S) × (r.W → S)) (v : V) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ S) r.site.symm
        ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ S).symm p) v =
        Sum.elim p.1 p.2 (r.site v) := by
    conv_lhs => rw [← r.site.symm_apply_apply v]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    cases r.site v <;> rfl
  have hsplit (x y : r.W → S) (v : V) :
      φ (Sum.elim x y (r.site v)) = Sum.elim (φ ∘ x) (φ ∘ y) (r.site v) := by
    cases r.site v <;> rfl
  simp only [Function.comp_apply, happ] at he
  rw [← he, integral_prod]
  · refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
    simp only [hsplit, r.sum_norm_sq_eq h (φ ∘ x) (φ ∘ y), Function.comp_apply, ← exp_add]
    ring_nf
  · refine .of_bound (Measurable.aestronglyMeasurable ?_) 1 (.of_forall fun p ↦ ?_)
    · have (v : V) : Measurable fun p : (r.W → S) × (r.W → S) ↦
          φ (Sum.elim p.1 p.2 (r.site v)) := by
        refine hφ.comp ?_
        cases r.site v <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
      exact measurable_exp.comp ((Finset.measurable_sum _ fun k _ ↦
        (((this _).sub (this _)).sub_const _).norm.pow_const 2).neg.div_const 2)
    · rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) zero_le_two

/-- **One reflection**: the square of the partition function is at most the product of the partition
functions of the two doubled shifts. -/
private lemma sq_integral_le_mul (hφ : Measurable φ) (r : BondReflection b) (h : K → E) :
    Z[h] ^ 2 ≤
      Z[fun k ↦ r.sign k • Sum.elim (Sum.elim
          (fun m ↦ r.sign (r.bond.symm (.inl (.inl m))) • h (r.bond.symm (.inl (.inl m))))
          fun m ↦ r.sign (r.bond.symm (.inl (.inl m))) • h (r.bond.symm (.inl (.inl m))))
          (fun _ ↦ 0) (r.bond k)] *
        Z[fun k ↦ r.sign k • Sum.elim (Sum.elim
          (fun m ↦ r.sign (r.bond.symm (.inl (.inr m))) • h (r.bond.symm (.inl (.inr m))))
          fun m ↦ r.sign (r.bond.symm (.inl (.inr m))) • h (r.bond.symm (.inl (.inr m))))
          (fun _ ↦ 0) (r.bond k)] := by
  classical
  have : Finite ((r.M ⊕ r.M) ⊕ r.N) := .of_equiv K r.bond
  have : Finite r.M := .of_injective (fun m ↦ (.inl (.inl m) : (r.M ⊕ r.M) ⊕ r.N))
    (Sum.inl_injective.comp Sum.inl_injective)
  have : Finite r.N := .of_injective (Sum.inr : r.N → (r.M ⊕ r.M) ⊕ r.N) Sum.inr_injective
  have := Fintype.ofFinite r.M
  have := Fintype.ofFinite r.N
  have : Finite (r.W ⊕ r.W) := .of_equiv V r.site
  have : Finite r.W := .of_injective (Sum.inl : r.W → r.W ⊕ r.W) Sum.inl_injective
  have := Fintype.ofFinite r.W
  set F : (r.M → E) → (r.W → S) → ℝ := fun c x ↦
    exp (-(∑ m, ‖φ (x (r.ends m).1) - φ (x (r.ends m).2) - c m‖ ^ 2) / 2) with hF
  set f : (r.W → S) → PiLp 2 (fun _ : r.N ↦ E) :=
    fun x ↦ WithLp.toLp 2 fun n ↦ φ (x (r.cut n)) with hf
  have hker (x y : r.W → S) (c : r.N → E) :
      exp (-(∑ n, ‖φ (x (r.cut n)) - φ (y (r.cut n)) - c n‖ ^ 2) / 2) =
        exp (-‖f x - f y - WithLp.toLp 2 c‖ ^ 2 / 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hker0 (x y : r.W → S) : exp (-(∑ n, ‖φ (x (r.cut n)) - φ (y (r.cut n))‖ ^ 2) / 2) =
      exp (-‖f x - f y‖ ^ 2 / 2) := by
    simpa using hker x y 0
  have hFi (c : r.M → E) : Integrable (F c) (Measure.pi fun _ ↦ ν) := by
    refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) zero_le_two
  have hfm : Measurable f :=
    (WithLp.measurable_toLp 2 _).comp (by fun_prop : Measurable fun x : r.W → S ↦
      fun n ↦ φ (x (r.cut n)))
  simp only [integral_eq_integral_integral ν hφ r, BondReflection.sign_smul_smul,
    Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, smul_zero, sub_zero, hker, hker0]
  exact sq_integral_integral_mul_exp_neg_norm_sq_le (hFi _) (hFi _) hfm hfm _

/-- **A reflection finds more vanishing shifts.** Suppose that the shifts `g` have a positive
partition function, that no shifts built from the values of `g` have a larger one, and that `g` does
not vanish on a cut bond. Then some shifts built from the values of `g` have the same partition
function and vanish on more bonds. -/
private lemma exists_card_zero_lt [DecidableEq E] (hφ : Measurable φ) (r : BondReflection b)
    {g : K → E} {n : r.N} (hn : g (r.bond.symm (.inr n)) ≠ 0) (hpos : 0 < Z[g])
    (hbest : ∀ g' : K → E, (∀ k, g' k = 0 ∨ ∃ (s : ℤˣ) (k' : K), g' k = s • g k') →
      Z[g'] ≤ Z[g]) :
    ∃ g' : K → E, (∀ k, g' k = 0 ∨ ∃ (s : ℤˣ) (k' : K), g' k = s • g k') ∧ Z[g'] = Z[g] ∧
      (Finset.univ.filter fun k ↦ g k = 0).card < (Finset.univ.filter fun k ↦ g' k = 0).card := by
  have hval (c : r.M → K) (k : K) :
      (r.sign k • Sum.elim (Sum.elim (fun m ↦ r.sign (c m) • g (c m))
        fun m ↦ r.sign (c m) • g (c m)) (fun _ ↦ 0) (r.bond k)) = 0 ∨
      ∃ (s : ℤˣ) (k' : K), (r.sign k • Sum.elim (Sum.elim (fun m ↦ r.sign (c m) • g (c m))
        fun m ↦ r.sign (c m) • g (c m)) (fun _ ↦ 0) (r.bond k)) = s • g k' := by
    rcases r.bond k with (m | m) | m
    · exact .inr ⟨r.sign k * r.sign (c m), c m, (mul_smul _ _ _).symm⟩
    · exact .inr ⟨r.sign k * r.sign (c m), c m, (mul_smul _ _ _).symm⟩
    · exact .inl (smul_zero _)
  have hsq := sq_integral_le_mul ν hφ r g
  have hcard := r.card_zero_lt_or_card_zero_lt g hn
  set gl : K → E := fun k ↦ r.sign k • Sum.elim (Sum.elim
    (fun m ↦ r.sign (r.bond.symm (.inl (.inl m))) • g (r.bond.symm (.inl (.inl m))))
    fun m ↦ r.sign (r.bond.symm (.inl (.inl m))) • g (r.bond.symm (.inl (.inl m))))
    (fun _ ↦ 0) (r.bond k) with hgl
  set gr : K → E := fun k ↦ r.sign k • Sum.elim (Sum.elim
    (fun m ↦ r.sign (r.bond.symm (.inl (.inr m))) • g (r.bond.symm (.inl (.inr m))))
    fun m ↦ r.sign (r.bond.symm (.inl (.inr m))) • g (r.bond.symm (.inl (.inr m))))
    (fun _ ↦ 0) (r.bond k) with hgr
  have hglv := hval fun m ↦ r.bond.symm (.inl (.inl m))
  have hgrv := hval fun m ↦ r.bond.symm (.inl (.inr m))
  have hl : Z[gl] ≤ Z[g] := hbest gl hglv
  have hr : Z[gr] ≤ Z[g] := hbest gr hgrv
  replace hsq : Z[g] ^ 2 ≤ Z[gl] * Z[gr] := hsq
  have hl0 : 0 ≤ Z[gl] := integral_nonneg fun _ ↦ (exp_pos _).le
  have hr0 : 0 ≤ Z[gr] := integral_nonneg fun _ ↦ (exp_pos _).le
  have hleq : Z[gl] = Z[g] := le_antisymm hl <| le_of_mul_le_mul_right
    (by nlinarith [mul_le_mul_of_nonneg_left hr hl0]) hpos
  have hreq : Z[gr] = Z[g] := le_antisymm hr <| le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_right hl hr0]) hpos
  rcases hcard with hcard | hcard
  · exact ⟨gl, hglv, hleq, hcard⟩
  · exact ⟨gr, hgrv, hreq, hcard⟩

/-- **Gaussian domination** (Fröhlich–Simon–Spencer): on a finite set of bonds, each of which is
cut by some reflection, shifting the bonds does not increase the partition function. -/
theorem integral_exp_neg_sum_norm_sq_le_of_bondReflection (hφ : Measurable φ) {J : Type*}
    (r : J → BondReflection b) (hcut : ∀ k, ∃ j n, (r j).bond k = .inr n) (h : K → E) :
    Z[h] ≤ Z[(0 : K → E)] := by
  classical
  set z : (K → E) → ℝ := fun g ↦ Z[g] with hz
  change z h ≤ z (0 : K → E)
  set T : Set E := insert 0 (Set.range h ∪ Set.range (-h)) with hT
  have hTfin : T.Finite := ((Set.finite_range h).union (Set.finite_range (-h))).insert 0
  have hTneg (s : ℤˣ) {v : E} (hv : v ∈ T) : s • v ∈ T := by
    obtain rfl | rfl := Int.units_eq_one_or s
    · rwa [one_smul]
    rw [Units.neg_smul, one_smul]
    rcases hv with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [hT]
    · exact .inr (.inr ⟨k, rfl⟩)
    · exact .inr (.inl ⟨k, by simp⟩)
  set H := (Set.Finite.pi fun _ : K ↦ hTfin).toFinset with hH
  have hmemH (g : K → E) : g ∈ H ↔ ∀ k, g k ∈ T := by simp [hH, Set.mem_pi]
  have hhH : h ∈ H := (hmemH h).2 fun k ↦ .inr (.inl ⟨k, rfl⟩)
  obtain ⟨g₀, hg₀, hmax⟩ := H.exists_max_image z ⟨h, hhH⟩
  obtain ⟨g, hg, hzero⟩ := (H.filter fun g ↦ z g = z g₀).exists_max_image
    (fun g ↦ (Finset.univ.filter fun k ↦ g k = 0).card) ⟨g₀, by simpa using hg₀⟩
  rw [Finset.mem_filter] at hg
  obtain hpos | hpos : z g = 0 ∨ 0 < z g :=
    (integral_nonneg fun _ ↦ (exp_pos _).le : (0 : ℝ) ≤ z g).eq_or_lt'
  · exact ((hmax h hhH).trans (hg.2.symm.trans hpos).le).trans
      (integral_nonneg fun _ ↦ (exp_pos _).le)
  suffices g = 0 by
    rw [← this, hg.2]
    exact hmax h hhH
  funext k
  by_contra hk
  obtain ⟨j, n, hjn⟩ := hcut k
  have hk' : g ((r j).bond.symm (.inr n)) ≠ 0 := by rwa [← hjn, Equiv.symm_apply_apply]
  have hmem (g' : K → E) (hg' : ∀ k, g' k = 0 ∨ ∃ (s : ℤˣ) (k' : K), g' k = s • g k') :
      g' ∈ H := (hmemH g').2 fun k ↦ by
    rcases hg' k with h0 | ⟨s, k', h'⟩
    · exact h0 ▸ Set.mem_insert _ _
    · exact h' ▸ hTneg s ((hmemH g).1 hg.1 k')
  obtain ⟨g', hg', hZ, hlt⟩ := exists_card_zero_lt ν hφ (r j) hk' hpos
    fun g' hg' ↦ (hmax g' (hmem g' hg')).trans hg.2.ge
  exact hlt.not_ge (hzero g' (Finset.mem_filter.2 ⟨hmem g' hg', hZ.trans hg.2⟩))

end GaussianDomination

end SimpleGraph

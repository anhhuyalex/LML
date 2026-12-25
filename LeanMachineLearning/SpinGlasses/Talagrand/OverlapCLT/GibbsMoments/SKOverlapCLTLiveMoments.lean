/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductOfWeightedSums
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Perturbation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairGaussian

/-!
# Live-replica T-moments: integrability and linearity in the disorder

The mixed T-moments of Talagrand, Section 1.10, integrate a product of Gibbs-mean dependent
factors over the replicas and then over the disorder. To expand a product of sums of such factors
into monomials one needs to interchange the disorder integral with a finite sum. The generic
finite-tilted integration calculus supplies this step; the model-specific measurable bounds
are proved once and reused by the exact expansion and later conditional moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- For fixed replicas, a `T`-factor is a continuous function of the vector of Gibbs means. -/
theorem continuous_flagged_overlap {R : Type*} {n : ℕ} (l s : Bool) (x y : R) (c d : ℝ)
    (ρ : R → Fin n → ℤˣ) :
    Continuous fun z : Fin n → ℝ => (c * ∑ i, (if l then (ρ x i : ℝ) - z i else z i) *
      (if s then (ρ y i : ℝ) - z i else z i)) - d := by
  cases l <;> cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- Finite linear combinations of observables that are continuous in the vector of Gibbs means can
be averaged termwise over the replicas and the disorder. -/
theorem integral_sk_replica_sum_mul_comp_mean {R ι : Type*} [Fintype R] (N : ℕ) (β h : ℝ)
    {E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ} (hE : E = skEnergy% N β h)
    {bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ}
    (hb : ∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g)))
    (t : Finset ι) (w : ι → ℝ) (Φ : ι → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ)
    (hΦ : ∀ i ρ, ∃ P : (Fin (N + 1) → ℝ) → ℝ, Continuous P ∧ ∀ g, Φ i g ρ = P (bmean g)) :
    ∫ g, ∫ ρ, ∑ i ∈ t, w i * Φ i g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
      ∑ i ∈ t, w i * ∫ g, ∫ ρ, Φ i g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  have hmeas : ∀ σ, Measurable fun g => E g σ := fun σ => by
    subst hE
    fun_prop
  choose P hP hPΦ using hΦ
  simp only [hPΦ]
  refine integral_integral_pi_count_tilted_sum_mul_comp E hmeas (m := bmean)
    (measurable_pi_iff.2 fun i => ?_) (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ))
      (b := 1)) (fun g i _ => ?_) t w
      (fun i z ρ => P i ρ z) hP
  · simp only [hb]
    exact measurable_integral_count_tilted E hmeas fun σ => (σ i : ℝ)
  · rw [hb]
    exact abs_le.1 (abs_integral_spin_le_one (E g) i)

/-- For fixed replicas, a product of `T`-factors is a continuous function of the vector of Gibbs
means. -/
theorem exists_continuous_eq_prod_T {R K : Type*} (N : ℕ) (q : ℝ)
    {bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ}
    {T : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ}
    (hT : ∀ l s x y g ρ, T l s x y g ρ = ((N + 1 : ℝ)⁻¹ * ∑ i,
      (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
      (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q))
    (l s : K → Bool) (x y : K → R) (t : Finset K) (ρ : R → Fin (N + 1) → ℤˣ) :
    ∃ P : (Fin (N + 1) → ℝ) → ℝ, Continuous P ∧
      ∀ g, ∏ k ∈ t, T (l k) (s k) (x k) (y k) g ρ = P (bmean g) :=
  ⟨_, continuous_finsetProd t fun k _ => continuous_flagged_overlap (l k) (s k) (x k) (y k)
    (N + 1 : ℝ)⁻¹ (if l k || s k then 0 else q) ρ,
    fun _ => prod_congr rfl fun _ _ => hT _ _ _ _ _ _⟩

/-- **Measurability and boundedness of a product of `T`-sums.** For every choice of data, the
integrand `∏_k ∑_m γ k m T(l,s;x,y)` is measurable in the disorder and uniformly bounded. -/
theorem sk_live_T_family_meas_bound (N : ℕ) (β h q : ℝ)
    {R : Type*} {K M : Type*} [Fintype K] [Fintype M]
    (l s : K → M → Bool) (x y : K → M → R) (γ : K → M → ℝ) :
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let Tp : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) →
        (R → Fin (N + 1) → ℤˣ) → ℝ := fun l s x y g ρ =>
      ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
        (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q)
    (∀ ρ : R → Fin (N + 1) → ℤˣ, Measurable fun g : FinPairs (N + 1) → ℝ =>
      ∏ k, ∑ m, γ k m * Tp (l k m) (s k m) (x k m) (y k m) g ρ) ∧
    ∀ g (ρ : R → Fin (N + 1) → ℤˣ),
      |∏ k, ∑ m, γ k m * Tp (l k m) (s k m) (x k m) (y k m) g ρ| ≤
        ∏ k, ∑ m, |γ k m| * (4 + |q|) := by
  intro E bmean Tp
  have hmeasE : ∀ σ, Measurable fun g : FinPairs (N + 1) → ℝ => E g σ := fun σ => by
    dsimp only [E]
    fun_prop
  have hbm : ∀ i, Measurable fun g : FinPairs (N + 1) → ℝ => bmean g i := fun i =>
    measurable_integral_count_tilted (fun g σ => E g σ) hmeasE (fun σ => (σ i : ℝ))
  have hTp_meas : ∀ l s x y (ρ : R → Fin (N + 1) → ℤˣ),
      Measurable fun g : FinPairs (N + 1) → ℝ => Tp l s x y g ρ := fun l s x y ρ =>
    (continuous_flagged_overlap l s x y (N + 1 : ℝ)⁻¹ (if l || s then 0 else q) ρ).measurable.comp
      (measurable_pi_iff.2 hbm)
  have hside : ∀ (c : Bool) (z : R) g (ρ : R → Fin (N + 1) → ℤˣ) i,
      |(if c then (ρ z i : ℝ) - bmean g i else bmean g i)| ≤ 2 := fun c z g ρ i => by
    have hb1 : |bmean g i| ≤ 1 := abs_integral_spin_le_one (E g) i
    cases c
    · exact hb1.trans one_le_two
    · exact (abs_sub _ _).trans ((add_le_add (Int.abs_units_cast_le_one _) hb1).trans_eq
        one_add_one_eq_two)
  have hTp_bound : ∀ l s x y g (ρ : R → Fin (N + 1) → ℤˣ), |Tp l s x y g ρ| ≤ 4 + |q| :=
    fun l s x y g ρ => by
    refine (abs_sub _ _).trans (add_le_add (LE.le.trans_eq ?_ (by norm_num : (2 * 2 : ℝ) = 4))
      (by split_ifs <;> simp))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    simpa using inv_card_mul_sum_le (ι := Fin (N + 1)) (R := ℝ) (by norm_num) fun i =>
      abs_mul_le_mul_of_abs_le (hside l x g ρ i) (hside s y g ρ i)
  refine ⟨fun ρ => Finset.measurable_prod _ fun k _ => Finset.measurable_sum _ fun m _ =>
    measurable_const.mul (hTp_meas _ _ _ _ ρ),
    fun g ρ => abs_prod_le_prod _ fun k _ => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hTp_bound _ _ _ _ g ρ) (abs_nonneg _))

/-- **Exact monomial expansion.** A product over factors `k` of finite sums of T-terms with
live replica labels is the sum over monomials `f : K → M` of `∏ γ` times the monomial's
disorder- and replica-averaged product. No hypothesis on the parameters is needed. -/
theorem sk_live_T_expansion_exact (N : ℕ) (β h q : ℝ)
    {R : Type*} [Fintype R] {K M : Type*} [Fintype K] [DecidableEq K] [Fintype M]
    (l s : K → M → Bool) (x y : K → M → R) (γ : K → M → ℝ) :
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let Tp : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) →
        (R → Fin (N + 1) → ℤˣ) → ℝ := fun l s x y g ρ =>
      ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
        (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q)
    (∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ k, ∑ m, γ k m * Tp (l k m) (s k m) (x k m) (y k m) g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) =
      ∑ f : K → M, (∏ k, γ k (f k)) * ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ k, Tp (l k (f k)) (s k (f k)) (x k (f k)) (y k (f k)) g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  intro E bmean Tp
  have h := integral_sk_replica_sum_mul_comp_mean (R := R) N β h (E := E) rfl (bmean := bmean)
    (fun _ _ => rfl) (univ : Finset (K → M)) (fun f => ∏ k, γ k (f k))
    (fun f g ρ => ∏ k, Tp (l k (f k)) (s k (f k)) (x k (f k)) (y k (f k)) g ρ) fun f ρ =>
      exists_continuous_eq_prod_T N q (T := Tp) (fun _ _ _ _ _ _ => rfl) (fun k => l k (f k))
        (fun k => s k (f k)) (fun k => x k (f k)) (fun k => y k (f k)) univ ρ
  rw [← h]
  simp only [prod_sum_mul_eq_sum_prod_mul_prod]

/-- **The T-reduction.** A product over factors `k` of finite sums `∑_m γ k m * T(l,s;x,y)` of
T-terms with live replica labels is, up to `O(k+1)`, the sum over monomials `f : K → M` of
`∏ γ` times the Gaussian reference of Proposition 1.10.4 for the monomial. The constant is chosen
before the model parameters and the site count; the factor data are fixed. -/
theorem sk_live_T_expansion_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type*} [Fintype R] [LinearOrder R]
    {K M : Type*} [Fintype K] [DecidableEq K] [Fintype M]
    (l s : K → M → Bool) (x y : K → M → R)
    (hxy : ∀ k m, l k m = true → s k m = true → x k m ≠ y k m) (γ : K → M → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ)
      (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ)
      (Tp : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ)
      (qhat : ℝ),
      E = skEnergy% N β h →
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      (∀ l s x y g ρ, Tp l s x y g ρ = ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
        (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q)) →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
    |(∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ k, ∑ m, γ k m * Tp (l k m) (s k m) (x k m) (y k m) g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      ∑ f : K → M, (∏ k, γ k (f k)) *
        ((∏ κ : R × R, ∫ z : ℝ, (√(skPairLimitVariance β q qhat / (N + 1 : ℝ)) * z) ^
            (Finset.univ.filter fun k => (l k (f k) = true ∧ s k (f k) = true) ∧
              (min (x k (f k)) (y k (f k)), max (x k (f k)) (y k (f k))) = κ).card
            ∂gaussianReal 0 1) *
          ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
            ∏ k ∈ Finset.univ.filter (fun k => ¬(l k (f k) = true ∧ s k (f k) = true)),
              Tp (l k (f k)) (s k (f k)) (x k (f k)) (y k (f k)) g ρ
            ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card K + 1 : ℕ) : ℝ) / 2) := by
  choose C hC0 hC using fun f : K → M => sk_T_pair_gaussian_moment_uniform hΘ (R := R)
    (J := K) (fun k => l k (f k)) (fun k => s k (f k))
    (fun k => if l k (f k) = true ∧ s k (f k) = true then min (x k (f k)) (y k (f k))
      else x k (f k))
    (fun k => if l k (f k) = true ∧ s k (f k) = true then max (x k (f k)) (y k (f k))
      else y k (f k))
    Finset.univ (fun k _ hl hs => by
      simp only [hl, hs, and_self, ite_true]
      exact min_lt_max.mpr (hxy k (f k) hl hs))
  have hw : 0 ≤ ∑ f : K → M, |∏ k, γ k (f k)| * C f :=
    sum_nonneg fun f _ => mul_nonneg (abs_nonneg _) (hC0 f).le
  refine ⟨∑ f : K → M, |∏ k, γ k (f k)| * C f + 1, by linarith, ?_⟩
  intro β h q hx N E bmean Tp qhat hE hb hT hqhat
  -- ordering the labels of the pair factors changes neither the factors nor the classes
  have hprod : ∀ (f : K → M) (t : Finset K), (∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
      ∏ k ∈ t, Tp (l k (f k)) (s k (f k)) (x k (f k)) (y k (f k)) g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) = _ := fun f t =>
    integral_congr_ae (ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun ρ =>
      prod_congr rfl fun k _ => (hT _ _ _ _ g ρ).trans (congrArg (fun c => (N + 1 : ℝ)⁻¹ * c - _)
        (sum_congr rfl fun i _ => (flagged_mul_min_max (fun x => (ρ x i : ℝ)) (bmean g i)
          (l k (f k)) (s k (f k)) (x k (f k)) (y k (f k))).symm))))
  obtain rfl : bmean = _ := funext₂ hb
  obtain rfl : Tp = _ := by funext l s x y g ρ; exact hT l s x y g ρ
  subst hE hqhat
  rw [sk_live_T_expansion_exact N β h q l s x y γ, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine (abs_sum_mul_le_div univ _ _ C fun f _ => ?_).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  refine (congrArg abs (congrArg₂ (· - ·) (hprod f univ) (congrArg₂ (· * ·)
    (prod_congr rfl fun κ _ => ?_) (hprod f _)))).trans_le
      (hC f β h q hx N _ _ _ _ rfl (fun _ _ => rfl) (fun _ => rfl) rfl)
  refine integral_congr_ae (ae_of_all _ fun z => congrArg (fun t : Finset K => _ ^ t.card)
    (filter_congr fun k _ => and_congr_right fun hk => ?_))
  simp only [hk.1, hk.2, and_self, ite_true]

/-- **Dropping pair terms.** If the pair labels of different factors are pairwise distinct, every
monomial containing a pair term has an odd (size one) pair class, so the pair terms of all factors
can be deleted at the cost of `O(k+1)`. -/
theorem sk_live_T_drop_pair_terms_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type*} [Fintype R] [LinearOrder R]
    {K M : Type*} [Fintype K] [Fintype M]
    (l s : K → M → Bool) (x y : K → M → R)
    (hxy : ∀ k m, l k m = true → s k m = true → x k m ≠ y k m) (γ : K → M → ℝ)
    (hinj : ∀ k k' m m', k ≠ k' → (l k m = true ∧ s k m = true) →
      (l k' m' = true ∧ s k' m' = true) → γ k m ≠ 0 → γ k' m' ≠ 0 →
      (min (x k m) (y k m), max (x k m) (y k m)) ≠
        (min (x k' m') (y k' m'), max (x k' m') (y k' m'))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let Tp : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) →
        (R → Fin (N + 1) → ℤˣ) → ℝ := fun l s x y g ρ =>
      ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
        (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q)
    |(∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ k, ∑ m, γ k m * Tp (l k m) (s k m) (x k m) (y k m) g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ k, ∑ m, (if l k m = true ∧ s k m = true then 0 else γ k m) *
          Tp (l k m) (s k m) (x k m) (y k m) g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card K + 1 : ℕ) : ℝ) / 2) := by
  classical
  obtain ⟨C, hC0, hC⟩ := sk_live_T_expansion_uniform hΘ l s x y hxy γ
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  intro E bmean Tp
  have h1 := hC β h q hx N _ _ _ _ rfl (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) rfl
  rw [sk_live_T_expansion_exact N β h q l s x y
    (fun k m => if l k m = true ∧ s k m = true then 0 else γ k m)]
  convert h1 using 3
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hγ : ∀ k, γ k (f k) ≠ 0
  swap
  · push Not at hγ
    obtain ⟨k1, hk1⟩ := hγ
    rw [prod_eq_zero (mem_univ k1) (by simp [hk1]), prod_eq_zero (mem_univ k1) hk1, zero_mul,
      zero_mul]
  by_cases hpf : ∃ k, l k (f k) = true ∧ s k (f k) = true
  · -- the class of the label of `k0` has one element, and odd Gaussian moments vanish
    obtain ⟨k0, hk0⟩ := hpf
    have hcard : ((Finset.univ : Finset K).filter fun k =>
        (l k (f k) = true ∧ s k (f k) = true) ∧
          (min (x k (f k)) (y k (f k)), max (x k (f k)) (y k (f k))) =
          (min (x k0 (f k0)) (y k0 (f k0)), max (x k0 (f k0)) (y k0 (f k0)))) = {k0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hk, heq⟩ => ?_, by rintro rfl; exact ⟨hk0, rfl⟩⟩
      by_contra hne
      exact hinj k k0 (f k) (f k0) hne hk hk0 (hγ k) (hγ k0) heq
    rw [prod_eq_zero (mem_univ k0) (by simp [hk0]), zero_mul]
    refine (mul_eq_zero_of_right _ (mul_eq_zero_of_left (prod_eq_zero (mem_univ
      (min (x k0 (f k0)) (y k0 (f k0)), max (x k0 (f k0)) (y k0 (f k0)))) ?_) _)).symm
    rw [hcard, Finset.card_singleton]
    exact integral_pow_scaled_gaussianReal_of_odd _ odd_one
  · simp only [not_exists] at hpf
    simp [hpf]

/-- **Exact expansion with one marked factor.** A weighted sum over the terms of the factor `k`
times the average of the product of the other factors, as a sum over monomials. -/
theorem sum_mul_integral_prod_erase_T_sum {R K M : Type*} [Fintype R] [Fintype K] [DecidableEq K]
    [Fintype M] (N : ℕ) (β h q : ℝ)
    {E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ} (hE : E = skEnergy% N β h)
    {bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ}
    (hb : ∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g)))
    {T : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ}
    (hT : ∀ l s x y g ρ, T l s x y g ρ = ((N + 1 : ℝ)⁻¹ * ∑ i,
      (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
      (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q))
    (l s : K → M → Bool) (x y : K → M → R) (γ : K → M → ℝ) (k : K) (b : M → ℝ) :
    (∑ m, γ k m * b m) *
        ∫ g, ∫ ρ, ∏ j ∈ univ.erase k, ∑ m, γ j m * T (l j m) (s j m) (x j m) (y j m) g ρ
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
      ∑ f : K → M, (∏ j, γ j (f j)) * (b (f k) *
        ∫ g, ∫ ρ, ∏ j ∈ univ.erase k, T (l j (f j)) (s j (f j)) (x j (f j)) (y j (f j)) g ρ
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) := by
  have h := integral_sk_replica_sum_mul_comp_mean (R := R) N β h hE hb (univ : Finset (K → M))
    (fun f => ∏ j, γ j (f j)) (fun f g ρ => b (f k) * ∏ j ∈ univ.erase k,
      T (l j (f j)) (s j (f j)) (x j (f j)) (y j (f j)) g ρ) fun f ρ => by
    obtain ⟨P, hPc, hPe⟩ := exists_continuous_eq_prod_T N q hT (fun j => l j (f j))
      (fun j => s j (f j)) (fun j => x j (f j)) (fun j => y j (f j)) (univ.erase k) ρ
    exact ⟨_, hPc.const_mul _, fun g => by rw [hPe]⟩
  simp only [integral_const_mul] at h
  rw [← h]
  have e g ρ := (sum_mul_mul_prod_erase_sum γ
    (fun j m => T (l j m) (s j m) (x j m) (y j m) g ρ) k b).symm
  simp only [e, integral_const_mul]

/-- **Integration by parts for a pair-only factor.** Let `S₀ = ∑_m γ₀ m T(1,1;u m,v m)` contain only
pair terms, and let `S_k = ∑_m γ k m T(l,s;x,y)` be arbitrary sums of `T`-factors. Then
`ν(S₀ ∏_k S_k) = A² / (N + 1) * ∑_k w_k ν(∏_{i ≠ k} S_i) + O(k+1)`, where `A²` is the limiting
variance of the pair component (`skPairLimitVariance`) and `w_k` is
the sum of `γ₀ m₀ γ k m` over the pair terms `m` of `S_k` with the unordered label `{u m₀, v m₀}`.
There is no condition on the labels. The constant depends on the factor data and on `Θ` only. -/
theorem sk_live_T_pair_only_mul_prod_uniform {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R K M M₀ : Type*} [Fintype R] [LinearOrder R] [Fintype K] [DecidableEq K] [Fintype M]
    [Fintype M₀] (u v : M₀ → R) (huv : ∀ m, u m ≠ v m) (γ₀ : M₀ → ℝ)
    (l s : K → M → Bool) (x y : K → M → R)
    (hxy : ∀ k m, l k m = true → s k m = true → x k m ≠ y k m) (γ : K → M → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ)
      (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ)
      (T : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ)
      (qhat : ℝ),
      E = skEnergy% N β h →
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      (∀ l s x y g ρ, T l s x y g ρ = ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
        (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q)) →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      |(∫ g, ∫ ρ, (∑ m, γ₀ m * T true true (u m) (v m) g ρ) *
            ∏ k, ∑ m, γ k m * T (l k m) (s k m) (x k m) (y k m) g ρ
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        skPairLimitVariance β q qhat / (N + 1 : ℝ) *
          ∑ k, (∑ m₀, ∑ m, if (l k m = true ∧ s k m = true) ∧ s(x k m, y k m) = s(u m₀, v m₀)
              then γ₀ m₀ * γ k m else 0) *
            ∫ g, ∫ ρ, ∏ i ∈ univ.erase k, ∑ m, γ i m * T (l i m) (s i m) (x i m) (y i m) g ρ
              ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
              ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
        C / ((N : ℝ) + 1) ^ (((Fintype.card K + 2 : ℕ) : ℝ) / 2) := by
  choose C hC0 hC using fun i : M₀ × (K → M) => sk_T_pair_contraction_uniform hΘ
    (fun k => l k (i.2 k)) (fun k => s k (i.2 k)) (fun k => x k (i.2 k)) (fun k => y k (i.2 k))
    (fun k => hxy k (i.2 k)) (u i.1) (v i.1) (huv i.1) univ
  let w : M₀ × (K → M) → ℝ := fun i => γ₀ i.1 * ∏ k, γ k (i.2 k)
  have hw : 0 ≤ ∑ i, |w i| * C i := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC0 i).le
  refine ⟨∑ i, |w i| * C i + 1, by linarith, fun β h q hx N E bmean T qhat hE hb hT hqhat => ?_⟩
  have hsum := abs_sum_mul_le_div univ w _ C fun i _ =>
    hC i β h q hx N E bmean T qhat hE hb hT hqhat
  refine (le_of_eq (congrArg abs ?_)).trans (hsum.trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
  have hlin := integral_sk_replica_sum_mul_comp_mean (R := R) N β h hE hb
    (univ : Finset (M₀ × (K → M))) w
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · rw [← hlin _ fun i ρ => ?_]
    · refine integral_congr_ae (ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun ρ => ?_))
      dsimp only
      rw [prod_univ_sum (fun _ => univ), Fintype.piFinset_univ, sum_mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun m _ => sum_congr rfl fun f _ => ?_
      rw [prod_mul_distrib]
      ring
    · obtain ⟨P, hPc, hPe⟩ := exists_continuous_eq_prod_T N q hT (fun k => l k (i.2 k))
        (fun k => s k (i.2 k)) (fun k => x k (i.2 k)) (fun k => y k (i.2 k)) univ ρ
      exact ⟨_, (continuous_flagged_overlap true true (u i.1) (v i.1) (N + 1 : ℝ)⁻¹ 0 ρ).mul hPc,
        fun g => by rw [hPe, hT]; rfl⟩
  · simp only [mul_sum, mul_left_comm (w _)]
    rw [sum_comm]
    simp only [← mul_sum]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun m₀ _ => ?_
    have h2 := sum_mul_integral_prod_erase_T_sum N β h q hE hb hT l s x y γ k fun m =>
      if (l k m = true ∧ s k m = true) ∧ s(x k m, y k m) = s(u m₀, v m₀) then γ₀ m₀ else 0
    simp only [mul_ite, mul_zero, mul_comm (γ k _) (γ₀ m₀)] at h2
    rw [h2]
    refine sum_congr rfl fun f _ => ?_
    simp only [w, ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs
    · ring
    · rfl

/-- **Pointwise T-expansion of an overlap.** For every real vector `b` (the Gibbs mean in the
applications) the centered overlap of two replicas is the sum of the four `T`-factors with all
flag choices (Talagrand, Eq. (1.246)). -/
theorem sum_flag_T_factor_eq_overlap {R : Type*} (N : ℕ) (q : ℝ) (b : Fin (N + 1) → ℝ)
    (ρ : R → Fin (N + 1) → ℤˣ) (x y : R) :
    (∑ ls : Bool × Bool, (((N + 1 : ℝ)⁻¹ * ∑ i,
        (if ls.1 then (ρ x i : ℝ) - b i else b i) *
        (if ls.2 then (ρ y i : ℝ) - b i else b i)) - (if ls.1 || ls.2 then 0 else q))) =
      (N + 1 : ℝ)⁻¹ * ∑ i, (ρ x i : ℝ) * (ρ y i : ℝ) - q := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    Bool.true_or, Bool.false_or, Bool.or_self, sub_zero]
  have : ∀ i : Fin (N + 1), ((ρ x i : ℝ) - b i) * ((ρ y i : ℝ) - b i) +
      ((ρ x i : ℝ) - b i) * b i + (b i * ((ρ y i : ℝ) - b i) + b i * b i) =
      (ρ x i : ℝ) * (ρ y i : ℝ) := fun i => by ring
  have hsum : (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - b i) * ((ρ y i : ℝ) - b i) +
      (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - b i) * b i +
      ((N + 1 : ℝ)⁻¹ * ∑ i, b i * ((ρ y i : ℝ) - b i) + (N + 1 : ℝ)⁻¹ * ∑ i, b i * b i) =
      (N + 1 : ℝ)⁻¹ * ∑ i, (ρ x i : ℝ) * (ρ y i : ℝ) := by
    rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 2
    funext i
    exact this i
  linarith only [hsum]

/-- **The increment in pair form.** For signs `sg₁(i₁) sg₂(i₂)` with `∑ sg = 0` on each factor,
the combination of centered overlaps `∑ sg₁ sg₂ (R_{X i₁,Y i₂} - q)` equals the corresponding
combination of pair `T`-factors `T(1,1;X i₁,Y i₂)`: all single and global terms cancel. -/
theorem sum_sign_overlap_eq_pair_T {R : Type*} (N : ℕ) (q : ℝ) (b : Fin (N + 1) → ℝ)
    (ρ : R → Fin (N + 1) → ℤˣ) (X Y : Bool → R) :
    (∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
      ((N + 1 : ℝ)⁻¹ * ∑ v, (ρ (X i.1) v : ℝ) * (ρ (Y i.2) v : ℝ) - q)) =
    ∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
      (((N + 1 : ℝ)⁻¹ * ∑ v, ((ρ (X i.1) v : ℝ) - b v) * ((ρ (Y i.2) v : ℝ) - b v))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  have hv : ∀ v : Fin (N + 1), ∀ x y : R, (ρ x v : ℝ) * (ρ y v : ℝ) =
      ((ρ x v : ℝ) - b v) * ((ρ y v : ℝ) - b v) + ((ρ x v : ℝ) - b v) * b v +
        (b v * ((ρ y v : ℝ) - b v) + b v * b v) := fun v x y => by ring
  have hsum : ∀ x y : R, (N + 1 : ℝ)⁻¹ * ∑ v, (ρ x v : ℝ) * (ρ y v : ℝ) =
      (N + 1 : ℝ)⁻¹ * ∑ v, ((ρ x v : ℝ) - b v) * ((ρ y v : ℝ) - b v) +
      (N + 1 : ℝ)⁻¹ * ∑ v, ((ρ x v : ℝ) - b v) * b v +
      ((N + 1 : ℝ)⁻¹ * ∑ v, b v * ((ρ y v : ℝ) - b v) + (N + 1 : ℝ)⁻¹ * ∑ v, b v * b v) :=
    fun x y => by
    rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 2
    funext v
    exact hv v x y
  simp only [hsum]
  ring

/-- **A centered overlap polynomial as a sum of `T`-terms.** For every real vector `b`,
`∑_i c i (R_{A i,B i} - q)` is the `T`-sum with coefficient `c i` on all four flag choices. -/
theorem sum_spec_eq_overlap_poly {R I : Type*} [Fintype I] (N : ℕ) (q : ℝ)
    (b : Fin (N + 1) → ℝ) (ρ : R → Fin (N + 1) → ℤˣ) (c : I → ℝ) (A B : I → R) :
    (∑ m : I × (Bool × Bool), c m.1 *
      (((N + 1 : ℝ)⁻¹ * ∑ i,
        (if m.2.1 then (ρ (A m.1) i : ℝ) - b i else b i) *
        (if m.2.2 then (ρ (B m.1) i : ℝ) - b i else b i)) - (if m.2.1 || m.2.2 then 0 else q))) =
    ∑ i, c i * ((N + 1 : ℝ)⁻¹ * ∑ v, (ρ (A i) v : ℝ) * (ρ (B i) v : ℝ) - q) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  exact sum_flag_T_factor_eq_overlap N q b ρ (A i) (B i)

/-- **Integration by parts for an increment of overlaps.** Let
`Inc = ∑ sg₁ sg₂ (R_{X i₁,Y i₂} - q)` and let `U_k = ∑_i c k i (R_{A k i,B k i} - q)` be arbitrary
overlap polynomials. Then
`ν(Inc ∏_k U_k) = A² / (N + 1) * ∑_k w_k ν(∏_{j ≠ k} U_j) + O(k+1)`, where `A²` is the limiting
variance of the pair component (`skPairLimitVariance`) and `w_k` is
the sum of `sg₁ sg₂ c k i` over the labels `{A k i, B k i} = {X i₁, Y i₂}`. -/
theorem sk_live_inc_mul_prod_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R K I : Type*} [Fintype R] [LinearOrder R] [Fintype K] [DecidableEq K] [Fintype I]
    (c : K → I → ℝ) (A B : K → I → R) (X Y : Bool → R)
    (hAB : ∀ k i, A k i ≠ B k i) (hXY : ∀ i₁ i₂, X i₁ ≠ Y i₂) (w : K → ℝ)
    (hw : ∀ k, w k = ∑ j : Bool × Bool, ∑ i, if s(A k i, B k i) = s(X j.1, Y j.2) then
      (if j.1 then (1 : ℝ) else -1) * (if j.2 then 1 else -1) * c k i else 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ) (qhat : ℝ),
      E = skEnergy% N β h →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      |(∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
          (∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
            ((N + 1 : ℝ)⁻¹ * ∑ v, (ρ (X i.1) v : ℝ) * (ρ (Y i.2) v : ℝ) - q)) *
          ∏ k, ∑ i, c k i * ((N + 1 : ℝ)⁻¹ * ∑ v, (ρ (A k i) v : ℝ) * (ρ (B k i) v : ℝ) - q)
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        skPairLimitVariance β q qhat / (N + 1 : ℝ) *
          ∑ k, w k * ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ k' ∈ univ.erase k,
              ∑ i, c k' i * ((N + 1 : ℝ)⁻¹ * ∑ v, (ρ (A k' i) v : ℝ) * (ρ (B k' i) v : ℝ) - q)
              ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
              ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
        C / ((N : ℝ) + 1) ^ (((Fintype.card K + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_live_T_pair_only_mul_prod_uniform hΘ (M := I × (Bool × Bool))
    (fun j : Bool × Bool => X j.1) (fun j => Y j.2) (fun j => hXY j.1 j.2)
    (fun j => (if j.1 then (1 : ℝ) else -1) * (if j.2 then 1 else -1))
    (fun _ m => m.2.1) (fun _ m => m.2.2) (fun k m => A k m.1) (fun k m => B k m.1)
    (fun k m _ _ => hAB k m.1) (fun k m => c k m.1)
  refine ⟨C, hC0, fun β h q hx N E qhat hE hqhat => ?_⟩
  have h1 := hC β h q hx N E _ _ qhat hE (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) hqhat
  simp only [sum_spec_eq_overlap_poly] at h1
  convert h1 using 6 with g
  · funext ρ
    rw [sum_sign_overlap_eq_pair_T N q
      (fun i => ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) ρ X Y]
    simp only [ite_true, Bool.or_self, sub_zero]
  · simp [hw, Fintype.sum_prod_type]

end SpinGlasses

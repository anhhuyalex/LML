/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MixtureProd
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPRectangularChain
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPStateEvolution

/-!
# State evolution for approximate message passing with a spiked rectangular matrix

For the iteration `rectAmpField` with `n × m` data: when `m / n → α > 0`, the iterate `u^k` behaves
like `μu_k u* + τu_k Z` and `v^k` like `μv_k v* + τv_k Z`, where the coefficients follow
`rectAmpStateEvolution`. Both statements come from state evolution for the symmetric iteration with
two blocks of coordinates.

## Main results

* `ProbabilityTheory.tendsto_measureReal_rectAmpField_fst`,
  `ProbabilityTheory.tendsto_measureReal_rectAmpField_snd`: state evolution for `u^k` and `v^k`.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (12.87)-(12.100).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### State evolution -/

section Limit

variable {μu μv : Measure ℝ} [IsProbabilityMeasure μu] [IsProbabilityMeasure μv]
  {lam α R : ℝ} {gu gv gu' gv' : ℕ → ℝ → ℝ} {B L M : ℕ → ℝ≥0}

local notation "ν̄" => ∑ a : Bool,
  (bif a then Real.toNNReal (α / (1 + α)) else Real.toNNReal (1 / (1 + α))) •
    rectAmpBlockLaw μu μv a

/-- Integrals against the mixture of the two blocks. -/
private theorem integral_mixture_prod (hα : 0 ≤ α) {F : (Bool × ℝ) × ℝ → ℝ} (hF : Measurable F)
    (hi : ∀ a, Integrable (fun q => F ((a, q.1), q.2))
      ((bif a then μv else μu).prod (gaussianReal 0 1))) :
    ∫ p, F p ∂(ν̄).prod (gaussianReal 0 1) =
      α / (1 + α) * (∫ q, F ((true, q.1), q.2) ∂μv.prod (gaussianReal 0 1)) +
      1 / (1 + α) * ∫ q, F ((false, q.1), q.2) ∂μu.prod (gaussianReal 0 1) := by
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hmap (a : Bool) : (rectAmpBlockLaw μu μv a).prod (gaussianReal 0 1) =
      ((bif a then μv else μu).prod (gaussianReal 0 1)).map (Prod.map (Prod.mk a) id) := by
    have : IsProbabilityMeasure (bif a then μv else μu) := by cases a <;> assumption
    rw [rectAmpBlockLaw, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  have hm (a : Bool) : Measurable (Prod.map (Prod.mk a : ℝ → Bool × ℝ) (id : ℝ → ℝ)) := by
    fun_prop
  have hint (a : Bool) : Integrable F ((rectAmpBlockLaw μu μv a).prod (gaussianReal 0 1)) := by
    rw [hmap, integrable_map_measure hF.aestronglyMeasurable (hm a).aemeasurable]
    exact hi a
  have hI (a : Bool) : ∫ p, F p ∂(rectAmpBlockLaw μu μv a).prod (gaussianReal 0 1) =
      ∫ q, F ((a, q.1), q.2) ∂(bif a then μv else μu).prod (gaussianReal 0 1) := by
    rw [hmap, integral_map (hm a).aemeasurable hF.aestronglyMeasurable]
    rfl
  have h0 : 0 ≤ α / (1 + α) := div_nonneg hα (by positivity)
  have h1 : 0 ≤ 1 / (1 + α) := by positivity
  rw [integral_sum_smul_prod _ _ _ hint, Fintype.sum_bool, hI, hI]
  simp only [Bool.cond_true, Bool.cond_false, NNReal.smul_def, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ h1, smul_eq_mul]

omit [IsProbabilityMeasure μu] [IsProbabilityMeasure μv] in
/-- The two integrals of one step of the chain, evaluated on the active block. -/
private theorem chain_recursion (hα : 0 ≤ α) {c a : Bool} {k : ℕ} (ha : xor c k.bodd = a)
    {e : ℝ × ℝ} (he : e = bif a then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1) :
    letI F := fun p : (Bool × ℝ) × ℝ =>
      √(1 + α) * rectAmpChainDenoiser gu gv c k p.1 (e.1 * p.1.2 + e.2 * p.2)
    (√(lam * (1 + α)) *
        (α / (1 + α) * (∫ q, q.1 * F ((true, q.1), q.2) ∂μv.prod (gaussianReal 0 1)) +
          1 / (1 + α) * ∫ q, q.1 * F ((false, q.1), q.2) ∂μu.prod (gaussianReal 0 1)),
      √(α / (1 + α) * (∫ q, F ((true, q.1), q.2) ^ 2 ∂μv.prod (gaussianReal 0 1)) +
        1 / (1 + α) * ∫ q, F ((false, q.1), q.2) ^ 2 ∂μu.prod (gaussianReal 0 1))) =
      bif !a then
        (√lam * ∫ q, q.1 * gu k ((rectAmpStateEvolution μu μv lam α gu gv k).1.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).1.2 * q.2) ∂μu.prod (gaussianReal 0 1),
          √(∫ q, gu k ((rectAmpStateEvolution μu μv lam α gu gv k).1.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).1.2 * q.2) ^ 2
              ∂μu.prod (gaussianReal 0 1)))
      else
        (√lam * α * ∫ q, q.1 * gv k ((rectAmpStateEvolution μu μv lam α gu gv k).2.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).2.2 * q.2) ∂μv.prod (gaussianReal 0 1),
          √(α * ∫ q, gv k ((rectAmpStateEvolution μu μv lam α gu gv k).2.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).2.2 * q.2) ^ 2
              ∂μv.prod (gaussianReal 0 1))) := by
  have h1 : (0 : ℝ) < 1 + α := by positivity
  have hs := Real.mul_self_sqrt h1.le
  have hon (y x : ℝ) :
      rectAmpChainDenoiser gu gv c k (a, y) x = bif a then gv k x else gu k x :=
    rectAmpChainDenoiser_active ha y x
  have hoff (y x : ℝ) : rectAmpChainDenoiser gu gv c k (!a, y) x = 0 :=
    rectAmpChainDenoiser_inactive (by rw [ha]; cases a <;> decide) y x
  have hlam : √(lam * (1 + α)) = √lam * √(1 + α) := Real.sqrt_mul' lam h1.le
  have hpull (ρ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
      ∫ q, q.1 * (√(1 + α) * g q) ∂ρ = √(1 + α) * ∫ q, q.1 * g q ∂ρ := by
    simp_rw [mul_left_comm _ (√(1 + α))]
    exact integral_const_mul _ _
  have hmean (w I : ℝ) :
      √(lam * (1 + α)) * (w / (1 + α) * (√(1 + α) * I)) = √lam * w * I := by
    rw [hlam]
    field_simp
    rw [Real.sq_sqrt h1.le]
  have hsq (w J : ℝ) : w / (1 + α) * ((1 + α) * J) = w * J := by field_simp
  cases a <;>
  · simp only [Bool.not_false, Bool.not_true] at hoff
    simp only [hon, hoff, he, Bool.cond_false, Bool.cond_true, Bool.not_false, Bool.not_true,
      mul_zero, integral_zero, zero_pow two_ne_zero, add_zero, zero_add, mul_pow,
      Real.sq_sqrt h1.le, hpull, integral_const_mul, hmean, hsq, mul_one, one_mul]

/-- State evolution of the chain `c` is the state evolution of the rectangular iteration on the
block that is active. -/
private theorem ampStateEvolution_chain (hα : 0 ≤ α) (hμu : ∀ᵐ x ∂μu, |x| ≤ R)
    (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (c : Bool) (k : ℕ) :
    ampStateEvolution (ν̄) Prod.snd (lam * (1 + α))
        (fun k s x => √(1 + α) * rectAmpChainDenoiser gu gv c k s x) k =
      bif xor c k.bodd then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1 := by
  induction k with
  | zero => cases c <;> simp [rectAmpStateEvolution_zero]
  | succ k ih =>
    set a := xor c k.bodd with ha
    set e := bif a then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1 with he
    set F := fun p : (Bool × ℝ) × ℝ =>
      √(1 + α) * rectAmpChainDenoiser gu gv c k p.1 (e.1 * p.1.2 + e.2 * p.2) with hF
    have hFm : Measurable F :=
      ((measurable_rectAmpChainDenoiser hu.measurable hv.measurable c k).comp
        ((by fun_prop : Measurable
          fun p : (Bool × ℝ) × ℝ => (e.1 * p.1.2 + e.2 * p.2, p.1)))).const_mul _
    have hFb (p) : |F p| ≤ √(1 + α) * B k := by
      rw [hF, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((isAmpDenoiser_rectAmpChain hu hv c p.1).abs_le k _)
        (Real.sqrt_nonneg _)
    have hmean := integral_mixture_prod (μu := μu) (μv := μv) hα
      (F := fun p => p.1.2 * F p) ((by fun_prop : Measurable fun p : (Bool × ℝ) × ℝ =>
        p.1.2).mul hFm) fun a' => by
        have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
        have hR' : ∀ᵐ x ∂(bif a' then μv else μu), |x| ≤ R := by cases a' <;> assumption
        refine Integrable.of_bound ((measurable_fst.mul (hFm.comp
          (by fun_prop))).aestronglyMeasurable) (R * (√(1 + α) * B k)) ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hR'] with q hq
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hq (hFb _) (abs_nonneg _) ((abs_nonneg _).trans hq)
    have hsq := integral_mixture_prod (μu := μu) (μv := μv) hα (F := fun p => F p ^ 2)
      (hFm.pow_const 2) fun a' => by
        have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
        refine Integrable.of_bound (((hFm.comp (by fun_prop)).pow_const 2).aestronglyMeasurable)
          ((√(1 + α) * B k) ^ 2) (ae_of_all _ fun q => ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hFb _) 2
    have hbit : xor c (k + 1).bodd = !a := by rw [Nat.bodd_succ, Bool.xor_not]
    rw [ampStateEvolution_succ, ih, hbit, rectAmpStateEvolution_succ]
    rw [hmean, hsq]
    exact chain_recursion hα ha.symm he

/-- The scaled chain denoisers satisfy the hypotheses of state evolution. -/
private theorem isAmpParameters_chain (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 (1 + α))) (c : Bool) :
    ∃ B' L' M' : ℕ → ℝ≥0, IsAmpParameters (lam * (1 + α)) (fun N => lam * r N)
      (fun k s x => √(1 + α) * rectAmpChainDenoiser gu gv c k s x)
      (fun k s x => √(1 + α) * rectAmpChainDenoiser gu' gv' c k s x)
      (fun N k s x => √(r N) * rectAmpChainDenoiser gu gv c k s x)
      (fun N k s x => √(r N) * rectAmpChainDenoiser gu' gv' c k s x) B' L' M' :=
  have h := isAmpDenoiser_rectAmpChain hu hv c
  IsAmpParameters.of_mul (hr.const_mul lam) hr.sqrt
    (measurable_rectAmpChainDenoiser hu.measurable hv.measurable c)
    (fun k s => (h s).abs_le k) (fun k s => (h s).hasDerivAt k)
    (fun k s => (h s).abs_deriv_le k) fun k s => (h s).lipschitzWith_deriv k

/-- The proportion of the coordinates that lie in one block. -/
private theorem tendsto_block_ratio (hα : 0 < α) {n m : ℕ → ℕ} (hn : ∀ᶠ N in atTop, 0 < n N)
    (hmn : Tendsto (fun N => (m N : ℝ) / n N) atTop (𝓝 α)) (a : Bool) :
    Tendsto (fun N => ((bif a then m N else n N : ℕ) : ℝ) / (n N + m N : ℕ)) atTop
      (𝓝 ((bif a then α else 1) / (1 + α))) := by
  have h : Tendsto (fun N => (bif a then (m N : ℝ) / n N else 1) / (1 + (m N : ℝ) / n N)) atTop
      (𝓝 ((bif a then α else 1) / (1 + α))) := by
    refine Tendsto.div ?_ (hmn.const_add 1) (by positivity)
    cases a
    exacts [tendsto_const_nhds, hmn]
  refine h.congr' ?_
  filter_upwards [hn] with N hN
  have : (n N : ℝ) ≠ 0 := by positivity
  cases a <;> simp only [Bool.cond_false, Bool.cond_true, Nat.cast_add] <;> field_simp

/-- The limit of the average over all coordinates of a test function that vanishes outside one
block. -/
private theorem integral_mixture_block (hα : 0 ≤ α) (a : Bool) {ψ : ℝ × ℝ → ℝ}
    (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) (e : ℝ × ℝ) :
    ∫ q, (if q.1.1 = a then ψ (e.1 * q.1.2 + e.2 * q.2, q.1.2) else 0)
        ∂(ν̄).prod (gaussianReal 0 1) =
      (bif a then α else 1) / (1 + α) *
        ∫ q, ψ (e.1 * q.1 + e.2 * q.2, q.1) ∂(bif a then μv else μu).prod (gaussianReal 0 1) := by
  have hm : Measurable fun q : (Bool × ℝ) × ℝ =>
      if q.1.1 = a then ψ (e.1 * q.1.2 + e.2 * q.2, q.1.2) else 0 :=
    Measurable.ite (measurable_fst.fst (measurableSet_singleton a))
      (hψm.comp (by fun_prop)) measurable_const
  rw [integral_mixture_prod hα hm]
  · cases a <;> simp
  · intro a'
    have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
    refine Integrable.of_bound (hm.comp (by fun_prop)).aestronglyMeasurable C
      (ae_of_all _ fun q => ?_)
    split_ifs
    exacts [hψC _, by simpa using (abs_nonneg _).trans (hψC 0)]

/-- A deviation of the average over one block is a deviation of the average over all
coordinates. -/
private theorem le_abs_mul_sub_mul {ρ c ε T I : ℝ} (hρ : 0 ≤ ρ) (h : ε ≤ |T - I|)
    (hc : c * ε / 2 ≤ ρ * ε - |ρ - c| * |I|) : c * ε / 2 ≤ |ρ * T - c * I| := by
  refine hc.trans ?_
  have h1 : ρ * ε ≤ |ρ * (T - I)| := by
    rw [abs_mul, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left h hρ
  have h2 := abs_sub_abs_le_abs_add (ρ * (T - I)) ((ρ - c) * I)
  rw [abs_mul (ρ - c)] at h2
  rw [show ρ * T - c * I = ρ * (T - I) + (ρ - c) * I by ring]
  linarith

/-- The signals of the symmetric iteration carry the label of their block. -/
private theorem ae_block_label {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ∀ᵐ p ∂(Measure.pi fun i : ι ⊕ κ => rectAmpBlockLaw μu μv (rectAmpBlock i)).prod
      (stdGaussian (EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)))), ∀ i, (p.1 i).1 = rectAmpBlock i := by
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hpi : ∀ᵐ y ∂Measure.pi fun i : ι ⊕ κ => rectAmpBlockLaw μu μv (rectAmpBlock i),
      ∀ i, (y i).1 = rectAmpBlock i :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval
      (μ := fun i : ι ⊕ κ => rectAmpBlockLaw μu μv (rectAmpBlock i)) i).ae
        (ae_fst_rectAmpBlockLaw μu μv _)
  exact Measure.quasiMeasurePreserving_fst.ae hpi

/-- If the second dimension grows proportionally to the first one, it tends to infinity. -/
private theorem tendsto_atTop_of_tendsto_natCast_div {α : ℝ} (hα : 0 < α) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hmn : Tendsto (fun N => (m N : ℝ) / n N) atTop (𝓝 α)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.1 ((hmn.pos_mul_atTop hα
    (tendsto_natCast_atTop_atTop.comp hn)).congr' ?_)
  filter_upwards [hn.eventually_gt_atTop 0] with N hN
  exact div_mul_cancel₀ _ (by positivity)

/-- State evolution for the symmetric iteration of the chain that is active on the block `a` at
step `k`, for test functions supported on that block. -/
private theorem tendsto_measureReal_rectAmpChainField (hα : 0 < α) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hmn : Tendsto (fun N => (m N : ℝ) / n N) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (k : ℕ) (a : Bool)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    letI e := bif a then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1
    Tendsto (fun N => ((Measure.pi fun i : Fin (n N) ⊕ Fin (m N) =>
        rectAmpBlockLaw μu μv (rectAmpBlock i)).prod (stdGaussian (EuclideanSpace ℝ
          ((Fin (n N) ⊕ Fin (m N)) × (Fin (n N) ⊕ Fin (m N)))))).real
      {p | ε ≤ |(Fintype.card (Fin (n N) ⊕ Fin (m N)) : ℝ)⁻¹ * ∑ i, (if (p.1 i).1 = a then
          ψ (rectAmpChainField lam gu gv gu' gv' (xor a k.bodd) p.1 p.2 k i, (p.1 i).2)
          else 0) -
        (bif a then α else 1) / (1 + α) * ∫ q, ψ (e.1 * q.1 + e.2 * q.2, q.1)
          ∂(bif a then μv else μu).prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  have hnpos : ∀ᶠ N in atTop, 0 < n N := hn.eventually_gt_atTop 0
  have hm := tendsto_atTop_of_tendsto_natCast_div hα hn hmn
  have hr : Tendsto (fun N => (Fintype.card (Fin (n N) ⊕ Fin (m N)) : ℝ) /
      Fintype.card (Fin (n N))) atTop (𝓝 (1 + α)) := by
    refine (hmn.const_add 1).congr' ?_
    filter_upwards [hnpos] with N hN
    have : (n N : ℝ) ≠ 0 := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    field_simp
  obtain ⟨B', L', M', hp⟩ := isAmpParameters_chain (lam := lam) hu hv hr (xor a k.bodd)
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hsym := tendsto_measureReal_ampField_goeAction (ν := rectAmpBlockLaw μu μv) (σ := Prod.snd)
    (R := R) (J := Bool) (ι := fun N => Fin (n N) ⊕ Fin (m N)) (b := fun _ => rectAmpBlock)
    (c := fun j => bif j then Real.toNNReal (α / (1 + α)) else Real.toNNReal (1 / (1 + α)))
    measurable_snd (fun j => (ae_map_iff (by fun_prop)
      (measurableSet_le (by fun_prop) measurable_const)).2 (by cases j <;> assumption))
    (fun j => by
      simp only [card_rectAmpBlock, Fintype.card_fin]
      cases j
      exacts [hn, hm])
    (fun j => by
      have h := tendsto_block_ratio hα hnpos hmn j
      simp only [card_rectAmpBlock, Fintype.card_sum, Fintype.card_fin]
      convert h using 2
      cases j
      exacts [Real.coe_toNNReal (1 / (1 + α)) (by positivity),
        Real.coe_toNNReal (α / (1 + α)) (by positivity)])
    hp k (ψ := fun q => if q.2.1 = a then ψ (q.1, q.2.2) else 0)
    (Measurable.ite (measurable_snd.fst (measurableSet_singleton a))
      (hψm.comp (by fun_prop)) measurable_const) (C := C)
    (fun q => by
      split_ifs
      exacts [hψC _, by simpa using (abs_nonneg _).trans (hψC 0)])
    (Lψ := Lψ) (fun v => by
      dsimp only
      split_ifs
      exacts [hψL _, LipschitzWith.const' _]) hε
  have hSE := ampStateEvolution_chain (lam := lam) hα.le hμu hμv hu hv (xor a k.bodd) k
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hSE
  rw [← integral_mixture_block (μu := μu) (μv := μv) hα.le a hψm hψC, ← hSE]
  exact hsym

/-- State evolution for the average over one block `a` of the rectangular model. -/
private theorem tendsto_measureReal_rectAmp_block (hα : 0 < α) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hmn : Tendsto (fun N => (m N : ℝ) / n N) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (k : ℕ) (a : Bool) {d : ℕ → ℕ}
    (hd : ∀ N, d N = bif a then m N else n N) (e : ∀ N, Fin (d N) → Fin (n N) ⊕ Fin (m N))
    (hsum : ∀ N (F : Fin (n N) ⊕ Fin (m N) → ℝ),
      (∑ i, if rectAmpBlock i = a then F i else 0) = ∑ j, F (e N j))
    {w s : ∀ N, ((Fin (n N) → ℝ) × (Fin (m N) → ℝ)) ×
      EuclideanSpace ℝ (Fin (n N) × Fin (m N)) → Fin (d N) → ℝ}
    (hw : ∀ N, Measurable (w N)) (hs : ∀ N, Measurable (s N))
    (hws : ∀ᶠ N in atTop, ∀ y G, (∀ i, (y i).1 = rectAmpBlock i) → ∀ j,
      rectAmpChainField lam gu gv gu' gv' (xor a k.bodd) y G k (e N j) =
          w N (rectAmpData (y, G)) j ∧ (y (e N j)).2 = s N (rectAmpData (y, G)) j)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    letI e' := bif a then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1
    Tendsto (fun N => (((Measure.pi fun _ : Fin (n N) => μu).prod
        (Measure.pi fun _ : Fin (m N) => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (Fin (n N) × Fin (m N))))).real
      {p | ε ≤ |(d N : ℝ)⁻¹ * ∑ j, ψ (w N p j, s N p j) -
        ∫ q, ψ (e'.1 * q.1 + e'.2 * q.2, q.1)
          ∂(bif a then μv else μu).prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  set e' := bif a then (rectAmpStateEvolution μu μv lam α gu gv k).2
    else (rectAmpStateEvolution μu μv lam α gu gv k).1 with he'
  set I := ∫ q, ψ (e'.1 * q.1 + e'.2 * q.2, q.1)
    ∂(bif a then μv else μu).prod (gaussianReal 0 1)
  set ca : ℝ := (bif a then α else 1) / (1 + α) with hca
  have hca0 : 0 < ca := by
    rw [hca]
    cases a <;> simp only [Bool.cond_false, Bool.cond_true] <;> positivity
  have hsym := tendsto_measureReal_rectAmpChainField (lam := lam) (gu' := gu') (gv' := gv') hα hn
    hmn hμu hμv hu hv k a hψm hψC hψL (ε := ca * ε / 2) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsym
  have hρ := tendsto_block_ratio hα (hn.eventually_gt_atTop 0) hmn a
  have hgap : ∀ᶠ N in atTop, ca * ε / 2 ≤
      ((d N : ℝ) / (n N + m N : ℕ)) * ε - |(d N : ℝ) / (n N + m N : ℕ) - ca| * |I| := by
    simp only [hd]
    refine ((hρ.mul_const ε).sub ((hρ.sub_const ca).abs.mul_const |I|)).eventually_const_le ?_
    rw [← hca, sub_self, abs_zero, zero_mul, sub_zero]
    exact half_lt_self (by positivity)
  filter_upwards [hgap, hws] with N hN hwsN
  have hF : Measurable fun p => (d N : ℝ)⁻¹ * ∑ j, ψ (w N p j, s N p j) - I :=
    ((Finset.measurable_sum _ fun j _ => hψm.comp (((measurable_pi_apply j).comp (hw N)).prodMk
      ((measurable_pi_apply j).comp (hs N)))).const_mul _).sub_const _
  have hmeas : MeasurableSet {p | ε ≤ |(d N : ℝ)⁻¹ * ∑ j, ψ (w N p j, s N p j) - I|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hF)
  rw [← (measurePreserving_rectAmpData μu μv).measureReal_preimage hmeas.nullMeasurableSet]
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_block_label (μu := μu) (μv := μv)] with p hp' hmem
  have hsame := hwsN p.1 p.2 hp'
  have hsumψ : (∑ i, if (p.1 i).1 = a then
        ψ (rectAmpChainField lam gu gv gu' gv' (xor a k.bodd) p.1 p.2 k i, (p.1 i).2) else 0) =
      ∑ j, ψ (w N (rectAmpData p) j, s N (rectAmpData p) j) := by
    simp only [hp']
    rw [hsum N fun i =>
      ψ (rectAmpChainField lam gu gv gu' gv' (xor a k.bodd) p.1 p.2 k i, (p.1 i).2)]
    exact Finset.sum_congr rfl fun j _ => by rw [(hsame j).1, (hsame j).2]
  have hd0 : (d N : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_mul, zero_sub] at hN
    exact (hN.trans (neg_nonpos.2 (by positivity))).not_gt (by positivity)
  have hmain := le_abs_mul_sub_mul (c := ca) (I := I) (by positivity) hmem hN
  have havg : (Fintype.card (Fin (n N) ⊕ Fin (m N)) : ℝ)⁻¹ *
        ∑ j, ψ (w N (rectAmpData p) j, s N (rectAmpData p) j) =
      (d N : ℝ) / (n N + m N : ℕ) *
        ((d N : ℝ)⁻¹ * ∑ j, ψ (w N (rectAmpData p) j, s N (rectAmpData p) j)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    field_simp
  rw [← havg, ← hsumψ] at hmain
  exact hmain

/-- **State evolution** for the iterate `u^k` of approximate message passing with a spiked
rectangular Gaussian matrix: when `m / n → α > 0`, the empirical average of a test function of
`u^k` and the signal `u*` converges in probability to its expectation under
`μu_k u* + τu_k Z`. -/
theorem tendsto_measureReal_rectAmpField_fst (hα : 0 < α) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hmn : Tendsto (fun N => (m N : ℝ) / n N) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
    {ε : ℝ} (hε : 0 < ε) :
    letI e := (rectAmpStateEvolution μu μv lam α gu gv k).1
    Tendsto (fun N => (((Measure.pi fun _ : Fin (n N) => μu).prod
        (Measure.pi fun _ : Fin (m N) => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (Fin (n N) × Fin (m N))))).real
      {p | ε ≤ |(n N : ℝ)⁻¹ * ∑ i, ψ ((rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) k).1 i, p.1.1 i) -
        ∫ q, ψ (e.1 * q.1 + e.2 * q.2, q.1) ∂μu.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  have hu' (k) : Measurable (gu' k) := (hu.lipschitzWith_deriv k).continuous.measurable
  have hv' (k) : Measurable (gv' k) := (hv.lipschitzWith_deriv k).continuous.measurable
  refine tendsto_measureReal_rectAmp_block (a := false) (d := n) (gu' := gu') (gv' := gv') hα hn hmn
    hμu hμv hu hv k (fun _ => rfl) (fun _ => Sum.inl)
    (fun N F => by simp [Fintype.sum_sum_type])
    (w := fun N p => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2 (fun i j => p.2 (i, j)) k).1)
    (s := fun _ p => p.1.1) (fun N => ?_) (fun _ => by fun_prop) ?_ hψm hψC hψL hε
  · exact (measurable_rectAmpField hu.measurable hv.measurable hu' hv' (by fun_prop) (by fun_prop)
      (Measurable.of_eval fun i => Measurable.of_eval fun j => by fun_prop) k).fst
  · filter_upwards [hn.eventually_gt_atTop 0] with N hN y G hy j
    have h := rectAmpChainField_eq (c := xor false k.bodd) (lam := lam) (gu := gu) (gv := gv)
      (gu' := gu')
      (gv' := gv') (G := G) (by simpa using hN) hy k
    exact ⟨h.1 (by simp) j, rfl⟩

/-- **State evolution** for the iterate `v^k` of approximate message passing with a spiked
rectangular Gaussian matrix: when `m / n → α > 0`, the empirical average of a test function of
`v^k` and the signal `v*` converges in probability to its expectation under
`μv_k v* + τv_k Z`. -/
theorem tendsto_measureReal_rectAmpField_snd (hα : 0 < α) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hmn : Tendsto (fun N => (m N : ℝ) / n N) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
    {ε : ℝ} (hε : 0 < ε) :
    letI e := (rectAmpStateEvolution μu μv lam α gu gv k).2
    Tendsto (fun N => (((Measure.pi fun _ : Fin (n N) => μu).prod
        (Measure.pi fun _ : Fin (m N) => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (Fin (n N) × Fin (m N))))).real
      {p | ε ≤ |(m N : ℝ)⁻¹ * ∑ i, ψ ((rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) k).2 i, p.1.2 i) -
        ∫ q, ψ (e.1 * q.1 + e.2 * q.2, q.1) ∂μv.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  have hu' (k) : Measurable (gu' k) := (hu.lipschitzWith_deriv k).continuous.measurable
  have hv' (k) : Measurable (gv' k) := (hv.lipschitzWith_deriv k).continuous.measurable
  refine tendsto_measureReal_rectAmp_block (a := true) (d := m) (gu' := gu') (gv' := gv') hα hn hmn
    hμu hμv hu hv k (fun _ => rfl) (fun _ => Sum.inr)
    (fun N F => by simp [Fintype.sum_sum_type])
    (w := fun N p => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2 (fun i j => p.2 (i, j)) k).2)
    (s := fun _ p => p.1.2) (fun N => ?_) (fun _ => by fun_prop) ?_ hψm hψC hψL hε
  · exact (measurable_rectAmpField hu.measurable hv.measurable hu' hv' (by fun_prop) (by fun_prop)
      (Measurable.of_eval fun i => Measurable.of_eval fun j => by fun_prop) k).snd
  · filter_upwards [hn.eventually_gt_atTop 0] with N hN y G hy j
    have h := rectAmpChainField_eq (c := xor true k.bodd) (lam := lam) (gu := gu) (gv := gv) (gu'
      := gu')
      (gv' := gv') (G := G) (by simpa using hN) hy k
    exact ⟨h.2 (by simp) j, rfl⟩

end Limit

end ProbabilityTheory

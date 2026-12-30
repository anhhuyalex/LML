/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCountable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.DensityWeight
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.RecursionChain
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PrefixSecondMoment
import LeanMachineLearning.ForMathlib.Probability.ReplicaSeries
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.ParisiRecursion

/-!
# Gaussian fields on a Ruelle cascade after a change of density

Let `v α` be the normalized weights of a Ruelle cascade of depth `r`. For `i` in a finite set `ι`
let `g i α = y i + ∑ p, δ p * (label p of α) i` be independent copies of a Gaussian field on the
leaves, where the labels are standard Gaussian variables and the root terms `y i` are independent of
them. Multiply the weights by `exp (∑ i, f (g i α))` for a Lipschitz function `f`, and normalize.

More generally, the function `f` can be different for every `i`: it is a member `f (t i)` of a
family with a common Lipschitz constant that is measurable in the parameter `t`. The function `g'`
below is then also a function of `t i`.

The averages over replicas of functions of the overlaps and of the fields `g i` do not change if the
weights with this density are replaced by the weights `v` of the cascade, and the fields `g i` by
fields `g' i` that are independent of the weights `v`. The fields `g' i` are independent copies of
one process: `g' i α = g' (y i) (labels i of α)`, where `g'` is one measurable function of the root
term and of independent uniform labels on the path to `α`. It depends on `ζ`, `δ` and `f`, but not
on the number of copies or of replicas. The conditional mean of a function `A` of `g'`, given the
labels up to the level `p`, has a second moment that is computed by the Parisi recursion of `f`.

For `f = log cosh` this is Eq. (4.36) of Panchenko's book. It describes the limits of the spins of
a mixed `p`-spin model: given the cascade and the fields `g' i`, the spin `i` of the replica `l`
has the mean `tanh (g' i (σ l))`, as in Eq. (4.37).

## Main results

* `SpinGlasses.exists_measurable_integral_densityWeight_gaussian`: the formula for fixed root terms.
* `SpinGlasses.exists_measurable_integral_cascade_tilt_gaussian`: the formula for random root terms,
  with the left side as an expectation of a quotient.
* `SpinGlasses.exists_measurable_integral_pi_cascade_tilt_gaussian`: the formula for tests of
  both the overlaps and the fields, integrated against products of normalized cascade measures.
* `SpinGlasses.integral_cascade_tilt_gaussian_overlap_eq`: for functions of the overlaps only, the
  change of density does not change the averages.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.4,
  Eqs. (4.34)–(4.37) and (4.57)–(4.60).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace SpinGlasses

section Gaussian

variable {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (δ : ℕ → ℝ)

/-- The field on the leaves: a root term, which is the second component of `x i`, and a sum of the
labels on the path. -/
local notation "field(" x ", " η "; " α ")" =>
  fun i => Prod.snd (x i) + ∑ p : Fin r, δ p * (leafLabel η α p : _ → ℝ) i

/-- The second moment of the mean of `A` over the last `r - p` levels of the recursion of `h`. -/
local notation "moment(" h ", " A ", " p ", " x ")" =>
  parisiRecursionMean (parisiRecursion h (r - p) (fun q => ζ (p + q)) fun q => δ (p + q))
    (fun z => parisiRecursionMean h A (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q)) z ^ 2)
    p ζ δ x

/-- The function of the Parisi recursion at the level `p`, for the root term `x` and the labels `θ`
on the path from the root to this level. -/
local notation "node(" h ", " p ", " x ", " θ ")" =>
  parisiRecursion h (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q)) (x + ∑ i : Fin p, δ i * θ i)

include hh in
private lemma integrable_exp_mul_node_snoc (p : ℕ) (x : ℝ) (θ : Fin p → ℝ) :
    Integrable (fun ξ => Real.exp (ζ p * node(h, p + 1, x, (Fin.snoc θ ξ : Fin (p + 1) → ℝ))))
      (gaussianReal 0 1) := by
  have := (lipschitzWith_parisiRecursion hh (r - (p + 1)) (fun q => ζ (p + 1 + q))
    fun q => δ (p + 1 + q)).integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ p)
      (x + ∑ i : Fin p, δ i * θ i) (δ p)
  simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last, add_assoc] using this

include hζ0 hh in
/-- The step of the Parisi recursion from the level `p + 1` to the level `p`, for the weights
`exp X`: the mean of the weight to the power `ζ p` is the weight of the parent to this power. -/
private lemma lintegral_exp_node_snoc_rpow {p : ℕ} (hp : p < r) (x : ℝ) (θ : Fin p → ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp node(h, p + 1, x, (Fin.snoc θ t : Fin (p + 1) → ℝ))) ^ ζ p
      ∂gaussianReal 0 1 = ENNReal.ofReal (Real.exp node(h, p, x, θ)) ^ ζ p := by
  rw [ofReal_exp_eq_lintegral_rpow (integrable_exp_mul_node_snoc hh δ p x θ)
    ((parisiRecursion_path h ζ δ x hp θ).trans (logMeanExp_of_ne_zero (hζ0 p hp).ne' _ _)),
    ENNReal.rpow_inv_rpow (hζ0 p hp).ne']

include hζ0 hh in
/-- The law of a label with the density of the weights `exp X` is a tilted Gaussian measure. -/
private lemma withDensity_exp_node_eq_tilted {p : ℕ} (hp : p < r) (x : ℝ) (θ : Fin p → ℝ) :
    ((gaussianReal 0 1).withDensity fun t =>
      (ENNReal.ofReal (Real.exp node(h, p + 1, x, (Fin.snoc θ t : Fin (p + 1) → ℝ))) /
        ENNReal.ofReal (Real.exp node(h, p, x, θ))) ^ ζ p) =
      (gaussianReal 0 1).tilted fun y => ζ p * parisiRecursion h (r - (p + 1))
        (fun q => ζ (p + 1 + q)) (fun q => δ (p + 1 + q))
          (x + ∑ i : Fin p, δ i * θ i + δ p * y) := by
  rw [withDensity_ofReal_exp_div_rpow_eq_tilted (hζ0 p hp)
    (integrable_exp_mul_node_snoc hh δ p x θ) (parisiRecursion_path h ζ δ x hp θ)]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last, add_assoc]

variable {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hfm : Measurable (uncurry f))
  (hf : ∀ t, LipschitzWith L (f t))

include hfm in
private lemma measurable_exp_node (p : ℕ) : Measurable fun q : (Θ × ℝ) × (Fin p → ℝ) =>
    ENNReal.ofReal (Real.exp node(f q.1.1, p, q.1.2, q.2)) := by
  have := measurable_uncurry_parisiRecursion hfm (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (this.comp
    (by fun_prop : Measurable fun q : (Θ × ℝ) × (Fin p → ℝ) =>
      (q.1.1, q.1.2 + ∑ i : Fin p, δ i * q.2 i))))

include hζ0 hζ1 hfm hf

/-- **The new marks for a Gaussian field with fixed root terms.** Let `f t` be a family of functions
with a common Lipschitz constant, measurable in the type `t`. There is one measurable function `g'`
of a type, of a root term and of the uniform labels on a path such that, for every finite number of
copies, for all types `t i` and root terms `x i` and for every bounded function `H` of the overlaps
and of the fields, the replica average of `H` for the weights with the density
`exp (∑ i, f (t i) (g i))` has the same expectation as the replica average for the weights of the
cascade and the fields `g' (t i, x i) (labels i)`. The second moments of the conditional means of
functions of `g' (t, x)`, which describe two replicas whose paths separate at the level `p`, are
computed by the recursion of `f t`. In the statement `x i` is the pair of the type and of the root
term. -/
theorem exists_measurable_integral_densityWeight_gaussian :
    ∃ g' : Θ × ℝ → (Fin r → unitInterval) → ℝ, Measurable (uncurry g') ∧
      (∀ {A : ℝ → ℝ}, Measurable A → ∀ {C : ℝ}, (∀ y, |A y| ≤ C) → ∀ x,
        (∀ p : Fin (r + 1),
          prefixSecondMoment volume r (fun θ => A (g' x θ)) p = moment(f x.1, A, p, x.2)) ∧
        ∫ θ, A (g' x θ) ∂(Measure.pi fun _ : Fin r => volume) =
          parisiRecursionMean (f x.1) A r ζ δ x.2) ∧
      ∀ {K ι : Type*} [Fintype K] [Fintype ι] (x : ι → Θ × ℝ)
        {H : (K → K → Fin (r + 1)) → (K → ι → ℝ) → ℝ}, (∀ Q, Measurable (H Q)) →
        ∀ {C : ℝ}, (∀ Q y, |H Q y| ≤ C) →
        ∫ z, ∑' σ : K → Fin r → ℕ, (∏ k, densityWeight(r, fun y : ι → ℝ =>
            ENNReal.ofReal (Real.exp (∑ i, f (x i).1 (y i))), z.1, fun α => field(x, z.2; α);
              σ k)) *
          H (fun k l => Fin.prefixOverlap (σ k) (σ l)) (fun k => field(x, z.2; σ k))
            ∂cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) =
        ∫ z, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, z.1; σ k)) *
          H (fun k l => Fin.prefixOverlap (σ k) (σ l))
            (fun k i => g' (x i) fun p => leafLabel z.2 (σ k) p i)
            ∂cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι =>
              (volume : Measure unitInterval)) := by
  -- the weights of the Parisi recursion at the levels of the tree
  let Y : (p : ℕ) → Θ × ℝ → (Fin p → ℝ) → ℝ≥0∞ := fun p x θ =>
    ENNReal.ofReal (Real.exp node(f x.1, p, x.2, θ))
  have hY : ∀ p, Measurable (uncurry (Y p)) := measurable_exp_node δ hfm
  obtain ⟨F', hF', hτ⟩ := exists_measurable_transition_density r (τ := fun _ => gaussianReal 0 1)
    hζ0 (F := fun _ _ _ t => t) (fun p => measurable_snd.snd) hY
    (fun p _ x θ => by simp [Y, Real.exp_pos]) (fun p _ x θ => ENNReal.ofReal_ne_top)
    fun p hp x => lintegral_exp_node_snoc_rpow hζ0 (hf x.1) δ hp x.2
  obtain ⟨Ψ, hΨ, hΨs, hΨ'⟩ := exists_measurable_pathMark_eq.{_, 0, 0, 0} hF'
  refine ⟨fun x θ => x.2 + ∑ p : Fin r, δ p * Ψ r x θ p, ?_, fun {A} hA {C} hC x => ?_,
    fun {K ι} _ _ x H hH C hC => ?_⟩
  · exact measurable_fst.snd.add (Finset.measurable_fun_sum _ fun p _ => (hΨ r).eval.const_mul _)
  · have hF'x (p : ℕ) := (hF' p).comp (measurable_prodMk_left (x := x))
    have hΨx (p : ℕ) := (hΨ p).comp (measurable_prodMk_left (x := x))
    have hτx := fun p hp θ => (hτ p hp x θ).symm.trans
      (Measure.map_id'.trans (withDensity_exp_node_eq_tilted hζ0 (hf x.1) δ hp x.2 θ))
    refine ⟨prefixSecondMoment_comp_chain_eq_parisiRecursionMean (hf x.1) (F' := fun p => F' p x)
      (Θ := fun p => Ψ p x) hF'x hΨx (fun p θ t => hΨs p x θ t) x.2 hτx hA hC, ?_⟩
    simpa only [Nat.sub_self, parisiRecursion_zero] using
      integral_comp_chain_eq_parisiRecursionMean (hf x.1) (F' := fun p => F' p x)
        (Θ := fun p => Ψ p x) hF'x hΨx (fun p θ t => hΨs p x θ t) x.2 hτx r le_rfl hA hC
  have key := (integral_cascade_densityWeight_pi r (P := cascadeLaw(ζ).prod labelLaw(fun _ =>
      Measure.pi fun _ : ι => gaussianReal 0 1)) hζ0 hζ1 (F := fun _ _ _ t => t)
    (F' := fun i p => F' p (x i)) (fun _ _ => measurable_snd)
    (fun i p => (hF' p).comp measurable_prodMk_left) (Y := fun i p => Y p (x i))
    (fun i p => (hY p).comp measurable_prodMk_left)
    (fun i p _ θ => by simp [Y, Real.exp_pos]) (fun i p _ θ => ENNReal.ofReal_ne_top)
    (fun i p hp θ => hτ p hp (x i) θ) HasLaw.id
    (H := fun Q y => H Q fun k i => (x i).2 + ∑ p : Fin r, δ p * y k i p)
    (fun Q => (hH Q).comp (by fun_prop)) (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top
      fun α => ?_).2.2
  · have e1 (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ) (α : Fin r → ℕ) (i : ι) :
        pathMark((fun _ _ t => t), fun v' n => v v' n i) α = fun p => leafLabel v α p i :=
      pathLabel_eq_leafLabel _ (fun _ (d : ℕ → ℝ) n => d n) r α
    have e2 (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → unitInterval) (α : Fin r → ℕ) (i : ι) :
        pathMark((fun p => F' p (x i)), fun v' n => v v' n i) α =
          Ψ r (x i) fun p => leafLabel v α p i := hΨ' r (x i) _ α
    have e3 (y : ι → Fin r → ℝ) : ∏ i, Y r (x i) (y i) = ENNReal.ofReal (Real.exp
        (∑ i, f (x i).1 ((x i).2 + ∑ p : Fin r, δ p * y i p))) := by
      simp only [Y, Nat.sub_self, parisiRecursion_zero, Real.exp_sum]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le).symm
    simp only [e1, e2, e3] at key
    exact key
  · refine (lintegral_mono fun s => ?_).trans_eq (by simp : ∫⁻ _, ENNReal.ofReal C
      ∂labelLaw(fun _ => Measure.pi fun _ : ι => (volume : Measure unitInterval)) =
        ENNReal.ofReal C)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC _ _)

/-- **A change of density by Gaussian fields** (Panchenko, Eq. (4.36)). Let `y i` be random
pairs of a type and of a root term that are independent of the cascade and of the labels. The
quotient of the replica average of `H ∏ k, exp (∑ i, f (t i) (g i (σ k)))`, where `t i` is the type
in `y i`, and of the power of the average of `exp (∑ i, f (t i) (g i))` has the same expectation as
the replica average of `H` for the fields `g' (y i) (labels i)`. On the left side the mean over the
cascade is taken last. -/
theorem exists_measurable_integral_cascade_tilt_gaussian (hmono : StrictMonoOn ζ (Set.Iio r)) :
    ∃ g' : Θ × ℝ → (Fin r → unitInterval) → ℝ, Measurable (uncurry g') ∧
      (∀ {A : ℝ → ℝ}, Measurable A → ∀ {C : ℝ}, (∀ y, |A y| ≤ C) → ∀ x,
        (∀ p : Fin (r + 1),
          prefixSecondMoment volume r (fun θ => A (g' x θ)) p = moment(f x.1, A, p, x.2)) ∧
        ∫ θ, A (g' x θ) ∂(Measure.pi fun _ : Fin r => volume) =
          parisiRecursionMean (f x.1) A r ζ δ x.2) ∧
      ∀ {K ι T : Type*} [Fintype K] [Fintype ι] [MeasurableSpace T] {Λ : Measure T}
        [IsProbabilityMeasure Λ] {y : T → ι → Θ × ℝ}, Measurable y →
        ∀ {H : (K → K → Fin (r + 1)) → (K → ι → ℝ) → ℝ}, (∀ Q, Measurable (H Q)) →
        ∀ {C : ℝ}, (∀ Q y, |H Q y| ≤ C) →
        ∫ u, ∫ z, (∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, u; σ k) *
            Real.exp (∑ i, f (y z.1 i).1 (field(y z.1, z.2; σ k) i))) *
              H (fun k l => Fin.prefixOverlap (σ k) (σ l)) fun k => field(y z.1, z.2; σ k)) /
          (∑' α, cascadeWeight(r, u; α) * Real.exp (∑ i, f (y z.1 i).1 (field(y z.1, z.2; α) i))) ^
            Fintype.card K
          ∂Λ.prod labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
        ∫ z, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, z.1.1; σ k)) *
          H (fun k l => Fin.prefixOverlap (σ k) (σ l))
            (fun k i => g' (y z.2 i) fun p => leafLabel z.1.2 (σ k) p i)
          ∂(cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι =>
            (volume : Measure unitInterval))).prod Λ := by
  obtain ⟨g', hg', hm, h⟩ := exists_measurable_integral_densityWeight_gaussian hζ0 hζ1 δ hfm hf
  refine ⟨g', hg', hm, fun {K ι T} _ _ _ Λ _ y hy H hH C hC => ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ _ => 0) 0)
  have hfield : ∀ α : Fin r → ℕ, Measurable fun z : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ)) × T => field(y z.2, z.1.2; α) := fun α => by
    simp only [leafLabel_def]
    fun_prop
  have hexp : ∀ α : Fin r → ℕ, Measurable fun z : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ)) × T =>
        ENNReal.ofReal (Real.exp (∑ i, f (y z.2 i).1 (field(y z.2, z.1.2; α) i))) := fun α =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (Finset.measurable_sum _ fun i _ => hfm.comp
        (((measurable_pi_apply i).comp (hy.comp measurable_snd)).fst.prodMk (hfield α).eval)))
  have hlab : ∀ (α : Fin r → ℕ) (i : ι), Measurable fun z : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → unitInterval)) × T =>
        (y z.2 i, fun p => leafLabel z.1.2 α p i) := fun α i => by
    simp only [leafLabel_def]
    fun_prop
  -- the averages with the density
  have I₁ := integrable_tsum_prod_div_tsum_mul
    (Q := (cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1)).prod Λ)
    (K := K) (w := fun α z => (∏ i, leafLabel z.1.1 α i) *
      ENNReal.ofReal (Real.exp (∑ i, f (y z.2 i).1 (field(y z.2, z.1.2; α) i))))
    (Φ := fun σ z => H (fun k l => Fin.prefixOverlap (σ k) (σ l)) fun k => field(y z.2, z.1.2; σ k))
    (fun α => .mul (by fun_prop) (hexp α))
    (fun σ => (hH _).comp (measurable_pi_iff.2 fun k => hfield (σ k))) hC0 fun σ z => hC _ _
  have I₂ := integrable_tsum_prod_div_tsum_mul
    (Q := (cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι =>
      (volume : Measure unitInterval))).prod Λ)
    (K := K) (w := fun α z => ∏ i, leafLabel z.1.1 α i)
    (Φ := fun σ z => H (fun k l => Fin.prefixOverlap (σ k) (σ l)) fun k i =>
      g' (y z.2 i) fun p => leafLabel z.1.2 (σ k) p i) (fun α => by fun_prop)
    (fun σ => (hH _).comp (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun i =>
      hg'.comp (hlab (σ k) i))) hC0 fun σ z => hC _ _
  refine (integral_congr_ae ((ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono HasLaw.id).mono
    fun u hu => integral_congr_ae (.of_forall fun z => ?_))).trans
      (I₁.integral_prod_prod_swap.2.symm.trans ((integral_prod_symm _ I₁).trans
        ((integral_congr_ae (.of_forall fun t => h (y t) hH hC)).trans
          (integral_prod_symm _ I₂).symm)))
  exact tsum_prod_cascadeWeight_mul_div_pow_eq (K := K) (v := u)
    (E := fun α => Real.exp (∑ i, f (y z.1 i).1 (field(y z.1, z.2; α) i)))
    (fun h0 => hu.1 (fun _ => 0) (tsum_eq_zero_iff.1 h0 _)) hu.2.ne
    (fun _ => (Real.exp_pos _).le) fun σ =>
      H (fun k l => Fin.prefixOverlap (σ k) (σ l)) fun k => field(y z.1, z.2; σ k)

/-- For Gaussian fields with fixed root terms, reweighting the cascade by the fields can be
evaluated by sampling from the original cascade and transforming the marks. The same measurable
transformation works for any finite sets of replicas and fields and for every bounded measurable
test of the overlaps and marks. -/
theorem exists_measurable_integral_pi_cascade_tilt_gaussian
    (hmono : StrictMonoOn ζ (Set.Iio r)) :
    ∃ g' : Θ × ℝ → (Fin r → unitInterval) → ℝ, Measurable (uncurry g') ∧
      (∀ {A : ℝ → ℝ}, Measurable A → ∀ {C : ℝ}, (∀ y, |A y| ≤ C) → ∀ x,
        (∀ p : Fin (r + 1),
          prefixSecondMoment volume r (fun θ => A (g' x θ)) p = moment(f x.1, A, p, x.2)) ∧
        ∫ θ, A (g' x θ) ∂(Measure.pi fun _ : Fin r => volume) =
          parisiRecursionMean (f x.1) A r ζ δ x.2) ∧
      ∀ {K ι : Type*} [Fintype K] [Fintype ι] (x : ι → Θ × ℝ)
        {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
        [∀ u, IsProbabilityMeasure (G u)],
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) /
          ∑' β : Fin r → ℕ, ∏ i, leafLabel u β i) →
        ∀ {H : (K → K → Fin (r + 1)) → (K → ι → ℝ) → ℝ}, (∀ Q, Measurable (H Q)) →
        ∀ {C : ℝ}, (∀ Q y, |H Q y| ≤ C) →
        ∫ u, ∫ ℓ, (∫ α, Real.exp (∑ i, f (x i).1 (field(x, ℓ; α) i)) ∂G u)⁻¹ ^
              Fintype.card K *
            ∫ σ : K → Fin r → ℕ, H (fun k l => Fin.prefixOverlap (σ k) (σ l))
                (fun k => field(x, ℓ; σ k)) *
              ∏ k, Real.exp (∑ i, f (x i).1 (field(x, ℓ; σ k) i))
                ∂Measure.pi (fun _ => G u)
          ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
        ∫ z, ∫ σ : K → Fin r → ℕ, H (fun k l => Fin.prefixOverlap (σ k) (σ l))
            (fun k i => g' (x i) fun p => leafLabel z.2 (σ k) p i) ∂Measure.pi (fun _ => G z.1)
          ∂(cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι =>
            (volume : Measure unitInterval))) := by
  obtain ⟨g', hg', hm, h⟩ := exists_measurable_integral_cascade_tilt_gaussian hζ0 hζ1 δ hfm hf hmono
  refine ⟨g', hg', hm, ?_⟩
  intro K ι _ _ x G _ hG H hH C hC
  have key := h (K := K) (ι := ι) (T := Unit) (Λ := Measure.dirac ())
    (y := fun _ => x) measurable_const hH hC
  have e : ∀ Φ : Unit × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ) → ℝ, ∫ z, Φ z
      ∂(Measure.dirac ()).prod labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) =
        ∫ ℓ, Φ ((), ℓ) ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) := fun Φ => by
    rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integral_map]
  simp only [e] at key
  rw [integral_fun_fst (fun z : _ × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → unitInterval) =>
    ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, z.1; σ k)) *
      H (fun k l => Fin.prefixOverlap (σ k) (σ l))
        (fun k i => g' (x i) fun p => leafLabel z.2 (σ k) p i)), probReal_univ, one_smul] at key
  have hreal : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, (G u).real {α} = cascadeWeight(r, u; α) :=
    hG.mono fun u hu α => by simp only [Measure.real, hu]
  refine (integral_congr_ae (hreal.mono fun u hu => ?_)).trans
    (key.trans (integral_congr_ae ?_))
  · refine integral_congr_ae (.of_forall fun ℓ => ?_)
    have hsum : ∀ φ : (Fin r → ℕ) → ℝ, ∫ α, φ α ∂G u = ∑' α, cascadeWeight(r, u; α) * φ α :=
      fun φ => by
        rw [← Measure.sum_smul_dirac (G u), integral_sum_dirac fun _ => measure_ne_top _ _]
        exact tsum_congr fun α => by rw [← hu α]; rfl
    dsimp only
    rw [integral_pi_eq_tsum, hsum, inv_pow, ← div_eq_inv_mul]
    congr 1
    exact tsum_congr fun σ => by simp only [hu, smul_eq_mul, Finset.prod_mul_distrib]; ring
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hreal] with z hu
    rw [integral_pi_eq_tsum]
    simp only [hu, smul_eq_mul]

/-- **A change of density by Gaussian fields does not change the law of the overlaps.** Let `G u`
be the random measure on the leaves with the normalized weights of the cascade, and let the fields
`∑ p, δ p * (label p of α) i`, `i ∈ ι`, be independent copies of the leaf field. Tilt `G u` by the
density `exp (∑ i, f (t i) (field i))`. Then every bounded function of the overlaps of finitely many
replicas has the same mean under the tilted measure as under `G u`. -/
theorem integral_cascade_tilt_gaussian_overlap_eq {K ι : Type*} [Fintype K] [Fintype ι]
    (hmono : StrictMonoOn ζ (Set.Iio r)) (t : ι → Θ)
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
    [∀ u, IsProbabilityMeasure (G u)]
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i) {F : (K → K → Fin (r + 1)) → ℝ} {C : ℝ}
    (hC : ∀ Q, |F Q| ≤ C) :
    ∫ u, ∫ ℓ, (∫ α, Real.exp (∑ i, f (t i) (∑ p : Fin r, δ p * leafLabel ℓ α p i)) ∂G u)⁻¹ ^
            Fintype.card K *
        ∫ σ : K → Fin r → ℕ, F (fun k k' => Fin.prefixOverlap (σ k) (σ k')) *
          ∏ k, Real.exp (∑ i, f (t i) (∑ p : Fin r, δ p * leafLabel ℓ (σ k) p i))
            ∂Measure.pi (fun _ => G u)
        ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
      ∫ u, ∫ σ : K → Fin r → ℕ, F (fun k k' => Fin.prefixOverlap (σ k) (σ k'))
        ∂Measure.pi (fun _ => G u) ∂cascadeLaw(ζ) := by
  obtain ⟨_, _, -, h⟩ := exists_measurable_integral_pi_cascade_tilt_gaussian hζ0 hζ1 δ hfm hf hmono
  have key := h (K := K) (ι := ι) (fun i => (t i, 0)) hG (H := fun Q _ => F Q)
    (fun _ => measurable_const) (fun Q _ => hC Q)
  rw [integral_fun_fst (fun u =>
    ∫ σ : K → Fin r → ℕ, F (fun k l => Fin.prefixOverlap (σ k) (σ l))
      ∂Measure.pi (fun _ => G u)), probReal_univ, one_smul] at key
  simpa only [zero_add] using key

end Gaussian

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# Gaussian integration by parts for the Gibbs measure

Let `(x, y)` be a centered jointly Gaussian field on a finite set `α`, with
`C(a, b) = 𝔼 x(a) y(b)`, and let `⟨·⟩ = Measure.count.tilted (y + h)` be the Gibbs measure of the
random energy `y` with a deterministic bias `h` (`h = log G` for a reference weight `G`; compare
[Panchenko, 2013, Eq. (1.27)]).  No definitions are introduced: Gibbs averages are integrals
against `Measure.count.tilted`, replicas are the `Measure.pi` of copies of it, and the Gaussian
input is Mathlib's `HasGaussianLaw` for the vector `(x, y)`.

## Main declarations

* `MeasureTheory.integral_pi_count_tilted`: the `R`-replica average as an explicit finite sum.
* `ProbabilityTheory.fderiv_integral_pi_count_tilted_add_apply`: the derivative of a replica average
  with respect to the energy, in any direction.
* `ProbabilityTheory.integral_mul_replica_average_gaussian`: integration by parts for `𝔼[W ⟨Φ⟩]`,
  where `W` is any centered variable that is jointly Gaussian with the energy.
* `ProbabilityTheory.integral_gibbs_replica_average_gaussian`: the replica covariance formula
  [Panchenko, 2013, Exercise 1.1, Eq. (1.29)], for an arbitrary finite replica index set `R` and
  an arbitrary observable `Φ` of the replicas; the extra replica is integrated out.
* `ProbabilityTheory.integral_gibbs_replica_average_gaussian_option`: the same with the `(n+1)`-st
  replica written as an `Option R`-indexed replica.
* `ProbabilityTheory.integral_gibbs_average_gaussian`: Lemma 1.1, Eq. (1.28),
  `𝔼⟨x(σ)⟩ = 𝔼⟨C(σ¹, σ¹) - C(σ¹, σ²)⟩`, the case of one replica and `Φ ≡ 1`.

The proof is Gaussian integration by parts
(`ProbabilityTheory.integral_smul_comp_eq_integral_fderiv_apply`) applied to the smooth function
`y ↦ ⟨Φ⟩_y`. For the factor `x(σ^{r₀})`, take `W = x(a)` and the observable `1[σ^{r₀} = a] Φ`, and
sum over `a`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped Matrix Topology

namespace ProbabilityTheory

variable {α R : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The Gibbs weight vector `a ↦ exp (f a) / ∑ b, exp (f b)` depends smoothly on `f`. -/
theorem differentiable_gibbsWeight [Fintype α] [Nonempty α] (a : α) :
    Differentiable ℝ fun f : α → ℝ => Real.exp (f a) / ∑ b, Real.exp (f b) := by
  have hZ : ∀ f : α → ℝ, ∑ b, Real.exp (f b) ≠ 0 := fun f =>
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have h : ∀ b : α, Differentiable ℝ fun f : α → ℝ => Real.exp (f b) := fun b =>
    Real.differentiable_exp.comp (differentiable_apply b)
  have hs : Differentiable ℝ fun f : α → ℝ => ∑ b, Real.exp (f b) :=
    Differentiable.fun_sum fun b _ => h b
  have := (h a).mul (hs.inv hZ)
  convert this using 1
  ext f
  simp [div_eq_mul_inv]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The replica average of `Ψ` is a smooth function of the energy `f`. -/
theorem differentiable_replicaAverage [Fintype α] [Nonempty α] [Fintype R] [DecidableEq R]
    (Ψ : (R → α) → ℝ) :
    Differentiable ℝ fun f : α → ℝ =>
      ∑ σ : R → α, (∏ r, Real.exp (f (σ r)) / ∑ b, Real.exp (f b)) * Ψ σ := by
  refine Differentiable.fun_sum fun σ _ => ?_
  refine Differentiable.mul ?_ (differentiable_const _)
  exact by
    have := fun r : R => differentiable_gibbsWeight (σ r)
    fun_prop

/-- A replica average of `Φ χ(σ^{j₀})` with `Φ` bounded by `M` is at most `M ⟨|χ|⟩`. -/
theorem abs_integral_pi_count_tilted_mul_eval_le [Finite α] [Nonempty α] [Fintype R]
    (f χ : α → ℝ) (j₀ : R) {Φ : (R → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∫ σ, Φ σ * χ (σ j₀) ∂(Measure.pi fun _ : R => Measure.count.tilted f)| ≤
      M * ∫ b, |χ b| ∂(Measure.count.tilted f) := by
  calc |∫ σ, Φ σ * χ (σ j₀) ∂(Measure.pi fun _ : R => Measure.count.tilted f)|
      ≤ ∫ σ, |Φ σ * χ (σ j₀)| ∂(Measure.pi fun _ : R => Measure.count.tilted f) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ σ, M * |χ (σ j₀)| ∂(Measure.pi fun _ : R => Measure.count.tilted f) := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun σ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hΦ σ) (abs_nonneg _)
    _ = M * ∫ b, |χ b| ∂(Measure.count.tilted f) := by
        rw [integral_const_mul]
        congr 1
        exact integral_comp_eval (μ := fun _ : R => Measure.count.tilted f) (i := j₀)
          (f := fun b => |χ b|) (measurable_of_finite _).aestronglyMeasurable

/-- The replica average with a deterministic shift `h` is smooth in the field `v`. -/
theorem differentiable_integral_pi_count_tilted_add [Finite α] [Nonempty α] [Fintype R]
    (Ψ : (R → α) → ℝ) (h : α → ℝ) :
    Differentiable ℝ fun v : α → ℝ =>
      ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun b => v b + h b) := by
  have := Fintype.ofFinite α
  classical
  have hfun : (fun v : α → ℝ => ∫ σ, Ψ σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun b => v b + h b)) = (fun f : α → ℝ => ∑ σ : R → α,
        (∏ r, Real.exp (f (σ r)) / ∑ b, Real.exp (f b)) * Ψ σ) ∘ fun v => v + h :=
    funext fun v => integral_pi_count_tilted (fun b => v b + h b) Ψ
  rw [hfun]
  exact (differentiable_replicaAverage Ψ).comp (differentiable_id.add_const h)

/-- **Derivative of a replica average with respect to the energy**, in the direction `u`:
`∂_u ⟨Φ⟩_{v + h} = ⟨Φ (∑ᵣ u(σʳ) - |R| ⟨u⟩)⟩_{v + h}`. -/
theorem fderiv_integral_pi_count_tilted_add_apply [Finite α] [Nonempty α] [Fintype R]
    (Φ : (R → α) → ℝ) (h v u : α → ℝ) :
    fderiv ℝ (fun v : α → ℝ =>
        ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun b => v b + h b)) v u =
      ∫ σ, Φ σ * (∑ r, u (σ r) - Fintype.card R *
          ∫ τ, u τ ∂(Measure.count.tilted fun b => v b + h b))
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun b => v b + h b) := by
  have := Fintype.ofFinite α
  have h1 := hasDerivAt_integral_pi_count_tilted_smul (Ψ := fun _ => Φ) (Ψ' := 0)
    (f := fun s b => (v + s • u) b + h b) (f' := u) (t := 0) (fun σ => hasDerivAt_const _ _)
    fun a => by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (u a)).const_add (v a)).add_const (h a)
  have hl : HasDerivAt (fun s : ℝ => v + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have h2 := (differentiable_integral_pi_count_tilted_add Φ h (v + (0 : ℝ) • u)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) hl
  simpa [mul_comm] using h2.unique h1

/-- In a replica average the mean `⟨c(σ, ·)⟩` over one more sample can be written with an
additional replica, indexed by `none`. -/
theorem integral_pi_option_mul_sub [Finite α] [Nonempty α] [Fintype R] (f : α → ℝ)
    (Φ S : (R → α) → ℝ) (c : (R → α) → α → ℝ) (n : ℝ) :
    ∫ τ, Φ (fun r => τ (some r)) * (S (fun r => τ (some r)) - n * c (fun r => τ (some r)) (τ none))
        ∂(Measure.pi fun _ : Option R => Measure.count.tilted f) =
      ∫ σ, Φ σ * (S σ - n * ∫ a, c σ a ∂(Measure.count.tilted f))
        ∂(Measure.pi fun _ : R => Measure.count.tilted f) := by
  have := Fintype.ofFinite α
  refine (integral_pi_option (Measure.count.tilted f)
    (fun σ a => Φ σ * (S σ - n * c σ a))).trans ?_
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only
  rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const, integral_const_mul]
  simp

section Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Gaussian integration by parts for a replica average, with any Gaussian factor.** Let the real
variable `W` be centered and jointly Gaussian with the random energy `y`. With `c(a) = 𝔼 W y(a)`,
`𝔼[W ⟨Φ⟩] = 𝔼⟨Φ (∑ᵣ c(σʳ) - |R| ⟨c⟩)⟩` for every observable `Φ` of `|R|` replicas. -/
theorem integral_mul_replica_average_gaussian [Finite α] [Nonempty α] [Fintype R]
    {W : Ω → ℝ} {y : α → Ω → ℝ} (hWy : HasGaussianLaw (fun ω => (W ω, fun a => y a ω)) P)
    (hW : ∫ ω, W ω ∂P = 0) (h : α → ℝ) (Φ : (R → α) → ℝ) :
    ∫ ω, W ω * ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a) ∂P =
      ∫ ω, ∫ σ, Φ σ * (∑ r, (∫ ω', W ω' * y (σ r) ω' ∂P) - Fintype.card R *
          ∫ τ, (∫ ω', W ω' * y τ ω' ∂P) ∂(Measure.count.tilted fun a => y a ω + h a))
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a) ∂P := by
  have := Fintype.ofFinite α
  classical
  set K : ℝ := ∑ σ, |Φ σ| with hK
  have hΦ : ∀ σ, |Φ σ| ≤ K := fun σ =>
    Finset.single_le_sum (f := fun σ => |Φ σ|) (fun _ _ => abs_nonneg _) (mem_univ σ)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd : ∀ v, ‖fderiv ℝ (fun v : α → ℝ => ∫ σ, Φ σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun b => v b + h b)) v‖ ≤
        K * (2 * Fintype.card R) := fun v => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [fderiv_integral_pi_count_tilted_add_apply, Real.norm_eq_abs, mul_assoc]
    refine abs_integral_pi_count_tilted_le _ fun σ => ?_
    rw [abs_mul]
    refine mul_le_mul (hΦ σ) ?_ (abs_nonneg _) hK0
    have h1 : |∑ r, u (σ r)| ≤ Fintype.card R * ‖u‖ :=
      Finset.abs_sum_le_card_mul_of_abs_le _ fun r => norm_le_pi_norm u (σ r)
    have h2 : |∫ τ, u τ ∂(Measure.count.tilted fun b => v b + h b)| ≤ ‖u‖ := by
      simpa using norm_integral_le_of_norm_le_const
        (μ := Measure.count.tilted fun b => v b + h b) (ae_of_all _ fun τ => norm_le_pi_norm u τ)
    calc _ ≤ |∑ r, u (σ r)| + |(Fintype.card R : ℝ) *
          ∫ τ, u τ ∂(Measure.count.tilted fun b => v b + h b)| := abs_sub _ _
      _ ≤ Fintype.card R * ‖u‖ + Fintype.card R * ‖u‖ := by
          rw [abs_mul, Nat.abs_cast]
          gcongr
      _ = _ := by ring
  have key := integral_smul_comp_eq_integral_fderiv_apply hWy hW
    (differentiable_integral_pi_count_tilted_add Φ h) (C := K) (c := 0)
    (D := K * (2 * Fintype.card R)) (d := 0)
    (fun v => by simpa using abs_integral_pi_count_tilted_le _ hΦ) (fun v => by simpa using hd v)
  have hcoord : ∀ a, (∫ ω, W ω • (fun a => y a ω) ∂P) a = ∫ ω, W ω * y a ω ∂P := fun a =>
    integral_smul_pi_apply_eq_integral_mul hWy.fst.memLp_two hWy.snd.memLp_two a
  simpa only [smul_eq_mul, fderiv_integral_pi_count_tilted_add_apply, hcoord] using key

/-- **Replica covariance formula with the extra replica (Panchenko Eq. (1.29)).**
`𝔼⟨Φ x(σ^{r₀})⟩ = 𝔼⟨Φ (∑ᵣ C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩`, where the right-hand side is a
Gibbs average over `n + 1` replicas indexed by `Option R`, the new replica being `none`. -/
theorem integral_gibbs_replica_average_gaussian_option [Finite α] [Nonempty α] [Fintype R]
    (x y : α → Ω → ℝ)
    (hxy : HasGaussianLaw (fun ω s => Sum.elim x y s ω) P)
    (hx : ∀ a, ∫ ω, x a ω ∂P = 0)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂P) (h : α → ℝ) (r₀ : R)
    (Φ : (R → α) → ℝ) :
    ∫ ω, ∫ σ, Φ σ * x (σ r₀) ω
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a) ∂P =
      ∫ ω, ∫ τ, Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none))
        ∂(Measure.pi fun _ : Option R => Measure.count.tilted fun a => y a ω + h a) ∂P := by
  have := Fintype.ofFinite α
  classical
  have hP := hxy.isProbabilityMeasure
  have hpair : ∀ a, HasGaussianLaw (fun ω => (x a ω, fun b => y b ω)) P := fun a =>
    hxy.map_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inl a)).prod
      (ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (Sum.inr b)))
  have hym : ∀ a, AEMeasurable (fun ω => y a ω + h a) P := fun a =>
    ((hpair a).snd.aemeasurable.eval a).add_const _
  have hstep := fun a => (integral_mul_replica_average_gaussian (hpair a) (hx a) h
    fun σ : R → α => if σ r₀ = a then Φ σ else 0).trans (integral_congr_ae (ae_of_all _ fun ω =>
      (integral_pi_option_mul_sub (fun b => y b ω + h b) (fun σ => if σ r₀ = a then Φ σ else 0)
        (fun σ => ∑ r, ∫ ω', x a ω' * y (σ r) ω' ∂P) (fun _ b => ∫ ω', x a ω' * y b ω' ∂P)
        (Fintype.card R)).symm))
  simp only [← hC] at hstep
  have hL : ∀ ω, ∫ σ, Φ σ * x (σ r₀) ω
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a) =
      ∑ a, x a ω * ∫ σ, (if σ r₀ = a then Φ σ else 0)
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a) := fun ω => by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun a _ => Integrable.of_finite]
    exact integral_congr_ae (ae_of_all _ fun σ => by simp [mul_comm])
  simp_rw [hL]
  have hi : ∀ a ∈ (univ : Finset α), Integrable (fun ω => x a ω *
      ∫ σ : R → α, (if σ r₀ = a then Φ σ else 0)
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a)) P := fun a _ =>
    (hpair a).fst.integrable.mul_bdd (c := ∑ σ, |Φ σ|)
    (aestronglyMeasurable_integral_pi_count_tilted hym fun σ => aestronglyMeasurable_const)
    (ae_of_all _ fun ω => abs_integral_pi_count_tilted_le _ fun σ => by
      refine le_trans ?_ (Finset.single_le_sum (f := fun σ => |Φ σ|) (fun _ _ => abs_nonneg _)
        (mem_univ σ))
      split_ifs <;> simp)
  refine (integral_finsetSum _ hi).trans ?_
  rw [Finset.sum_congr rfl fun a _ => hstep a]
  have hsum := integral_gibbs_finset_sum P (fun ω a => y a ω + h a) hym univ (fun _ : α => (1 : ℝ))
    fun a (τ : Option R → α) => (if τ (some r₀) = a then Φ (fun r => τ (some r)) else 0) *
      (∑ r, C a (τ (some r)) - Fintype.card R * C a (τ none))
  simp only [one_mul] at hsum
  rw [← hsum]
  simp

/-- **Gaussian integration by parts for replica averages of the Gibbs measure**
(Panchenko Exercise 1.1, Eq. (1.29)).  Let `(x, y)` be a jointly Gaussian field on a finite set
`α` with `x` centered (`y` may have any mean), `C a b = 𝔼 x(a) y(b)`,
and let `⟨·⟩` be the `R`-fold product of the Gibbs measure of the energy `y + h`.  For every
observable `Φ` of the `|R|` replicas,
`𝔼⟨Φ x(σ^{r₀})⟩ = 𝔼⟨Φ (∑ᵣ C(σ^{r₀}, σʳ) - |R| 𝔼_τ C(σ^{r₀}, τ))⟩`,
where `τ` is drawn from the Gibbs measure itself (the extra replica `σ^{n+1}`). -/
theorem integral_gibbs_replica_average_gaussian [Finite α] [Nonempty α] [Fintype R]
    (x y : α → Ω → ℝ)
    (hxy : HasGaussianLaw (fun ω s => Sum.elim x y s ω) P)
    (hx : ∀ a, ∫ ω, x a ω ∂P = 0)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂P) (h : α → ℝ) (r₀ : R)
    (Φ : (R → α) → ℝ) :
    ∫ ω, ∫ σ, Φ σ * x (σ r₀) ω
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a) ∂P =
      ∫ ω, ∫ σ, Φ σ * (∑ r, C (σ r₀) (σ r) - Fintype.card R *
          ∫ τ, C (σ r₀) τ ∂(Measure.count.tilted fun a => y a ω + h a))
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => y a ω + h a) ∂P := by
  rw [integral_gibbs_replica_average_gaussian_option x y hxy hx C hC h r₀ Φ]
  exact integral_congr_ae (ae_of_all _ fun ω => integral_pi_option_mul_sub (fun a => y a ω + h a) Φ
    (fun σ => ∑ r, C (σ r₀) (σ r)) (fun σ => C (σ r₀)) (Fintype.card R))

/-- **Gaussian integration by parts for the Gibbs measure (Panchenko Lemma 1.1, Eq. (1.28)):**
`𝔼⟨x(σ)⟩ = 𝔼⟨C(σ¹, σ¹) - C(σ¹, σ²)⟩`, the case of one replica and `Φ ≡ 1`. -/
theorem integral_gibbs_average_gaussian [Finite α] [Nonempty α] (x y : α → Ω → ℝ)
    (hxy : HasGaussianLaw (fun ω s => Sum.elim x y s ω) P)
    (hx : ∀ a, ∫ ω, x a ω ∂P = 0)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂P) (h : α → ℝ) :
    ∫ ω, ∫ a, x a ω ∂(Measure.count.tilted fun a => y a ω + h a) ∂P =
      ∫ ω, ∫ p : α × α, (C p.1 p.1 - C p.1 p.2)
        ∂((Measure.count.tilted fun a => y a ω + h a).prod
          (Measure.count.tilted fun a => y a ω + h a)) ∂P := by
  have := Fintype.ofFinite α
  have h1 := integral_gibbs_replica_average_gaussian (R := Unit) x y hxy hx C hC h ()
    (fun _ => 1)
  have e1 : ∀ ω, ∫ σ : Unit → α, (1 : ℝ) * x (σ ()) ω
      ∂(Measure.pi fun _ : Unit => Measure.count.tilted fun a => y a ω + h a) =
      ∫ a, x a ω ∂(Measure.count.tilted fun a => y a ω + h a) := fun ω => by
    simpa using integral_comp_eval (μ := fun _ : Unit => Measure.count.tilted fun a => y a ω + h a)
      (i := ()) (f := fun a => x a ω) (measurable_of_finite _).aestronglyMeasurable
  have e2 : ∀ ω, ∫ σ : Unit → α, (1 : ℝ) * (∑ r : Unit, C (σ ()) (σ r) - Fintype.card Unit *
        ∫ τ, C (σ ()) τ ∂(Measure.count.tilted fun a => y a ω + h a))
      ∂(Measure.pi fun _ : Unit => Measure.count.tilted fun a => y a ω + h a) =
      ∫ p : α × α, (C p.1 p.1 - C p.1 p.2)
        ∂((Measure.count.tilted fun a => y a ω + h a).prod
          (Measure.count.tilted fun a => y a ω + h a)) := fun ω => by
    rw [integral_prod _ Integrable.of_finite]
    simp only [one_mul, Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one]
    rw [integral_comp_eval (μ := fun _ : Unit => Measure.count.tilted fun a => y a ω + h a)
      (i := ()) (f := fun a => C a a - ∫ τ, C a τ ∂(Measure.count.tilted fun a => y a ω + h a))
      (measurable_of_finite _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const]
    simp
  simpa only [e1, e2] using h1

end Gaussian

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaFreeEnergyFluctuation
public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.GibbsMeanFluctuation
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PiGeneratingFunction

/-!
# The fluctuation (4.138) of the free energy of the diluted model

This file proves Talagrand's estimate (6.187)-(6.193) in the proof of Lemma 6.7.7: with
`φ(x) = N⁻¹ log ⟨exp (x N R)⟩` the free energy of the overlap `R` of `n` replicas, the disorder
fluctuation `E (φ(x) - E φ(x))²` is at most `K / N`
(`exists_integral_sq_sub_integral_replicaFreeEnergy_le`), under exactly the book's assumptions
(6.173) (Lipschitz terms) and (6.178) (`E θ(0)² < ∞`).

The proof is the Efron-Stein inequality over the independent clauses
(`integral_sq_sub_integral_le_sum_integral_update`); the effect of replacing the clause `I` by
the empty clause is bounded by the second moment of its energy (`sq_replicaFreeEnergy_update_sub_le`
and `integral_sq_replicaFreeEnergy_update_sub_le`), which is averaged over the random clause with
the compound Poisson identity (`lintegral_lintegral_sq_sum_range_poisson_infinitePi_le`), controlled
by the one-site second moments (`exists_integral_sq_replica_tilted_le`), whose exponential moment
in the number of terms through a site is bounded by the Poisson generating function
(`integrable_and_integral_exp_mul_sum_count_le`); finally the number of clauses
`binom(N, p) ≤ N γ₀ / p` gives the factor `N⁻¹`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function

universe u1 u2 u3 v

namespace SpinGlasses

variable {ι : Type u1} {κ : Type u2} {T : Type v} [Fintype ι] [LinearOrder ι] [Fintype κ]

open scoped NNReal

/-- The free energy of the replica Gibbs measure is a measurable function of the disorder. -/
theorem measurable_replicaFreeEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} [MeasurableSpace T]
    (hθm : Measurable (Function.uncurry θ)) (w : ℝ≥0) {f : κ → ℝ → ℝ}
    (hfm : ∀ l, Measurable (f l)) (x : ℝ) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      replicaFreeEnergy p θ w f ω x := by
  have hXm : Measurable fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_prod _ fun m _ =>
      (hfm m).comp ((measurable_pi_apply m).comp (measurable_pi_apply i))
  exact (measurable_cgf_tilted_disorder (measurable_replicaEnergy_uncurry hθm) hXm x).const_mul _

/-- The free energy of the replica Gibbs measure is bounded by `x D ^ n` for `x ≥ 0`. -/
theorem abs_replicaFreeEnergy_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} (hθ0 : ∀ t s, θ t s ≤ 0)
    (w : ℝ≥0) {f : κ → ℝ → ℝ} {D : ℝ} (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (hN : 0 < Fintype.card ι) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) {x : ℝ}
    (hx : 0 ≤ x) (hθm : ∀ t, Measurable (θ t)) :
    |replicaFreeEnergy p θ w f ω x| ≤ x * D ^ Fintype.card κ := by
  have hXm : Measurable fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_prod _ fun m _ =>
      (hfm m).comp ((measurable_pi_apply m).comp (measurable_pi_apply i))
  have hXb : ∀ σ : ι → κ → ℝ, |∑ i, ∏ l, f l (σ i l)| ≤ Fintype.card ι * D ^ Fintype.card κ :=
    fun σ => by
    calc |∑ i, ∏ l, f l (σ i l)| ≤ ∑ i, |∏ l, f l (σ i l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, D ^ Fintype.card κ :=
          Finset.sum_le_sum fun i _ => abs_prod_le_pow_card_of_abs_le hb (σ i)
      _ = _ := by simp
  have hp : IsProbabilityMeasure ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
      gaussianReal 0 w).tilted (replicaEnergy p θ ω)) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_replicaEnergy hθm ω).aemeasurable
      (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
  have h := abs_cgf_le_mul_of_abs_le hXm.aemeasurable hXb (μ := (Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted (replicaEnergy p θ ω)) x
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  rw [replicaFreeEnergy, abs_mul, abs_inv, abs_of_pos hNpos, abs_of_nonneg hx] at *
  calc (Fintype.card ι : ℝ)⁻¹ * |cgf _ _ x| ≤ (Fintype.card ι : ℝ)⁻¹ *
        (x * (Fintype.card ι * D ^ Fintype.card κ)) :=
        mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hx] using h) (by positivity)
    _ = _ := by field_simp

omit [Fintype ι] in
/-- The energy of a clause is jointly measurable in the clause and the configuration. -/
theorem measurable_clauseEnergy_uncurry {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} [MeasurableSpace T]
    (hθm : Measurable (Function.uncurry θ)) (I : {I : Finset ι // I.card = p}) :
    Measurable (Function.uncurry fun (c : ℕ × (ℕ → T)) (σ : ι → κ → ℝ) =>
      clauseEnergy p θ I c σ) := by
  have hg : Measurable fun q : ℕ × ((ℕ → T) × (ι → κ → ℝ)) =>
      clauseEnergy p θ I (q.1, q.2.1) q.2.2 := by
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun y : (ℕ → T) × (ι → κ → ℝ) => ∑ l : κ, ∑ k ∈ range n,
      θ (y.1 k) ((fun j => y.2 j l) ∘ I.1.orderEmbOfFin I.2)
    refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun k _ => ?_
    have h2 : Measurable fun y : (ℕ → T) × (ι → κ → ℝ) =>
        ((y.1 k, (fun j => y.2 j l) ∘ I.1.orderEmbOfFin I.2) : T × (Fin p → ℝ)) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk (measurable_pi_iff.2 fun j =>
        (measurable_pi_apply l).comp
          ((measurable_pi_apply (I.1.orderEmbOfFin I.2 j)).comp measurable_snd))
    exact hθm.comp h2
  have hφ : Measurable fun q : (ℕ × (ℕ → T)) × (ι → κ → ℝ) => (q.1.1, (q.1.2, q.2)) := by
    fun_prop
  exact hg.comp hφ

/-- **Effect of one clause on the free energy (Talagrand (6.189)-(6.192)).** Let the clause `I` be
replaced, in a disorder `ω`, by a random `Po(lam) ⊗ ν^{⊗ℕ}` clause `c` instead of the empty clause
`c₀`. Under (6.173) and `E θ(0)² < ∞` (6.178), the mean over `c` of the squared change of the free
energy at `x ≥ 0` is at most `2 N⁻² (lam + lam²) (4 n² E θ(0)² + 2 A² n p (S_x + S_0))`, where
`S_x` (`S_0`) is the sum over the `p` sites of `I` and the replicas of the second moments of the
spins under the Gibbs measure of `ω[I := c₀]` tilted by `x N R` (without the tilt). -/
theorem integral_sq_replicaFreeEnergy_update_sub_le {p : ℕ}
    [DecidableEq {I : Finset ι // I.card = p}] [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} {f : κ → ℝ → ℝ} {D : ℝ}
    (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D) (hN : 0 < Fintype.card ι)
    (lam : ℝ≥0) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
    (I : {I : Finset ι // I.card = p}) (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) {x : ℝ} (hx : 0 ≤ x)
    (hG : ∀ s l, MemLp (fun σ : ι → κ → ℝ => σ s l) 2 ((Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted fun σ =>
        replicaEnergy p θ (Function.update ω I c₀) σ + x * ∑ i, ∏ m, f m (σ i m)))
    (hG0 : ∀ s l, MemLp (fun σ : ι → κ → ℝ => σ s l) 2 ((Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (replicaEnergy p θ (Function.update ω I c₀))))
    {Sx S0 : ℝ}
    (hSx : ∑ l, ∑ j : Fin p, ∫ σ, σ (I.1.orderEmbOfFin I.2 j) l ^ 2 ∂(Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted (fun σ =>
        replicaEnergy p θ (Function.update ω I c₀) σ + x * ∑ i, ∏ m, f m (σ i m)) ≤ Sx)
    (hS0 : ∑ l, ∑ j : Fin p, ∫ σ, σ (I.1.orderEmbOfFin I.2 j) l ^ 2 ∂(Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (replicaEnergy p θ (Function.update ω I c₀)) ≤ S0) :
    ∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2
      ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ≤
      2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
        ((2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
            2 * (A : ℝ) ^ 2 * Fintype.card κ * p * Sx) +
          (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
            2 * (A : ℝ) ^ 2 * Fintype.card κ * p * S0))) := by
  set μ₀ : Measure (ι → κ → ℝ) := Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w
    with hμ₀
  set X : (ι → κ → ℝ) → ℝ := fun σ => ∑ i, ∏ m, f m (σ i m) with hX
  set g : (ι → κ → ℝ) → ℝ := replicaEnergy p θ (Function.update ω I c₀) with hg
  set κc : Measure (ℕ × (ℕ → T)) := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
    with hκc
  have hθm' : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hXm : Measurable X := Finset.measurable_sum _ fun i _ => Finset.measurable_prod _
    fun m _ => (hfm m).comp ((measurable_pi_apply m).comp (measurable_pi_apply i))
  have hXb : ∀ σ, |X σ| ≤ Fintype.card ι * D ^ Fintype.card κ := fun σ => by
    calc |X σ| ≤ ∑ i, |∏ l, f l (σ i l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, D ^ Fintype.card κ :=
          Finset.sum_le_sum fun i _ => abs_prod_le_pow_card_of_abs_le hb (σ i)
      _ = _ := by simp
  have hgm : Measurable g := measurable_replicaEnergy hθm' _
  have hg0 : ∀ σ, g σ ≤ 0 := replicaEnergy_nonpos hθ0 _
  have hP0 : IsProbabilityMeasure (μ₀.tilted g) :=
    isProbabilityMeasure_tilted_of_ae_le hgm.aemeasurable (ae_of_all _ hg0)
  have hPx : IsProbabilityMeasure (μ₀.tilted fun σ => g σ + x * X σ) :=
    isProbabilityMeasure_tilted_of_ae_le (C := x * (Fintype.card ι * D ^ Fintype.card κ))
      (hgm.add (hXm.const_mul x)).aemeasurable (ae_of_all _ fun σ => by
        have := (le_abs_self _).trans (hXb σ)
        nlinarith [hg0 σ, mul_le_mul_of_nonneg_left this hx])
  set M₂ : ℝ := ∫ t, θ t 0 ^ 2 ∂ν with hM₂
  set a : (ℕ × (ℕ → T)) → ℝ := fun c =>
    ∫ σ, clauseEnergy p θ I c σ ^ 2 ∂(μ₀.tilted fun σ => g σ + x * X σ) with ha
  set a0 : (ℕ × (ℕ → T)) → ℝ := fun c => ∫ σ, clauseEnergy p θ I c σ ^ 2 ∂(μ₀.tilted g) with ha0
  have hapos : ∀ c, 0 ≤ a c := fun c => integral_nonneg fun σ => sq_nonneg _
  have ha0pos : ∀ c, 0 ≤ a0 c := fun c => integral_nonneg fun σ => sq_nonneg _
  have hce2 : Measurable (Function.uncurry fun (c : ℕ × (ℕ → T)) (σ : ι → κ → ℝ) =>
      clauseEnergy p θ I c σ ^ 2) := (measurable_clauseEnergy_uncurry hθm I).pow_const 2
  have hamr : Measurable a :=
    (StronglyMeasurable.integral_prod_right' (ν := μ₀.tilted fun σ => g σ + x * X σ)
      hce2.stronglyMeasurable).measurable
  have hbn : ∀ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
      replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2 ≤
      2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (a c + a0 c) := fun c =>
    sq_replicaFreeEnergy_update_sub_le hθm' hθ0 w f hfm hb ω I c c₀ hc₀ x
      (memLp_clauseEnergy hA hG0 I c) (memLp_clauseEnergy hA hG I c)
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hΦm : Measurable fun c : ℕ × (ℕ → T) =>
      replicaFreeEnergy p θ w f (Function.update ω I c) x :=
    (measurable_replicaFreeEnergy hθm w hfm x).comp (measurable_update ω)
  have hbint : Integrable (fun c : ℕ × (ℕ → T) =>
      (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2) κc := by
    refine Integrable.of_bound ((hΦm.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((2 * (x * D ^ Fintype.card κ)) ^ 2) (ae_of_all _ fun c => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_replicaFreeEnergy_le hθ0 w hfm hb hN (Function.update ω I c) hx hθm'
    have h2 := abs_replicaFreeEnergy_le hθ0 w hfm hb hN (Function.update ω I c₀) hx hθm'
    have h3 := abs_sub (replicaFreeEnergy p θ w f (Function.update ω I c) x)
      (replicaFreeEnergy p θ w f (Function.update ω I c₀) x)
    have h4 : |replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x| ≤ 2 * (x * D ^ Fintype.card κ) := by
      linarith
    nlinarith [abs_nonneg (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x), sq_abs
      (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x)]
  have hK1 : 0 ≤ 2 * (A : ℝ) ^ 2 * Fintype.card κ * p := by positivity
  have hSxn : 0 ≤ Sx := le_trans (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun σ => sq_nonneg _) hSx
  have hS0n : 0 ≤ S0 := le_trans (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun σ => sq_nonneg _) hS0
  have hM₂n : 0 ≤ M₂ := integral_nonneg fun t => sq_nonneg _
  have hlam : (0 : ℝ) ≤ (lam : ℝ) + (lam : ℝ) ^ 2 := by positivity
  have hBx := lintegral_ofReal_integral_sq_clauseEnergy_le hθm hA ν hM hG I lam
  have hB0 := lintegral_ofReal_integral_sq_clauseEnergy_le hθm hA ν hM hG0 I lam
  have hBx' : ∫⁻ c, ENNReal.ofReal (a c) ∂κc ≤ ENNReal.ofReal (((lam : ℝ) + (lam : ℝ) ^ 2) *
      (2 * (Fintype.card κ : ℝ) ^ 2 * M₂ + 2 * (A : ℝ) ^ 2 * Fintype.card κ * p * Sx)) :=
    hBx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_left hSx hK1
      linarith) hlam))
  have hB0' : ∫⁻ c, ENNReal.ofReal (a0 c) ∂κc ≤ ENNReal.ofReal (((lam : ℝ) + (lam : ℝ) ^ 2) *
      (2 * (Fintype.card κ : ℝ) ^ 2 * M₂ + 2 * (A : ℝ) ^ 2 * Fintype.card κ * p * S0)) :=
    hB0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_left hS0 hK1
      linarith) hlam))
  have hchain : ENNReal.ofReal (∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2 ∂κc) ≤
      ENNReal.ofReal (2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2) *
        (∫⁻ c, ENNReal.ofReal (a c) ∂κc + ∫⁻ c, ENNReal.ofReal (a0 c) ∂κc) := by
    rw [ofReal_integral_eq_lintegral_ofReal hbint (ae_of_all _ fun c => sq_nonneg _)]
    calc _ ≤ ∫⁻ c, ENNReal.ofReal (2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2) *
          (ENNReal.ofReal (a c) + ENNReal.ofReal (a0 c)) ∂κc := lintegral_mono fun c => by
          rw [← ENNReal.ofReal_add (hapos c) (ha0pos c), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hbn c)
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left hamr.ennreal_ofReal]
  have hfin := hchain.trans (mul_le_mul_right (add_le_add hBx' hB0') _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hfin
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  refine hfin.trans_eq ?_
  ring

omit [Fintype κ] in
/-- Replacing the clause `I` by a clause with no terms does not increase the number of terms through
any site. -/
theorem sum_update_count_le {p : ℕ} [DecidableEq {I : Finset ι // I.card = p}]
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (I : {I : Finset ι // I.card = p})
    (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) (s : ι) :
    ∑ J with s ∈ J.1, ((Function.update ω I c₀ J).1 : ℝ) ≤ ∑ J with s ∈ J.1, ((ω J).1 : ℝ) := by
  refine Finset.sum_le_sum fun J _ => ?_
  by_cases h : J = I
  · subst h; simp [hc₀]
  · simp [Function.update_of_ne h]

/-- **Second moments of the spins of a clause after removing the clause.** If the second moment of
every spin under the Gibbs measure of a disorder `ω'` tilted by `x N R` is at most
`K₀ exp (K₀ (A r_s + x D ^ n))`, then for `ω' = ω[I := c₀]` (`c₀` without terms) and `0 ≤ x ≤ lam₀`
the sum over the sites of `I` and the replicas of these second moments is at most
`n K₀ exp (K₀ lam₀ D ^ n) ∑_{j} exp (K₀ A r_{I j} (ω))`. -/
theorem sum_integral_sq_update_le {p : ℕ} [DecidableEq {I : Finset ι // I.card = p}]
    {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0} {f : κ → ℝ → ℝ} {D A K₀ lam₀ : ℝ} (hA0 : 0 ≤ A)
    (hK0 : 0 ≤ K₀) (hDn : 0 ≤ D ^ Fintype.card κ)
    (hK : ∀ (ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) {x : ℝ}, 0 ≤ x → ∀ (s : ι) (l : κ),
      ∫ σ, σ s l ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (fun σ => replicaEnergy p θ ω' σ + x * ∑ i, ∏ m, f m (σ i m)) ≤
        K₀ * exp (K₀ * (A * (∑ I with s ∈ I.1, ((ω' I).1 : ℝ)) + x * D ^ Fintype.card κ)))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (I : {I : Finset ι // I.card = p})
    (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ lam₀) :
    ∑ l, ∑ j : Fin p, ∫ σ, σ (I.1.orderEmbOfFin I.2 j) l ^ 2 ∂(Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted (fun σ =>
        replicaEnergy p θ (Function.update ω I c₀) σ + x * ∑ i, ∏ m, f m (σ i m)) ≤
      Fintype.card κ * K₀ * exp (K₀ * (lam₀ * D ^ Fintype.card κ)) *
        ∑ j : Fin p, exp (K₀ * (A * ∑ J with I.1.orderEmbOfFin I.2 j ∈ J.1, ((ω J).1 : ℝ))) := by
  rw [mul_sum]
  calc _ ≤ ∑ _l : κ, ∑ j : Fin p, K₀ * exp (K₀ * (lam₀ * D ^ Fintype.card κ)) *
        exp (K₀ * (A * ∑ J with I.1.orderEmbOfFin I.2 j ∈ J.1, ((ω J).1 : ℝ))) := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
        refine (hK _ hx _ l).trans ?_
        rw [mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK0
        have h1 := sum_update_count_le ω I c₀ hc₀ (I.1.orderEmbOfFin I.2 j)
        have h2 : x * D ^ Fintype.card κ ≤ lam₀ * D ^ Fintype.card κ :=
          mul_le_mul_of_nonneg_right hxl hDn
        nlinarith [mul_le_mul_of_nonneg_left h1 hA0]
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **Exponential moment of the number of terms through a site.** In the diluted model each clause
`I` carries `Po(lam)` terms (and independent marks of law `ν`). If `lam binom(N - 1, p - 1) ≤ γ₀`
and `c ≥ 0`, then `E exp (c r_s) ≤ exp (γ₀ (e^c - 1))` for the number `r_s` of terms through the
site `s` (Talagrand, proof of Lemma 6.7.3). -/
theorem integrable_and_integral_exp_mul_sum_count_le {β : Type*} [MeasurableSpace β] (p : ℕ)
    (ν : Measure β)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) {γ₀ : ℝ}
    (hlam : (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀) {c : ℝ} (hc : 0 ≤ c)
    (s : ι) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × β =>
        exp (c * ∑ I with s ∈ I.1, ((ω I).1 : ℝ)))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => (poissonMeasure lam).prod ν) ∧
    ∫ ω : {I : Finset ι // I.card = p} → ℕ × β, exp (c * ∑ I with s ∈ I.1, ((ω I).1 : ℝ))
      ∂(Measure.pi fun _ : {I : Finset ι // I.card = p} => (poissonMeasure lam).prod ν) ≤
      exp (γ₀ * (exp c - 1)) := by
  have h := integrable_and_integral_pow_sum_pi_poissonMeasure_prod ν lam
    ({I : {I : Finset ι // I.card = p} | s ∈ I.1} : Finset _) (exp c)
  have hrw : ∀ ω : {I : Finset ι // I.card = p} → ℕ × β,
      exp (c * ∑ I with s ∈ I.1, ((ω I).1 : ℝ)) =
        exp c ^ ∑ I ∈ ({I : {I : Finset ι // I.card = p} | s ∈ I.1} : Finset _), (ω I).1 := by
    intro ω
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_comm]
  simp_rw [hrw]
  refine ⟨h.1, h.2.le.trans ?_⟩
  refine exp_le_exp.2 ?_
  have hcard : ((({I : {I : Finset ι // I.card = p} | s ∈ I.1} : Finset _).card : ℕ) : ℝ) ≤
      ((Fintype.card ι - 1).choose (p - 1) : ℝ) := by
    have := card_filter_subset_clause_le p ({s} : Finset ι)
    simp only [card_singleton, singleton_subset_iff] at this
    exact_mod_cast this
  have h1 : 0 ≤ exp c - 1 := by linarith [Real.add_one_le_exp c]
  calc (lam : ℝ) * (({I : {I : Finset ι // I.card = p} | s ∈ I.1} : Finset _).card : ℝ) *
        (exp c - 1) ≤ (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) * (exp c - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard lam.coe_nonneg) h1
    _ ≤ γ₀ * (exp c - 1) := mul_le_mul_of_nonneg_right hlam h1

/-- **The Poisson mean of the effect of one clause on the free energy.** Under (6.173), (6.178) and
the one-site moment bound `hK`, averaging `integral_sq_replicaFreeEnergy_update_sub_le` over the
other clauses (whose number of terms through a site has exponential moment
`exp (γ₀ (e^c - 1))`) gives, for `0 ≤ x ≤ lam₀`, `E (φ_{ω[I := c]} (x) - φ_{ω[I := c₀]} (x))² ≤
N⁻² (lam + lam²) Q` with
`Q = 4 (2 n² E θ(0)² + 2 A² n² p² K₀ exp (K₀ lam₀ D^n) exp (γ₀ (e^{K₀ A} - 1)))`. -/
theorem integral_integral_sq_replicaFreeEnergy_update_sub_le {p : ℕ}
    [DecidableEq {I : Finset ι // I.card = p}] [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ}
    {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} {f : κ → ℝ → ℝ} {D : ℝ}
    (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D) (hN : 0 < Fintype.card ι)
    (lam : ℝ≥0) {γ₀ : ℝ}
    (hlam : (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀) {K₀ lam₀ : ℝ}
    (hK0 : 0 ≤ K₀)
    (hK : ∀ (ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) {x : ℝ}, 0 ≤ x → ∀ (s : ι) (l : κ),
      MemLp (fun σ : ι → κ → ℝ => σ s l) 2 ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        gaussianReal 0 w).tilted fun σ => replicaEnergy p θ ω' σ + x * ∑ i, ∏ m, f m (σ i m)) ∧
      ∫ σ, σ s l ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
        (fun σ => replicaEnergy p θ ω' σ + x * ∑ i, ∏ m, f m (σ i m)) ≤
        K₀ * exp (K₀ * (A * (∑ I with s ∈ I.1, ((ω' I).1 : ℝ)) + x * D ^ Fintype.card κ)))
    (I : {I : Finset ι // I.card = p}) (c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) {x : ℝ} (hx : 0 ≤ x)
    (hxl : x ≤ lam₀) :
    ∫ ω, ∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2
      ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
        (4 * (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
          2 * (A : ℝ) ^ 2 * Fintype.card κ * p * (Fintype.card κ * K₀ *
            exp (K₀ * (lam₀ * D ^ Fintype.card κ)) * p *
            exp (γ₀ * (exp (K₀ * A) - 1)))))) := by
  set P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hP
  have hθm' : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hDn : 0 ≤ D ^ Fintype.card κ := pow_card_nonneg_of_abs_le hb
  have hA0 : (0 : ℝ) ≤ A := A.coe_nonneg
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  set M₂ : ℝ := ∫ t, θ t 0 ^ 2 ∂ν with hM₂
  set K₁ : ℝ := 2 * (A : ℝ) ^ 2 * Fintype.card κ * p with hK₁
  set E₀ : ℝ := exp (K₀ * (lam₀ * D ^ Fintype.card κ)) with hE₀
  set Γ : ℝ := exp (γ₀ * (exp (K₀ * A) - 1)) with hΓ
  set u : Fin p → ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun j ω =>
    exp (K₀ * (A * ∑ J with I.1.orderEmbOfFin I.2 j ∈ J.1, ((ω J).1 : ℝ))) with hu
  have hui : ∀ j, Integrable (u j) P ∧ ∫ ω, u j ω ∂P ≤ Γ := fun j => by
    have h := integrable_and_integral_exp_mul_sum_count_le p (Measure.infinitePi fun _ : ℕ => ν)
      lam hlam (c := K₀ * A) (mul_nonneg hK0 hA0) (I.1.orderEmbOfFin I.2 j)
    simp only [mul_assoc] at h
    exact h
  set S : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    n * K₀ * E₀ * ∑ j, u j ω with hS
  have hpt : ∀ ω, ∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2
      ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ≤
      2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) *
        ((2 * n ^ 2 * M₂ + K₁ * S ω) + (2 * n ^ 2 * M₂ + K₁ * S ω))) := fun ω => by
    have hx0 : (0 : ℝ) ≤ 0 := le_rfl
    have hG0eq : (fun σ : ι → κ → ℝ => replicaEnergy p θ (Function.update ω I c₀) σ +
        0 * ∑ i, ∏ m, f m (σ i m)) = replicaEnergy p θ (Function.update ω I c₀) :=
      funext fun σ => by simp
    refine integral_sq_replicaFreeEnergy_update_sub_le hθm hA hθ0 ν hM hfm hb hN lam ω I c₀ hc₀ hx
      (fun s l => (hK _ hx s l).1) (fun s l => by simpa [hG0eq] using (hK _ hx0 s l).1)
      (Sx := S ω) (S0 := S ω) ?_ ?_
    · exact sum_integral_sq_update_le hA0 hK0 hDn (fun ω' x' hx' s l => (hK ω' hx' s l).2) ω I c₀
        hc₀ hx hxl
    · have := sum_integral_sq_update_le (w := w) (θ := θ) (f := f) hA0 hK0 hDn
        (fun ω' x' hx' s l => (hK ω' hx' s l).2) ω I c₀ hc₀ hx0 (hx.trans hxl)
      simpa [hG0eq, hS, hE₀, hu, hn] using this
  set Cl : ℝ := (lam : ℝ) + (lam : ℝ) ^ 2 with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  have hNinv : 0 ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 := by positivity
  set α : ℝ := 2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (Cl * (2 * (2 * n ^ 2 * M₂))) with hα
  set β : ℝ := 2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (Cl * (2 * (K₁ * (n * K₀ * E₀)))) with hβ
  have hβ0 : 0 ≤ β := by
    have : 0 ≤ K₁ := by rw [hK₁]; positivity
    have : 0 ≤ E₀ := (exp_pos _).le
    have : 0 ≤ n := by rw [hn]; positivity
    positivity
  have hgeq : ∀ ω, 2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (Cl *
      ((2 * n ^ 2 * M₂ + K₁ * S ω) + (2 * n ^ 2 * M₂ + K₁ * S ω))) =
      α + β * ∑ j, u j ω := fun ω => by
    simp only [hα, hβ, hS]
    ring
  have hgi : Integrable (fun ω => α + β * ∑ j, u j ω) P :=
    (integrable_const α).add ((integrable_finsetSum _ fun j _ => (hui j).1).const_mul β)
  have hnn : 0 ≤ᵐ[P] fun ω => ∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2
      ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) :=
    ae_of_all _ fun ω => integral_nonneg fun c => sq_nonneg _
  refine (integral_mono_of_nonneg hnn hgi
    (ae_of_all _ fun ω => (hpt ω).trans (le_of_eq (hgeq ω)))).trans ?_
  · rw [integral_add (integrable_const α)
      ((integrable_finsetSum _ fun j _ => (hui j).1).const_mul β),
      integral_const_mul β (fun ω => ∑ j, u j ω), integral_finsetSum _ fun j _ => (hui j).1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1 : ∑ j, ∫ ω, u j ω ∂P ≤ p * Γ := by
      calc _ ≤ ∑ _j : Fin p, Γ := Finset.sum_le_sum fun j _ => (hui j).2
        _ = _ := by simp
    have := mul_le_mul_of_nonneg_left h1 hβ0
    refine (add_le_add_right this α).trans (le_of_eq ?_)
    simp only [hα, hβ]
    ring

/-- **The fluctuation (4.138) of the free energy of the diluted model.** Under (6.173) (the terms
`θ t` are `A`-Lipschitz for the `ℓ¹` distance), `θ ≤ 0`, `E θ(0)² < ∞` (6.178), and with
`lam binom(N - 1, p - 1) ≤ γ₀`, there is `K`, not depending on the number `N` of sites, such that
for `0 ≤ x ≤ lam₀`, `E (φ(x) - E φ(x))² ≤ K / N`, where `φ(x) = N⁻¹ log ⟨exp (x N R)⟩` is the free
energy of the overlap `N R = ∑_i ∏_l f_l (σ_i^l)` of `n` replicas (Talagrand (6.187)-(6.193):
Efron-Stein over the clauses, and the effect of a clause bounded through the one-site moments). -/
theorem exists_integral_sq_sub_integral_replicaFreeEnergy_le {p : ℕ} (hp : 1 ≤ p)
    [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) {f : κ → ℝ → ℝ} {D : ℝ}
    (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|) {lam₀ γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      ∀ x ∈ Set.Icc 0 lam₀,
      ∫ ω, (replicaFreeEnergy p θ w f ω x - ∫ ω', replicaFreeEnergy p θ w f ω' x
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ^ 2
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
        K / Fintype.card ι := by
  classical
  obtain ⟨K₀, hK0, hK⟩ := exists_integral_sq_replica_tilted_le.{u1, u2, v} hw A
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hθm' : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hA0 : (0 : ℝ) ≤ A := A.coe_nonneg
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  set M₂ : ℝ := ∫ t, θ t 0 ^ 2 ∂ν with hM₂
  set K₁ : ℝ := 2 * (A : ℝ) ^ 2 * Fintype.card κ * p with hK₁
  set E₀ : ℝ := exp (K₀ * (lam₀ * D ^ Fintype.card κ)) with hE₀
  set Γ : ℝ := exp (γ₀ * (exp (K₀ * A) - 1)) with hΓ
  set Q : ℝ := 4 * (2 * n ^ 2 * M₂ + K₁ * (n * K₀ * E₀ * p * Γ)) with hQ
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ M₂ := integral_nonneg fun t => sq_nonneg _
    have : 0 ≤ K₁ := by rw [hK₁]; positivity
    have : 0 ≤ E₀ := (exp_pos _).le
    have : 0 ≤ Γ := (exp_pos _).le
    have : 0 ≤ n := by rw [hn]; positivity
    rw [hQ]; positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨γ₀ * (1 + γ₀) * Q / p, by positivity, fun ι _ _ hN lam hlam x hx => ?_⟩
  have hD : 0 ≤ D ^ Fintype.card κ := pow_card_nonneg_of_abs_le hb
  have hxn : 0 ≤ x := hx.1
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set c₀ : ℕ × (ℕ → T) := (0, fun _ => t₀) with hc₀
  have hES := integral_sq_sub_integral_le_sum_integral_update
    (μ := fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    (Φ := fun ω => replicaFreeEnergy p θ w f ω x) (measurable_replicaFreeEnergy hθm w hfm x)
    (B := x * D ^ Fintype.card κ) (fun ω => abs_replicaFreeEnergy_le hθ0 w hfm hb hN ω hxn hθm')
    (fun _ => c₀)
  refine hES.trans ?_
  have hI : ∀ I : {I : Finset ι // I.card = p},
      ∫ ω, ∫ c, (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2
      ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) * Q) := fun I =>
    integral_integral_sq_replicaFreeEnergy_update_sub_le hθm hA hθ0 ν hM hfm hb hN lam hlam hK0
      (fun ω' x' hx' s l => hK ι κ T p hA hθ0 ω' f hb hL hx' s l) I c₀ rfl hxn hx.2
  refine (Finset.sum_le_sum fun I _ => hI I).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, nsmul_eq_mul]
  set N : ℕ := Fintype.card ι with hNdef
  by_cases hpN : p ≤ N
  · have hid : (N : ℝ) * ((N - 1).choose (p - 1) : ℝ) = (N.choose p : ℝ) * p := by
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      rw [hN', hp']
      simp only [Nat.add_sub_cancel]
      exact_mod_cast Nat.add_one_mul_choose_eq N' p'
    have hch : (1 : ℝ) ≤ ((N - 1).choose (p - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hlamγ : (lam : ℝ) ≤ γ₀ := by
      have : (0 : ℝ) ≤ lam := lam.coe_nonneg
      nlinarith
    have hcl : (N.choose p : ℝ) * (lam : ℝ) ≤ N * γ₀ / p := by
      rw [le_div_iff₀ hp0]
      have : (N.choose p : ℝ) * (lam : ℝ) * p = lam * (N * ((N - 1).choose (p - 1) : ℝ)) := by
        rw [hid]; ring
      rw [this]
      nlinarith [lam.coe_nonneg, hNr]
    have hcl2 : (N.choose p : ℝ) * ((lam : ℝ) + (lam : ℝ) ^ 2) ≤ N * γ₀ / p * (1 + γ₀) := by
      have h0 : (0 : ℝ) ≤ N.choose p := Nat.cast_nonneg _
      have : (N.choose p : ℝ) * ((lam : ℝ) + (lam : ℝ) ^ 2) =
          (N.choose p : ℝ) * lam + (N.choose p : ℝ) * lam * lam := by ring
      rw [this]
      have h1 : (N.choose p : ℝ) * lam * lam ≤ N * γ₀ / p * γ₀ :=
        mul_le_mul hcl hlamγ lam.coe_nonneg (by positivity)
      nlinarith
    calc (N.choose p : ℝ) * (((N : ℝ)⁻¹) ^ 2 * (((lam : ℝ) + (lam : ℝ) ^ 2) * Q))
        = ((N : ℝ)⁻¹) ^ 2 * ((N.choose p : ℝ) * ((lam : ℝ) + (lam : ℝ) ^ 2)) * Q := by ring
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * (N * γ₀ / p * (1 + γ₀)) * Q := by
          gcongr
      _ = _ := by
          field_simp
  · have : N.choose p = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]
    simp only [Nat.cast_zero, zero_mul]
    positivity

end SpinGlasses

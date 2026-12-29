/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFactorProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.ExpectedLogProductAverageAbel
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedFiniteCombination
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudFreshTerm
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.ExpectedLogProductAverage
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# The product structure (6.117) in the Franz-Leone proof

Under (6.117) `exp θ(σ_1, …, σ_p) = a (1 + b f_1(σ_1) ⋯ f_p(σ_p))`, the clause term is
`productTheta f`, with the mark `x = ((a, b), w)`, `(a, b)` of any joint law `Qab` independent of
`w : Fin p → W`, the i.i.d. random functions `f (w j)`; the site term of the interpolation is
`productSite f m j₀ = log (a (1 + b f_{j₀}(σ) ∏_{j ≠ j₀} m_j))`, `m_j = ⟨f_j⟩_X`, that is
`U(σ) = log ⟨exp θ(σ_1, …, σ_{p-1}, σ)⟩_X`.

## Main declarations

* `SpinGlasses.productTheta`, `SpinGlasses.productSite`.
* `SpinGlasses.fresh_combination_le`: for any probability weight `μ`, the fresh-clause and
  fresh-site Gibbs averages satisfy the combination inequality that Lemma 6.5.5 gives.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace SpinGlasses

variable {ι S W : Type*} {p : ℕ}

/-- The clause term under (6.117): `log (a (1 + b ∏_j f_j(s_j)))` for the mark `((a, b), w)`. -/
noncomputable def productTheta (f : W → S → ℝ) : (ℝ × ℝ) × (Fin p → W) → (Fin p → S) → ℝ :=
  fun x s => log (x.1.1 * (1 + x.1.2 * ∏ j, f (x.2 j) (s j)))

/-- The site term of the interpolation: `U(s) = log (a (1 + b f_{j₀}(s) ∏_{j ≠ j₀} m_j))`, the log
of the average of `exp θ` over all slots but `j₀`. -/
noncomputable def productSite (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p) :
    (ℝ × ℝ) × (Fin p → W) → S → ℝ :=
  fun x s => log (x.1.1 * (1 + x.1.2 * (f (x.2 j₀) s * ∏ j ∈ univ.erase j₀, m (x.2 j))))

section Assumptions

variable [Fintype S] [MeasurableSpace W]

/-- **The hypotheses of Talagrand's Section 6.5 for the product form (6.117).** `f` is the random
function `f_j` (with `m = ⟨f⟩_X` its `X`-average, in the book), `b` and `a` the random numbers of
(6.117), and `F` an envelope `|f|, |m| ≤ F`. The fields are: finite moments and measurability of
`f, m` (book silent; needed for the integrals), (6.118) as `E(-b)^n ≥ 0`, (6.120) as `sign`,
(6.119) as `|b| ∏ F ≤ 1` (with `F = sup |f|`), the reality of `θ` and `U` as the positivity of
`1 + b R`, and the integrability of the logarithms `log (1 + b R)` (book silent). The law `Qb` is
the law of `b`; the scalar `a`, which cancels between the endpoints of the interpolation, is not
part of it (see `fresh_combination_le`). -/
structure ProductAssumptions (Qb : Measure ℝ) (Q : Measure W) (f : W → S → ℝ) (m : W → ℝ)
    (j₀ : Fin p) (F : W → ℝ) : Prop where
  moments_f : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q
  moments_m : ∀ k : ℕ, Integrable (fun w => m w ^ k) Q
  sign : ((∀ w s, 0 ≤ f w s) ∧ ∀ w, 0 ≤ m w) ∨ Even p
  measurable_f : ∀ s, Measurable fun w => f w s
  measurable_m : Measurable m
  moment_b : ∀ n : ℕ, 0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qb
  abs_f_le : ∀ w s, |f w s| ≤ F w
  abs_m_le : ∀ w, |m w| ≤ F w
  abs_b_mul_le_one : ∀ᵐ z ∂Qb.prod (Measure.pi fun _ : Fin p => Q), |z.1| * ∏ j, F (z.2 j) ≤ 1
  pos_theta : ∀ᵐ z ∂Qb.prod (Measure.pi fun _ : Fin p => Q),
    ∀ s : Fin p → S, 0 < 1 + z.1 * ∏ j, f (z.2 j) (s j)
  pos_site : ∀ᵐ z ∂Qb.prod (Measure.pi fun _ : Fin p => Q),
    ∀ s : S, 0 < 1 + z.1 * (f (z.2 j₀) s * ∏ j ∈ univ.erase j₀, m (z.2 j))
  pos_mean : ∀ᵐ z ∂Qb.prod (Measure.pi fun _ : Fin p => Q), 0 < 1 + z.1 * ∏ j, m (z.2 j)
  integrable_theta : ∀ s : Fin p → S, Integrable
    (fun z : ℝ × (Fin p → W) => log (1 + z.1 * ∏ j, f (z.2 j) (s j)))
    (Qb.prod (Measure.pi fun _ : Fin p => Q))
  integrable_site : ∀ s : S, Integrable
    (fun z : ℝ × (Fin p → W) => log (1 + z.1 * (f (z.2 j₀) s * ∏ j ∈ univ.erase j₀, m (z.2 j))))
    (Qb.prod (Measure.pi fun _ : Fin p => Q))
  integrable_mean : Integrable (fun z : ℝ × (Fin p → W) => log (1 + z.1 * ∏ j, m (z.2 j)))
    (Qb.prod (Measure.pi fun _ : Fin p => Q))

end Assumptions

section Averages

variable [Fintype S] [MeasurableSpace W]

/-- **The book's `m_j = ⟨f_j⟩_X`: the hypotheses on `m` follow from those on `f`.** Let `ν w` be a
probability weight on `S` (the law of the cavity spin `X`, random with `w`) and
`m w = ∑_s ν w s f w s`. Then the bound `|m| ≤ F`, the moments of `m`, its sign, and the positivity
and logarithmic integrability of the site and mean factors
`1 + b f_{j₀}(s) ∏_{j ≠ j₀} m_j`, `1 + b ∏_j m_j` all follow from the positivity of
`1 + b ∏_j f_j(s_j)`
(the book's `exp θ > 0`), the integrability of its logarithm, the envelope `|f| ≤ F`, `|b| ∏ F ≤ 1`,
(6.118) and (6.120), because these factors are `⟨1 + b ∏_j f_j(s_j)⟩` for the product weights
(`integrable_log_one_add_mul_prod_sum`). The integrability of `log (1 + b ∏_j f_j(s_j))`, and of the
moments of `f`, remain assumptions: (6.119) alone gives neither (for example `b = 0`). -/
theorem ProductAssumptions.of_averages (Qb : Measure ℝ) (Q : Measure W) (f : W → S → ℝ)
    (ν : W → S → ℝ) (j₀ : Fin p) (F : W → ℝ)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q)
    (hsign : (∀ w s, 0 ≤ f w s) ∨ Even p)
    (hfm : ∀ s, Measurable fun w => f w s) (hνm : ∀ s, Measurable fun w => ν w s)
    (hν0 : ∀ w s, 0 ≤ ν w s) (hν1 : ∀ w, ∑ s, ν w s = 1)
    (hb : ∀ n : ℕ, 0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qb) (hF : ∀ w s, |f w s| ≤ F w)
    (hρ : ∀ᵐ z ∂Qb.prod (Measure.pi fun _ : Fin p => Q), |z.1| * ∏ j, F (z.2 j) ≤ 1)
    (hpθ : ∀ᵐ z ∂Qb.prod (Measure.pi fun _ : Fin p => Q),
      ∀ s : Fin p → S, 0 < 1 + z.1 * ∏ j, f (z.2 j) (s j))
    (hiθ : ∀ s : Fin p → S, Integrable
      (fun z : ℝ × (Fin p → W) => log (1 + z.1 * ∏ j, f (z.2 j) (s j)))
      (Qb.prod (Measure.pi fun _ : Fin p => Q))) :
    ProductAssumptions Qb Q f (fun w => ∑ s, ν w s * f w s) j₀ F := by
  set Pz := Qb.prod (Measure.pi fun _ : Fin p => Q) with hPz
  have hmm : Measurable fun w => ∑ s, ν w s * f w s :=
    Finset.measurable_sum _ fun s _ => (hνm s).mul (hfm s)
  have hmF : ∀ w, |∑ s, ν w s * f w s| ≤ F w := fun w =>
    (abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ s, |ν w s * f w s| ≤ ∑ s, ν w s * F w := sum_le_sum fun s _ => by
            rw [abs_mul, abs_of_nonneg (hν0 w s)]
            exact mul_le_mul_of_nonneg_left (hF w s) (hν0 w s)
        _ = F w := by rw [← sum_mul, hν1, one_mul]
  have hkey := integrable_log_one_add_mul_prod_sum (J := Fin p) (S := S) Pz
    (fun j s w => ν (w j) s) (fun j s w => f (w j) s)
    (fun j s w => hν0 _ _) (fun j w => hν1 _) (fun j s => (hνm s).comp (measurable_pi_apply j))
    (fun j s => (hfm s).comp (measurable_pi_apply j)) hpθ hiθ
  have hsite := integrable_log_one_add_mul_mul_prod_erase_sum (J := Fin p) (S := S) Pz
    (fun j s w => ν (w j) s) (fun j s w => f (w j) s)
    (fun j s w => hν0 _ _) (fun j w => hν1 _) (fun j s => (hνm s).comp (measurable_pi_apply j))
    (fun j s => (hfm s).comp (measurable_pi_apply j)) hpθ hiθ j₀
  refine ⟨hf, ?_, ?_, hfm, hmm, hb, hF, hmF, hρ, hpθ, ?_, ?_, hiθ, ?_, ?_⟩
  · intro k
    have hint : ∀ s : S, Integrable (fun w => |f w s| ^ k) Q := fun s => by
      have := (hf k fun _ => s).abs
      simpa [abs_prod] using this
    refine Integrable.mono' (integrable_finsetSum (univ : Finset S) fun s _ => hint s)
      (hmm.pow_const k).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    calc |∑ s, ν w s * f w s| ^ k ≤ (∑ s, ν w s * |f w s|) ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
            rw [abs_mul, abs_of_nonneg (hν0 w s)])) k
      _ ≤ ∑ s, ν w s * |f w s| ^ k :=
          Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun s _ => hν0 w s) (hν1 w)
            (fun s _ => abs_nonneg _) k
      _ ≤ ∑ s, |f w s| ^ k := sum_le_sum fun s _ => by
          have : ν w s ≤ 1 := by
            rw [← hν1 w]
            exact single_le_sum (f := fun s => ν w s) (fun s _ => hν0 w s) (mem_univ s)
          exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) this
  · rcases hsign with h | h
    · exact Or.inl ⟨h, fun w => sum_nonneg fun s _ => mul_nonneg (hν0 w s) (h w s)⟩
    · exact Or.inr h
  · exact ae_all_iff.2 fun s => (hsite s).1
  · exact hkey.1
  · exact fun s => (hsite s).2
  · exact hkey.2

end Averages


section Exchangeable

variable [MeasurableSpace W] [Fintype S]

omit [Fintype S] in
theorem measurable_productTheta (f : W → S → ℝ) (hfm : ∀ s, Measurable fun w => f w s) :
    Measurable fun (x : (ℝ × ℝ) × (Fin p → W)) (s : Fin p → S) => productTheta f x s :=
  measurable_pi_iff.2 fun s => Real.measurable_log.comp (measurable_fst.fst.mul
    (measurable_const.add (measurable_fst.snd.mul (Finset.measurable_prod _ fun j _ =>
      (hfm (s j)).comp ((measurable_pi_apply j).comp measurable_snd)))))

omit [Fintype S] in
/-- **Exchangeability of the clause term.** Under (6.117) with i.i.d. `f_j`, the law of the random
function `θ` is invariant under permuting its `p` arguments: `ν.map (x ↦ θ x ∘ ρ) = ν.map θ`. -/
theorem productTheta_exchangeable (Qab : Measure (ℝ × ℝ)) [IsProbabilityMeasure Qab]
    (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (hfm : ∀ s, Measurable fun w => f w s) (ρ : Equiv.Perm (Fin p)) :
    (Qab.prod (Measure.pi fun _ : Fin p => Q)).map (fun x s => productTheta f x (s ∘ ρ)) =
      (Qab.prod (Measure.pi fun _ : Fin p => Q)).map (fun x s => productTheta f x s) := by
  have hT : MeasurePreserving
      (fun x : (ℝ × ℝ) × (Fin p → W) => (x.1, fun j => x.2 (ρ.symm j)))
      (Qab.prod (Measure.pi fun _ : Fin p => Q)) (Qab.prod (Measure.pi fun _ : Fin p => Q)) :=
    (MeasurePreserving.id Qab).prod (measurePreserving_pi_comp_injective Q ρ.symm.injective)
  have hΘ := measurable_productTheta (p := p) f hfm
  have hfun : (fun (x : (ℝ × ℝ) × (Fin p → W)) (s : Fin p → S) => productTheta f x (s ∘ ρ)) =
      (fun (y : (ℝ × ℝ) × (Fin p → W)) (s : Fin p → S) => productTheta f y s) ∘
        (fun x : (ℝ × ℝ) × (Fin p → W) => (x.1, fun j => x.2 (ρ.symm j))) := by
    funext x s
    simp only [productTheta, Function.comp_apply]
    congr 4
    exact (Equiv.prod_comp ρ (fun i => f (x.2 (ρ.symm i)) (s i))).symm.trans (by simp) |>.symm
  rw [hfun, (hT.identDistrib_comp hΘ).map_eq]

end Exchangeable

section Bound

variable [MeasurableSpace W] [Fintype S]

/-- **Integrability of a fresh term `log (a (1 + b R))`:** if `a > 0`, `log a` is integrable,
`1 + b R > 0` and `log (1 + b R)` is integrable (the last two under the law of `(b, w)`). -/
theorem integrable_log_mul_one_add (Qab : Measure (ℝ × ℝ)) [IsProbabilityMeasure Qab]
    (Q : Measure W) [IsProbabilityMeasure Q]
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    (R : (Fin p → W) → ℝ)
    (hpos : ∀ᵐ z ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q), 0 < 1 + z.1 * R z.2)
    (hint : Integrable (fun z : ℝ × (Fin p → W) => log (1 + z.1 * R z.2))
      ((Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q))) :
    Integrable (fun x : (ℝ × ℝ) × (Fin p → W) => log (x.1.1 * (1 + x.1.2 * R x.2)))
      (Qab.prod (Measure.pi fun _ : Fin p => Q)) := by
  have hbw := measurePreserving_map_snd_prod Qab (Measure.pi fun _ : Fin p => Q)
  have hae1 : ∀ᵐ x ∂Qab.prod (Measure.pi fun _ : Fin p => Q), 0 < x.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae ha
  have hae2' : ∀ᵐ x ∂Qab.prod (Measure.pi fun _ : Fin p => Q), 0 < 1 + x.1.2 * R x.2 :=
    hbw.quasiMeasurePreserving.ae hpos
  have h1 : Integrable (fun x : (ℝ × ℝ) × (Fin p → W) => log x.1.1)
      (Qab.prod (Measure.pi fun _ : Fin p => Q)) :=
    (measurePreserving_fst (μ := Qab)
      (ν := Measure.pi fun _ : Fin p => Q)).integrable_comp_of_integrable hla
  have h2 : Integrable (fun x : (ℝ × ℝ) × (Fin p → W) => log (1 + x.1.2 * R x.2))
      (Qab.prod (Measure.pi fun _ : Fin p => Q)) := hbw.integrable_comp_of_integrable hint
  refine (h1.add h2).congr ?_
  filter_upwards [hae1, hae2'] with x hx1 hx2
  simp only [Pi.add_apply]
  rw [Real.log_mul hx1.ne' hx2.ne']

omit [Fintype S] in
theorem measurable_productSite (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (hfm : ∀ s, Measurable fun w => f w s) (hmm : Measurable m) (s : S) :
    Measurable fun x : (ℝ × ℝ) × (Fin p → W) => productSite f m j₀ x s :=
  Real.measurable_log.comp (measurable_fst.fst.mul (measurable_const.add (measurable_fst.snd.mul
    (((hfm s).comp ((measurable_pi_apply j₀).comp measurable_snd)).mul
      (Finset.measurable_prod _ fun j _ =>
        hmm.comp ((measurable_pi_apply j).comp measurable_snd))))))

/-- The common bound of the clause and site terms: `∑_s |θ(x)(s)| + ∑_s |U(x)(s)|`. -/
noncomputable def productBound (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (x : (ℝ × ℝ) × (Fin p → W)) : ℝ :=
  ∑ s : Fin p → S, |productTheta f x s| + ∑ s : S, |productSite f m j₀ x s|

omit [MeasurableSpace W] in
/-- The clause term is at most `productBound`. -/
private theorem abs_productTheta_le_productBound (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (x : (ℝ × ℝ) × (Fin p → W)) (s : Fin p → S) :
    |productTheta f x s| ≤ productBound f m j₀ x :=
  (single_le_sum (f := fun s : Fin p → S => |productTheta f x s|) (fun _ _ => abs_nonneg _)
    (mem_univ s)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))

omit [MeasurableSpace W] in
/-- The site term is at most `productBound`. -/
private theorem abs_productSite_le_productBound (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (x : (ℝ × ℝ) × (Fin p → W)) (s : S) : |productSite f m j₀ x s| ≤ productBound f m j₀ x :=
  (single_le_sum (f := fun s : S => |productSite f m j₀ x s|) (fun _ _ => abs_nonneg _)
    (mem_univ s)).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))

/-- The bound `∑ |θ| + ∑ |U|` is integrable. -/
theorem integrable_productBound (Qab : Measure (ℝ × ℝ)) [IsProbabilityMeasure Qab]
    (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (m : W → ℝ) (j₀ : Fin p) (F : W → ℝ) (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab) :
    Integrable (productBound f m j₀) (Qab.prod (Measure.pi fun _ : Fin p => Q)) := by
  refine (integrable_finsetSum _ fun s _ => ?_).add (integrable_finsetSum _ fun s _ => ?_)
  · exact (integrable_log_mul_one_add Qab Q ha hla
      (fun w => ∏ j, f (w j) (s j)) (hA.pos_theta.mono fun z hz => hz s)
      (hA.integrable_theta s)).abs
  · exact (integrable_log_mul_one_add Qab Q ha hla
      (fun w => f (w j₀) s * ∏ j ∈ univ.erase j₀, m (w j)) (hA.pos_site.mono fun z hz => hz s)
      (hA.integrable_site s)).abs

end Bound

section Combination

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype S] [MeasurableSpace W]

omit [Nonempty ι] in
/-- **The Gibbs average of a fresh clause.** For a probability weight `μ` on configurations and
`X_v = ∑_σ μ σ ∏_j f_j(σ_{v_j})`: `1 + b X_v > 0` almost surely, `log (1 + b X_v)` is integrable,
and `E log ⟨exp θ(σ ∘ v)⟩ = E log a + E log (1 + b X_v)`. -/
theorem ProductAssumptions.integral_log_sum_mul_exp_productTheta {Qab : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure Qab] {Q : Measure W} [IsProbabilityMeasure Q] {f : W → S → ℝ}
    {m : W → ℝ} {j₀ : Fin p} {F : W → ℝ} (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {μ : (ι → S) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (v : Fin p → ι) :
    ((∀ᵐ z ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q),
        0 < 1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (v j))) ∧
      Integrable (fun z : ℝ × (Fin p → W) =>
          log (1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (v j))))
        ((Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q))) ∧
      ∫ x, log (∑ σ, μ σ * exp (productTheta f x (σ ∘ v)))
          ∂Qab.prod (Measure.pi fun _ : Fin p => Q) =
        ∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W),
          log (1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (v j)))
            ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q) := by
  have hpos := hA.pos_theta.mono fun z hz (σ : ι → S) => hz fun j => σ (v j)
  have h := integrable_log_one_add_mul_sum (V := Fin p → W) _ (fun σ _ => μ σ)
    (fun σ w => ∏ j, f (w j) (σ (v j))) (fun σ _ => hμ0 σ) (fun _ => hμ1)
    (fun _ => measurable_const) (fun σ => Finset.measurable_prod _ fun j _ =>
      (hA.measurable_f _).comp (measurable_pi_apply j)) hpos
    fun σ => hA.integrable_theta fun j => σ (v j)
  exact ⟨h, integral_log_sum_mul_exp_log_mul_product Qab (Measure.pi fun _ : Fin p => Q) μ hμ0 hμ1
    (fun w σ => ∏ j, f (w j) (σ (v j))) ha hpos hla h.2⟩

omit [Nonempty ι] in
/-- **The Gibbs average of a fresh site term.** For a probability weight `μ` on configurations and
`X_i = (∑_σ μ σ f_{j₀}(σ_i)) ∏_{j ≠ j₀} m_j`: `1 + b X_i > 0` almost surely, `log (1 + b X_i)` is
integrable, and `E log ⟨exp U(σ_i)⟩ = E log a + E log (1 + b X_i)`. -/
theorem ProductAssumptions.integral_log_sum_mul_exp_productSite {Qab : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure Qab] {Q : Measure W} [IsProbabilityMeasure Q] {f : W → S → ℝ}
    {m : W → ℝ} {j₀ : Fin p} {F : W → ℝ} (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {μ : (ι → S) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (i : ι) :
    ((∀ᵐ z ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q),
        0 < 1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ i)) * ∏ j ∈ univ.erase j₀, m (z.2 j))) ∧
      Integrable (fun z : ℝ × (Fin p → W) => log (1 + z.1 *
          ((∑ σ, μ σ * f (z.2 j₀) (σ i)) * ∏ j ∈ univ.erase j₀, m (z.2 j))))
        ((Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q))) ∧
      ∫ x, log (∑ σ, μ σ * exp (productSite f m j₀ x (σ i)))
          ∂Qab.prod (Measure.pi fun _ : Fin p => Q) =
        ∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W), log (1 + z.1 *
          ((∑ σ, μ σ * f (z.2 j₀) (σ i)) * ∏ j ∈ univ.erase j₀, m (z.2 j)))
            ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q) := by
  have hpos := hA.pos_site.mono fun z hz (σ : ι → S) => hz (σ i)
  have h := integrable_log_one_add_mul_sum (V := Fin p → W) _ (fun σ _ => μ σ)
    (fun σ w => f (w j₀) (σ i) * ∏ j ∈ univ.erase j₀, m (w j)) (fun σ _ => hμ0 σ) (fun _ => hμ1)
    (fun _ => measurable_const) (fun σ => ((hA.measurable_f _).comp (measurable_pi_apply j₀)).mul
      (Finset.measurable_prod _ fun j _ => hA.measurable_m.comp (measurable_pi_apply j))) hpos
    fun σ => hA.integrable_site (σ i)
  have h' := integral_log_sum_mul_exp_log_mul_product Qab (Measure.pi fun _ : Fin p => Q) μ hμ0 hμ1
    (fun w σ => f (w j₀) (σ i) * ∏ j ∈ univ.erase j₀, m (w j)) ha hpos hla h.2
  simp_rw [← mul_assoc (μ _), ← sum_mul] at h h'
  exact ⟨h, h'⟩

/-- **The Gibbs average of a fresh clause and of a fresh site, for a fixed Gibbs weight.** With the
product structure (6.117) and the hypotheses `ProductAssumptions` (Lemma 6.5.5 at `|b X| ≤ 1`), for
every probability weight `μ` on configurations, with `N` sites and `p` slots,
`N^{-p} ∑_{v} E log ⟨exp θ(σ ∘ v)⟩ - p N⁻¹ ∑_i E log ⟨exp U(σ_i)⟩ ≤ -(p - 1) E log ⟨exp θ⟩_X`,
where `E log ⟨exp θ⟩_X = E log a + E log (1 + b ∏_j m_j)`. -/
theorem fresh_combination_le (Qab : Measure (ℝ × ℝ)) [IsProbabilityMeasure Qab]
    (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (m : W → ℝ) (μ : (ι → S) → ℝ) (j₀ : Fin p) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (F : W → ℝ) (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab) :
    ((Fintype.card ι : ℝ)⁻¹) ^ p * ∑ v : Fin p → ι, ∫ x, log (∑ σ, μ σ *
          exp (productTheta f x (σ ∘ v))) ∂Qab.prod (Measure.pi fun _ : Fin p => Q) -
      p * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ x, log (∑ σ, μ σ *
          exp (productSite f m j₀ x (σ i))) ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) ≤
      -(p - 1) * (∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W), log (1 + z.1 * ∏ j, m (z.2 j))
        ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)) := by
  set Pz : Measure (ℝ × (Fin p → W)) := (Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)
  have hF0 (w : W) : 0 ≤ F w := (abs_nonneg _).trans (hA.abs_m_le w)
  have hVθ := hA.integral_log_sum_mul_exp_productTheta (ι := ι) ha hla hμ0 hμ1
  have hVu := hA.integral_log_sum_mul_exp_productSite (ι := ι) ha hla hμ0 hμ1
  have hρ := hA.abs_b_mul_le_one
  have habs (z : ℝ × (Fin p → W)) (X : ℝ) (hX : |X| ≤ ∏ j, F (z.2 j))
      (hz : |z.1| * ∏ j, F (z.2 j) ≤ 1) : |z.1 * X| ≤ 1 :=
    (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hX (abs_nonneg _)).trans hz)
  have hmain := expected_log_product_average_combination_nonpos_of_abs_le_one
    (Qab.map Prod.snd) Q f m μ j₀ hμ0 hμ1 hA.moments_f hA.moments_m (by simpa using hA.sign)
    hA.measurable_f hA.measurable_m hA.moment_b
    (fun v => ⟨(hρ.and (hVθ v).1.1).mono fun z hz =>
      ⟨habs z _ (abs_sum_mul_prod_le_prod μ hμ0 hμ1 f F hA.abs_f_le v z.2) hz.1, hz.2⟩,
        (hVθ v).1.2⟩)
    (fun i => ⟨(hρ.and (hVu i).1.1).mono fun z hz =>
      ⟨habs z _ (abs_sum_mul_mul_prod_erase_le_prod μ hμ0 hμ1 f m F hA.abs_f_le hA.abs_m_le hF0 j₀
        i z.2) hz.1, hz.2⟩, (hVu i).1.2⟩)
    ⟨(hρ.and hA.pos_mean).mono fun z hz =>
      ⟨habs z _ (Finset.abs_prod_le_prod _ fun _ _ => hA.abs_m_le _) hz.1, hz.2⟩,
        hA.integrable_mean⟩
  simp only [Fintype.card_fin] at hmain
  simp_rw [fun v => (hVθ v).2, fun i => (hVu i).2]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e1 : (Fintype.card ι : ℝ)⁻¹ ^ p * (Fintype.card ι : ℝ) ^ p = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hN, one_pow]
  linear_combination hmain + (∫ ab, log ab.1 ∂Qab) * e1 -
    p * (∫ ab, log ab.1 ∂Qab) * inv_mul_cancel₀ hN

/-- The inequality of `fresh_combination_le` for the increments of `log ∑ exp E` when the fresh
clause or the fresh site term is added to an energy `E`. -/
theorem fresh_combination_log_sum_exp_le [Nonempty S] (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (m : W → ℝ) (E : (ι → S) → ℝ) (j₀ : Fin p) (F : W → ℝ)
    (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab) :
    ((Fintype.card ι : ℝ)⁻¹) ^ p * ∑ v : Fin p → ι, ∫ x,
          (log (∑ σ, exp (E σ + productTheta f x (σ ∘ v))) - log (∑ σ, exp (E σ)))
          ∂Qab.prod (Measure.pi fun _ : Fin p => Q) -
      p * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ x,
          (log (∑ σ, exp (E σ + productSite f m j₀ x (σ i))) - log (∑ σ, exp (E σ)))
          ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) ≤
      -(p - 1) * (∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W), log (1 + z.1 * ∏ j, m (z.2 j))
        ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)) := by
  have h1 (x : (ℝ × ℝ) × (Fin p → W)) (v : Fin p → ι) :=
    log_sum_exp_add_sub E fun σ => productTheta f x (σ ∘ v)
  have h2 (x : (ℝ × ℝ) × (Fin p → W)) (i : ι) :=
    log_sum_exp_add_sub E fun σ => productSite f m j₀ x (σ i)
  simp_rw [h1, h2]
  exact fresh_combination_le Qab Q f m _ j₀
    (fun σ => by simpa using (sum_exp_div_sum_exp_mem_Icc E {σ}).1) (sum_exp_div_sum_exp E)
    F hA ha hla

end Combination


section Derivative

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype S] [Nonempty S] [MeasurableSpace W]

/-- **Proposition 6.5.3 at the level of derivatives.** Under (6.117) and the hypotheses of
Lemma 6.5.5 (in envelope form), for `0 < t < 1` the derivative of `φ(s) = E log Z` (the Poisson
cloud of `dilutedCloudTerm (productTheta f) (productSite f m j₀)`) satisfies
`N⁻¹ φ'(t) ≤ -(γ (p - 1) / p) E log ⟨exp θ⟩_X + 2 γ (∫ B) (p - 1) / N`,
with `E log ⟨exp θ⟩_X = E log a + E log (1 + b ∏_j m_j)` and `B = productBound`. -/
theorem exists_hasDerivAt_dilutedCloud_product_le (hp : 0 < p) (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Q : Measure W) [IsProbabilityMeasure Q]
    (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (F : W → ℝ) (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {γ l t : ℝ} (hγ : 0 < γ) (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ d : ℝ, HasDerivAt (fun s : ℝ => ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W)) =>
            dilutedCloudTerm (productTheta f) (productSite f m j₀) b (τ (b, j))) n τ σ))
          ∂Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ =>
            Qab.prod (Measure.pi fun _ : Fin p => Q))
        ∂Measure.pi fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
            s * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal) d t ∧
      (Fintype.card ι : ℝ)⁻¹ * d ≤
        -(γ / p * (p - 1)) * (∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W),
          log (1 + z.1 * ∏ j, m (z.2 j)) ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)) +
          2 * γ * (∫ x, productBound f m j₀ x
            ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) * (p - 1) /
            Fintype.card ι := by
  set ν := Qab.prod (Measure.pi fun _ : Fin p => Q) with hν
  have hθm := measurable_pi_iff.1 (measurable_productTheta (p := p) f hA.measurable_f)
  have hum := measurable_productSite f m j₀ hA.measurable_f hA.measurable_m
  have hBi := integrable_productBound Qab Q f m j₀ F hA ha hla
  have hθB := abs_productTheta_le_productBound (p := p) f m j₀
  have huB := abs_productSite_le_productBound (p := p) f m j₀
  obtain ⟨d, J, hJ, hd, hbound⟩ := hasDerivAt_dilutedCloud_abs_sub_le hp (productTheta f)
    (productSite f m j₀) ν (productBound f m j₀) hBi hθB huB hθm hum
    (productTheta_exchangeable Qab Q f hA.measurable_f) hγ hl ht0 ht1
  simp only [hJ] at hbound
  refine ⟨d, hd, ?_⟩
  set ε : {I : Finset ι // I.card = p} ⊕ ι → ℕ →
      (({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W)) → (ι → S) → ℝ :=
    fun b j τ => dilutedCloudTerm (productTheta f) (productSite f m j₀) b (τ (b, j)) with hε
  have hEm (n : {I : Finset ι // I.card = p} ⊕ ι → ℕ) (σ : ι → S) :
      Measurable fun τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W) =>
        cloudEnergy ε n τ σ :=
    Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun j _ =>
      ((measurable_and_integrable_dilutedCloudTerm _ _ ν _ hBi hθB huB hθm hum).1 b σ).comp
        (measurable_pi_apply (b, j))
  set pn := Measure.pi fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
    (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
      t * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal with hpn
  set P := Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ => ν) with hP
  set C3 : ℝ := ∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W), log (1 + z.1 * ∏ j, m (z.2 j))
    ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q) with hC3
  have hkey := sum_mul_integral_integral_le pn P
    (Sum.elim (fun v : Fin p → ι => fun n τ => ∫ x, (log (∑ σ, exp (cloudEnergy ε n τ σ +
        productTheta f x (σ ∘ v))) - log (∑ σ, exp (cloudEnergy ε n τ σ))) ∂ν)
      (fun i : ι => fun n τ => ∫ x, (log (∑ σ, exp (cloudEnergy ε n τ σ +
        productSite f m j₀ x (σ i))) - log (∑ σ, exp (cloudEnergy ε n τ σ))) ∂ν))
    (Sum.elim (fun _ => ((Fintype.card ι : ℝ)⁻¹) ^ p)
      (fun _ => -(p * (Fintype.card ι : ℝ)⁻¹)))
    (K := ∫ x, productBound f m j₀ x ∂ν) (C := -(p - 1) * C3) ?_ ?_ ?_
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum, inv_pow] at hkey
    refine (sub_le_iff_le_add.1 (abs_le.1 hbound).2).trans ?_
    linear_combination mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ γ / p)
  · rintro (v | i) n
    · exact measurable_integral_log_sum_exp_add_sub ν _ (hEm n) (fun σ => productTheta f · (σ ∘ v))
        (fun σ => (hθm _))
    · exact measurable_integral_log_sum_exp_add_sub ν _ (hEm n)
        (fun σ => productSite f m j₀ · (σ i)) (fun σ => hum _)
  · rintro (v | i) n τ
    · exact abs_integral_log_sum_exp_add_sub_le_of_forall ν _ hBi
        (fun x σ => productTheta f x (σ ∘ v)) (fun x σ => hθB _ _) _
    · exact abs_integral_log_sum_exp_add_sub_le_of_forall ν _ hBi
        (fun x σ => productSite f m j₀ x (σ i)) (fun x σ => huB _ _) _
  · intro n τ
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum]
    linarith [fresh_combination_log_sum_exp_le Qab Q f m (cloudEnergy ε n τ) j₀ F hA ha hla]

end Derivative


section Theorem

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype S] [Nonempty S] [MeasurableSpace W]

/-- **The Franz-Leone bound in interpolation form (Theorem 6.5.1, before evaluating `φ(0)`).**
Under (6.117)-(6.120) (in envelope form), `E log Z` at the end `t = 1` of the interpolation, which
is `N p_N(γ)`, is at most `E log Z` at `t = 0` plus
`N (-(γ (p - 1) / p) E log ⟨exp θ⟩_X + 2 γ (∫ B) (p - 1) / N)`. -/
theorem integral_log_sum_exp_cloudEnergy_one_le_zero_add (hp : 0 < p) (Qab : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Qab] (Q : Measure W) [IsProbabilityMeasure Q]
    (f : W → S → ℝ) (m : W → ℝ) (j₀ : Fin p)
    (F : W → ℝ) (hA : ProductAssumptions (Qab.map Prod.snd) Q f m j₀ F)
    (ha : ∀ᵐ ab ∂Qab, 0 < ab.1) (hla : Integrable (fun ab : ℝ × ℝ => log ab.1) Qab)
    {γ l : ℝ} (hγ : 0 ≤ γ) (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
    ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W)) =>
            dilutedCloudTerm (productTheta f) (productSite f m j₀) b (τ (b, j))) n τ σ))
          ∂Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ =>
            Qab.prod (Measure.pi fun _ : Fin p => Q))
        ∂Measure.pi (fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
            1 * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal) ≤
      ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W)) =>
            dilutedCloudTerm (productTheta f) (productSite f m j₀) b (τ (b, j))) n τ σ))
          ∂Measure.infinitePi (fun _ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ =>
            Qab.prod (Measure.pi fun _ : Fin p => Q))
        ∂Measure.pi (fun a : {I : Finset ι // I.card = p} ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a +
            0 * Sum.elim (fun _ => l) (fun _ => -γ) a).toNNReal) +
        Fintype.card ι * (-(γ / p * (p - 1)) * (∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W),
          log (1 + z.1 * ∏ j, m (z.2 j)) ∂(Qab.map Prod.snd).prod (Measure.pi fun _ : Fin p => Q)) +
          2 * γ * (∫ x, productBound f m j₀ x
            ∂Qab.prod (Measure.pi fun _ : Fin p => Q)) * (p - 1) /
            Fintype.card ι) := by
  rcases hγ.eq_or_lt with h0 | hγ
  · -- `γ = 0`: all Poisson rates vanish at both ends, so the two measures coincide
    subst h0
    have hl0 : ∀ I : {I : Finset ι // I.card = p}, l = 0 := fun I => by
      rcases mul_eq_zero.1 hl with h | h
      · exact h
      · exfalso
        rw [Nat.cast_eq_zero, Nat.choose_eq_zero_iff] at h
        have := Finset.card_le_univ I.val
        omega
    have hmean : ∀ a : {I : Finset ι // I.card = p} ⊕ ι,
        (Sum.elim (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) a + 1 * Sum.elim (fun _ => l)
          (fun _ => -(0 : ℝ)) a).toNNReal =
        (Sum.elim (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) a + 0 * Sum.elim (fun _ => l)
          (fun _ => -(0 : ℝ)) a).toNNReal := by
      rintro (I | i)
      · simp [hl0 I]
      · simp
    simp only [hmean]
    simp
  set ν := Qab.prod (Measure.pi fun _ : Fin p => Q) with hν
  have hθm : ∀ s, Measurable fun x => productTheta f x s := fun s =>
    measurable_pi_iff.1 (measurable_productTheta (p := p) f hA.measurable_f) s
  have hum := measurable_productSite f m j₀ hA.measurable_f hA.measurable_m
  have hBi := integrable_productBound Qab Q f m j₀ F hA ha hla
  have hθB := abs_productTheta_le_productBound (p := p) f m j₀
  have huB := abs_productSite_le_productBound (p := p) f m j₀
  obtain ⟨hg, hint, hM⟩ := measurable_and_integrable_dilutedCloudTerm (ι := ι) (productTheta f)
      (productSite f m j₀)
    ν (productBound f m j₀) hBi hθB huB hθm hum
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hCpos : (0 : ℝ) < ((Fintype.card ι - 1).choose (p - 1) : ℝ) := by
    rcases Nat.eq_zero_or_pos ((Fintype.card ι - 1).choose (p - 1)) with h | h
    · rw [h] at hl; simp at hl; linarith
    · exact_mod_cast h
  have hlpos : 0 < l := by
    by_contra hneg
    replace hneg := not_lt.1 hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hCpos.le]
  refine integral_log_sum_exp_cloudEnergy_marks_le_of_derivative_le (fun _ => ν)
    (dilutedCloudTerm (productTheta f) (productSite f m j₀)) hg hint hM
    (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ)) (Sum.elim (fun _ => l) (fun _ => -γ))
    (fun a => ?_) (fun a => ?_) (fun a => ?_) (fun t ht => ?_)
  · rcases a with I | i <;> simp [hγ.le]
  · rcases a with I | i <;> simp [hlpos.le]
  · rcases a with I | i <;> simp [hlpos, hγ]
  · obtain ⟨d, hd, hle⟩ := exists_hasDerivAt_dilutedCloud_product_le hp Qab Q f m j₀ F hA ha hla
      hγ hl ht.1 ht.2
    exact ⟨d, hd, (inv_mul_le_iff₀ hN).1 hle⟩

end Theorem

end SpinGlasses

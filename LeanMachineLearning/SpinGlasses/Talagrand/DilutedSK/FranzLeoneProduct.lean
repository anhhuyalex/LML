/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneDerivative
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFactorProduct
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.ExpectedLogProductAverageAbel
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedFiniteCombination
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib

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
  classical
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
  have hsite : ∀ s : S, (∀ᵐ z ∂Pz, 0 < 1 + z.1 *
        (f (z.2 j₀) s * ∏ j ∈ univ.erase j₀, ∑ s', ν (z.2 j) s' * f (z.2 j) s')) ∧
      Integrable (fun z : ℝ × (Fin p → W) => log (1 + z.1 *
        (f (z.2 j₀) s * ∏ j ∈ univ.erase j₀, ∑ s', ν (z.2 j) s' * f (z.2 j) s'))) Pz := fun s => by
    have h := integrable_log_one_add_mul_prod_sum (J := Fin p) (S := S) Pz
      (fun j s' w => if j = j₀ then (if s' = s then 1 else 0) else ν (w j) s')
      (fun j s' w => f (w j) s')
      (fun j s' w => by split_ifs <;> simp [hν0])
      (fun j w => by
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, hν1])
      (fun j s' => by
        by_cases hj : j = j₀
        · simp [hj]
        · simp only [hj, ite_false]
          exact (hνm s').comp (measurable_pi_apply j))
      (fun j s' => (hfm s').comp (measurable_pi_apply j)) hpθ hiθ
    have e : ∀ w : Fin p → W, ∏ j, ∑ s', (if j = j₀ then (if s' = s then (1 : ℝ) else 0)
        else ν (w j) s') * f (w j) s' =
        f (w j₀) s * ∏ j ∈ univ.erase j₀, ∑ s', ν (w j) s' * f (w j) s' := fun w => by
      rw [← mul_prod_erase univ _ (mem_univ j₀)]
      congr 1
      · simp
      · exact prod_congr rfl fun j hj => by simp [(mem_erase.1 hj).1]
    simp_rw [e] at h
    exact h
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
  obtain ⟨hf, hm, hsign, hfm, hmm, hb, hF, hmF, hρ, hpθ, hpu, hpm, hiθ, hiu, him⟩ := hA
  set Pw : Measure (Fin p → W) := Measure.pi fun _ : Fin p => Q with hPw
  set Pz : Measure (ℝ × (Fin p → W)) := (Qab.map Prod.snd).prod Pw with hPz
  have hF0 : ∀ w, 0 ≤ F w := fun w => (abs_nonneg _).trans (hmF w)
  have hcoord : ∀ (j : Fin p) (s : S), Measurable fun w : Fin p → W => f (w j) s := fun j s =>
    (hfm s).comp (measurable_pi_apply j)
  have hmc : ∀ j : Fin p, Measurable fun w : Fin p → W => m (w j) := fun j =>
    hmm.comp (measurable_pi_apply j)
  -- the Gibbs averages of the three expansion variables stay in the class of the factors
  have hVθ := fun v : Fin p → ι => integrable_log_one_add_mul_sum (V := Fin p → W) Pz
    (fun σ _ => μ σ)
    (hμ0 := fun σ _ => hμ0 σ) (hμ1 := fun _ => hμ1) (hμm := fun σ => measurable_const)
    (fun σ w => ∏ j, f (w j) (σ (v j)))
    (fun σ => Finset.measurable_prod _ fun j _ => hcoord j _)
    (hpθ.mono fun z hz σ => hz fun j => σ (v j)) fun σ => hiθ fun j => σ (v j)
  have hVu0 := fun i : ι => integrable_log_one_add_mul_sum (V := Fin p → W) Pz (fun σ _ => μ σ)
    (hμ0 := fun σ _ => hμ0 σ) (hμ1 := fun _ => hμ1) (hμm := fun σ => measurable_const)
    (fun σ w => f (w j₀) (σ i) * ∏ j ∈ univ.erase j₀, m (w j))
    (fun σ => ((hcoord j₀ _).mul (Finset.measurable_prod _ fun j _ => hmc j)))
    (hpu.mono fun z hz σ => hz (σ i)) fun σ => hiu (σ i)
  have hsum : ∀ (i : ι) (w : Fin p → W),
      ∑ σ, μ σ * (f (w j₀) (σ i) * ∏ j ∈ univ.erase j₀, m (w j)) =
        (∑ σ, μ σ * f (w j₀) (σ i)) * ∏ j ∈ univ.erase j₀, m (w j) := fun i w => by
    rw [sum_mul]; exact sum_congr rfl fun σ _ => by ring
  have hVu : ∀ i : ι, (∀ᵐ z ∂Pz, 0 < 1 + z.1 *
        ((∑ σ, μ σ * f (z.2 j₀) (σ i)) * ∏ j ∈ univ.erase j₀, m (z.2 j))) ∧
      Integrable (fun z : ℝ × (Fin p → W) => log (1 + z.1 *
        ((∑ σ, μ σ * f (z.2 j₀) (σ i)) * ∏ j ∈ univ.erase j₀, m (z.2 j)))) Pz := fun i => by
    have h := hVu0 i
    simp_rw [hsum i] at h
    exact h
  have hAv : ∀ v : Fin p → ι,
      ∫ x, log (∑ σ, μ σ * exp (productTheta f x (σ ∘ v))) ∂Qab.prod Pw =
        ∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W), log (1 + z.1 *
          ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (v j))) ∂Pz := fun v =>
    integral_log_sum_mul_exp_log_mul_product Qab Pw μ hμ0 hμ1
      (fun w σ => ∏ j, f (w j) (σ (v j))) ha (hpθ.mono fun z hz σ => hz fun j => σ (v j)) hla
      (hVθ v).2
  have hAu : ∀ i : ι,
      ∫ x, log (∑ σ, μ σ * exp (productSite f m j₀ x (σ i))) ∂Qab.prod Pw =
        ∫ ab, log ab.1 ∂Qab + ∫ z : ℝ × (Fin p → W), log (1 + z.1 *
          ((∑ σ, μ σ * f (z.2 j₀) (σ i)) * ∏ j ∈ univ.erase j₀, m (z.2 j))) ∂Pz := fun i => by
    have h := integral_log_sum_mul_exp_log_mul_product Qab Pw μ hμ0 hμ1
      (fun w σ => f (w j₀) (σ i) * ∏ j ∈ univ.erase j₀, m (w j)) ha
      (hpu.mono fun z hz σ => hz (σ i)) hla (hVu0 i).2
    simp_rw [hsum] at h
    exact h
  have habs : ∀ (z : ℝ × (Fin p → W)) (X : ℝ), |X| ≤ ∏ j, F (z.2 j) →
      |z.1| * ∏ j, F (z.2 j) ≤ 1 → |z.1 * X| ≤ 1 := fun z X hX hz =>
    (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hX (abs_nonneg _)).trans hz)
  have hmain := expected_log_product_average_combination_nonpos_of_abs_le_one
    (Qab.map Prod.snd) Q f m μ j₀
    hμ0 hμ1 hf hm (by simpa using hsign) hfm hmm hb
    (fun v => ⟨(hρ.and (hVθ v).1).mono fun z hz =>
      ⟨habs z _ (abs_sum_mul_prod_le_prod μ hμ0 hμ1 f F hF v z.2) hz.1, hz.2⟩, (hVθ v).2⟩)
    (fun i => ⟨(hρ.and (hVu i).1).mono fun z hz =>
      ⟨habs z _ (abs_sum_mul_mul_prod_erase_le_prod μ hμ0 hμ1 f m F hF hmF hF0 j₀ i z.2) hz.1,
        hz.2⟩, (hVu i).2⟩)
    ⟨(hρ.and hpm).mono fun z hz =>
      ⟨habs z _ (Finset.abs_prod_le_prod _ fun _ _ => hmF _) hz.1, hz.2⟩, him⟩
  simp only [Fintype.card_fin] at hmain
  simp_rw [hAv, hAu]
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  set L : ℝ := ∫ ab, log ab.1 ∂Qab
  set N : ℝ := (Fintype.card ι : ℝ)
  have e : N⁻¹ ^ p * (N ^ p * L + ∑ v : Fin p → ι, ∫ z : ℝ × (Fin p → W), log (1 + z.1 *
        ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (v j))) ∂Pz) - p * (N⁻¹ * (N * L + ∑ i : ι,
        ∫ z : ℝ × (Fin p → W), log (1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ i)) *
          ∏ j ∈ univ.erase j₀, m (z.2 j))) ∂Pz)) =
      (1 - p) * L + (N⁻¹ ^ p * ∑ v : Fin p → ι, ∫ z : ℝ × (Fin p → W), log (1 + z.1 *
        ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (v j))) ∂Pz - p * (N⁻¹ * ∑ i : ι,
        ∫ z : ℝ × (Fin p → W), log (1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ i)) *
          ∏ j ∈ univ.erase j₀, m (z.2 j))) ∂Pz)) := by
    have e1 : N⁻¹ ^ p * N ^ p = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]
    have e2 : N⁻¹ * N = 1 := inv_mul_cancel₀ hN.ne'
    linear_combination L * e1 - (p * L) * e2
  rw [e]
  linarith [hmain]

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
  have hθm : ∀ s, Measurable fun x => productTheta f x s := fun s =>
    measurable_pi_iff.1 (measurable_productTheta (p := p) f hA.measurable_f) s
  have hum := measurable_productSite f m j₀ hA.measurable_f hA.measurable_m
  have hBi := integrable_productBound Qab Q f m j₀ F hA ha hla
  have hθB : ∀ x s, |productTheta f x s| ≤ productBound f m j₀ x := fun x s =>
    (single_le_sum (f := fun s : Fin p → S => |productTheta f x s|) (fun _ _ => abs_nonneg _)
      (mem_univ s)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  have huB : ∀ x s, |productSite f m j₀ x s| ≤ productBound f m j₀ x := fun x s =>
    (single_le_sum (f := fun s : S => |productSite f m j₀ x s|) (fun _ _ => abs_nonneg _)
      (mem_univ s)).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
  have hexch := fun ρ : Equiv.Perm (Fin p) => productTheta_exchangeable Qab Q f hA.measurable_f ρ
  obtain ⟨d, hd, hbound⟩ := hasDerivAt_dilutedCloud_abs_sub_le hp (productTheta f)
    (productSite f m j₀) ν (productBound f m j₀) hBi hθB huB hθm hum hexch hγ hl ht0 ht1
  refine ⟨d, hd, ?_⟩
  set ε : {I : Finset ι // I.card = p} ⊕ ι → ℕ →
      (({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W)) → (ι → S) → ℝ :=
    fun b j τ => dilutedCloudTerm (productTheta f) (productSite f m j₀) b (τ (b, j)) with hε
  have hterm : ∀ (b : {I : Finset ι // I.card = p} ⊕ ι) (j : ℕ) (σ : ι → S),
      Measurable fun τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W) =>
        ε b j τ σ := by
    rintro (I | i) j σ
    · exact (hθm _).comp (measurable_pi_apply (Sum.inl I, j))
    · exact (hum _).comp (measurable_pi_apply (Sum.inr i, j))
  have hEm : ∀ (n : {I : Finset ι // I.card = p} ⊕ ι → ℕ) (σ : ι → S),
      Measurable fun τ : ({I : Finset ι // I.card = p} ⊕ ι) × ℕ → (ℝ × ℝ) × (Fin p → W) =>
        cloudEnergy ε n τ σ :=
    fun n σ => Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun j _ =>
      hterm b j σ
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
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum,
      inv_pow] at hkey
    obtain ⟨-, h2⟩ := abs_le.1 hbound
    refine (sub_le_iff_le_add.1 h2).trans ?_
    have hγp : 0 ≤ γ / p := by positivity
    beta_reduce at h2
    have habs : ∀ (X : ℝ), X ≤ -(p - 1) * C3 → (2 * γ * ∫ x, productBound f m j₀ x ∂ν) *
        (p - 1) / Fintype.card ι + γ / p * X ≤
        -(γ / p * (p - 1)) * C3 + 2 * γ * (∫ x, productBound f m j₀ x ∂ν) * (p - 1) /
          Fintype.card ι := fun X hX => by
      have := mul_le_mul_of_nonneg_left hX hγp
      have e : (2 * γ * ∫ x, productBound f m j₀ x ∂ν) * (p - 1) / Fintype.card ι =
          2 * γ * (∫ x, productBound f m j₀ x ∂ν) * (p - 1) / Fintype.card ι := by ring
      nlinarith [this, e]
    refine habs _ ?_
    linarith [hkey]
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
    have hg := gibbsWeight_nonneg_sum_eq_one (fun σ => cloudEnergy ε n τ σ)
    have hfc := fresh_combination_le Qab Q f m
      (fun σ => exp (cloudEnergy ε n τ σ) / ∑ σ', exp (cloudEnergy ε n τ σ')) j₀ hg.1
      hg.2 F hA ha hla
    have e1 : ∀ v : Fin p → ι, ∫ x, (log (∑ σ, exp (cloudEnergy ε n τ σ +
        productTheta f x (σ ∘ v))) - log (∑ σ, exp (cloudEnergy ε n τ σ))) ∂ν =
        ∫ x, log (∑ σ, exp (cloudEnergy ε n τ σ) / (∑ σ', exp (cloudEnergy ε n τ σ')) *
          exp (productTheta f x (σ ∘ v))) ∂ν := fun v =>
      integral_congr_ae (ae_of_all _ fun x => log_sum_exp_add_sub
        (fun σ => cloudEnergy ε n τ σ) (fun σ => productTheta f x (σ ∘ v)))
    have e2 : ∀ i : ι, ∫ x, (log (∑ σ, exp (cloudEnergy ε n τ σ +
        productSite f m j₀ x (σ i))) - log (∑ σ, exp (cloudEnergy ε n τ σ))) ∂ν =
        ∫ x, log (∑ σ, exp (cloudEnergy ε n τ σ) / (∑ σ', exp (cloudEnergy ε n τ σ')) *
          exp (productSite f m j₀ x (σ i))) ∂ν := fun i =>
      integral_congr_ae (ae_of_all _ fun x => log_sum_exp_add_sub
        (fun σ => cloudEnergy ε n τ σ) (fun σ => productSite f m j₀ x (σ i)))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, e1, e2, ← mul_sum]
    rw [← hν] at hfc
    linarith [hfc, hC3]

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
  have hθB : ∀ x s, |productTheta f x s| ≤ productBound f m j₀ x := fun x s =>
    (single_le_sum (f := fun s : Fin p → S => |productTheta f x s|) (fun _ _ => abs_nonneg _)
      (mem_univ s)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  have huB : ∀ x s, |productSite f m j₀ x s| ≤ productBound f m j₀ x := fun x s =>
    (single_le_sum (f := fun s : S => |productSite f m j₀ x s|) (fun _ _ => abs_nonneg _)
      (mem_univ s)).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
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
    refine ⟨d, hd, ?_⟩
    have := mul_le_mul_of_nonneg_left hle hN.le
    rwa [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this

end Theorem

end SpinGlasses

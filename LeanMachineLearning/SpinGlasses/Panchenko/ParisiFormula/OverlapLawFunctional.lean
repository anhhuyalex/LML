/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.OverlapLaw
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence

/-!
# The Parisi functional as a continuous functional of the law of the overlap array

The Parisi functional is defined for order parameters with finite support. By Lemma 3.1 it is a
difference of two free energies for the random weights of a Ruelle probability cascade. The
Aizenman–Sims–Starr representation is a difference of the same form for the Gibbs measure of the
model. Theorem 1.3 shows that such a difference is a continuous functional `Φ` of the law of the
overlap array of a sample. So one functional `Φ` gives the Parisi functional on the laws of the
cascades and the increments of the free energy on the laws of the Gibbs measures.

Two consequences are proved here. The infimum of the Parisi functional is a lower bound for `Φ` on
all laws of arrays with the Ghirlanda–Guerra identities. And the Parisi functional has exactly one
continuous extension to all laws on `[0, 1]`.

## Main declarations

* `SpinGlasses.exists_continuousMap_eq_parisiFunctional`: the functional `Φ`.
* `SpinGlasses.exists_tendsto_cascade_overlapLaw`: every law of overlap arrays with the
  Ghirlanda–Guerra identities is a limit of the laws of cascades.
* `SpinGlasses.parisiInfimum`: the infimum of the Parisi functional.
* `SpinGlasses.parisiInfimum_le`: the lower bound for `Φ`.
* `SpinGlasses.apply_eq_of_map_apply_zero_one_eq`: the value of the continuous extension.
* `SpinGlasses.existsUnique_continuousMap_parisiFunctional`: Lemma 3.4.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.6 and 3.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix ENNReal

namespace SpinGlasses

/-- The law of a family of independent standard Gaussian variables. -/
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

variable {r : ℕ} {ζ q : ℕ → ℝ}

/-- **The Parisi functional as a pair of free energies of the cascade** (Panchenko, Eq. (3.80)).
Let `G` be the random measure with the normalized weights of the cascade with the parameters `ζ`.
The Parisi functional is `𝔼 log ∫ 2 cosh (g_Cz) dG - 𝔼 log ∫ exp (g_Cy) dG` for the Gaussian fields
on the leaves with the covariances `Cz (q (α ∧ β))` and `Cy (q (α ∧ β)) - Cy (q 0)`. This is
`parisiFunctional_eq_cascade`, with the mean over the cascade outside. -/
theorem integral_cascade_log_two_cosh_sub_log_exp_eq_parisiFunctional
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r))
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
    [∀ u, IsProbabilityMeasure (G u)]
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i) (Cz : ℝ → ℝ) {Cy : ℝ → ℝ} (hCy : ∀ p < r, Cy (q p) ≤ Cy (q (p + 1))) :
    ∫ u, ((∫ z, Real.log (∫ α, 2 * Real.cosh ((√(Cz (q 0)) • fun _ => 1) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(Cz (q (i + 1)) - Cz (q i)) • fun _ => 1) ⬝ᵥ leafLabel z.2 α i) ∂G u)
            ∂(γ[Unit].prod labelLaw(fun _ => γ[Unit]))) -
        ∫ ℓ, Real.log (∫ α, Real.exp (∑ i : Fin r, √(1 * (Cy (q (i + 1)) - Cy (q i))) *
          leafLabel ℓ α i) ∂G u) ∂labelLaw(fun _ => gaussianReal 0 1)) ∂cascadeLaw(ζ) =
      parisiFunctional Cz Cy r ζ q := by
  have h2 := integral_log_tsum_cascadeWeight_mul_exp_linear hζ0 hζ1 hmono
    (c := fun p => 1 * (Cy (q (p + 1)) - Cy (q p)))
    (fun p hp => by rw [one_mul]; exact sub_nonneg.2 (hCy p hp))
    (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)))
  have h3 := integral_log_tsum_cascadeWeight_mul_sum_exp_siteField hζ0 hζ1 hmono (ι := Unit)
    (√(Cz (q 0))) fun p => √(Cz (q (p + 1)) - Cz (q p))
  have e1 : ∀ (z : (Unit → ℝ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Unit → ℝ)) (α : Fin r → ℕ),
      ∑ σ : Unit → ℤˣ, Real.exp ((√(Cz (q 0)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 + ∑ i : Fin r,
        (√(Cz (q (i + 1)) - Cz (q i)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i) =
      2 * Real.cosh ((√(Cz (q 0)) • fun _ => 1) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(Cz (q (i + 1)) - Cz (q i)) • fun _ => 1) ⬝ᵥ leafLabel z.2 α i) :=
    fun z α => by
      rw [sum_exp_siteField (√(Cz (q 0))) (fun p => √(Cz (q (p + 1)) - Cz (q p))) z.1]
      simp [dotProduct, Real.exp_log (mul_pos two_pos (Real.cosh_pos _))]
  have hsum : ∀ᵐ u ∂cascadeLaw(ζ), ∀ f : (Fin r → ℕ) → ℝ,
      ∫ α, f α ∂G u = ∑' α, cascadeWeight(r, u; α) * f α := hG.mono fun u hu f => by
    rw [← Measure.sum_smul_dirac (G u), integral_sum_dirac fun _ => measure_ne_top _ _]
    simp only [hu, smul_eq_mul]
  simp only [e1, Fintype.card_unit, Nat.cast_one, one_mul] at h3
  rw [integral_congr_ae (hsum.mono fun u hu => by simp only [hu]; rfl),
    integral_sub h3.1 h2.1.integral_prod_left, h3.2, ← integral_prod _ h2.1, h2.2,
    parisiFunctional]
  simp only [one_mul]

/-- **The pair of free energies in the Aizenman–Sims–Starr representation and the Parisi functional
are the same functional of the overlap array.** Let `Cz` and `Cy` be continuous on `[-1, 1]` and
nondecreasing and nonnegative on `[0, 1]`, with `Cy 0 = 0`. There is a continuous function `Φ` on
the laws of infinite arrays with two properties.

* Let `G` be a random probability measure on a space `S` with an overlap `q` that has values in
  `[-1, 1]` and is `1` on the diagonal. Let `z`, `y` be centered Gaussian processes with the
  covariances `Cz (q s t)` and `Cy (q s t)`, independent of `G`. Then
  `𝔼 log ∫ 2 cosh z dG - 𝔼 log ∫ exp y dG` is the value of `Φ` at the law of the overlap array of a
  sample from `G`.
* If the law of an array satisfies the Ghirlanda–Guerra identities and has the diagonal `1`, and if
  the law of one entry gives the mass `ζ p - ζ (p - 1)` to the point `q p`, then the value of `Φ` is
  the Parisi functional with the parameters `ζ` and `q`. -/
theorem exists_continuousMap_eq_parisiFunctional {Cz Cy : ℝ → ℝ}
    (hCz : ContinuousOn Cz (Icc (-1) 1)) (hCy : ContinuousOn Cy (Icc (-1) 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hym : MonotoneOn Cy (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hy0 : Cy 0 = 0) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ), Measurable (uncurry q) →
        (∀ s t, q s t ∈ Icc (-1 : ℝ) 1) → (∀ s, q s s = 1) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (z : S → Ω → ℝ)
          (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (y : S → Ω' → ℝ),
        Measurable (uncurry z) → IsGaussianProcess z P → (∀ s, ∫ ω, z s ω ∂P = 0) →
        (∀ s t, ∫ ω, z s ω * z t ω ∂P = Cz (q s t)) →
        Measurable (uncurry y) → IsGaussianProcess y P' → (∀ s, ∫ ω, y s ω ∂P' = 0) →
        (∀ s t, ∫ ω, y s ω * y t ω ∂P' = Cy (q s t)) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ((∫ ω, Real.log (∫ s, 2 * Real.cosh (z s ω) ∂G a) ∂P) -
            ∫ ω, Real.log (∫ s, Real.exp (y s ω) ∂G a) ∂P') ∂μ) ∧
      ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
        ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
          IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
          ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
            Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
              ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
                Measure.dirac (q p)) → Φ Γ = parisiFunctional Cz Cy r ζ q := by
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨Φ₁, h₁⟩ := exists_continuousMap_integral_log_integral_comp.{0, 0, 0}
    (hCz.domRestrict.comp (continuous_projIcc (h := hI))) (Cz 1).toNNReal
    (φ := fun x => 2 * Real.cosh x) (by fun_prop) (fun x => by positivity)
    Real.two_cosh_le_exp_abs_mul Real.inv_two_cosh_le_exp_abs_mul
  obtain ⟨Φ₂, h₂⟩ := exists_continuousMap_integral_log_integral_comp.{0, 0, 0}
    (hCy.domRestrict.comp (continuous_projIcc (h := hI))) (Cy 1).toNNReal
    Real.continuous_exp Real.exp_pos exp_le_exp_abs_mul inv_exp_le_exp_abs_mul
  have hΦ := fun (S : Type) [MeasurableSpace S] (q : S → S → ℝ) (hqm : Measurable (uncurry q))
      (hq : ∀ s t, q s t ∈ Icc (-1 : ℝ) 1) (hq1 : ∀ s, q s s = 1)
      (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (z : S → Ω → ℝ)
      (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (y : S → Ω' → ℝ)
      (hzm : Measurable (uncurry z)) (hz : IsGaussianProcess z P) (hz0 : ∀ s, ∫ ω, z s ω ∂P = 0)
      (hzc : ∀ s t, ∫ ω, z s ω * z t ω ∂P = Cz (q s t))
      (hym : Measurable (uncurry y)) (hy : IsGaussianProcess y P') (hy0 : ∀ s, ∫ ω, y s ω ∂P' = 0)
      (hyc : ∀ s t, ∫ ω, y s ω * y t ω ∂P' = Cy (q s t)) (Λ : ProbabilityMeasure (ℕ → ℕ → ℝ))
      (hΛ : (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
        (fun σ l l' => q (σ l) (σ l'))) => by
    obtain ⟨hi₁, he₁⟩ := h₁ S q hqm A μ G hG Ω P z hzm hz hz0
      (fun s => by simp_rw [sq, hzc, hq1]; exact Real.le_coe_toNNReal _)
      fun s t => by simp [hzc, projIcc_of_mem hI (hq s t)]
    obtain ⟨hi₂, he₂⟩ := h₂ S q hqm A μ G hG Ω' P' y hym hy hy0
      (fun s => by simp_rw [sq, hyc, hq1]; exact Real.le_coe_toNNReal _)
      fun s t => by simp [hyc, projIcc_of_mem hI (hq s t)]
    exact (congrArg₂ (· - ·) (he₁ Λ hΛ) (he₂ Λ hΛ)).trans (integral_sub hi₁ hi₂).symm
  refine ⟨Φ₁ - Φ₂, hΦ, fun {r ζ q} hζ0 hζ1 hmono hq hq0 hqr Γ hΓ h01 => ?_⟩
  obtain ⟨G, hGp, hG⟩ := exists_kernel_cascade r hζ0 hζ1 hmono
  have hqm : ∀ m ≤ r, q m ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨hq0.symm.trans_le (hq (Nat.zero_le r) hm (Nat.zero_le m)),
      (hq hm (le_refl r) hm).trans_eq hqr⟩
  have hl := isGhirlandaGuerraOverlapLaw_cascade hζ0 hζ1 hmono (q := fun p : Fin (r + 1) => q p)
    (fun a b h => hq (Fin.is_le a) (Fin.is_le b) h) hq0 HasLaw.id G.measurable hG rfl
  have hp := isProbabilityMeasure_of_eq_map_bind (P := cascadeLaw(ζ)) G.measurable
    (K := fun α β : Fin r → ℕ => q (Fin.prefixOverlap α β)) rfl
  have hΓe := hΓ.eq_of_map_apply_zero_one_eq (by simpa [hqr] using hl.1) (h01.trans hl.2.symm)
  have hψ : ∀ {C : ℝ → ℝ}, MonotoneOn C (Icc 0 1) → ∀ p < r, C (q p) ≤ C (q (p + 1)) :=
    fun hC p hp => hC (hqm p hp.le) (hqm (p + 1) hp) (hq hp.le hp p.le_succ)
  refine (hΦ (Fin r → ℕ) (fun α β => q (Fin.prefixOverlap α β)) (measurable_of_countable _)
    (fun α β => ⟨by linarith [(hqm _ (Fin.is_le (Fin.prefixOverlap α β))).1],
      (hqm _ (Fin.is_le (Fin.prefixOverlap α β))).2⟩)
    (fun α => by rw [Fin.prefixOverlap_self, Fin.val_last, hqr]) _
    cascadeLaw(ζ) G G.measurable _ (γ[Unit].prod labelLaw(fun _ => γ[Unit])) _ _
    labelLaw(fun _ => gaussianReal 0 1) _
    (measurable_from_prod_countable_right fun α => ?_)
    ((isGaussianProcess_siteField (ι := Unit) (q := q) (r := r) Cz
      fun (_ : Unit) _ => 1).comp_right fun α => ((), α))
    (integral_siteField (ι := Unit) Cz fun _ => 1)
    (fun α β => (integral_siteField_mul (ι := Unit) (hq0.symm ▸ hz0) (hψ hzm) _ _ α β).trans
      (by simp))
    (measurable_from_prod_countable_right fun α => ?_)
    (isGaussianProcess_leafField fun p => √(1 * (Cy (q (p + 1)) - Cy (q p))))
    (integral_leafField fun p => √(1 * (Cy (q (p + 1)) - Cy (q p))))
    (fun α β => (integral_sqrt_mul_leafField_mul zero_le_one (hψ hym) α β).trans
      (by rw [hq0, hy0, sub_zero, one_mul])) Γ hΓe).trans
    (integral_cascade_log_two_cosh_sub_log_exp_eq_parisiFunctional hζ0 hζ1 hmono hG Cz (hψ hym))
  · simp only [leafLabel_def, dotProduct, uncurry]
    fun_prop
  · simp only [leafLabel_def, uncurry]
    fun_prop

/-- The parameters of the Parisi functional are the parameters of a law of overlap arrays: the law
of the overlaps of the Ruelle cascade. -/
theorem exists_isGhirlandaGuerraOverlapLaw_map_eq_sum_dirac (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r))
    (hq0 : q 0 = 0) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      IsGhirlandaGuerraOverlapLaw (q r) (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      (Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) =
        Measure.sum fun p : Fin (r + 1) => ENNReal.ofReal
          ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
            Measure.dirac (q p) := by
  obtain ⟨G, hGp, hG⟩ := exists_kernel_cascade r hζ0 hζ1 hmono
  exact ⟨⟨_, isProbabilityMeasure_of_eq_map_bind (P := cascadeLaw(ζ)) G.measurable
    (K := fun α β : Fin r → ℕ => q (Fin.prefixOverlap α β)) rfl⟩,
    isGhirlandaGuerraOverlapLaw_cascade hζ0 hζ1 hmono (q := fun p : Fin (r + 1) => q p)
      (fun a b h => hq (Fin.is_le a) (Fin.is_le b) h) hq0 HasLaw.id G.measurable hG rfl⟩

/-- **Approximation by Ruelle cascades.** Every law of overlap arrays with the Ghirlanda–Guerra
identities is a limit of the laws of the overlap arrays of Ruelle cascades. -/
theorem exists_tendsto_cascade_overlapLaw {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    ∃ Γ' : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ), Tendsto Γ' atTop (𝓝 Γ) ∧
      ∀ n, IsGhirlandaGuerraOverlapLaw 1 (Γ' n : Measure (ℕ → ℕ → ℝ)) ∧
        ∃ (r : ℕ) (ζ q : ℕ → ℝ), (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
          StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
          ((Γ' n : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
            Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
              ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
                Measure.dirac (q p)) := by
  obtain ⟨ν, hν, h⟩ := exists_tendsto_sum_dirac_parameters (q := 1) (μ := Γ.map fun R => R 0 1)
    ((ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Icc).2
      hΓ.ae_apply_zero_one_mem_Icc)
  choose r ζ p hζ0 hζ1 hmono hp hp0 hp1 hνp using h
  let q : ∀ n, ℕ → ℝ := fun n i => if h : i < r n + 1 then p n ⟨i, h⟩ else 1
  have hqp : ∀ n (i : Fin (r n + 1)), q n i = p n i := fun n i => dite_eq_left i.isLt
  have hq : ∀ n, StrictMonoOn (q n) (Iic (r n)) := fun n a ha b hb hab => by
    simp only [q, dite_eq_left (Nat.lt_succ_of_le (mem_Iic.1 ha)),
      dite_eq_left (Nat.lt_succ_of_le (mem_Iic.1 hb))]
    exact hp n hab
  have hq0 : ∀ n, q n 0 = 0 := fun n => (hqp n 0).trans (hp0 n)
  have hqr : ∀ n, q n (r n) = 1 := fun n => (hqp n (Fin.last _)).trans (hp1 n)
  choose Γ' hΓ' h01 using fun n => exists_isGhirlandaGuerraOverlapLaw_map_eq_sum_dirac
    (hζ0 n) (hζ1 n) (hmono n) (hq n).monotoneOn (hq0 n)
  simp only [hqr] at hΓ'
  have hΓν : ∀ n, (Γ' n).map (fun R => R 0 1) = ν n := fun n =>
    ProbabilityMeasure.toMeasure_injective ((h01 n).trans (by simp only [hqp, hνp]))
  obtain ⟨Γ₀, h1, h2, h3⟩ := exists_tendsto_of_tendsto_map_apply_zero_one hΓ'
    (by simpa only [hΓν] using hν)
  have h0 : Γ₀ = Γ := ProbabilityMeasure.toMeasure_injective
    (h1.eq_of_map_apply_zero_one_eq hΓ (congrArg ProbabilityMeasure.toMeasure h3))
  exact ⟨Γ', h0 ▸ h2, fun n => ⟨hΓ' n, r n, ζ n, q n, hζ0 n, hζ1 n, hmono n, hq n, hq0 n, hqr n,
    h01 n⟩⟩

/-- **The infimum of the Parisi functional** (Panchenko, Eq. (3.12)) over all discrete order
parameters: the numbers `0 < ζ 0 < … < ζ (r - 1) < 1` and `0 = q 0 < … < q r = 1`, for all `r`. -/
noncomputable def parisiInfimum (ξ' θ : ℝ → ℝ) : ℝ :=
  sInf {x | ∃ (r : ℕ) (ζ q : ℕ → ℝ), (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
    StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
    x = parisiFunctional ξ' θ r ζ q}

section Extension

variable {Cz Cy : ℝ → ℝ} {Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}
  (hΦ : ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
    StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
    ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
        Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
          ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
            Measure.dirac (q p)) → Φ Γ = parisiFunctional Cz Cy r ζ q)

include hΦ

/-- The values of the Parisi functional are bounded below, because they are values of a continuous
function on the compact set of the laws of overlap arrays. -/
theorem bddBelow_parisiFunctional : BddBelow {x | ∃ (r : ℕ) (ζ q : ℕ → ℝ), (∀ p < r, 0 < ζ p) ∧
    (∀ p < r, ζ p < 1) ∧ StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
    x = parisiFunctional Cz Cy r ζ q} := by
  refine ((isCompact_setOf_isGhirlandaGuerraOverlapLaw 1).bddBelow_image
    Φ.continuous.continuousOn).mono ?_
  rintro _ ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, rfl⟩
  obtain ⟨Γ, hΓ, h⟩ := exists_isGhirlandaGuerraOverlapLaw_map_eq_sum_dirac hζ0 hζ1 hmono
    hq.monotoneOn hq0
  rw [hqr] at hΓ
  exact ⟨Γ, hΓ, hΦ hζ0 hζ1 hmono hq.monotoneOn hq0 hqr Γ hΓ h⟩

/-- The infimum of the Parisi functional is a lower bound for `Φ` on all laws of overlap arrays with
the Ghirlanda–Guerra identities. -/
theorem parisiInfimum_le {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    parisiInfimum Cz Cy ≤ Φ Γ := by
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  refine ge_of_tendsto' ((Φ.continuous.tendsto Γ).comp hΓ') fun n => ?_
  obtain ⟨hn, r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := h n
  exact csInf_le (bddBelow_parisiFunctional hΦ) ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr,
    hΦ hζ0 hζ1 hmono hq.monotoneOn hq0 hqr _ hn h01⟩

end Extension

/-- **The value of a continuous extension of the Parisi functional** (Panchenko, Lemma 3.4). Let `Φ`
be a continuous function on the laws of infinite arrays, and let `F` be a continuous function on the
laws on `[0, 1]`. Suppose that both are equal to the Parisi functional for the discrete order
parameters. If the law `Γ` satisfies the Ghirlanda–Guerra identities and has the marginal `μ`, then
`F μ = Φ Γ`. -/
theorem apply_eq_of_map_apply_zero_one_eq {Cz Cy : ℝ → ℝ}
    {Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}
    (hΦ : ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
      StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
          Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
            ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
              Measure.dirac (q p)) → Φ Γ = parisiFunctional Cz Cy r ζ q)
    {F : C(ProbabilityMeasure (Icc (0 : ℝ) 1), ℝ)}
    (hF : ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
      StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
      ∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1), ((μ : Measure (Icc (0 : ℝ) 1)).map (↑)) =
        Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
          ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
            Measure.dirac (q p)) → F μ = parisiFunctional Cz Cy r ζ q)
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    {μ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (hμ : (μ : Measure (Icc (0 : ℝ) 1)).map (↑) =
      (Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) : F μ = Φ Γ := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_isGhirlandaGuerraOverlapLaw 1
  have hΨ' := fun μ => congrArg ProbabilityMeasure.toMeasure (hΨ μ)
  have hΨΓ : Ψ μ = ⟨Γ, hΓ⟩ := Subtype.ext (ProbabilityMeasure.toMeasure_injective
    ((Ψ μ).property.eq_of_map_apply_zero_one_eq hΓ ((hΨ' μ).trans hμ)))
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  have hlim : Tendsto (fun n => Ψ.symm ⟨Γ' n, (h n).1⟩) atTop (𝓝 μ) := by
    rw [← Ψ.symm_apply_apply μ, hΨΓ]
    exact (Ψ.symm.continuous.tendsto _).comp (tendsto_subtype_rng.2 hΓ')
  refine tendsto_nhds_unique ((F.continuous.tendsto μ).comp hlim)
    (((Φ.continuous.tendsto _).comp hΓ').congr fun n => ?_)
  obtain ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := (h n).2
  exact (hΦ hζ0 hζ1 hmono hq.monotoneOn hq0 hqr _ (h n).1 h01).trans
    (hF hζ0 hζ1 hmono hq.monotoneOn hq0 hqr _ (((hΨ' _).symm.trans (by
    rw [Ψ.apply_symm_apply]; rfl)).trans h01)).symm

/-- **Lemma 3.4 (Panchenko): the Parisi functional of a general order parameter.**  The Parisi
functional, which is defined for laws on `[0, 1]` with finite support that contains `0` and `1`, has
exactly one continuous extension to the space of all laws on `[0, 1]` with the weak topology. So the
limit of `𝓟(ζⁿ)` for `ζⁿ → ζ` exists and does not depend on the sequence. -/
theorem existsUnique_continuousMap_parisiFunctional {Cz Cy : ℝ → ℝ}
    (hCz : ContinuousOn Cz (Icc (-1) 1)) (hCy : ContinuousOn Cy (Icc (-1) 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hym : MonotoneOn Cy (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hy0 : Cy 0 = 0) :
    ∃! F : C(ProbabilityMeasure (Icc (0 : ℝ) 1), ℝ),
      ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
        ∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1), ((μ : Measure (Icc (0 : ℝ) 1)).map (↑)) =
          Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
            ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
              Measure.dirac (q p)) → F μ = parisiFunctional Cz Cy r ζ q := by
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousMap_eq_parisiFunctional hCz hCy hzm hym hz0 hy0
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_isGhirlandaGuerraOverlapLaw 1
  have hΨ' := fun μ => congrArg ProbabilityMeasure.toMeasure (hΨ μ)
  refine ⟨⟨fun μ => Φ (Ψ μ), by fun_prop⟩, fun {r ζ q} hζ0 hζ1 hmono hq hq0 hqr μ hμ =>
    hΦ hζ0 hζ1 hmono hq hq0 hqr _ (Ψ μ).property ((hΨ' μ).trans hμ), fun F' hF' => ?_⟩
  ext μ
  exact apply_eq_of_map_apply_zero_one_eq hΦ hF' (Ψ μ).property (hΨ' μ).symm

end SpinGlasses

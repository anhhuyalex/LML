/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPerturbation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm

/-!
# Gibbs averages of two random energies that are close in mean square

Let `G` be a probability measure on a set of states, and let `A x t` and `B x t` be two energies of
the state `x` that depend on a random parameter `t` with the law `γ`. Suppose that `A - B` is small
in `L²(G ⊗ γ)`, that `exp A` and `exp B` are bounded in `L²(G ⊗ γ)`, and that the partition function
`∫ exp B dG` is at least `κ > 0`. Then the mean free energies of `A` and `B` are close, and so are
the mean replica averages of bounded observables. The energies need not be
bounded, and no lower bound for the partition function of `A` is needed.

## Main results

* `MeasureTheory.integral_integral_abs_exp_sub_exp_le`: `𝔼 ∫ |exp A - exp B| dG ≤ 2 K ε`.
* `MeasureTheory.integral_log_integral_exp_sub_le_of_integral_sq_le`:
  `𝔼 log ∫ exp B dG - 𝔼 log ∫ exp A dG ≤ κ⁻¹ K ε`, without a bound of `exp A`.
* `MeasureTheory.abs_integral_log_integral_exp_sub_le_of_integral_sq_le`:
  `|𝔼 log ∫ exp B dG - 𝔼 log ∫ exp A dG| ≤ 2 κ⁻¹ K ε`.
* `MeasureTheory.abs_integral_integral_pi_tilted_sub_le_of_integral_sq_le`: the mean averages of an
  observable `|F| ≤ C` of `n` replicas differ by at most `4 n C κ⁻¹ K ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {G : Measure X}
  [IsProbabilityMeasure G] {γ : Measure T} [IsProbabilityMeasure γ] {A B : X → T → ℝ} {K ε κ : ℝ}

/-- `|e^a - e^b| ≤ |a - b| (e^a + e^b)`. -/
theorem _root_.Real.abs_exp_sub_exp_le_abs_sub_mul_add (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have key {a b : ℝ} (h : b ≤ a) : |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp a := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
    rw [← Real.exp_add, sub_add_cancel] at h1
    linarith
  have h0 := abs_nonneg (a - b)
  rcases le_total b a with h | h
  · nlinarith [key h, Real.exp_pos b]
  · rw [abs_sub_comm, abs_sub_comm a]
    rw [abs_sub_comm] at h0
    nlinarith [key h, Real.exp_pos a]

/-- **Cauchy–Schwarz for the difference of two energies.** -/
theorem integrable_and_integral_abs_sub_mul_exp_le (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hd : MemLp (fun p : X × T => A p.1 p.2 - B p.1 p.2) 2 (G.prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 (G.prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - B p.1 p.2) ^ 2 ∂G.prod γ ≤ ε ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2) :
    Integrable (fun p : X × T => |A p.1 p.2 - B p.1 p.2| * Real.exp (B p.1 p.2)) (G.prod γ) ∧
      ∫ t, ∫ x, |A x t - B x t| * Real.exp (B x t) ∂G ∂γ ≤ K * ε := by
  have hi : Integrable (fun p : X × T => |A p.1 p.2 - B p.1 p.2| * Real.exp (B p.1 p.2))
      (G.prod γ) := hd.abs.integrable_mul hB
  refine ⟨hi, ?_⟩
  rw [← integral_prod_symm (fun p : X × T => |A p.1 p.2 - B p.1 p.2| * Real.exp (B p.1 p.2)) hi,
    mul_comm K]
  exact (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le hd.abs hB hε hK
    (by simpa only [Pi.abs_apply, sq_abs] using hdε) hBK)

/-- **The weights are close in `L¹`.** -/
theorem integral_integral_abs_exp_sub_exp_le (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hd : MemLp (fun p : X × T => A p.1 p.2 - B p.1 p.2) 2 (G.prod γ))
    (hA : MemLp (fun p : X × T => Real.exp (A p.1 p.2)) 2 (G.prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 (G.prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - B p.1 p.2) ^ 2 ∂G.prod γ ≤ ε ^ 2)
    (hAK : ∫ p : X × T, Real.exp (A p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2) :
    ∫ t, ∫ x, |Real.exp (A x t) - Real.exp (B x t)| ∂G ∂γ ≤ 2 * K * ε := by
  obtain ⟨h1, h1'⟩ := integrable_and_integral_abs_sub_mul_exp_le hK hε hd hB hdε hBK
  obtain ⟨h2, h2'⟩ := integrable_and_integral_abs_sub_mul_exp_le (A := B) (B := A) hK hε
    (hd.neg.ae_eq (ae_of_all _ fun p => neg_sub _ _)) hA
    (by simpa only [sub_sq_comm] using hdε) hAK
  have hi : Integrable (fun p : X × T => |Real.exp (A p.1 p.2) - Real.exp (B p.1 p.2)|)
      (G.prod γ) := ((hA.integrable (by norm_num)).sub (hB.integrable (by norm_num))).abs
  rw [← integral_prod_symm (fun p : X × T => |Real.exp (A p.1 p.2) - Real.exp (B p.1 p.2)|) hi]
  rw [← integral_prod_symm (fun p : X × T => |A p.1 p.2 - B p.1 p.2| * Real.exp (B p.1 p.2)) h1]
    at h1'
  rw [← integral_prod_symm (fun p : X × T => |B p.1 p.2 - A p.1 p.2| * Real.exp (A p.1 p.2)) h2]
    at h2'
  refine (integral_mono hi (h2.add h1) fun p => ?_).trans ?_
  · simp only [Pi.add_apply]
    rw [abs_sub_comm (B p.1 p.2), ← mul_add]
    exact Real.abs_exp_sub_exp_le_abs_sub_mul_add _ _
  · rw [integral_add' h2 h1]
    linarith

/-- The logarithm of a random partition function is integrable if the partition function is
integrable and is bounded below by a positive constant, by `log κ ≤ log z ≤ z`. -/
theorem integrable_log_integral_exp_of_ae_le (hκ : 0 < κ)
    (hB : Integrable (fun p : X × T => Real.exp (B p.1 p.2)) (G.prod γ))
    (hBκ : ∀ᵐ t ∂γ, κ ≤ ∫ x, Real.exp (B x t) ∂G) :
    Integrable (fun t => Real.log (∫ x, Real.exp (B x t) ∂G)) γ := by
  have hZ := hB.integral_prod_right
  refine ((integrable_const |Real.log κ|).add hZ).mono'
    hZ.aestronglyMeasurable.aemeasurable.log.aestronglyMeasurable ?_
  filter_upwards [hBκ] with t ht
  have h1 := Real.log_le_log hκ ht
  have h2 := Real.log_le_self (hκ.le.trans ht)
  have h3 := neg_abs_le (Real.log κ)
  have h4 := abs_nonneg (Real.log κ)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **The mean free energy of `A` is not much smaller than that of `B`** if the energies are close
in mean square. Only the partition function of `B` has to be bounded below. -/
theorem integral_log_integral_exp_sub_le_of_integral_sq_le (hK : 0 ≤ K) (hε : 0 ≤ ε) (hκ : 0 < κ)
    (hd : MemLp (fun p : X × T => A p.1 p.2 - B p.1 p.2) 2 (G.prod γ))
    (hA : MemLp (fun p : X × T => Real.exp (A p.1 p.2)) 2 (G.prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 (G.prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - B p.1 p.2) ^ 2 ∂G.prod γ ≤ ε ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hBκ : ∀ᵐ t ∂γ, κ ≤ ∫ x, Real.exp (B x t) ∂G)
    (hAi : Integrable (fun t => Real.log (∫ x, Real.exp (A x t) ∂G)) γ) :
    ∫ t, Real.log (∫ x, Real.exp (B x t) ∂G) ∂γ - ∫ t, Real.log (∫ x, Real.exp (A x t) ∂G) ∂γ ≤
      κ⁻¹ * (K * ε) := by
  have hBi := integrable_log_integral_exp_of_ae_le hκ (hB.integrable (by norm_num)) hBκ
  obtain ⟨h1, h1'⟩ := integrable_and_integral_abs_sub_mul_exp_le hK hε hd hB hdε hBK
  have h2 := h1.integral_prod_right
  rw [← integral_sub hBi hAi]
  refine (integral_mono_ae (hBi.sub hAi) (h2.const_mul κ⁻¹) ?_).trans ?_
  · filter_upwards [hBκ, h1.prod_left_ae, (hA.integrable (by norm_num)).prod_left_ae,
      (hB.integrable (by norm_num)).prod_left_ae,
      ((hd.aestronglyMeasurable.mul hB.aestronglyMeasurable).prodMk_right)] with t ht hi1 hiA hiB hm
    have hZ : 0 < ∫ x, Real.exp (B x t) ∂G := hκ.trans_le ht
    have hi1' : Integrable (fun x => Real.exp (B x t) * (A x t - B x t)) G :=
      (hi1.congr' (by simpa [mul_comm] using hm) (ae_of_all _ fun x => by simp [mul_comm]))
    have h3 := (log_integral_exp_add_sub_log_integral_exp_mem_Icc (g := fun x => B x t)
      (e := fun x => A x t - B x t) hiB ((integrable_tilted_iff hiB _).2 (by simpa using hi1'))
      ((integrable_tilted_iff hiB _).2 (by simpa [← Real.exp_add] using hiA))).1
    simp only [add_sub_cancel] at h3
    have h4 : -(κ⁻¹ * ∫ x, |A x t - B x t| * Real.exp (B x t) ∂G) ≤
        ∫ x, (A x t - B x t) ∂(G.tilted fun x => B x t) := by
      rw [integral_tilted]
      have h5 : ∫ x, (Real.exp (B x t) / ∫ x, Real.exp (B x t) ∂G) • (A x t - B x t) ∂G =
          (∫ x, Real.exp (B x t) ∂G)⁻¹ * ∫ x, Real.exp (B x t) * (A x t - B x t) ∂G := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
      rw [h5, neg_le]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.2 hZ)]
      refine mul_le_mul (inv_anti₀ hκ ht) ((abs_integral_le_integral_abs).trans_eq ?_)
        (abs_nonneg _) (inv_pos.2 hκ).le
      exact integral_congr_ae (ae_of_all _ fun x => by simp [abs_mul, mul_comm])
    simp only [Pi.sub_apply]
    linarith
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h1' (inv_pos.2 hκ).le

/-- **The mean free energies of `A` and `B` are close** if the energies are close in mean square.
Only the partition function of `B` has to be bounded below. -/
theorem abs_integral_log_integral_exp_sub_le_of_integral_sq_le (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hκ : 0 < κ) (hd : MemLp (fun p : X × T => A p.1 p.2 - B p.1 p.2) 2 (G.prod γ))
    (hA : MemLp (fun p : X × T => Real.exp (A p.1 p.2)) 2 (G.prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 (G.prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - B p.1 p.2) ^ 2 ∂G.prod γ ≤ ε ^ 2)
    (hAK : ∫ p : X × T, Real.exp (A p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hBκ : ∀ᵐ t ∂γ, κ ≤ ∫ x, Real.exp (B x t) ∂G)
    (hAi : Integrable (fun t => Real.log (∫ x, Real.exp (A x t) ∂G)) γ) :
    |∫ t, Real.log (∫ x, Real.exp (B x t) ∂G) ∂γ - ∫ t, Real.log (∫ x, Real.exp (A x t) ∂G) ∂γ| ≤
      κ⁻¹ * (2 * K * ε) := by
  have hκ' := (inv_pos.2 hκ).le
  refine abs_le.2 ⟨?_, (integral_log_integral_exp_sub_le_of_integral_sq_le hK hε hκ hd hA hB hdε hBK
    hBκ hAi).trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hK hε]) hκ')⟩
  have hBi := integrable_log_integral_exp_of_ae_le hκ (hB.integrable (by norm_num)) hBκ
  have hi := ((hA.integrable (by norm_num)).sub (hB.integrable (by norm_num))).abs
  have h2 : Integrable (fun t => ∫ x, |Real.exp (A x t) - Real.exp (B x t)| ∂G) γ :=
    hi.integral_prod_right
  rw [neg_le, neg_sub, ← integral_sub hAi hBi]
  refine (integral_mono_ae (hAi.sub hBi) (h2.const_mul κ⁻¹) ?_).trans ?_
  · -- `log a - log b ≤ (a - b) / b`
    filter_upwards [hBκ, (hA.integrable (by norm_num)).prod_left_ae,
      (hB.integrable (by norm_num)).prod_left_ae] with t ht hiA hiB
    have hZ : 0 < ∫ x, Real.exp (B x t) ∂G := hκ.trans_le ht
    have hZA : 0 < ∫ x, Real.exp (A x t) ∂G := integral_exp_pos hiA
    have h3 : 0 ≤ ∫ x, |Real.exp (A x t) - Real.exp (B x t)| ∂G :=
      integral_nonneg fun _ => abs_nonneg _
    simp only [Pi.sub_apply]
    calc _ = Real.log ((∫ x, Real.exp (A x t) ∂G) / ∫ x, Real.exp (B x t) ∂G) :=
          (Real.log_div hZA.ne' hZ.ne').symm
      _ ≤ (∫ x, Real.exp (A x t) ∂G) / (∫ x, Real.exp (B x t) ∂G) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hZA hZ)
      _ = (∫ x, Real.exp (B x t) ∂G)⁻¹ * ∫ x, (Real.exp (A x t) - Real.exp (B x t)) ∂G := by
          rw [integral_sub hiA hiB]
          field_simp
      _ ≤ (∫ x, Real.exp (B x t) ∂G)⁻¹ * ∫ x, |Real.exp (A x t) - Real.exp (B x t)| ∂G :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans abs_integral_le_integral_abs)
            (inv_pos.2 hZ).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hκ ht) h3
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_integral_abs_exp_sub_exp_le hK hε hd hA hB hdε hAK
      hBK) hκ'

/-- **The mean replica averages for `A` and `B` are close** if the energies are close in mean
square. Only the partition function of `B` has to be bounded below. -/
theorem abs_integral_integral_pi_tilted_sub_le_of_integral_sq_le {ι : Type*} [Fintype ι]
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hκ : 0 < κ)
    (hd : MemLp (fun p : X × T => A p.1 p.2 - B p.1 p.2) 2 (G.prod γ))
    (hA : MemLp (fun p : X × T => Real.exp (A p.1 p.2)) 2 (G.prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 (G.prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - B p.1 p.2) ^ 2 ∂G.prod γ ≤ ε ^ 2)
    (hAK : ∫ p : X × T, Real.exp (A p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hBκ : ∀ᵐ t ∂γ, κ ≤ ∫ x, Real.exp (B x t) ∂G) {F : (ι → X) → ℝ}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : ι => G)) {C : ℝ} (hC : ∀ σ, |F σ| ≤ C)
    (hAi : Integrable (fun t => ∫ σ, F σ ∂Measure.pi fun _ : ι => G.tilted fun x => A x t) γ)
    (hBi : Integrable (fun t => ∫ σ, F σ ∂Measure.pi fun _ : ι => G.tilted fun x => B x t) γ) :
    |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : ι => G.tilted fun x => A x t) ∂γ -
        ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : ι => G.tilted fun x => B x t) ∂γ| ≤
      C * (Fintype.card ι * (4 * (κ⁻¹ * (K * ε)))) := by
  have hG0 : Nonempty X := G.nonempty_of_neZero
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => hG0.some)
  have hi := ((hA.integrable (by norm_num)).sub (hB.integrable (by norm_num))).abs
  have h2 : Integrable (fun t => ∫ x, |Real.exp (A x t) - Real.exp (B x t)| ∂G) γ :=
    hi.integral_prod_right
  rw [← integral_sub hAi hBi]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hAi.sub hBi).abs
    (h2.const_mul (C * (Fintype.card ι * (2 * κ⁻¹)))) ?_).trans ?_)
  · filter_upwards [hBκ, (hA.integrable (by norm_num)).prod_left_ae,
      (hB.integrable (by norm_num)).prod_left_ae] with t ht hiA hiB
    have hZ : 0 < ∫ x, Real.exp (B x t) ∂G := hκ.trans_le ht
    have h3 := abs_inv_pow_mul_integral_pi_sub_le (ι := ι) hiA hiB (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le) (integral_exp_pos hiA) hZ hF hC
    have e (E : X → ℝ) : ∫ σ, F σ ∂(Measure.pi fun _ : ι => G.tilted E) =
        (∫ x, Real.exp (E x) ∂G)⁻¹ ^ Fintype.card ι *
          ∫ σ, F σ * ∏ i, Real.exp (E (σ i)) ∂(Measure.pi fun _ : ι => G) := by
      rw [integral_pi_tilted_eq_inv_smul, integral_pi_exp_sum]
      simp only [Real.exp_sum, smul_eq_mul, inv_pow, mul_comm (F _)]
    rw [← e, ← e] at h3
    refine h3.trans ?_
    have h4 : 0 ≤ ∫ x, |Real.exp (A x t) - Real.exp (B x t)| ∂G :=
      integral_nonneg fun _ => abs_nonneg _
    have h5 := mul_le_mul_of_nonneg_left (inv_anti₀ hκ ht) h4
    rw [mul_assoc C, mul_assoc (Fintype.card ι : ℝ)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hC0
    rw [div_eq_mul_inv]
    linarith
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_integral_abs_exp_sub_exp_le hK hε hd hA hB hdε hAK
      hBK) (by positivity)).trans_eq (by ring)

end MeasureTheory

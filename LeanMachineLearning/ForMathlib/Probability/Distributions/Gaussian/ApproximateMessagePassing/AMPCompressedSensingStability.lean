/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensing
public import LeanMachineLearning.ForMathlib.Analysis.Normed.PiLpLipschitz
public import LeanMachineLearning.ForMathlib.Probability.Moments.PseudoLipschitzAverage

/-!
# Stability of approximate message passing in compressed sensing

Deterministic bounds on the iteration `csAmp` when the matrix has bounded operator norm: the
iterates stay bounded, and the iterations of two families of denoisers stay close when the
denoisers are close and their derivatives differ only near a set which the effective observation
rarely visits.

## Main results

* `ProbabilityTheory.csAmp_bounds`: the bounds on the matrix and on the data.
* `ProbabilityTheory.exists_forall_norm_csAmp_le`: the iterates are bounded.
* `ProbabilityTheory.norm_csAmp_succ_sub_le`: one step of the comparison.
* `ProbabilityTheory.exists_forall_norm_csAmp_sub_le`: continuity in the data.
* `ProbabilityTheory.abs_average_observation_sub_le`: averages of pseudo-Lipschitz functions.

## References

The bounds are the elementary stability estimates behind the treatment of Lipschitz denoisers in
M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans. Inform.
Theory 57 (2011); these statements are in none of the source texts of this library.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The root mean square size of a vector, at the scale of `n` coordinates. -/
local notation "𝐍[" n ", " v "]" => ‖WithLp.toLp 2 v‖ / √(n : ℝ)

/-- A vector with entries bounded by `c` has norm at most `√card * c`. -/
private theorem norm_le_sqrt_card_mul {α : Type*} [Fintype α] {v : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |v i| ≤ c) : ‖WithLp.toLp 2 v‖ ≤ √(Fintype.card α) * c := by
  refine (PiLp.norm_le_norm_of_forall_norm_le (y := WithLp.toLp 2 fun _ : α => c)
    fun i => ?_).trans_eq ?_
  · simpa [abs_of_nonneg hc] using h i
  · rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_mul, Real.sqrt_sq hc]

/-- A Lipschitz function applied to the coordinates of two vectors, up to a uniform error. -/
private theorem norm_comp_sub_le {α : Type*} [Fintype α] {f g : ℝ → ℝ} {L : ℝ≥0} {e : ℝ}
    (hf : LipschitzWith L f) (he : 0 ≤ e) (hfg : ∀ x, |g x - f x| ≤ e) (r s : α → ℝ) :
    ‖WithLp.toLp 2 ((fun j => f (r j)) - fun j => g (s j))‖ ≤
      L * ‖WithLp.toLp 2 (r - s)‖ + √(Fintype.card α) * e := by
  have h1 : ‖WithLp.toLp 2 ((fun j => f (r j)) - fun j => f (s j))‖ ≤
      L * ‖WithLp.toLp 2 (r - s)‖ := by
    have h := (PiLp.lipschitzWith_toLp_comp (p := 2) (β := fun _ : α => ℝ)
      fun _ => hf).dist_le_mul (WithLp.toLp 2 r) (WithLp.toLp 2 s)
    rwa [dist_eq_norm, dist_eq_norm] at h
  have h2 : ‖WithLp.toLp 2 ((fun j => f (s j)) - fun j => g (s j))‖ ≤ √(Fintype.card α) * e :=
    norm_le_sqrt_card_mul he fun j => by
      rw [Pi.sub_apply, abs_sub_comm]
      exact hfg _
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sub_add_sub_cancel (fun j => f (r j)) (fun j => f (s j)), WithLp.toLp_add]
  exact norm_add_le _ _

/-- The sum of the differences of two derivatives, one of which is piecewise Lipschitz, the other
close to it away from the set `T` of coordinates near a jump. -/
private theorem sum_abs_deriv_sub_le {d f : ℝ → ℝ} {J K B : ℝ≥0} {e ρ : ℝ} {T : Set ℝ}
    (he : 0 ≤ e) (hρ : 0 < ρ)
    (hd : ∀ x y, |d x - d y| ≤ K * |x - y| +
      J * (Set.indicator T 1 y + Set.indicator {z | ρ ≤ |x - z|} 1 y))
    (hg : ∀ x, x ∉ T → |f x - d x| ≤ e) (hfg : ∀ x, |f x - d x| ≤ B) (r s : κ → ℝ) :
    ∑ j, |d (r j) - f (s j)| ≤ Fintype.card κ * e +
      (J + B) * ∑ j, Set.indicator T 1 (s j) +
      J * (‖WithLp.toLp 2 (r - s)‖ ^ 2 / ρ ^ 2) +
      K * (√(Fintype.card κ) * ‖WithLp.toLp 2 (r - s)‖) := by
  have hsum : ‖WithLp.toLp 2 (r - s)‖ ^ 2 / ρ ^ 2 = ∑ j, (r j - s j) ^ 2 / ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_div]
    simp
  have h1 : ∑ j, |r j - s j| ≤ √(Fintype.card κ) * ‖WithLp.toLp 2 (r - s)‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : κ => (1 : ℝ)) fun j => |r j - s j|
    simpa [EuclideanSpace.norm_eq, sq_abs] using h
  have key (j : κ) : |d (r j) - f (s j)| ≤ e + (J + B) * Set.indicator T 1 (s j) +
      J * ((r j - s j) ^ 2 / ρ ^ 2) + K * |r j - s j| := by
    have h2 : Set.indicator {z | ρ ≤ |r j - z|} 1 (s j) ≤ (r j - s j) ^ 2 / ρ ^ 2 := by
      by_cases h : ρ ≤ |r j - s j|
      · rw [Set.indicator_of_mem (s := {z | ρ ≤ |r j - z|}) h, Pi.one_apply,
          one_le_div (pow_pos hρ 2), ← sq_abs (r j - s j)]
        exact pow_le_pow_left₀ hρ.le h 2
      · rw [Set.indicator_of_notMem (s := {z | ρ ≤ |r j - z|}) h]
        positivity
    have h3 : |f (s j) - d (s j)| ≤ e + B * Set.indicator T 1 (s j) := by
      by_cases h : s j ∈ T
      · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
        exact (hfg _).trans (le_add_of_nonneg_left he)
      · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
        exact hg _ h
    have h4 := abs_sub_le (d (r j)) (d (s j)) (f (s j))
    rw [abs_sub_comm (d (s j))] at h4
    have h5 := mul_le_mul_of_nonneg_left h2 J.coe_nonneg
    have h6 := hd (r j) (s j)
    linarith
  refine (sum_le_sum fun j _ => key j).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [hsum]
  gcongr

/-- The effective observation is bounded by the size of the iteration. -/
theorem norm_transpose_mulVec_add_le {A : Matrix ι κ ℝ} {z : ι → ℝ} {x : κ → ℝ} {a W Z n : ℝ}
    (ha : 0 ≤ a)
    (hA : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hz : ‖WithLp.toLp 2 z‖ / √n ≤ W) (hx : ‖WithLp.toLp 2 x‖ / √n ≤ Z) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ z + x)‖ / √n ≤ a * W + Z := by
  rw [WithLp.toLp_add]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right (hA _) (Real.sqrt_nonneg _)).trans ?_) hx
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hz ha

/-- The Onsager coefficient of a derivative bounded by `L` is at most `c L`. -/
private theorem abs_inv_card_mul_sum_le {f : ℝ → ℝ} {c : ℝ} {L : ℝ≥0}
    (hn : 0 < Fintype.card ι) (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι)
    (hf : ∀ x, |f x| ≤ L) (s : κ → ℝ) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ j, f (s j)| ≤ c * L := by
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hn']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hf (s j)).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hdn.trans_eq (mul_comm _ _)) L.coe_nonneg

/-- The square root of the number of unknowns relative to that of the measurements. -/
private theorem sqrt_card_div_le {c : ℝ} (hn : 0 < Fintype.card ι) (hc : 0 ≤ c)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι) :
    √(Fintype.card κ : ℝ) / √(Fintype.card ι : ℝ) ≤ √c := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn)), ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hdn

/-- The size of the next estimate in terms of that of the effective observation. -/
private theorem norm_csAmp_fst_succ_le {A : Matrix ι κ ℝ} {y : ι → ℝ} {η η' : ℕ → ℝ → ℝ}
    {c g₀ b : ℝ} {L : ℝ≥0} {t : ℕ} (hn : 0 < Fintype.card ι) (hc : 0 ≤ c)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι) (hg₀ : 0 ≤ g₀)
    (hη : LipschitzWith L (η t)) (h0 : |η t 0| ≤ g₀)
    (hr : 𝐍[Fintype.card ι, csAmpObservation A y η η' t] ≤ b) :
    𝐍[Fintype.card ι, (csAmp A y η η' (t + 1)).1] ≤ L * b + √c * g₀ := by
  set r := csAmpObservation A y η η' t with hr_def
  have h1 : ‖WithLp.toLp 2 ((csAmp A y η η' (t + 1)).1)‖ ≤
      L * ‖WithLp.toLp 2 r‖ + √(Fintype.card κ) * g₀ := by
    have h2 := norm_comp_sub_le (α := κ) hη (le_refl (0 : ℝ)) (g := η t) (by simp) r 0
    rw [mul_zero, add_zero, sub_zero] at h2
    have h3 : ‖WithLp.toLp 2 (fun _ : κ => η t 0)‖ ≤ √(Fintype.card κ) * g₀ :=
      norm_le_sqrt_card_mul hg₀ fun _ => h0
    have e1 : (csAmp A y η η' (t + 1)).1 =
        ((fun j => η t (r j)) - fun j => η t ((0 : κ → ℝ) j)) + fun _ => η t 0 := by
      rw [csAmp_succ_fst]
      funext j
      simp [hr_def]
    rw [e1, WithLp.toLp_add]
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  refine (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc, mul_div_right_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hr L.coe_nonneg)
    (mul_le_mul_of_nonneg_right (sqrt_card_div_le hn hc hdn) hg₀)

/-- The size of the next residual. -/
private theorem norm_csAmp_snd_succ_le {A : Matrix ι κ ℝ} {y : ι → ℝ} {η η' : ℕ → ℝ → ℝ}
    {a c Y X Z : ℝ} {L : ℝ≥0} {t : ℕ} (hn : 0 < Fintype.card ι) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι)
    (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hy : 𝐍[Fintype.card ι, y] ≤ Y) (hη' : ∀ x, |η' t x| ≤ L)
    (hx : 𝐍[Fintype.card ι, (csAmp A y η η' (t + 1)).1] ≤ X)
    (hz : 𝐍[Fintype.card ι, (csAmp A y η η' t).2] ≤ Z) :
    𝐍[Fintype.card ι, (csAmp A y η η' (t + 1)).2] ≤ Y + a * X + c * L * Z := by
  have hb := abs_inv_card_mul_sum_le hn hdn hη' (csAmpObservation A y η η' t)
  rw [csAmp_succ_snd, WithLp.toLp_add, WithLp.toLp_sub, WithLp.toLp_smul]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) (norm_smul_le _ _))) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div, add_div, mul_div_assoc, Real.norm_eq_abs]
  refine add_le_add (add_le_add hy ?_) (mul_le_mul hb hz (by positivity) (by positivity))
  refine (div_le_div_of_nonneg_right (hA _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx ha

/-- A dominating sequence for the size of the iteration. -/
private theorem norm_csAmp_le {A : Matrix ι κ ℝ} {y : ι → ℝ} {η η' : ℕ → ℝ → ℝ} {a c Y g₀ P : ℝ}
    {L : ℝ≥0} {w : ℕ → ℝ} (hn : 0 < Fintype.card ι)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι) (ha : 0 ≤ a) (hc : 0 ≤ c) (hg₀ : 0 ≤ g₀)
    (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hAt : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hy : 𝐍[Fintype.card ι, y] ≤ Y) (hη : ∀ t, LipschitzWith L (η t))
    (hη' : ∀ t x, |η' t x| ≤ L) (hP : 1 + (a + 1) * (L * (a + 1) + √c * g₀) + c * L ≤ P)
    (hw0 : w 0 = Y) (hw : ∀ t, w (t + 1) = P * (w t + 1)) (t : ℕ) (h0 : ∀ s < t, |η s 0| ≤ g₀) :
    𝐍[Fintype.card ι, (csAmp A y η η' t).1] ≤ w t ∧
      𝐍[Fintype.card ι, (csAmp A y η η' t).2] ≤ w t ∧ Y ≤ w t := by
  have hY : 0 ≤ Y := le_trans (by positivity) hy
  have hL := L.coe_nonneg
  have hP1 : 1 ≤ P := le_trans (by
    have : 0 ≤ (a + 1) * (L * (a + 1) + √c * g₀) + c * L := by positivity
    linarith) hP
  induction t with
  | zero => exact ⟨by simp [csAmp_zero, hw0, hY], by rw [csAmp_zero, hw0]; exact hy, hw0.ge⟩
  | succ t ih =>
    obtain ⟨hx, hz, hYw⟩ := ih fun s hs => h0 s (hs.trans t.lt_succ_self)
    have hW : 0 ≤ w t := hY.trans hYw
    have hrn : 𝐍[Fintype.card ι, csAmpObservation A y η η' t] ≤ (a + 1) * w t := by
      rw [csAmpObservation_def, add_mul, one_mul]
      exact norm_transpose_mulVec_add_le ha hAt hz hx
    have hx' := norm_csAmp_fst_succ_le hn hc hdn hg₀ (hη t) (h0 t t.lt_succ_self) hrn
    have hz' := norm_csAmp_snd_succ_le hn ha hc hdn hA hy (hη' t) hx' hz
    have e1 : 0 ≤ (L : ℝ) * (a + 1) := by positivity
    have e2 : 0 ≤ √c * g₀ := by positivity
    have e3 : 0 ≤ c * (L : ℝ) := by positivity
    have k1 : L * (a + 1) ≤ P := by nlinarith
    have k2 : √c * g₀ ≤ P := by nlinarith
    have k3 : 1 + a * (L * (a + 1)) + c * L ≤ P := by nlinarith
    have k4 : a * (√c * g₀) ≤ P := by nlinarith
    rw [hw t]
    refine ⟨hx'.trans ?_, hz'.trans ?_, hYw.trans ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right k1 hW]
    · nlinarith [mul_le_mul_of_nonneg_right k3 hW]
    · nlinarith [mul_le_mul_of_nonneg_right hP1 hW]

/-- A bound on the operator norm of a real matrix bounds the matrix and its transpose on
vectors. -/
theorem norm_mulVec_le_of_l2_opNorm_le [DecidableEq κ] {A : Matrix ι κ ℝ} {a : ℝ}
    (hA : ‖A‖ ≤ a) :
    (∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) ∧
      ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖ := by
  classical
  refine ⟨fun v => (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)).trans (by gcongr), fun v => ?_⟩
  refine (Matrix.l2_opNorm_mulVec Aᵀ (WithLp.toLp 2 v)).trans ?_
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  gcongr

/-- The bounds on the matrix and on the data used in the comparison. -/
theorem csAmp_bounds {A : Matrix ι κ ℝ} [DecidableEq κ] {w : ι → ℝ} {x : κ → ℝ}
    {a c R : ℝ} (hn : 0 < Fintype.card ι) (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hA : ‖A‖ ≤ a) (hw : ∀ i, |w i| ≤ R) (hx : ∀ j, |x j| ≤ R) :
    (∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) ∧
      (∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) ∧
      𝐍[Fintype.card ι, A *ᵥ x + w] ≤ a * (√c * R) + R := by
  classical
  set n := Fintype.card ι with hn_def
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  obtain ⟨h1, h2⟩ := norm_mulVec_le_of_l2_opNorm_le hA
  have hx' : 𝐍[n, x] ≤ √c * R := by
    rw [div_le_iff₀ hsn]
    refine (norm_le_sqrt_card_mul hR hx).trans ?_
    rw [mul_right_comm, ← Real.sqrt_mul hc]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdn) hR
  have hw' : 𝐍[n, w] ≤ R := by
    rw [div_le_iff₀ hsn, mul_comm]
    exact norm_le_sqrt_card_mul hR hw
  refine ⟨h1, h2, ?_⟩
  rw [WithLp.toLp_add]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) hsn.le).trans ?_
  rw [add_div]
  refine add_le_add ?_ hw'
  refine (div_le_div_of_nonneg_right (h1 x) hsn.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx' ha

/-- **The iteration stays bounded**, uniformly in the dimensions, when the matrix and its transpose
are bounded, the data are bounded in root mean square and the number of unknowns per measurement is
bounded. -/
theorem exists_forall_norm_csAmp_le_of_norm_le {η η' : ℕ → ℝ → ℝ} {L : ℝ≥0}
    (hη : ∀ t, LipschitzWith L (η t)) (hη' : ∀ t x, |η' t x| ≤ L) {a c Y : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hY : 0 ≤ Y) (t : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (y : ι → ℝ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ c * Fintype.card ι →
      (∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) →
      (∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) →
      𝐍[Fintype.card ι, y] ≤ Y →
      𝐍[Fintype.card ι, (csAmp A y η η' t).1] ≤ W ∧
        𝐍[Fintype.card ι, (csAmp A y η η' t).2] ≤ W := by
  set g₀ := ∑ s ∈ range t, |η s 0| with hg₀_def
  have hg₀ : 0 ≤ g₀ := by positivity
  set P := 1 + (a + 1) * (L * (a + 1) + √c * g₀) + c * L with hP
  set w : ℕ → ℝ := fun s => (fun x => P * (x + 1))^[s] Y with hw_def
  have hw (s : ℕ) : w (s + 1) = P * (w s + 1) := Function.iterate_succ_apply' _ _ _
  have hw0 (s : ℕ) : 0 ≤ w s := by
    induction s with
    | zero => exact hY
    | succ s ih => rw [hw]; positivity
  refine ⟨w t, hw0 t, fun ι κ _ _ A y hn hdn h1 h2 hy => ?_⟩
  obtain ⟨hx', hz', -⟩ := norm_csAmp_le (w := w) (η' := η') hn hdn ha hc hg₀ h1 h2 hy hη hη'
    hP.ge rfl hw t fun s hs =>
      single_le_sum (f := fun s => |η s 0|) (fun _ _ => abs_nonneg _) (mem_range.2 hs)
  exact ⟨hx', hz'⟩

/-- **The iteration stays bounded**, uniformly in the dimensions, when the operator norm of the
matrix, the signal, the noise and the number of unknowns per measurement are bounded. -/
theorem exists_forall_norm_csAmp_le {η η' : ℕ → ℝ → ℝ} {L : ℝ≥0}
    (hη : ∀ t, LipschitzWith L (η t)) (hη' : ∀ t x, |η' t x| ≤ L) {a c R : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (t : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ]
      (A : Matrix ι κ ℝ) (w : ι → ℝ) (x : κ → ℝ), 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ c * Fintype.card ι → ‖A‖ ≤ a → (∀ i, |w i| ≤ R) →
      (∀ j, |x j| ≤ R) →
      𝐍[Fintype.card ι, (csAmp A (A *ᵥ x + w) η η' t).1] ≤ W ∧
        𝐍[Fintype.card ι, (csAmp A (A *ᵥ x + w) η η' t).2] ≤ W := by
  obtain ⟨W, hW0, hW⟩ := exists_forall_norm_csAmp_le_of_norm_le hη hη' ha hc
    (show 0 ≤ a * (√c * R) + R by positivity) t
  refine ⟨W, hW0, fun ι κ _ _ _ A v x hn hdn hA hv hx => ?_⟩
  obtain ⟨h1, h2, hy⟩ := csAmp_bounds hn hdn hc hR hA hv hx
  exact hW ι κ A _ hn hdn h1 h2 hy

/-- The difference of the two Onsager coefficients. -/
private theorem abs_onsager_sub_le {d f : ℝ → ℝ} {J K B : ℝ≥0} {a c e τ δ : ℝ} {T : Set ℝ}
    (hn : 0 < Fintype.card ι) (hc : 0 ≤ c) (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι)
    (he : 0 ≤ e) (hτ : 0 < τ)
    (hd : ∀ x y, |d x - d y| ≤ K * |x - y| +
      J * (Set.indicator T 1 y + Set.indicator {z | τ ≤ |x - z|} 1 y))
    (hg : ∀ x, x ∉ T → |f x - d x| ≤ e) (hfg : ∀ x, |f x - d x| ≤ B) {r s : κ → ℝ} {ν : ℝ}
    (hrs : 𝐍[Fintype.card ι, r - s] ≤ (a + 1) * δ)
    (hν : (Fintype.card ι : ℝ)⁻¹ * ∑ j, Set.indicator T 1 (s j) ≤ ν) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ j, d (r j) - (Fintype.card ι : ℝ)⁻¹ * ∑ j, f (s j)| ≤
      c * e + (J + B) * ν + J * ((a + 1) * δ / τ) ^ 2 + K * √c * ((a + 1) * δ) := by
  set n := Fintype.card ι with hn_def
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := sum_abs_deriv_sub_le (κ := κ) he hτ hd hg hfg r s
  have h2 : |(n : ℝ)⁻¹ * ∑ j, d (r j) - (n : ℝ)⁻¹ * ∑ j, f (s j)| ≤
      (n : ℝ)⁻¹ * ∑ j, |d (r j) - f (s j)| := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  have hsq : (n : ℝ)⁻¹ * ‖WithLp.toLp 2 (r - s)‖ ^ 2 = 𝐍[n, r - s] ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn'.le, div_eq_inv_mul]
  have hlin : (n : ℝ)⁻¹ * (√(Fintype.card κ) * ‖WithLp.toLp 2 (r - s)‖) =
      √(Fintype.card κ) / √(n : ℝ) * 𝐍[n, r - s] := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hn'.le, div_eq_inv_mul]
  have hcard : (n : ℝ)⁻¹ * (Fintype.card κ * e) ≤ c * e := by
    rw [inv_mul_le_iff₀ hn', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdn.trans_eq (mul_comm _ _)) he
  have e1 : (n : ℝ)⁻¹ * (Fintype.card κ * e + (J + B) * ∑ j, Set.indicator T 1 (s j) +
      J * (‖WithLp.toLp 2 (r - s)‖ ^ 2 / τ ^ 2) +
      K * (√(Fintype.card κ) * ‖WithLp.toLp 2 (r - s)‖)) =
      (n : ℝ)⁻¹ * (Fintype.card κ * e) +
        (J + B) * ((n : ℝ)⁻¹ * ∑ j, Set.indicator T 1 (s j)) +
        J * ((n : ℝ)⁻¹ * ‖WithLp.toLp 2 (r - s)‖ ^ 2 / τ ^ 2) +
        K * ((n : ℝ)⁻¹ * (√(Fintype.card κ) * ‖WithLp.toLp 2 (r - s)‖)) := by ring
  rw [e1, hsq, hlin, ← div_pow]
  have h3 : 𝐍[n, r - s] / τ ≤ (a + 1) * δ / τ := by gcongr
  have h4 : √(Fintype.card κ) / √(n : ℝ) * 𝐍[n, r - s] ≤ √c * ((a + 1) * δ) :=
    mul_le_mul (sqrt_card_div_le hn hc hdn) hrs (by positivity) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h4 K.coe_nonneg
  rw [← mul_assoc (K : ℝ) √c] at h5
  gcongr

/-- The difference of two residuals. -/
private theorem norm_csAmp_snd_succ_sub_le {A : Matrix ι κ ℝ} {y y' : ι → ℝ}
    {η η' g g' : ℕ → ℝ → ℝ} {a X β γ δ W ε : ℝ} {t : ℕ} (ha : 0 ≤ a)
    (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hx : 𝐍[Fintype.card ι, (csAmp A y η η' (t + 1)).1 - (csAmp A y' g g' (t + 1)).1] ≤ X)
    (hβ : |(Fintype.card ι : ℝ)⁻¹ * ∑ j, η' t (csAmpObservation A y η η' t j) -
      (Fintype.card ι : ℝ)⁻¹ * ∑ j, g' t (csAmpObservation A y' g g' t j)| ≤ β)
    (hγ : |(Fintype.card ι : ℝ)⁻¹ * ∑ j, g' t (csAmpObservation A y' g g' t j)| ≤ γ)
    (hz : 𝐍[Fintype.card ι, (csAmp A y η η' t).2 - (csAmp A y' g g' t).2] ≤ δ)
    (hW : 𝐍[Fintype.card ι, (csAmp A y η η' t).2] ≤ W)
    (hy : 𝐍[Fintype.card ι, y - y'] ≤ ε) :
    𝐍[Fintype.card ι, (csAmp A y η η' (t + 1)).2 - (csAmp A y' g g' (t + 1)).2] ≤
      a * X + β * W + γ * δ + ε := by
  set b := (Fintype.card ι : ℝ)⁻¹ * ∑ j, η' t (csAmpObservation A y η η' t j) with hb
  set bg := (Fintype.card ι : ℝ)⁻¹ * ∑ j, g' t (csAmpObservation A y' g g' t j) with hbg
  have e1 : (csAmp A y η η' (t + 1)).2 - (csAmp A y' g g' (t + 1)).2 =
      -(A *ᵥ ((csAmp A y η η' (t + 1)).1 - (csAmp A y' g g' (t + 1)).1)) +
        (b - bg) • (csAmp A y η η' t).2 +
        bg • ((csAmp A y η η' t).2 - (csAmp A y' g g' t).2) + (y - y') := by
    rw [csAmp_succ_snd, csAmp_succ_snd, ← hb, ← hbg, mulVec_sub]
    module
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans hβ
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans hγ
  rw [e1, WithLp.toLp_add, WithLp.toLp_add, WithLp.toLp_add, WithLp.toLp_neg, WithLp.toLp_smul,
    WithLp.toLp_smul]
  refine (div_le_div_of_nonneg_right (norm_add_le_of_le norm_add₃_le le_rfl)
    (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  refine add_le_add ?_ hy
  rw [norm_neg, norm_smul, norm_smul, add_div, add_div, mul_div_assoc, mul_div_assoc,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine add_le_add (add_le_add ?_ (mul_le_mul hβ hW (by positivity) hβ0))
    (mul_le_mul hγ hz (by positivity) hγ0)
  refine (div_le_div_of_nonneg_right (hA _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx ha

/-- The arithmetic which collects the errors of one step. -/
private theorem step_arithmetic {a c J K B L e δ ν q W X β : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hν : 0 ≤ ν) (hq : 0 ≤ q) (hW : 0 ≤ W) (hX : X ≤ (L * (a + 1) + √c) * (δ + e))
    (hβ : β ≤ c * e + (J + B) * ν + J * (a + 1) ^ 2 * q + K * √c * ((a + 1) * δ)) :
    let C := (a + 1) * (L * (a + 1) + √c) + c * L +
      W * (c + (J + B) + J * (a + 1) ^ 2 + K * √c * (a + 1))
    X ≤ C * (δ + e + ν + q) ∧ a * X + β * W + c * L * δ ≤ C * (δ + e + ν + q) := by
  intro C
  set S := δ + e + ν + q with hS
  have h1 : δ + e ≤ S := by linarith
  have hS0 : 0 ≤ S := by positivity
  have hX' : X ≤ (L * (a + 1) + √c) * S := hX.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hβ' : β ≤ (c + (J + B) + J * (a + 1) ^ 2 + K * √c * (a + 1)) * S := by
    refine hβ.trans ?_
    have t1 : c * e ≤ c * S := mul_le_mul_of_nonneg_left (by linarith) hc
    have t2 : (J + B) * ν ≤ (J + B) * S := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have t3 : J * (a + 1) ^ 2 * q ≤ J * (a + 1) ^ 2 * S :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have t4 : K * √c * ((a + 1) * δ) ≤ K * √c * (a + 1) * S := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have m1 : 0 ≤ (L * (a + 1) + √c) * S := by positivity
  have m2 : 0 ≤ a * ((L * (a + 1) + √c) * S) := by positivity
  have m3 : 0 ≤ (c + (J + B) + J * (a + 1) ^ 2 + K * √c * (a + 1)) * S * W := by positivity
  have m4 : 0 ≤ c * L * S := by positivity
  have hC : C * S = a * ((L * (a + 1) + √c) * S) +
      (c + (J + B) + J * (a + 1) ^ 2 + K * √c * (a + 1)) * S * W + c * L * S +
      (L * (a + 1) + √c) * S := by
    simp only [C]
    ring
  refine ⟨by linarith, ?_⟩
  have t1 := mul_le_mul_of_nonneg_left hX' ha
  have t2 := mul_le_mul_of_nonneg_right hβ' hW
  have t3 : c * L * δ ≤ c * L * S := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- One step of the comparison of two iterations, run on data `y` and `y'`: if they are `δ`-close
at time `t`, they are close at time `t + 1`, up to the approximation error `e`, the mass `ν` of the
coordinates near a jump of `η'`, `(δ / τ)²` and, for the residual, the distance `ε` of the data. -/
theorem norm_csAmp_succ_sub_le {A : Matrix ι κ ℝ} {y y' : ι → ℝ} {η η' g g' : ℕ → ℝ → ℝ}
    {a c W e τ δ ν ε : ℝ} {L J K B : ℝ≥0} {T : Set ℝ} {t : ℕ} (hn : 0 < Fintype.card ι)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hτ : 0 < τ) (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hAt : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hη : LipschitzWith L (η t)) (hg : ∀ x, |g t x - η t x| ≤ e)
    (hd : ∀ x y, |η' t x - η' t y| ≤ K * |x - y| +
      J * (Set.indicator T 1 y + Set.indicator {z | τ ≤ |x - z|} 1 y))
    (hg' : ∀ x, x ∉ T → |g' t x - η' t x| ≤ e) (hB : ∀ x, |g' t x - η' t x| ≤ B)
    (hgL : ∀ x, |g' t x| ≤ L)
    (hx : 𝐍[Fintype.card ι, (csAmp A y η η' t).1 - (csAmp A y' g g' t).1] ≤ δ)
    (hz : 𝐍[Fintype.card ι, (csAmp A y η η' t).2 - (csAmp A y' g g' t).2] ≤ δ)
    (hW : 𝐍[Fintype.card ι, (csAmp A y η η' t).2] ≤ W)
    (hν : (Fintype.card ι : ℝ)⁻¹ * ∑ j, Set.indicator T 1 (csAmpObservation A y' g g' t j) ≤ ν)
    (hy : 𝐍[Fintype.card ι, y - y'] ≤ ε) :
    let C := (a + 1) * (L * (a + 1) + √c) + c * L +
      W * (c + (J + B) + J * (a + 1) ^ 2 + K * √c * (a + 1))
    𝐍[Fintype.card ι, (csAmp A y η η' (t + 1)).1 - (csAmp A y' g g' (t + 1)).1] ≤
        C * (δ + e + ν + (δ / τ) ^ 2) ∧
      𝐍[Fintype.card ι, (csAmp A y η η' (t + 1)).2 - (csAmp A y' g g' (t + 1)).2] ≤
        C * (δ + e + ν + (δ / τ) ^ 2) + ε := by
  intro C
  set n := Fintype.card ι with hn_def
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set r := csAmpObservation A y η η' t with hr
  set s := csAmpObservation A y' g g' t with hs
  have hδ : 0 ≤ δ := le_trans (by positivity) hx
  have hν0 : 0 ≤ ν := le_trans (mul_nonneg (by positivity)
    (sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => by simp) _)) hν
  have hrs : 𝐍[n, r - s] ≤ (a + 1) * δ := by
    have e1 : r - s = Aᵀ *ᵥ ((csAmp A y η η' t).2 - (csAmp A y' g g' t).2) +
        ((csAmp A y η η' t).1 - (csAmp A y' g g' t).1) := by
      rw [hr, hs, csAmpObservation_def, csAmpObservation_def, mulVec_sub]
      abel
    rw [e1, add_mul, one_mul]
    exact norm_transpose_mulVec_add_le ha hAt hz hx
  have hx' : 𝐍[n, (csAmp A y η η' (t + 1)).1 - (csAmp A y' g g' (t + 1)).1] ≤
      (L * (a + 1) + √c) * (δ + e) := by
    have h1 := norm_comp_sub_le (α := κ) hη he hg r s
    rw [csAmp_succ_fst, csAmp_succ_fst, ← hr, ← hs]
    refine (div_le_div_of_nonneg_right h1 hsn.le).trans ?_
    rw [add_div, mul_div_assoc, mul_div_right_comm]
    refine (add_le_add (mul_le_mul_of_nonneg_left hrs L.coe_nonneg)
      (mul_le_mul_of_nonneg_right (sqrt_card_div_le hn hc hdn) he)).trans ?_
    have h2 : 0 ≤ (L : ℝ) * (a + 1) * e := by positivity
    have h3 : 0 ≤ √c * δ := by positivity
    linarith [show (L * (a + 1) + √c) * (δ + e) =
      L * ((a + 1) * δ) + √c * e + (L * (a + 1) * e + √c * δ) by ring]
  have hbb := abs_onsager_sub_le hn hc hdn he hτ hd hg' hB hrs hν
  have hz' := norm_csAmp_snd_succ_sub_le ha hA hx' hbb
    (abs_inv_card_mul_sum_le hn hdn hgL s) hz hW hy
  have h := step_arithmetic (a := a) (c := c) (J := J) (K := K) (B := B) (L := L) (e := e) (δ := δ)
    (ν := ν) (q := (δ / τ) ^ 2) (W := W) ha hc J.coe_nonneg K.coe_nonneg B.coe_nonneg L.coe_nonneg
    he hδ hν0 (sq_nonneg _) (le_trans (by positivity) hW) le_rfl
    (le_of_eq (by rw [mul_div_assoc, mul_pow, mul_assoc (J : ℝ)] :
      c * e + (J + B) * ν + J * ((a + 1) * δ / τ) ^ 2 + K * √c * ((a + 1) * δ) =
        c * e + (J + B) * ν + J * (a + 1) ^ 2 * (δ / τ) ^ 2 + K * √c * ((a + 1) * δ)))
  exact ⟨hx'.trans h.1, hz'.trans (add_le_add_left h.2 ε)⟩

/-- **The iteration depends continuously on the data**, uniformly in the dimensions: for denoisers
with bounded Lipschitz derivatives, data which are close in root mean square give iterates which
are close in root mean square at a given time. -/
theorem exists_forall_norm_csAmp_sub_le {η η' : ℕ → ℝ → ℝ} {L : ℝ≥0} {M : ℕ → ℝ≥0}
    (hη : ∀ t, LipschitzWith L (η t)) (hη' : ∀ t x, |η' t x| ≤ L)
    (hη'' : ∀ t, LipschitzWith (M t) (η' t)) {a c Y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hY : 0 ≤ Y)
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (y y' : ι → ℝ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ c * Fintype.card ι →
      (∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) →
      (∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) →
      𝐍[Fintype.card ι, y] ≤ Y → 𝐍[Fintype.card ι, y - y'] ≤ δ →
      𝐍[Fintype.card ι, (csAmp A y η η' t).1 - (csAmp A y' η η' t).1] ≤ ε ∧
        𝐍[Fintype.card ι, (csAmp A y η η' t).2 - (csAmp A y' η η' t).2] ≤ ε := by
  induction t generalizing ε with
  | zero =>
    refine ⟨ε, hε, fun ι κ _ _ A y y' _ _ _ _ _ hyy => ?_⟩
    simpa [csAmp_zero] using ⟨hε.le, hyy⟩
  | succ t ih =>
    obtain ⟨W, hW0, hW⟩ := exists_forall_norm_csAmp_le_of_norm_le hη hη' ha hc hY t
    set C := (a + 1) * (L * (a + 1) + √c) + c * L +
      W * (c + (0 + 0) + 0 * (a + 1) ^ 2 + M t * √c * (a + 1)) with hC
    have hC0 : 0 ≤ C := by positivity
    set r := min 1 (ε / (4 * (C + 1))) with hr
    have hr0 : 0 < r := lt_min one_pos (by positivity)
    have hCr : C * (r + r ^ 2) ≤ ε / 2 := by
      have h1 : r ^ 2 ≤ r := by nlinarith [min_le_left 1 (ε / (4 * (C + 1)))]
      have h2 : r * (4 * (C + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_left h1 hC0]
    obtain ⟨δ, hδ, h⟩ := ih hr0
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ι κ _ _ A y y' hn hdn hA hAt hy hyy => ?_⟩
    obtain ⟨hx, hz⟩ := h ι κ A y y' hn hdn hA hAt hy (hyy.trans (min_le_left _ _))
    have hstep := norm_csAmp_succ_sub_le (A := A) (y := y) (y' := y') (η := η) (η' := η') (g := η)
      (g' := η') (a := a) (c := c) (W := W) (e := 0) (τ := 1) (δ := r) (ν := 0)
      (ε := min δ (ε / 2)) (L := L) (J := 0) (K := M t) (B := 0) (T := ∅) (t := t) hn hdn ha hc
      le_rfl one_pos hA hAt (hη t) (by simp) (fun u v => by
        simpa [Real.dist_eq] using (hη'' t).dist_le_mul u v) (by simp) (by simp) (hη' t) hx hz
      (hW ι κ A y hn hdn hA hAt hy).2 (by simp) hyy
    simp only [NNReal.coe_zero, add_zero, div_one] at hstep
    have hm := min_le_right δ (ε / 2)
    exact ⟨hstep.1.trans (by linarith), hstep.2.trans (by linarith)⟩

/-- Averages of a pseudo-Lipschitz test function over two effective observations which are close
in mean square are close. -/
theorem abs_average_observation_sub_le {ψ : ℝ × ℝ → ℝ} {Lψ : ℝ≥0}
    (hψ : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    (r s x : κ → ℝ) {n q W δ : ℝ} (hn : 0 < n) (hq : 0 ≤ q)
    (hk : (Fintype.card κ : ℝ)⁻¹ ≤ q ^ 2 / n) (hs : ‖WithLp.toLp 2 s‖ / √n ≤ W)
    (hrs : ‖WithLp.toLp 2 (r - s)‖ / √n ≤ δ) (hqδ : q * δ ≤ 1) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (r j, x j) -
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (s j, x j)| ≤
      Lψ * √(3 * (2 + 4 * (q * W) ^ 2)) * (q * δ) := by
  have hW : 0 ≤ W := le_trans (by positivity) hs
  have hδ : 0 ≤ δ := le_trans (by positivity) hrs
  have hmean (v : κ → ℝ) {b : ℝ} (hv : ‖WithLp.toLp 2 v‖ / √n ≤ b) :
      (Fintype.card κ : ℝ)⁻¹ * ∑ j, ‖fun _ : Unit => v j‖ ^ 2 ≤ (q * b) ^ 2 := by
    have h1 : ∑ j, ‖fun _ : Unit => v j‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, pi_norm_const]
    have h2 : ‖WithLp.toLp 2 v‖ ^ 2 / n ≤ b ^ 2 := by
      have h3 := pow_le_pow_left₀ (by positivity) hv 2
      rwa [div_pow, Real.sq_sqrt hn.le] at h3
    rw [h1, mul_pow]
    refine (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  refine abs_average_sub_le_of_pseudoLipschitz (A := Unit) (ψ := fun p => ψ (p.1 (), p.2))
    (L := Lψ) (fun a b v => ?_) (x := fun j _ => r j) (y := fun j _ => s j) x (sq_nonneg _)
    (mul_nonneg hq hδ) hqδ (hmean s hs) (hmean (r - s) hrs)
  have e1 (c : Unit → ℝ) : ‖c‖ = |c ()| := by
    rw [show c = fun _ => c () from rfl, pi_norm_const, Real.norm_eq_abs]
  rw [e1, e1, e1]
  exact hψ _ _ _

end ProbabilityTheory

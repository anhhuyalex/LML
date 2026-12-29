/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.GriffithsInequalities
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The cost of a seam in a ferromagnetic Ising model

Flip the signs of the couplings `β` on a set `P` of bonds of a finite graph. The ratio of the two
partition functions is at most `exp (-2 N μ² (β - β₁))` when `N` disjoint closed walks through a
vertex `g` cross `P` an odd number of times, and every vertex `v` on them has
`⟨σ_v σ_g⟩ ≥ μ` for the couplings between `β₁` and `β`. With `g` the wired boundary this is the
inequality of Lebowitz and Pfister between the surface tension and the magnetization.

## Main results

* `Ising.sum_exp_seam_div_le_exp`: the bound.

## References

* J. L. Lebowitz, C. E. Pfister, *Surface tension and phase coexistence*, Phys. Rev. Lett. 46
  (1981), 1031-1033.
* J. Ginibre, *General formulation of Griffiths' inequalities*, Comm. Math. Phys. 16 (1970),
  310-328.
-/

public section

open Finset MeasureTheory Real

namespace Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The product of the spins at two vertices. -/
local notation "χ[" a ", " b "]" =>
  (Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) b)

/-- The mean of the product of the spins at `a` and `b`, for the couplings `K` on the bonds with
ends `p`. -/
local notation "⟨" p ", " K "; " a ", " b "⟩" =>
  (∫ σ : V → ℤˣ, ((χ[a, b] σ : ℤ) : ℝ) ∂Measure.tilted Measure.count
    fun σ ↦ ∑ e : E, K e * ((χ[Prod.fst (p e), Prod.snd (p e)] σ : ℤ) : ℝ))

/-- The partition function. -/
local notation "Z[" p ", " K "]" =>
  (∑ σ : V → ℤˣ, exp (∑ e : E, K e * ((χ[Prod.fst (p e), Prod.snd (p e)] σ : ℤ) : ℝ)))

omit [DecidableEq E] in
/-- The derivative of the logarithm of the partition function along a ray of couplings. -/
private lemma hasDerivAt_log_sum_exp (p : E → V × V) (ε : E → ℝ) (t : ℝ) :
    HasDerivAt (fun t ↦ log Z[p, fun e ↦ ε e * t])
      (∑ e, ε e * ⟨p, fun e ↦ ε e * t; (p e).1, (p e).2⟩) t := by
  classical
  have hmean (a b : V) : ⟨p, fun e ↦ ε e * t; a, b⟩ =
      (∑ σ, exp (∑ e, ε e * t * ((χ[(p e).1, (p e).2] σ : ℤ) : ℝ)) * ((χ[a, b] σ : ℤ) : ℝ)) /
        Z[p, fun e ↦ ε e * t] := by
    rw [integral_count_tilted_smul, sum_div]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [smul_eq_mul, div_mul_eq_mul_div]
  have hterm (σ : V → ℤˣ) : HasDerivAt
      (fun t ↦ exp (∑ e, ε e * t * ((χ[(p e).1, (p e).2] σ : ℤ) : ℝ)))
      (exp (∑ e, ε e * t * ((χ[(p e).1, (p e).2] σ : ℤ) : ℝ)) *
        ∑ e, ε e * ((χ[(p e).1, (p e).2] σ : ℤ) : ℝ)) t := by
    refine HasDerivAt.exp (HasDerivAt.fun_sum fun e _ ↦ ?_)
    simpa using ((hasDerivAt_id t).const_mul (ε e)).mul_const _
  refine ((HasDerivAt.fun_sum (u := univ) fun σ _ ↦ hterm σ).log
    (sum_pos (fun σ _ ↦ exp_pos _) univ_nonempty).ne').congr_deriv ?_
  simp only [hmean, mul_div_assoc', ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ sum_congr rfl fun σ _ ↦ by ring

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Telescoping with signs. -/
private lemma abs_sub_prod_mul_le_sum (u ε : ℕ → ℝ) (hε : ∀ k, |ε k| = 1) (L : ℕ) :
    |u L - (∏ k ∈ range L, ε k) * u 0| ≤ ∑ k ∈ range L, |u (k + 1) - ε k * u k| := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, prod_range_succ]
    have h : u (L + 1) - (∏ k ∈ range L, ε k) * ε L * u 0 =
        (u (L + 1) - ε L * u L) + ε L * (u L - (∏ k ∈ range L, ε k) * u 0) := by ring
    rw [h, add_comm (∑ k ∈ range L, _)]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rwa [abs_mul, hε, one_mul]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A closed walk through `g` that crosses the seam an odd number of times. -/
private lemma two_mul_sq_le_sum_walk {m m' : V → ℝ} {g : V} {μ : ℝ} (hμ : 0 < μ)
    (hg : m g = 1) (hg' : m' g = 1) (v : ℕ → V) (ε : ℕ → ℝ) (hε : ∀ k, |ε k| = 1) {L : ℕ}
    (h0 : v 0 = g) (hL : v L = g) (hodd : ∏ k ∈ range L, ε k = -1)
    (hm : ∀ k ≤ L, μ ≤ m (v k)) :
    2 * μ ^ 2 ≤
      ∑ k ∈ range L, |m (v k) * m' (v (k + 1)) - ε k * (m (v (k + 1)) * m' (v k))| := by
  set u : ℕ → ℝ := fun k ↦ m' (v k) / m (v k) with hu
  have h := abs_sub_prod_mul_le_sum u ε hε L
  have h2 : |u L - (∏ k ∈ range L, ε k) * u 0| = 2 := by
    simp only [hu, h0, hL, hg, hg', hodd]
    norm_num
  rw [h2] at h
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg μ)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun k hk ↦ ?_
  have hk := mem_range.1 hk
  have h1 := hm k hk.le
  have h3 := hm (k + 1) hk
  have hp : 0 < m (v k) := hμ.trans_le h1
  have hq : 0 < m (v (k + 1)) := hμ.trans_le h3
  have he : m (v k) * m' (v (k + 1)) - ε k * (m (v (k + 1)) * m' (v k)) =
      (u (k + 1) - ε k * u k) * (m (v k) * m (v (k + 1))) := by
    simp only [hu]
    field_simp
  rw [he, abs_mul, abs_of_pos (mul_pos hp hq), sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 hμ.le hp.le) (abs_nonneg _)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- **Ginibre's inequality for one bond** of the seam or outside it. -/
private lemma abs_cross_le [Finite V] (p : E → V × V) {ε : E → ℝ} (hε : ∀ e, |ε e| = 1) {t : ℝ}
    (ht : 0 ≤ t) (g : V) (e : E) :
    |⟨p, fun _ ↦ t; (p e).1, g⟩ * ⟨p, fun e ↦ ε e * t; (p e).2, g⟩ -
        ε e * (⟨p, fun _ ↦ t; (p e).2, g⟩ * ⟨p, fun e ↦ ε e * t; (p e).1, g⟩)| ≤
      ⟨p, fun _ ↦ t; (p e).1, (p e).2⟩ -
        ε e * ⟨p, fun e ↦ ε e * t; (p e).1, (p e).2⟩ := by
  have hprod : χ[(p e).1, g] * χ[(p e).2, g] = χ[(p e).1, (p e).2] := by
    ext σ : 1
    change σ (p e).1 * σ g * (σ (p e).2 * σ g) = σ (p e).1 * σ (p e).2
    rw [mul_mul_mul_comm, Int.units_mul_self, mul_one]
  have h := abs_integral_tilted_character_cross_le (μ := Measure.count (α := V → ℤˣ))
    (χ := fun e ↦ χ[(p e).1, (p e).2]) (K := fun _ ↦ t) (K' := fun e ↦ ε e * t)
    (α := χ[(p e).1, g]) (β := χ[(p e).2, g]) (.of_discrete) (.of_discrete)
    (fun _ ↦ .of_discrete) (fun e ↦ by rw [abs_mul, hε, one_mul, abs_of_nonneg ht])
    (s := -ε e) (by rw [abs_neg, hε])
  rw [hprod] at h
  simpa only [neg_mul, ← sub_eq_add_neg] using h

/-- The failure of the two systems, with couplings `t` and `ε t`, to agree across the bond `e`. -/
local notation "c[" p ", " ε ", " t ", " g ", " e "]" =>
  |⟨p, fun _ ↦ t; Prod.fst (p e), g⟩ * ⟨p, fun e ↦ ε e * t; Prod.snd (p e), g⟩ -
    ε e * (⟨p, fun _ ↦ t; Prod.snd (p e), g⟩ * ⟨p, fun e ↦ ε e * t; Prod.fst (p e), g⟩)|

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The derivative of the logarithm of the ratio of the partition functions. -/
private lemma sum_sign_mul_sub_le [Finite V] (p : E → V × V) {ε : E → ℝ} (hε : ∀ e, |ε e| = 1)
    {t : ℝ} (ht : 0 ≤ t) (g : V) :
    ∑ e, (ε e * ⟨p, fun e ↦ ε e * t; (p e).1, (p e).2⟩ -
        ⟨p, fun _ ↦ t; (p e).1, (p e).2⟩) ≤
      -∑ e, c[p, ε, t, g, e] := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun e _ ↦ ?_
  have h := abs_cross_le p hε ht g e
  linarith

omit [Fintype V] [DecidableEq V] in
/-- Disjoint closed walks through `g` crossing the seam an odd number of times add up. -/
private lemma two_mul_card_le_sum_cross [Finite V] (p : E → V × V) (g : V) (P : Finset E)
    {I : Type*} [Fintype I] (L : I → ℕ) (v : I → ℕ → V) (b : I → ℕ → E) {ε : E → ℝ}
    (hε : ∀ e, ε e = ite (e ∈ P) (-1) 1) {t μ : ℝ} (hμ : 0 ≤ μ) (hstart : ∀ i, v i 0 = g)
    (hend : ∀ i, v i (L i) = g)
    (hb : ∀ i, ∀ k < L i, s((p (b i k)).1, (p (b i k)).2) = s(v i k, v i (k + 1)))
    (hodd : ∀ i, Odd #{k ∈ range (L i) | b i k ∈ P})
    (hinj : Set.InjOn (fun x : Σ _ : I, ℕ ↦ b x.1 x.2) (univ.sigma fun i ↦ range (L i)))
    (hm : ∀ i, ∀ k ≤ L i, μ ≤ ⟨p, fun _ ↦ t; v i k, g⟩) :
    2 * Fintype.card I * μ ^ 2 ≤ ∑ e, c[p, ε, t, g, e] := by
  classical
  have hε1 (e : E) : |ε e| = 1 := by
    rw [hε]
    split_ifs <;> simp
  set m : V → ℝ := fun a ↦ ⟨p, fun _ ↦ t; a, g⟩ with hmdef
  set m' : V → ℝ := fun a ↦ ⟨p, fun e ↦ ε e * t; a, g⟩ with hm'def
  set c : E → ℝ := fun e ↦ |m (p e).1 * m' (p e).2 - ε e * (m (p e).2 * m' (p e).1)| with hc
  change _ ≤ ∑ e, c e
  have hone (K : E → ℝ) : ⟨p, K; g, g⟩ = 1 := by
    have : IsProbabilityMeasure (Measure.tilted (Measure.count (α := V → ℤˣ))
        fun σ ↦ ∑ e : E, K e * ((χ[(p e).1, (p e).2] σ : ℤ) : ℝ)) :=
      isProbabilityMeasure_tilted .of_finite
    simp
  rcases hμ.eq_or_lt with rfl | hμ
  · simpa using sum_nonneg fun e _ ↦ abs_nonneg _
  have hwalk (i : I) : 2 * μ ^ 2 ≤ ∑ k ∈ range (L i), c (b i k) := by
    refine (two_mul_sq_le_sum_walk (m := m) (m' := m') hμ (hone _) (hone _) (v i)
      (fun k ↦ ε (b i k)) (fun k ↦ hε1 _) (hstart i) (hend i) ?_ (hm i)).trans_eq
      (sum_congr rfl fun k hk ↦ ?_)
    · simp only [hε]
      rw [prod_ite, prod_const, prod_const_one, mul_one, (hodd i).neg_one_pow]
    rcases Sym2.eq_iff.1 (hb i k (mem_range.1 hk)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [hc, h1, h2]
    · have hsq : ε (b i k) * ε (b i k) = 1 := by
        rcases abs_eq (zero_le_one' ℝ) |>.1 (hε1 (b i k)) with h | h <;> rw [h] <;> ring
      have hflip (x y : ℝ) : |x - ε (b i k) * y| = |y - ε (b i k) * x| := by
        have h : x - ε (b i k) * y = -ε (b i k) * (y - ε (b i k) * x) := by
          linear_combination (-x) * hsq
        rw [h, abs_mul, abs_neg, hε1, one_mul]
      simp only [hc, h1, h2]
      exact hflip _ _
  calc (2 : ℝ) * Fintype.card I * μ ^ 2 = ∑ _i : I, 2 * μ ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ i, ∑ k ∈ range (L i), c (b i k) := sum_le_sum fun i _ ↦ hwalk i
    _ = ∑ e ∈ (univ.sigma fun i ↦ range (L i)).image (fun x ↦ b x.1 x.2), c e := by
        rw [sum_image hinj, sum_sigma]
    _ ≤ ∑ e, c e := sum_le_univ_sum_of_nonneg fun e ↦ abs_nonneg _

variable (p : E → V × V) (g : V) (P : Finset E) {I : Type*} [Fintype I] (L : I → ℕ)
  (v : I → ℕ → V) (b : I → ℕ → E)

/-- The seam couplings: `-t` on `P` and `t` elsewhere. -/
local notation "J[" t "]" => fun e ↦ ite (e ∈ P) (-1 : ℝ) 1 * t

/-- **The cost of a seam** (Lebowitz and Pfister 1981). Flip the signs of the couplings `β` on the
bonds `P`. If `N` closed walks through `g`, with distinct bonds, each cross `P` an odd number of
times, and `⟨σ_v σ_g⟩_t ≥ μ` on their vertices for `β₁ ≤ t ≤ β`, then the partition function
drops by a factor at most `exp (-2 N μ² (β - β₁))`. -/
theorem sum_exp_seam_div_le_exp {β₁ β μ : ℝ} (hβ₁ : 0 ≤ β₁) (hββ : β₁ ≤ β) (hμ : 0 ≤ μ)
    (hstart : ∀ i, v i 0 = g) (hend : ∀ i, v i (L i) = g)
    (hb : ∀ i, ∀ k < L i, s((p (b i k)).1, (p (b i k)).2) = s(v i k, v i (k + 1)))
    (hodd : ∀ i, Odd #{k ∈ range (L i) | b i k ∈ P})
    (hinj : Set.InjOn (fun x : Σ _ : I, ℕ ↦ b x.1 x.2) (univ.sigma fun i ↦ range (L i)))
    (hm : ∀ t ∈ Set.Icc β₁ β, ∀ i, ∀ k ≤ L i, μ ≤ ⟨p, fun _ ↦ t; v i k, g⟩) :
    Z[p, J[β]] / Z[p, fun _ ↦ β] ≤ exp (-(2 * Fintype.card I * μ ^ 2 * (β - β₁))) := by
  classical
  have hpos (K : E → ℝ) : 0 < Z[p, K] := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  set F : ℝ → ℝ := fun t ↦ log Z[p, J[t]] - log Z[p, fun _ ↦ t] with hF
  have hder (t : ℝ) : HasDerivAt F (∑ e, (ite (e ∈ P) (-1 : ℝ) 1 *
      ⟨p, J[t]; (p e).1, (p e).2⟩ - ⟨p, fun _ ↦ t; (p e).1, (p e).2⟩)) t := by
    have h := (hasDerivAt_log_sum_exp p (fun e ↦ ite (e ∈ P) (-1) 1) t).sub
      (hasDerivAt_log_sum_exp p (fun _ ↦ 1) t)
    simp only [one_mul] at h
    rwa [← sum_sub_distrib] at h
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun t ↦ (hder t).continuousAt
  have hmono (a c κ : ℝ) (h : ∀ t ∈ Set.Ioo a c, deriv F t + κ ≤ 0) :
      AntitoneOn (fun t ↦ F t + κ * t) (Set.Icc a c) := by
    have hd (t : ℝ) := (hder t).differentiableAt.hasDerivAt.add ((hasDerivAt_id t).const_mul κ)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a c)
      (hcont.add (continuous_const.mul continuous_id)).continuousOn
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [mul_one]
    exact h t (by rwa [interior_Icc] at ht)
  have hε (e : E) : |ite (e ∈ P) (-1 : ℝ) 1| = 1 := by split_ifs <;> simp
  have h0 : F β₁ ≤ 0 := by
    have h := hmono 0 β₁ 0 (fun t ht ↦ by
      rw [add_zero, (hder t).deriv]
      exact (sum_sign_mul_sub_le p hε ht.1.le g).trans
        (neg_nonpos.2 (sum_nonneg fun e _ ↦ abs_nonneg _)))
      (Set.left_mem_Icc.2 hβ₁) (Set.right_mem_Icc.2 hβ₁) hβ₁
    have hF0 : F 0 = 0 := by simp [hF]
    simpa [hF0] using h
  have h1 := hmono β₁ β (2 * Fintype.card I * μ ^ 2) (fun t ht ↦ by
    rw [(hder t).deriv]
    have h := (sum_sign_mul_sub_le p hε (hβ₁.trans ht.1.le) g).trans (neg_le_neg
      (two_mul_card_le_sum_cross p g P L v b (fun _ ↦ rfl) hμ hstart hend hb hodd hinj
        (hm t (Set.Ioo_subset_Icc_self ht))))
    linarith) (Set.left_mem_Icc.2 hββ) (Set.right_mem_Icc.2 hββ) hββ
  rw [← exp_log (div_pos (hpos _) (hpos _)), exp_le_exp, log_div (hpos _).ne' (hpos _).ne']
  change F β ≤ _
  simp only at h1
  linarith

end Ising

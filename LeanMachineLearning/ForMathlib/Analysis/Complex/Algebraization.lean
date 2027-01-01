/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/

module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.AlgebraizationEstimates
public import LeanMachineLearning.ForMathlib.Analysis.Complex.MeromorphicRelation
public import LeanMachineLearning.ForMathlib.Analysis.Complex.LogDerivativeRadius
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.TranscendentalReduction
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# An arithmetic algebraization criterion

A convergent power series with rational coefficients, whose denominators grow at most
exponentially, and which is algebraic over the field `Mer(ℂ)` of meromorphic functions on the plane,
is algebraic over `ℚ(z)`.

This is Proposition E.7 of
Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun, *Differential transcendence and
non-holonomicity of the three-dimensional Ising model*, arXiv:2612.02396.
The proof there goes through the Riemann surface of the relation and its Green functions. The proof
here replaces them by the Schwarz lemma for the product of the branches
and the three-circle theorem.
-/

@[expose] public section

open Filter Metric Set Topology Polynomial TauCeti.RiemannSurface

open scoped PowerSeries

namespace Complex

/-- If the coefficients of `z ↦ P (z, φ z)` vanish below `t`, then `q (z) ^ m * P` vanishes to order
`t` along the graph of `φ`. -/
theorem eventually_norm_le_pow_along_graph {S : Set ℂ} {F : ℂ → ℂ[X]} {x₀ : ℂ × ℂ} {φ h : ℂ → ℂ}
    {c R B₀ V : ℝ} {m t : ℕ} {q : ℂ[X]} {a : ℕ → ℂ} (hc : 0 < c) (hR : 0 < R)
    (hgraph : ∀ z : ℂ, ‖z‖ < 2 * c → z ≠ 0 →
      z ∉ S ∧ (z, φ z) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀)
    (hq : ∀ z ∈ closedBall (0 : ℂ) R, z ∉ S → ‖q.eval z‖ ≤ B₀)
    (hh : DifferentiableOn ℂ h (ball 0 (3 * c / 2)))
    (hsum : ∀ᶠ z in 𝓝 0, HasSum (fun l => a l * z ^ l) (h z)) (ha : ∀ l < t, a l = 0)
    (hV : ∀ z ∈ ball (0 : ℂ) (3 * c / 2), ‖h z‖ ≤ V) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (z, φ z) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀ ∧
      ‖q.eval z ^ m * h z‖ ≤ B₀ ^ m * (V / (3 * c / 2) ^ t) * ‖z‖ ^ t := by
  have hr₁ : (0 : ℝ) < 3 * c / 2 := by positivity
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (lt_min hc (lt_min hr₁ hR))),
    self_mem_nhdsWithin] with z hz hz0
  rw [mem_ball_zero_iff, lt_min_iff, lt_min_iff] at hz
  obtain ⟨hzc, hz1, hzR⟩ := hz
  have hz2 : ‖z‖ < 2 * c := by linarith
  refine ⟨(hgraph z hz2 hz0).2, ?_⟩
  have hhz := norm_le_mul_div_pow_of_hasSum hr₁ hh hsum ha hV (mem_ball_zero_iff.2 hz1)
  have hqz := hq z (mem_closedBall_zero_iff.2 hzR.le) (hgraph z hz2 hz0).1
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans hqz
  rw [norm_mul, norm_pow, mul_assoc]
  gcongr
  refine hhz.trans_eq ?_
  rw [div_pow]
  ring

/-- A point of a circle of radius `ρ ≤ c / 2` about `c > 0` is nonzero, of norm at most
`3 c / 2`. -/
theorem ne_zero_and_norm_le_of_mem_sphere {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ≤ c / 2) {z : ℂ}
    (hz : z ∈ sphere (c : ℂ) ρ) : z ≠ 0 ∧ ‖z‖ ≤ 3 * c / 2 := by
  have hzc : ‖z - c‖ = ρ := by rwa [mem_sphere, dist_eq_norm] at hz
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [zero_sub, norm_neg, hcn] at hzc
    linarith
  · have := norm_sub_norm_le z c
    rw [hzc, hcn] at this
    linarith

/-- **The analytic estimate on the circle.** Let `a` be the Taylor coefficients at `0` of
`z ↦ P (z, φ z)`, where the graph of `φ` lies in one component of the root space, and suppose that
`a l = 0` for `l < t`. If `q (z) ^ m * P` is at most `H` on the root space over the disk of radius
`R`, and smallness of the product over the branches spreads to the graph over the circle of radius
`c` with exponent `κ`, then `P (z, φ z)` is at most `H * R ^ (-t κ) / c ^ (m deg q)` on that
circle. -/
theorem norm_le_on_circle_of_transfer {S : Set ℂ} {F : ℂ → ℂ[X]} {d : ℕ}
    (hF : IsSeparableFamily Sᶜ F d) (hS : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S) (hF0 : ∀ z, F z ≠ 0)
    {x₀ : ℂ × ℂ} {φ : ℂ → ℂ} {r c ρ κ R B₀ H : ℝ} {m t : ℕ} {K : Set ℂ} {q : ℂ[X]}
    (hc : 0 < c) (hcr : 2 * c ≤ r) (hc1 : 2 * c ≤ 1) (hρ : ρ ≤ c / 2)
    (hφ : DifferentiableOn ℂ φ (ball 0 r))
    (hgraph : ∀ z : ℂ, ‖z‖ < 2 * c → z ≠ 0 →
      z ∉ S ∧ (z, φ z) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀)
    (htr : ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g → (∀ p ∈ rootSpace Sᶜ F, p.1 ∈ K → ‖g p‖ ≤ 1) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∀ z ∈ sphere (c : ℂ) ρ, ‖∏ w ∈ componentRoots Sᶜ F x₀ z, g (z, w)‖ ≤ ε) →
          ∀ z ∈ sphere (0 : ℂ) c, ‖g (z, φ z)‖ ≤ ε ^ κ)
    (hR : 1 ≤ R) (hK : K ⊆ ball 0 R) (hH : 0 < H)
    (hq : ∀ z ∈ closedBall (0 : ℂ) R, z ∉ S → ‖q.eval z‖ ≤ B₀)
    (hqlow : ∀ z : ℂ, ‖z‖ = c → c ^ q.natDegree ≤ ‖q.eval z‖)
    {P : ℂ × ℂ → ℂ} (hP : Differentiable ℂ P)
    (hPb : ∀ x ∈ rootSpace Sᶜ F, x.1 ∈ ball 0 R → ‖q.eval x.1 ^ m * P x‖ ≤ H)
    {a : ℕ → ℂ} (hsum : ∀ᶠ z in 𝓝 0, HasSum (fun l => a l * z ^ l) (P (z, φ z)))
    (ha : ∀ l < t, a l = 0) :
    ∀ z ∈ sphere (0 : ℂ) c, ‖P (z, φ z)‖ ≤ H * ((1 / R) ^ t) ^ κ / c ^ (q.natDegree * m) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  set h : ℂ → ℂ := fun z => P (z, φ z) with hh
  have hhd : DifferentiableOn ℂ h (ball 0 r) :=
    hP.comp_differentiableOn (differentiableOn_id.prodMk hφ)
  set r₁ : ℝ := 3 * c / 2 with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁r : closedBall (0 : ℂ) r₁ ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  obtain ⟨V, hV⟩ := (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn
    (hhd.continuousOn.mono hr₁r)
  have hh₁ : DifferentiableOn ℂ h (ball 0 r₁) := hhd.mono (ball_subset_closedBall.trans hr₁r)
  set g : ℂ × ℂ → ℂ := fun x => q.eval x.1 ^ m * P x / (H : ℂ) with hg
  have hgd : Differentiable ℂ g := by
    have hqd : Differentiable ℂ fun x : ℂ × ℂ => q.eval x.1 :=
      (Polynomial.differentiable q).comp differentiable_fst
    simp only [hg]
    fun_prop
  have hnorm (x : ℂ × ℂ) : ‖g x‖ = ‖q.eval x.1 ^ m * P x‖ / H := by
    simp only [hg]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hH.le]
  have hg1 (x : ℂ × ℂ) (hx : x ∈ rootSpace Sᶜ F) (hxR : x.1 ∈ ball 0 R) : ‖g x‖ ≤ 1 := by
    rw [hnorm, div_le_one hH]
    exact hPb x hx hxR
  have h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ w, (z, w) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀ ∧
      ‖g (z, w)‖ ≤ (B₀ ^ m * (V / (3 * c / 2) ^ t) / H) * ‖z‖ ^ t := by
    filter_upwards [eventually_norm_le_pow_along_graph (m := m) hc hR0 hgraph hq hh₁ hsum ha
      (fun w hw => hV w (ball_subset_closedBall hw))] with z hz
    refine ⟨φ z, hz.1, ?_⟩
    rw [hnorm, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hz.2 hH.le
  set ε : ℝ := (1 / R) ^ t with hε
  have hε0 : 0 < ε := pow_pos (one_div_pos.2 hR0) _
  have hε1 : ε ≤ 1 := pow_le_one₀ (one_div_pos.2 hR0).le ((div_le_one hR0).2 hR)
  have hsmall := htr g hgd (fun x hx hxK => hg1 x hx (hK hxK)) ε hε0 hε1 (fun z hz => by
    obtain ⟨hz0, hzn⟩ := ne_zero_and_norm_le_of_mem_sphere hc hρ hz
    have hz2 : ‖z‖ < 2 * c := by linarith
    refine (hF.norm_prod_componentRoots_le hS hF0 x₀ hgd hR0 hg1 h0
      (mem_ball_zero_iff.2 (by linarith)) (hgraph z hz2 hz0).1).trans
      (pow_le_pow_left₀ (by positivity) ?_ _)
    exact div_le_div_of_nonneg_right (by linarith) hR0.le)
  intro z hz
  have h1 := hsmall z hz
  rw [hnorm, div_le_iff₀ hH, norm_mul, norm_pow] at h1
  rw [le_div_iff₀ (by positivity), mul_comm, mul_comm H]
  refine le_trans ?_ h1
  change _ ≤ ‖q.eval z‖ ^ m * ‖h z‖
  rw [pow_mul]
  gcongr
  exact hqlow z (mem_sphere_zero_iff_norm.1 hz)

/-- Cauchy's estimate for the `t`-th Taylor coefficient of a holomorphic function from its bound
on a circle. -/
theorem norm_coeff_le_of_forall_mem_sphere {h : ℂ → ℂ} {a : ℕ → ℂ} {r c A : ℝ} {t : ℕ}
    (hc : 0 < c) (hcr : c < r) (hh : DifferentiableOn ℂ h (ball 0 r))
    (hsum : ∀ᶠ z in 𝓝 0, HasSum (fun l => a l * z ^ l) (h z))
    (hA : ∀ z ∈ sphere (0 : ℂ) c, ‖h z‖ ≤ A) : ‖a t‖ ≤ A / c ^ t := by
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t hc
    (hh.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hcr))).diffContOnCl hA
  rw [Complex.iteratedDeriv_eq_factorial_mul_of_hasSum hsum, norm_mul, Complex.norm_natCast,
    mul_div_assoc] at hC
  exact le_of_mul_le_mul_left hC (by exact_mod_cast t.factorial_pos)

end Complex

namespace PowerSeries

/-- Comparison of the lower and upper bounds for the leading coefficient. -/
theorem pow_mul_pow_le_of_bounds {c R κ D δ H A : ℝ} {m t e : ℕ} (hc : 0 < c) (hR : 0 < R)
    (hD : 0 < D) (hδ : 0 ≤ δ) (hδD : δ ≤ D ^ (t + 1)) (hlow : 1 ≤ δ ^ m * A)
    (hA : A ≤ H * ((1 / R) ^ t) ^ κ / (c ^ (e * m) * c ^ t)) :
    (R ^ κ * c) ^ t * c ^ (e * m) ≤ D ^ (m * (t + 1)) * H := by
  have hεκ : ((1 / R) ^ t) ^ κ = 1 / (R ^ κ) ^ t := by
    rw [one_div_pow, one_div, Real.inv_rpow (pow_nonneg hR.le _), one_div,
      Real.rpow_pow_comm hR.le]
  have hδm : δ ^ m ≤ D ^ (m * (t + 1)) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ hδ hδD m
  rw [hεκ] at hA
  have hA0 : 0 ≤ A :=
    (pos_of_mul_pos_right (one_pos.trans_le hlow) (pow_nonneg hδ _)).le
  have hfin := hlow.trans (mul_le_mul hδm hA hA0 (by positivity))
  have hpos : 0 < (R ^ κ) ^ t * (c ^ (e * m) * c ^ t) :=
    mul_pos (pow_pos (Real.rpow_pos_of_pos hR _) _) (mul_pos (pow_pos hc _) (pow_pos hc _))
  have he : D ^ (m * (t + 1)) * (H * (1 / (R ^ κ) ^ t) / (c ^ (e * m) * c ^ t))
      = D ^ (m * (t + 1)) * H / ((R ^ κ) ^ t * (c ^ (e * m) * c ^ t)) := by
    ring
  rw [he, one_le_div hpos] at hfin
  rw [mul_pow, mul_assoc, mul_comm (c ^ t)]
  exact hfin

/-- The leading coefficient of the auxiliary series is not too small. -/
theorem one_le_pow_mul_norm_coeff_sum {f : ℚ⟦X⟧} {δ N m n t : ℕ} (hδ : 0 < δ)
    (hint : ∀ l ≤ N, ∃ k : ℤ, (δ : ℚ) * coeff l f = k) (ht : t ≤ N)
    (c : Fin (n + 1) × Fin (m + 1) → ℤ)
    (h : coeff t (∑ p : Fin (n + 1) × Fin (m + 1),
      C (c p : ℚ) * (X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ))) ≠ 0) :
    1 ≤ (δ : ℝ) ^ m * ‖((coeff t (∑ p : Fin (n + 1) × Fin (m + 1),
      C (c p : ℚ) * (X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ))) : ℚ) : ℂ)‖ := by
  have hk (p : Fin (n + 1) × Fin (m + 1)) : ∃ k : ℤ,
      (δ : ℚ) ^ m * coeff t (X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)) = k :=
    exists_intCast_eq_pow_mul_coeff_X_pow_mul hint (Nat.lt_succ_iff.1 p.2.isLt) p.1 t ht
  choose k hk using hk
  have := one_le_mul_norm_of_intCast_eq h (pow_pos hδ m)
    ⟨∑ p, c p * k p, by
      rw [map_sum, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_C_mul, Int.cast_mul, ← hk, Nat.cast_pow]
      ring⟩
  exact_mod_cast this

/-- The Taylor series of the auxiliary polynomial evaluated along the germ of `f`. -/
theorem eventually_hasSum_auxiliary {f : ℚ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hf : Summable fun n => ‖((coeff n f : ℚ) : ℂ)‖ * r ^ n) {m n : ℕ}
    (c : Fin (n + 1) × Fin (m + 1) → ℤ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun l => ((coeff l (∑ p : Fin (n + 1) × Fin (m + 1),
      C (c p : ℚ) * (X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ))) : ℚ) : ℂ) * z ^ l)
      (∑ p : Fin (n + 1) × Fin (m + 1),
        (c p : ℂ) * (z ^ (p.1 : ℕ) * sumComplex f z ^ (p.2 : ℕ))) := by
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  have := hasSum_sum_mul_sumComplex_pow hf (fun p => (c p : ℚ)) (fun p => (p.1 : ℕ))
    (fun p => (p.2 : ℕ)) (mem_ball_zero_iff.1 hz).le
  simpa only [Rat.cast_intCast] using this

/-- For a transcendental series whose germ satisfies the hypotheses of the transfer of smallness,
the auxiliary polynomials of all degrees `n` force `4 ^ n` to grow at most like `n ^ 4`. -/
theorem four_pow_le_of_transfer {f : ℚ⟦X⟧} (htrans : Transcendental ℚ[X] f) {S : Set ℂ}
    {F : ℂ → ℂ[X]} {d : ℕ} (hF : IsSeparableFamily Sᶜ F d) (hS : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S)
    (hF0 : ∀ z, F z ≠ 0) {x₀ : ℂ × ℂ} {r c ρ κ R B B₀ ρ₀ : ℝ} {D m : ℕ} {K : Set ℂ} {q : ℂ[X]}
    (hm0 : 0 < m)
    (hc : 0 < c) (hcr : 2 * c ≤ r) (hc1 : 2 * c ≤ 1) (hρ : ρ ≤ c / 2)
    (hf : Summable fun n => ‖((coeff n f : ℚ) : ℂ)‖ * r ^ n)
    (hgraph : ∀ z : ℂ, ‖z‖ < 2 * c → z ≠ 0 →
      z ∉ S ∧ (z, sumComplex f z) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀)
    (htr : ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g → (∀ p ∈ rootSpace Sᶜ F, p.1 ∈ K → ‖g p‖ ≤ 1) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∀ z ∈ sphere (c : ℂ) ρ, ‖∏ w ∈ componentRoots Sᶜ F x₀ z, g (z, w)‖ ≤ ε) →
          ∀ z ∈ sphere (0 : ℂ) c, ‖g (z, sumComplex f z)‖ ≤ ε ^ κ)
    (hR : 1 ≤ R) (hK : K ⊆ ball 0 R) (hB₀ : 1 ≤ B₀)
    (hq : ∀ z ∈ closedBall (0 : ℂ) R, z ∉ S → ‖q.eval z‖ ≤ B₀ ∧
      ∀ w, (F z).IsRoot w → ‖q.eval z * w‖ ≤ B₀)
    (hqlow : ∀ z : ℂ, ‖z‖ = c → c ^ q.natDegree ≤ ‖q.eval z‖)
    (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hB1 : 1 ≤ B)
    (hB : ∀ N, ∑ n ∈ Finset.range N, ‖((coeff n f : ℚ) : ℂ)‖ * ρ₀ ^ n ≤ B)
    (hD : 0 < D) (den : ℕ → ℕ) (hden : ∀ N, 0 < den N ∧ den N ≤ D ^ (N + 1))
    (hint : ∀ N, ∀ n ≤ N, ∃ k : ℤ, (den N : ℚ) * coeff n f = k)
    (hY : (D : ℝ) ^ m ≤ R ^ κ * c) (hX1 : 1 ≤ R ^ κ * c * ρ₀ / (D : ℝ) ^ (2 * m))
    (hX : 4 * R ^ 2 ≤ (R ^ κ * c * ρ₀ / (D : ℝ) ^ (2 * m)) ^ (m + 1)) (n : ℕ) :
    (4 : ℝ) ^ n ≤ ((D : ℝ) ^ (2 * m) / c ^ (q.natDegree * m) * (m + 1) ^ 2 * B ^ m * B₀ ^ m) ^ 2
      * (n + 1) ^ 4 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  set T : ℕ := (m + 1) * (n + 1) / 2 with hT
  have hT0 : 0 < T := Nat.div_pos (Nat.mul_le_mul (by lia : 2 ≤ m + 1) (by lia : 1 ≤ n + 1)) two_pos
  have hTn : (m + 1) * n ≤ 2 * T := by rw [hT, Nat.mul_succ]; lia
  obtain ⟨cf, hcf0, hcfb, hcfz⟩ := exists_intVec_coeff_sum_eq_zero hρ₀ hρ₀1 hB1 hB m n T (den T)
    (hden T).1 (hint T) hT0 (by lia)
  set G : ℚ⟦X⟧ := ∑ p : Fin (n + 1) × Fin (m + 1),
    C (cf p : ℚ) * (X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)) with hG
  have hG0 : G ≠ 0 := sum_intCast_mul_ne_zero_of_transcendental htrans hcf0
  classical
  have hex : ∃ t, coeff t G ≠ 0 := exists_coeff_ne_zero_iff_ne_zero.2 hG0
  set t := Nat.find hex with ht
  have htG : coeff t G ≠ 0 := Nat.find_spec hex
  have hTt : T ≤ t := le_of_not_gt fun h => htG (hcfz t h)
  set Λ : ℝ := (den T : ℝ) ^ m * B ^ m / ρ₀ ^ T with hΛ
  set M : ℕ := (m + 1) * (n + 1) with hM
  set H : ℝ := (M : ℝ) * ((M : ℝ) * Λ * R ^ n * B₀ ^ m) with hH
  have hH0 : 0 < H := by
    have : 0 < M := Nat.mul_pos m.succ_pos n.succ_pos
    have : (0 : ℝ) < den T := by exact_mod_cast (hden T).1
    have : 0 < B := one_pos.trans_le hB1
    have : 0 < B₀ := one_pos.trans_le hB₀
    positivity
  set P : ℂ × ℂ → ℂ := fun x => ∑ p : Fin (n + 1) × Fin (m + 1),
    (cf p : ℂ) * (x.1 ^ (p.1 : ℕ) * x.2 ^ (p.2 : ℕ)) with hP
  have hsum : ∀ᶠ z in 𝓝 0,
      HasSum (fun l => ((coeff l G : ℚ) : ℂ) * z ^ l) (P (z, sumComplex f z)) :=
    eventually_hasSum_auxiliary (by linarith) hf cf
  have hPd : Differentiable ℂ P := by simp only [hP]; fun_prop
  have hcirc := Complex.norm_le_on_circle_of_transfer (m := m) (t := t) (H := H) (B₀ := B₀) (P := P)
    (a := fun l => ((coeff l G : ℚ) : ℂ)) hF hS hF0 hc hcr hc1 hρ
    (differentiableOn_sumComplex hf) hgraph htr hR hK hH0 (fun z hz hzS => (hq z hz hzS).1) hqlow
    hPd
    (fun x hx hxR => by
      have hxq := hq x.1 (ball_subset_closedBall hxR) hx.1
      exact norm_pow_mul_sum_le hcfb hR hB₀ (mem_ball_zero_iff.1 hxR).le hxq.1 (hxq.2 x.2 hx.2))
    hsum (fun l hl => by rw [not_not.1 (Nat.find_min hex hl), Rat.cast_zero])
  have ha : ‖((coeff t G : ℚ) : ℂ)‖
      ≤ H * ((1 / R) ^ t) ^ κ / (c ^ (q.natDegree * m) * c ^ t) := by
    rw [← div_div]
    exact Complex.norm_coeff_le_of_forall_mem_sphere (h := fun z => P (z, sumComplex f z))
      (a := fun l => ((coeff l G : ℚ) : ℂ)) hc (by linarith)
      (hPd.comp_differentiableOn
        (differentiableOn_id.prodMk (differentiableOn_sumComplex hf))) hsum hcirc
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hlow := one_le_pow_mul_norm_coeff_sum (hden t).1 (hint t) le_rfl cf htG
  refine four_pow_le_of_leading_bounds (Z := R ^ κ) (c := c) (ρ := ρ₀) (R := R) (δ := den T)
    (t := t) (T := T) hc hρ₀ hB1 hB₀ hR hD (hden T).2 hTt hTn hY hX1 hX ?_
  exact pow_mul_pow_le_of_bounds hc hR0 hD' (Nat.cast_nonneg _)
    (by exact_mod_cast (hden t).2) hlow ha

/-- A property which holds on a punctured neighborhood of `0` holds on a punctured disk of radius
`2 c`, which may be taken inside the disk of radius `min r 1`. -/
theorem exists_punctured_disk {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z) {r : ℝ}
    (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ 2 * c ≤ r ∧ 2 * c ≤ 1 ∧ ∀ z : ℂ, ‖z‖ < 2 * c → z ≠ 0 → p z := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hp
  have h2 : 2 * (min ε (min r 1) / 2) = min ε (min r 1) := mul_div_cancel₀ _ two_ne_zero
  refine ⟨min ε (min r 1) / 2, half_pos (lt_min hε (lt_min hr one_pos)),
    h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    h2.trans_le ((min_le_right _ _).trans (min_le_right _ _)), fun z hz hz0 => hsub ⟨?_, hz0⟩⟩
  rw [mem_ball_zero_iff]
  exact hz.trans_le (h2.trans_le (min_le_left _ _))

/-- For a root `φ` on a punctured disk, smallness of the product over the branches about the point
`c` spreads to the graph of `φ` over the circle of radius `c`. -/
theorem _root_.Polynomial.IsSeparableFamily.exists_transfer_to_circle {S : Set ℂ} {F : ℂ → ℂ[X]}
    {d : ℕ} (hF : IsSeparableFamily Sᶜ F d) {φ : ℂ → ℂ} {r c : ℝ} (hc : 0 < c) (hcr : 2 * c ≤ r)
    (hφ : DifferentiableOn ℂ φ (ball 0 r))
    (hpunct : ∀ z : ℂ, ‖z‖ < 2 * c → z ≠ 0 → z ∉ S ∧ (F z).IsRoot (φ z)) :
    ∃ x₀ : ℂ × ℂ, (∀ z : ℂ, ‖z‖ < 2 * c → z ≠ 0 →
        z ∉ S ∧ (z, φ z) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀) ∧
      ∃ ρ ≤ c / 2, ∃ K : Set ℂ, IsCompact K ∧ ∃ κ : ℝ, 0 < κ ∧
        ∀ g : ℂ × ℂ → ℂ, Differentiable ℂ g →
          (∀ p ∈ rootSpace Sᶜ F, p.1 ∈ K → ‖g p‖ ≤ 1) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            (∀ z ∈ sphere (c : ℂ) ρ, ‖∏ w ∈ componentRoots Sᶜ F x₀ z, g (z, w)‖ ≤ ε) →
              ∀ z ∈ sphere (0 : ℂ) c, ‖g (z, φ z)‖ ≤ ε ^ κ := by
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set x₀ : ℂ × ℂ := ((c : ℂ), φ c) with hx₀
  have hgraph (z : ℂ) (hz : ‖z‖ < 2 * c) (hz0 : z ≠ 0) :
      z ∉ S ∧ (z, φ z) ∈ connectedComponentIn (rootSpace Sᶜ F) x₀ :=
    ⟨(hpunct z hz hz0).1, mem_connectedComponentIn_rootSpace_graph (Ω := Sᶜ) (F := F)
      (by positivity) (hφ.continuousOn.mono (ball_subset_ball hcr))
      (fun w hw hw0 => ⟨(hpunct w (mem_ball_zero_iff.1 hw) hw0).1,
        (hpunct w (mem_ball_zero_iff.1 hw) hw0).2⟩)
      (mem_ball_zero_iff.2 (by rw [hcn]; linarith)) hc0 (mem_ball_zero_iff.2 hz) hz0⟩
  have hsph (z : ℂ) (hz : z ∈ sphere (0 : ℂ) c) : ‖z‖ < 2 * c ∧ z ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, norm_pos_iff.1 (hz ▸ hc)⟩
  have hLc : IsCompact ((fun z => (z, φ z)) '' sphere (0 : ℂ) c) :=
    (isCompact_sphere _ _).image_of_continuousOn
      (continuousOn_id.prodMk (hφ.continuousOn.mono fun z hz =>
        mem_ball_zero_iff.2 ((hsph z hz).1.trans_le hcr)))
  have hx₀E : x₀ ∈ rootSpace Sᶜ F :=
    connectedComponentIn_subset _ _ (hgraph c (by rw [hcn]; linarith) hc0).2
  obtain ⟨ρ, -, hρc, K, -, hKc, κ, hκ, H⟩ :=
    hF.exists_norm_le_rpow_of_norm_prod_le hx₀E (half_pos hc) hLc (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hgraph z (hsph z hz).1 (hsph z hz).2).2)
  exact ⟨x₀, hgraph, ρ, hρc, K, hKc, κ, hκ, fun g hg hb ε hε hε1 hprod z hz =>
    H g hg hb ε hε hε1 hprod _ ⟨z, hz, rfl⟩⟩

/-- **Arithmetic algebraization** (Li, Li, Qi and Sun, arXiv:2612.02396, Proposition E.7). Let `f`
be a power series with rational coefficients which converges near `0`, whose coefficients up to
degree `N` have a common denominator at most `D ^ (N + 1)`. If the germ of `f` at `0` is algebraic
over the field of meromorphic functions on `ℂ`, then `f` is algebraic over `ℚ[z]`. -/
theorem isAlgebraic_of_meromorphic_relation (f : ℚ⟦X⟧) {r : ℝ} (hr : 0 < r)
    (hf : Summable fun n => ‖((coeff n f : ℚ) : ℂ)‖ * r ^ n) {D : ℕ} (hD : 0 < D)
    (den : ℕ → ℕ) (hden : ∀ N, 0 < den N ∧ den N ≤ D ^ (N + 1))
    (hint : ∀ N, ∀ n ≤ N, ∃ k : ℤ, (den N : ℚ) * coeff n f = k)
    {P : (MeromorphicFunction ℂ)[X]} (hP : P ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ Finset.range (P.natDegree + 1),
      (P.coeff j).finitePart z * sumComplex f z ^ j = 0) :
    IsAlgebraic ℚ[X] f := by
  by_contra htr
  have hφd := differentiableOn_sumComplex hf
  have hφa : AnalyticAt ℂ (sumComplex f) 0 :=
    hφd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨S, F, d, a, hS, -, hSne, hF, hFm, hFd, ham, hac, hco, hroot⟩ :=
    exists_isSeparableFamily_of_relation hφa hP h
  obtain ⟨c, hc, hcr, hc1, hpunct⟩ :=
    exists_punctured_disk (p := fun z => z ∉ S ∧ (F z).IsRoot (sumComplex f z))
      ((hSne 0).and hroot) hr
  obtain ⟨x₀, hgraph, ρ, hρc, K, hKc, κ, hκ, H⟩ :=
    hF.exists_transfer_to_circle hc hcr hφd hpunct
  -- Constants for the coefficient bounds, then the degree in `f`, then the radius.
  set ρ₀ : ℝ := min r (1 / 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min hr (by norm_num)
  set B : ℝ := max 1 (∑' n, ‖((coeff n f : ℚ) : ℂ)‖ * r ^ n) with hBd
  have hB (N : ℕ) : ∑ n ∈ Finset.range N, ‖((coeff n f : ℚ) : ℂ)‖ * ρ₀ ^ n ≤ B := by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_)
      ((hf.sum_le_tsum (Finset.range N) fun n _ => by positivity).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀0.le (min_le_left _ _) n)
      (norm_nonneg _)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / κ)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hκm : 2 < κ * (m + 1) := by
    rw [div_lt_iff₀ hκ] at hm
    nlinarith
  obtain ⟨M, hM⟩ := hKc.isBounded.subset_ball 0
  obtain ⟨R, hR1, hMR, hY, hX1, hX⟩ := Complex.exists_radius_of_pos hκ hc hρ₀0
    (D := (D : ℝ)) (by exact_mod_cast hD) hκm M
  obtain ⟨q, hqm, hqS, B₀, hB₀, hq⟩ :=
    Complex.exists_polynomial_norm_eval_mul_root_le hFm hFd ham hS hSne hac hco R
  have hqlow (z : ℂ) (hz : ‖z‖ = c) : c ^ q.natDegree ≤ ‖q.eval z‖ := by
    refine Complex.pow_natDegree_le_norm_eval hqm hc.le fun b hb => ?_
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [sub_zero, hz]
    have : 2 * c ≤ ‖b‖ := le_of_not_gt fun h => (hpunct b h hb0).1 (hqS b hb)
    have := norm_sub_norm_le b z
    rw [norm_sub_rev] at this
    linarith
  exact Complex.not_forall_four_pow_le _ fun n =>
    four_pow_le_of_transfer htr hF hSne (fun z => (hFm z).ne_zero) hm0 hc hcr hc1 hρc hf hgraph
      H hR1
      (hM.trans (ball_subset_ball hMR)) hB₀ hq hqlow hρ₀0
      ((min_le_right _ _).trans (by norm_num)) (le_max_left _ _) hB hD den hden hint hY hX1 hX n

/-- `g' = g (log g)'` for a series with constant coefficient `1`. -/
theorem derivative_eq_mul_derivative_logOf {g : ℚ⟦X⟧} (hg0 : constantCoeff g = 1) :
    derivative (R := ℚ) g = g * derivative (R := ℚ) (logOf g) := by
  have hsub : HasSubst (g - 1) := .of_constantCoeff_zero' (by rw [map_sub, hg0, map_one, sub_self])
  have h := congrArg (subst (g - 1)) (derivative_log_mul_one_add_X (A := ℚ))
  rw [← coe_substAlgHom hsub, map_mul, map_add, map_one, coe_substAlgHom hsub, subst_X hsub,
    add_sub_cancel] at h
  rw [logOf_eq, derivative_subst (hg := hsub), map_sub, Derivation.map_one_eq_zero, sub_zero,
    ← mul_assoc, mul_comm g, h, one_mul]

/-- **An integer series with a positive radius of convergence whose logarithmic derivative is
that of a convergent series**: every series `G` with `G 0 = 1` is `exp (log G)`, so it converges
as soon as `log G` does. -/
theorem exists_summable_norm_coeff_intCast_of_logOf {G : ℤ⟦X⟧} (hG0 : constantCoeff G = 1)
    {r : ℝ} (hr : 0 < r)
    (hlog : Summable fun n => ‖((coeff n (logOf (G.map (Int.castRingHom ℚ))) : ℚ) : ℂ)‖ * r ^ n) :
    ∃ s > (0 : ℝ), Summable fun n => ‖((coeff n (G.map (Int.castRingHom ℚ)) : ℚ) : ℂ)‖ * s ^ n := by
  set g := G.map (Int.castRingHom ℚ) with hg
  have hg0 : constantCoeff g = 1 := by
    rw [hg, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hG0, map_one]
  have hode := derivative_eq_mul_derivative_logOf hg0
  have hder (p : ℚ⟦X⟧) : derivative (R := ℂ) (p.map (algebraMap ℚ ℂ))
      = (derivative (R := ℚ) p).map (algebraMap ℚ ℂ) := by
    ext n
    simp [coeff_derivative]
  have hC := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hode
  rw [map_mul, ← hder, ← hder] at hC
  have := exists_summable_norm_coeff_of_derivative_eq_mul hC hr
    (by simpa only [coeff_map, eq_ratCast] using hlog)
  simpa only [coeff_map, eq_ratCast] using this

/-- **A transcendental integer series satisfies no meromorphic relation** (the reduction step in
Li–Li–Qi–Sun, Theorem 4.6): if `G ∈ ℤ⟦X⟧` converges near `0` and is transcendental over `ℚ[X]`,
then no nonzero polynomial with meromorphic coefficients vanishes on its germ at `0`. -/
theorem not_meromorphic_relation_of_transcendental_intCast {G : ℤ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hG : Summable fun n => ‖((coeff n (G.map (Int.castRingHom ℚ)) : ℚ) : ℂ)‖ * r ^ n)
    (htr : Transcendental ℚ[X] (G.map (Int.castRingHom ℚ)))
    {P : (MeromorphicFunction ℂ)[X]} (hP : P ≠ 0) :
    ¬∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ Finset.range (P.natDegree + 1),
      (P.coeff j).finitePart z * sumComplex (G.map (Int.castRingHom ℚ)) z ^ j = 0 := fun h =>
  htr <| isAlgebraic_of_meromorphic_relation _ hr hG (D := 1) one_pos (fun _ => 1)
    (fun N => ⟨one_pos, (one_pow (N + 1)).ge⟩)
    (fun _ n _ => ⟨coeff n G, by simp⟩) hP h

end PowerSeries

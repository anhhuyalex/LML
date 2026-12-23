/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothingVariances

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyExpansion

/-!
# The minimax formula for the free energy with one potential for each constraint

If the number of constraints is at most `a N` with `a < 1`, then the mean free energy is, up to
`K / √N`, the value `sup_ρ inf_q` of the replica-symmetric functional. The constant `K` does not
depend on the potentials, so every constraint may have its own threshold.

The proof uses two properties of the functional. On a line of constant `ρ`, the derivative in `q` is
`g(q) / (2 (ρ - q)²)` with a function `g` that has slope at least `1 - a`. On a ray
`√q = c (ρ - q)`, the functional is the sum of a concave function and
`(1 - a) / 2 * log (ρ - q)`. The mean overlaps are almost a critical point, so they are almost a
minimum on their line and almost a maximum on their ray.

## Main declarations

* `SpinGlasses.exists_free_energy_minimax_bounds`

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, Section 3.3.
* W.-K. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Module Set Filter
open scoped RealInnerProductSpace Real Topology

/-- The lower bound of the derivative to the right of a near critical point `q₀`. -/
private theorem neg_le_div_sq_of_le_sub {ρ q₀ x c η y y₀ : ℝ} (hx₀ : q₀ < x) (hx : x < ρ)
    (hg : c * (x - q₀) ≤ y - y₀) (hc : 0 ≤ c) (hη : |y₀| ≤ η) (hη' : η ≤ c * (ρ - q₀) / 2) :
    -(2 * η / (ρ - q₀) ^ 2) ≤ y / (2 * (ρ - x) ^ 2) := by
  have hv₀ : 0 < ρ - q₀ := sub_pos.2 (hx₀.trans hx)
  have hη0 := (abs_nonneg _).trans hη
  have g1 := (abs_le.1 hη).1
  have hv : 0 < ρ - x := sub_pos.2 hx
  rcases le_total ((ρ - q₀) / 2) (ρ - x) with hw | hw
  · have h1 : -η ≤ y := by linarith only [hg, g1, mul_nonneg hc (sub_nonneg.2 hx₀.le)]
    have h2 : (ρ - q₀) ^ 2 ≤ 4 * (ρ - x) ^ 2 := by nlinarith only [hw, hv₀]
    rw [le_div_iff₀ (by positivity), neg_mul, neg_le, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith only [h1, h2, hη0, mul_le_mul_of_nonneg_left h2 hη0,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (ρ - q₀))]
  · have h1 : 0 ≤ y := by
      have := mul_le_mul_of_nonneg_left (by linarith only [hw] : (ρ - q₀) / 2 ≤ x - q₀) hc
      linarith only [this, hg, g1, hη']
    exact (neg_nonpos.2 (by positivity)).trans (by positivity)

/-- **A near critical point on a line is a near minimum.** Let `Φ' = g / (2 (ρ - q)²)` on `(0, ρ)`,
where `g` has slope at least `c`, and let `|g q₀| ≤ η` with a small `η`. Then
`Φ q ≥ Φ q₀ - 2 η |q - q₀| / (ρ - q₀)²` on `[0, ρ)`. -/
theorem sub_mul_abs_sub_le_of_hasDerivAt_div_sq {Φ g : ℝ → ℝ} {ρ q₀ c η : ℝ}
    (hΦ : ContinuousOn Φ (Ico 0 ρ))
    (hd : ∀ q ∈ Ioo 0 ρ, HasDerivAt Φ (g q / (2 * (ρ - q) ^ 2)) q)
    (hg : ∀ q ∈ Ico 0 ρ, ∀ q' ∈ Ico 0 ρ, q ≤ q' → c * (q' - q) ≤ g q' - g q) (hc : 0 ≤ c)
    (hq₀ : q₀ ∈ Ico 0 ρ) (hη : |g q₀| ≤ η) (hη' : η ≤ c * (ρ - q₀) / 2) {q : ℝ}
    (hq : q ∈ Ico 0 ρ) : Φ q₀ - 2 * η / (ρ - q₀) ^ 2 * |q - q₀| ≤ Φ q := by
  have hv₀ : 0 < ρ - q₀ := sub_pos.2 hq₀.2
  have hη0 := (abs_nonneg _).trans hη
  have g2 := (abs_le.1 hη).2
  set L := 2 * η / (ρ - q₀) ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hdl (x : ℝ) : HasDerivAt (fun q => L * q) L x := by simpa using (hasDerivAt_id x).const_mul L
  have hcl : ContinuousOn (fun q => L * q) (Ico 0 ρ) := by fun_prop
  rcases le_total q₀ q with h | h
  · have hs : Ico q₀ ρ ⊆ Ico 0 ρ := Ico_subset_Ico_left hq₀.1
    have hmono : MonotoneOn (fun q => Φ q + L * q) (Ico q₀ ρ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) ((hΦ.add hcl).mono hs)
        (fun x hx => ?_) fun x hx => ?_ <;> rw [interior_Ico] at hx <;>
        have hx' : x ∈ Ioo 0 ρ := ⟨hq₀.1.trans_lt hx.1, hx.2⟩ <;>
        have hD := (hd x hx').add (hdl x)
      · exact hD.differentiableAt.differentiableWithinAt
      · refine le_of_le_of_eq ?_ hD.deriv.symm
        linarith only [neg_le_div_sq_of_le_sub hx.1 hx.2
          (hg q₀ hq₀ x ⟨hx'.1.le, hx.2⟩ hx.1.le) hc hη hη']
    have := hmono ⟨le_rfl, hq₀.2⟩ ⟨h, hq.2⟩ h
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    simp only at this
    linarith only [this]
  · have hs : Icc 0 q₀ ⊆ Ico 0 ρ := fun x hx => ⟨hx.1, hx.2.trans_lt hq₀.2⟩
    have hanti : AntitoneOn (fun q => Φ q - L * q) (Icc 0 q₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((hΦ.sub hcl).mono hs)
        (fun x hx => ?_) fun x hx => ?_ <;> rw [interior_Icc] at hx <;>
        have hx' : x ∈ Ioo 0 ρ := ⟨hx.1, hx.2.trans hq₀.2⟩ <;>
        have hD := (hd x hx').sub (hdl x)
      · exact hD.differentiableAt.differentiableWithinAt
      · refine hD.deriv.trans_le (sub_nonpos.2 ?_)
        have hv : ρ - q₀ ≤ ρ - x := by linarith only [hx.2]
        have hgx := hg x ⟨hx.1.le, hx'.2⟩ q₀ hq₀ hx.2.le
        have h1 : g x ≤ η := by
          linarith only [hgx, g2, mul_nonneg hc (sub_nonneg.2 hx.2.le)]
        refine div_le_div₀ (by positivity) (by linarith only [h1, hη0]) (by positivity) ?_
        have := pow_le_pow_left₀ hv₀.le hv 2
        nlinarith only [this, sq_nonneg (ρ - x)]
    have := hanti ⟨hq.1, h⟩ ⟨hq₀.1, le_rfl⟩ h
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    simp only at this
    linarith only [this]

/-- **A near critical point of a function with a logarithmic part is a near maximum.** Let
`f - b log` be concave on `(0, ∞)` with `b > 0`, and let `f' v₀ = m` with `|m| v₀ ≤ b / 2`. Then
`f ≤ f v₀ + |m| v₀`. -/
theorem ConcaveOn.le_add_abs_mul_of_sub_mul_log {f : ℝ → ℝ} {b m v₀ : ℝ} (hb : 0 < b)
    (hf : ConcaveOn ℝ (Ioi 0) fun v => f v - b * Real.log v) (hv₀ : 0 < v₀)
    (hd : HasDerivAt f m v₀) (hm : |m| * v₀ ≤ b / 2) {v : ℝ} (hv : 0 < v) :
    f v ≤ f v₀ + |m| * v₀ := by
  have h := hf.le_add_mul_sub_of_hasDerivAt hv₀
    (hd.sub ((Real.hasDerivAt_log hv₀.ne').const_mul b)) hv
  set s : ℝ := m * v₀ / b with hs
  have hsb : s * b = m * v₀ := by rw [hs]; field_simp
  have hs2 : |s| ≤ 1 / 2 := by
    rw [hs, abs_div, abs_mul, abs_of_pos hv₀, abs_of_pos hb, div_le_iff₀ hb]
    linarith only [hm]
  obtain ⟨s1, s2⟩ := abs_le.1 hs2
  have hs1 : 0 < 1 - s := by linarith only [s2]
  have l1 := Real.log_le_sub_one_of_pos (mul_pos hs1 (div_pos hv hv₀))
  rw [Real.log_mul hs1.ne' (div_pos hv hv₀).ne', Real.log_div hv.ne' hv₀.ne'] at l1
  have l2 := Real.one_sub_inv_le_log_of_pos hs1
  have l3 : (1 - s)⁻¹ - 1 - s ≤ |s| := by
    rw [show (1 - s)⁻¹ - 1 - s = s ^ 2 / (1 - s) by field_simp; ring, div_le_iff₀ hs1, ← sq_abs]
    nlinarith only [abs_nonneg s, hs2, s2]
  have l4 : Real.log v - Real.log v₀ ≤ (1 - s) * (v / v₀ - 1) + |s| := by
    linarith only [l1, l2, l3]
  have l5 := mul_le_mul_of_nonneg_left l4 hb.le
  have e1 : b * |s| = |m| * v₀ := by
    rw [hs, abs_div, abs_mul, abs_of_pos hv₀, abs_of_pos hb]
    field_simp
  have e2 : b * ((1 - s) * (v / v₀ - 1)) = b * v₀⁻¹ * (v - v₀) - m * (v - v₀) := by
    rw [hs]
    field_simp
  rw [mul_add, e1, e2] at l5
  linarith only [h, l5]

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The derivative of the free energy of one constraint along a curve in the quadrant of the two
variances. -/
theorem IsConstraintPotential.hasDerivAt_log_gaussian_average {D : ℝ} {u : ℝ → ℝ}
    (hu : IsConstraintPotential D u) {q v : ℝ → ℝ} {q' v' t : ℝ} (hq : HasDerivAt q q' t)
    (hv : HasDerivAt v v' t) (hq0 : ∀ᶠ s in 𝓝 t, 0 ≤ q s) (hv0 : ∀ᶠ s in 𝓝 t, 0 ≤ v s) :
    HasDerivAt (fun s => rowFree[u, (q s), (v s)])
      (v' / 2 * rowRBar[u, (q t), (v t)] +
        q' / 2 * (rowRBar[u, (q t), (v t)] - rowR[u, (q t), (v t)])) t := by
  obtain ⟨K, -, hK⟩ := IsConstraintPotential.exists_abs_log_gaussian_average_expansion_le D
  set r := rowR[u, (q t), (v t)]
  set rB := rowRBar[u, (q t), (v t)]
  have hE : HasDerivAt (fun s => rowFree[u, (q s), (v s)] - rowFree[u, (q t), (v t)] -
      ((v s - v t) / 2 * rB + (q s - q t) / 2 * (rB - r))) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [sub_self, zero_div, zero_mul, add_zero, sub_zero, smul_zero]
    have hO : (fun s => |q s - q t| + |v s - v t|) =O[𝓝 t] fun s => s - t :=
      hq.isBigO_sub.norm_left.add hv.isBigO_sub.norm_left
    have ho : (fun s => s - t) =o[𝓝 t] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (continuous_sub_right t).tendsto t
    have h2 : (fun s => (|q s - q t| + |v s - v t|) ^ 2) =o[𝓝 t] fun s => s - t := by
      simpa only [pow_two, mul_one] using hO.mul_isLittleO (hO.trans_isLittleO ho)
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound K ?_) h2
    filter_upwards [hq0, hv0] with s hs hs'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hK u hu _ _ _ _ hq0.self_of_nhds hs hv0.self_of_nhds hs').1
  have hl := (((hv.sub_const (v t)).div_const 2).mul_const rB).add
    (((hq.sub_const (q t)).div_const 2).mul_const (rB - r))
  refine (((hE.add hl).add_const rowFree[u, (q t), (v t)]).congr_deriv
    (zero_add _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  ring

/-- The gradient of the replica-symmetric functional in the variables `q` and `v = ρ - q`, along a
curve. -/
theorem hasDerivAt_shcherbinaTirozzi_rsFunctional {N M : ℕ} {κ h D : ℝ} {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, IsConstraintPotential D (u k)) {ρ q : ℝ → ℝ} {ρ' q' t : ℝ} (hρ : HasDerivAt ρ ρ' t)
    (hq : HasDerivAt q q' t) (hq0 : ∀ᶠ s in 𝓝 t, 0 ≤ q s) (hv0 : q t < ρ t) :
    HasDerivAt (fun s => rsFunctional[N, κ, h, u, (ρ s), (q s)])
      (q' * (1 / (2 * (ρ t - q t)) - κ + (N : ℝ)⁻¹ * ∑ k,
          (rowRBar[u k, (q t), (ρ t - q t)] - rowR[u k, (q t), (ρ t - q t)]) / 2) +
        (ρ' - q') * (1 / (2 * (ρ t - q t)) - q t / (2 * (ρ t - q t) ^ 2) - κ + h ^ 2 / 2 +
          (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, (q t), (ρ t - q t)] / 2)) t := by
  have hv := hρ.sub hq
  have hvt : 0 < ρ t - q t := sub_pos.2 hv0
  have hv1 : ∀ᶠ s in 𝓝 t, 0 ≤ ρ s - q s :=
    (hv.continuousAt.eventually (lt_mem_nhds (by simpa using hvt))).mono fun s hs => hs.le
  have hs := (HasDerivAt.fun_sum fun (k : Fin M) (_ : k ∈ Finset.univ) =>
    (hu k).hasDerivAt_log_gaussian_average hq hv hq0 hv1).const_mul (N : ℝ)⁻¹
  have h1 := hq.div (hv.const_mul 2) (by simpa using hvt.ne')
  have h2 := (hv.log (by simpa using hvt.ne')).div_const 2
  have h3 := hρ.const_mul κ
  have h4 := (hv.const_mul (h ^ 2)).div_const 2
  refine ((((hs.add h1).add h2).sub h3).add h4).congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [mul_add q', mul_add (ρ' - q'), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  have e : ∑ k, (N : ℝ)⁻¹ * ((ρ' - q') / 2 * rowRBar[u k, (q t), (ρ t - q t)] +
      q' / 2 * (rowRBar[u k, (q t), (ρ t - q t)] - rowR[u k, (q t), (ρ t - q t)])) =
      ∑ k, q' * ((N : ℝ)⁻¹ * ((rowRBar[u k, (q t), (ρ t - q t)] -
        rowR[u k, (q t), (ρ t - q t)]) / 2)) +
      ∑ k, (ρ' - q') * ((N : ℝ)⁻¹ * (rowRBar[u k, (q t), (ρ t - q t)] / 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  field_simp
  ring

/-- On a line of constant `ρ`, the function `(ρ - q)² r - q` is nonincreasing in `q`. -/
theorem IsConstraintPotential.antitoneOn_sq_mul_sub {D : ℝ} {u : ℝ → ℝ}
    (hu : IsConstraintPotential D u) (ρ : ℝ) :
    AntitoneOn (fun q => (ρ - q) ^ 2 * rowR[u, q, (ρ - q)] - q) (Ico 0 ρ) := by
  obtain ⟨C, hC1, hC⟩ := IsConstraintPotential.exists_isLogBoundedDerivSeq D
  obtain ⟨f, hf, f0, f1, -⟩ := hC u hu
  simpa only [gaussianAverageRatio_def, f0, f1] using hf.antitoneOn_sq_mul_integral_ratio_one_sq_sub
    hC1 (by simpa only [f0, Real.log_exp] using hu.concaveOn) ρ

/-- On a ray `√q = c v`, the free energy of one constraint plus `log v / 2` is concave in `v`. -/
theorem IsConstraintPotential.concaveOn_ray {D : ℝ} {u : ℝ → ℝ} (hu : IsConstraintPotential D u)
    {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ioi 0) fun v => rowFree[u, (c ^ 2 * v ^ 2), v] + Real.log v / 2 := by
  obtain ⟨C, -, hC⟩ := IsConstraintPotential.exists_isLogBoundedDerivSeq D
  obtain ⟨f, hf, f0, -, -⟩ := hC u hu
  have h := hf.concaveOn_integral_log_ray (by simpa only [f0, Real.log_exp] using hu.concaveOn) c
  simp only [f0] at h
  refine h.congr fun v hv => ?_
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg hc (mem_Ioi.1 hv).le)]

/-- **The functional on a ray** `√q = c v` is the sum of a concave function and
`(1 - a) / 2 * log v`, if the number of constraints is at most `a N`. -/
theorem concaveOn_rsFunctional_ray_sub_log {N M : ℕ} {κ h D a c : ℝ} {u : Fin M → ℝ → ℝ}
    (hN : 0 < N) (hu : ∀ k, IsConstraintPotential D (u k)) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hM : (M : ℝ) ≤ a * N) :
    ConcaveOn ℝ (Ioi 0) fun v =>
      rsFunctional[N, κ, h, u, (c ^ 2 * v ^ 2 + v), (c ^ 2 * v ^ 2)] -
        (1 - a) / 2 * Real.log v := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ConcaveOn ℝ (Ioi 0) fun v =>
      ∑ k, (rowFree[u k, (c ^ 2 * v ^ 2), v] + Real.log v / 2) := by
    refine ConcaveOn.congr (f := ∑ k, fun v => rowFree[u k, (c ^ 2 * v ^ 2), v] + Real.log v / 2)
      ?_ fun v _ => Finset.sum_apply _ _ _
    exact Finset.sum_induction _ (ConcaveOn ℝ (Ioi 0)) (fun _ _ => ConcaveOn.add)
      (concaveOn_const 0 (convex_Ioi 0)) fun k _ => (hu k).concaveOn_ray hc
  have h2 : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have h3 : ConvexOn ℝ (Ioi 0) fun v : ℝ => v ^ 2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).subset (subset_univ _) (convex_Ioi 0)
  have h4 : ConcaveOn ℝ (Ioi 0) fun v : ℝ => (c ^ 2 / 2 - κ + h ^ 2 / 2) * v :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  have ha : 0 ≤ (a - M / N) / 2 := by
    have : (M : ℝ) / N ≤ a := (div_le_iff₀ hN0).2 hM
    linarith only [this]
  refine ((((h1.smul (inv_nonneg.2 hN0.le)).add (h2.smul ha)).sub
    (h3.smul (mul_nonneg hκ (sq_nonneg c)))).add h4).congr fun v hv => ?_
  have hv0 : v ≠ 0 := (mem_Ioi.1 hv).ne'
  simp only [Pi.add_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **The functional on a line of constant `ρ`** is continuous on `[0, ρ)`, and its derivative is
`g / (2 (ρ - q)²)`, where `g` has slope at least `1 - a` if the number of constraints is at most
`a N`. -/
theorem rsFunctional_line {N M : ℕ} {κ h D a ρ : ℝ} {u : Fin M → ℝ → ℝ} (hN : 0 < N)
    (hu : ∀ k, IsConstraintPotential D (u k)) (hM : (M : ℝ) ≤ a * N) {g : ℝ → ℝ}
    (hg : ∀ q, g q = q - (ρ - q) ^ 2 *
      (h ^ 2 + (N : ℝ)⁻¹ * ∑ k, rowR[u k, q, (ρ - q)])) :
    ContinuousOn (fun q => rsFunctional[N, κ, h, u, ρ, q]) (Ico 0 ρ) ∧
      (∀ q ∈ Ioo 0 ρ, HasDerivAt (fun q => rsFunctional[N, κ, h, u, ρ, q])
        (g q / (2 * (ρ - q) ^ 2)) q) ∧
      ∀ q ∈ Ico 0 ρ, ∀ q' ∈ Ico 0 ρ, q ≤ q' → (1 - a) * (q' - q) ≤ g q' - g q := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq q' hq' hqq => ?_⟩
  · have hq2 : √q ^ 2 = q := Real.sq_sqrt hq.1
    have h1 := hasDerivAt_shcherbinaTirozzi_rsFunctional (N := N) (κ := κ) (h := h) hu
      (ρ := fun _ => ρ)
      (q := fun t => t ^ 2) (t := √q) (hasDerivAt_const _ _) ((hasDerivAt_id √q).pow 2)
      (.of_forall fun t => sq_nonneg t) (by rw [hq2]; exact hq.2)
    have h2 := ContinuousAt.comp_continuousWithinAt (f := fun q => √q) (s := Ico 0 ρ) (x := q)
      h1.continuousAt Real.continuous_sqrt.continuousWithinAt
    refine h2.congr (fun x hx => ?_) ?_
    · simp only [Function.comp_apply, Real.sq_sqrt hx.1]
    · simp only [Function.comp_apply, hq2]
  · refine (hasDerivAt_shcherbinaTirozzi_rsFunctional (N := N) (κ := κ) (h := h) hu
      (ρ := fun _ => ρ)
      (q := fun t => t) (hasDerivAt_const _ _) (hasDerivAt_id q)
      ((lt_mem_nhds hq.1).mono fun s hs => hs.le) hq.2).congr_deriv ?_
    have hv : ρ - q ≠ 0 := (sub_pos.2 hq.2).ne'
    rw [hg]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib]
    field_simp
    ring
  · have key (k : Fin M) : (ρ - q') ^ 2 * rowR[u k, q', (ρ - q')] -
        (ρ - q) ^ 2 * rowR[u k, q, (ρ - q)] ≤ q' - q := by
      have := (hu k).antitoneOn_sq_mul_sub ρ hq hq' hqq
      simp only at this
      linarith only [this]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN0.le)
    have h3 : (N : ℝ)⁻¹ * (M * (q' - q)) ≤ a * (q' - q) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hqq)
      rw [inv_mul_le_iff₀ hN0, mul_comm]
      exact hM
    have h4 : (ρ - q') ^ 2 * h ^ 2 ≤ (ρ - q) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.2 hq'.2.le) (by linarith only [hqq]) 2) (sq_nonneg h)
    rw [hg, hg]
    linarith only [h2, h3, h4]

/-- A near critical point of the functional is a near minimum on its line of constant `ρ`. -/
private theorem rsFunctional_le_on_line {N M : ℕ} {κ h D a c Q ε ρ₀ q₀ : ℝ}
    {u : Fin M → ℝ → ℝ} (hN : 0 < N) (hu : ∀ k, IsConstraintPotential D (u k)) (ha : a < 1)
    (hM : (M : ℝ) ≤ a * N) (hc : 0 < c) (p1 : 0 ≤ q₀) (p2 : ρ₀ ≤ Q) (p3 : c ≤ ρ₀ - q₀)
    (p4 : |1 / (2 * (ρ₀ - q₀)) - κ + (N : ℝ)⁻¹ * ∑ k,
      (rowRBar[u k, q₀, (ρ₀ - q₀)] - rowR[u k, q₀, (ρ₀ - q₀)]) / 2| ≤ ε)
    (p5 : |1 / (2 * (ρ₀ - q₀)) - q₀ / (2 * (ρ₀ - q₀) ^ 2) - κ + h ^ 2 / 2 +
      (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, q₀, (ρ₀ - q₀)] / 2| ≤ ε)
    (hs1 : 4 * Q ^ 2 * ε ≤ (1 - a) * c / 2) {q : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ₀) :
    rsFunctional[N, κ, h, u, ρ₀, q₀] ≤
      rsFunctional[N, κ, h, u, ρ₀, q] + 2 * (4 * Q ^ 2 * ε) / c ^ 2 * Q := by
  have hv₀ : 0 < ρ₀ - q₀ := hc.trans_le p3
  have hq₀ρ : q₀ < ρ₀ := sub_pos.1 hv₀
  have hvQ : ρ₀ - q₀ ≤ Q := by linarith only [p1, p2]
  have hQ : 0 ≤ Q := hv₀.le.trans hvQ
  have hb : 0 < 1 - a := sub_pos.2 ha
  have hε : 0 ≤ ε := (abs_nonneg _).trans p4
  let g (q : ℝ) : ℝ := q - (ρ₀ - q) ^ 2 * (h ^ 2 + (N : ℝ)⁻¹ * ∑ k, rowR[u k, q, (ρ₀ - q)])
  obtain ⟨l1, l2, l3⟩ := rsFunctional_line (κ := κ) (g := g) hN hu hM fun _ => rfl
  have hgq : |g q₀| ≤ 4 * Q ^ 2 * ε := by
    set G₁ := 1 / (2 * (ρ₀ - q₀)) - κ + (N : ℝ)⁻¹ * ∑ k,
      (rowRBar[u k, q₀, (ρ₀ - q₀)] - rowR[u k, q₀, (ρ₀ - q₀)]) / 2 with hG₁
    set G₂ := 1 / (2 * (ρ₀ - q₀)) - q₀ / (2 * (ρ₀ - q₀) ^ 2) - κ + h ^ 2 / 2 +
      (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, q₀, (ρ₀ - q₀)] / 2 with hG₂
    have e : g q₀ = 2 * (ρ₀ - q₀) ^ 2 * (G₁ - G₂) := by
      simp only [g, hG₁, hG₂, ← Finset.sum_div, Finset.sum_sub_distrib]
      have := hv₀.ne'
      field_simp
      ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀.le hvQ 2) two_pos.le)
      ((abs_sub _ _).trans (add_le_add p4 p5)) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have key := sub_mul_abs_sub_le_of_hasDerivAt_div_sq l1 l2 l3 hb.le ⟨p1, hq₀ρ⟩ hgq
    (hs1.trans (by
      have := mul_le_mul_of_nonneg_left p3 hb.le
      linarith only [this])) ⟨hq, hqρ⟩
  have hb1 : 2 * (4 * Q ^ 2 * ε) / (ρ₀ - q₀) ^ 2 * |q - q₀| ≤ 2 * (4 * Q ^ 2 * ε) / c ^ 2 * Q :=
    mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hc.le p3 2))
      (abs_le.2 ⟨by linarith only [hq, hq₀ρ, p2], by linarith only [hqρ, p1, p2]⟩)
      (abs_nonneg _) (by positivity)
  linarith only [key, hb1]

/-- A near critical point of the functional is a near maximum on its ray. -/
private theorem exists_rsFunctional_le_on_ray {N M : ℕ} {κ h D a c Q ε ρ₀ q₀ : ℝ}
    {u : Fin M → ℝ → ℝ} (hN : 0 < N) (hu : ∀ k, IsConstraintPotential D (u k)) (ha : a < 1)
    (hM : (M : ℝ) ≤ a * N) (hc : 0 < c) (p1 : 0 ≤ q₀) (p2 : ρ₀ ≤ Q) (p3 : c ≤ ρ₀ - q₀)
    (p4 : |1 / (2 * (ρ₀ - q₀)) - κ + (N : ℝ)⁻¹ * ∑ k,
      (rowRBar[u k, q₀, (ρ₀ - q₀)] - rowR[u k, q₀, (ρ₀ - q₀)]) / 2| ≤ ε)
    (p5 : |1 / (2 * (ρ₀ - q₀)) - q₀ / (2 * (ρ₀ - q₀) ^ 2) - κ + h ^ 2 / 2 +
      (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, q₀, (ρ₀ - q₀)] / 2| ≤ ε)
    (hκ : 0 ≤ κ) (hs2 : (2 * Q / c + 1) * ε * Q ≤ (1 - a) / 2 / 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q, 0 ≤ q ∧ q < ρ ∧ rsFunctional[N, κ, h, u, ρ, q] ≤
      rsFunctional[N, κ, h, u, ρ₀, q₀] + (2 * Q / c + 1) * ε * Q := by
  have hv₀ : 0 < ρ₀ - q₀ := hc.trans_le p3
  have hq₀ρ : q₀ < ρ₀ := sub_pos.1 hv₀
  have hvQ : ρ₀ - q₀ ≤ Q := by linarith only [p1, p2]
  have hQ : 0 ≤ Q := hv₀.le.trans hvQ
  have hb : 0 < 1 - a := sub_pos.2 ha
  have hε : 0 ≤ ε := (abs_nonneg _).trans p4
  let s : ℝ := √q₀ / (ρ₀ - q₀)
  have hs : 0 ≤ s := by positivity
  have hsq : s ^ 2 * (ρ₀ - q₀) ^ 2 = q₀ := by
    simp only [s]
    rw [div_pow, Real.sq_sqrt p1]
    field_simp
  -- the point of the ray with the given `ρ`
  obtain ⟨v, ⟨hv0, hvρ⟩, hv⟩ : ∃ v ∈ Icc 0 ρ, s ^ 2 * v ^ 2 + v = ρ := by
    refine intermediate_value_Icc hρ.le (f := fun v => s ^ 2 * v ^ 2 + v) (by fun_prop)
      ⟨by simpa using hρ.le, ?_⟩
    have : 0 ≤ s ^ 2 * ρ ^ 2 := by positivity
    simpa using this
  have hvp : 0 < v := by
    rcases hv0.eq_or_lt with rfl | h0
    · exact absurd (by simpa using hv) hρ.ne
    · exact h0
  refine ⟨s ^ 2 * v ^ 2, by positivity, by linarith only [hv, hvp], ?_⟩
  have hconc := concaveOn_rsFunctional_ray_sub_log (h := h) hN hu hκ hs hM
  have hq1 : HasDerivAt (fun x : ℝ => s ^ 2 * x ^ 2) (s ^ 2 * (2 * (ρ₀ - q₀))) (ρ₀ - q₀) := by
    simpa using ((hasDerivAt_id (ρ₀ - q₀)).pow 2).const_mul (s ^ 2)
  have hρ1 : HasDerivAt (fun x : ℝ => s ^ 2 * x ^ 2 + x) (s ^ 2 * (2 * (ρ₀ - q₀)) + 1)
      (ρ₀ - q₀) := hq1.add (hasDerivAt_id _)
  have hd := hasDerivAt_shcherbinaTirozzi_rsFunctional (N := N) (κ := κ) (h := h) hu hρ1 hq1
    (.of_forall fun x => mul_nonneg (sq_nonneg s) (sq_nonneg x))
    (lt_add_of_pos_right _ hv₀)
  simp only [hsq, add_sub_cancel, add_sub_cancel_left, one_mul] at hd hconc
  set G₁ := 1 / (2 * (ρ₀ - q₀)) - κ + (N : ℝ)⁻¹ * ∑ k,
    (rowRBar[u k, q₀, (ρ₀ - q₀)] - rowR[u k, q₀, (ρ₀ - q₀)]) / 2
  set G₂ := 1 / (2 * (ρ₀ - q₀)) - q₀ / (2 * (ρ₀ - q₀) ^ 2) - κ + h ^ 2 / 2 +
    (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, q₀, (ρ₀ - q₀)] / 2
  have hs3 : s ^ 2 * (2 * (ρ₀ - q₀)) ≤ 2 * Q / c := by
    rw [show s ^ 2 * (2 * (ρ₀ - q₀)) = 2 * (s ^ 2 * (ρ₀ - q₀) ^ 2) / (ρ₀ - q₀) by field_simp, hsq]
    exact div_le_div₀ (by positivity) (by linarith only [hq₀ρ, p2]) hc p3
  have hm : |s ^ 2 * (2 * (ρ₀ - q₀)) * G₁ + G₂| ≤ (2 * Q / c + 1) * ε := by
    refine (abs_add_le _ _).trans ((add_le_add ?_ p5).trans_eq
      (by ring : 2 * Q / c * (ε) + ε = (2 * Q / c + 1) * ε))
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hs3 p4 (abs_nonneg _) (by positivity)
  have hm2 := mul_le_mul hm hvQ hv₀.le (by positivity : 0 ≤ (2 * Q / c + 1) * ε)
  have key := ConcaveOn.le_add_abs_mul_of_sub_mul_log (by positivity) hconc hv₀ hd
    (hm2.trans hs2) hvp
  simp only [hsq] at key
  rw [show ρ - s ^ 2 * v ^ 2 = v by linarith only [hv], ← hv]
  linarith only [key, hm2]

/-- The size of `N` that is needed for the estimates on the line and on the ray. -/
private theorem div_le_and_div_mul_le_of_add_le {E m b c s : ℝ} (hE : 0 ≤ E) (hm : 0 ≤ m)
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (h : 2 * E / (b * c) + 4 * m / b ≤ s) :
    E / s ≤ b * c / 2 ∧ m / s ≤ b / 2 / 2 := by
  have h1 := (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * m / b)).trans h
  have h2 := (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * E / (b * c))).trans h
  rw [div_le_iff₀ (by positivity)] at h1 h2
  rw [div_le_iff₀ hs, div_le_iff₀ hs]
  constructor
  · linarith only [h1]
  · linarith only [h2]

/-- **The minimax formula for the free energy with one potential for each constraint.** Let the
number of constraints be at most `a N` with `a < 1`, and let `F` be the mean free energy without the
constant `log (2 π e) / 2`. Up to `K / √N`,
* there is `ρ ∈ (0, Q]` such that `F` is at most the functional at `(ρ, q)` for every `q ∈ [0, ρ)`;
* for every `ρ > 0` there is `q ∈ [0, ρ)` such that the functional at `(ρ, q)` is at most `F`.

So `F` is `sup_ρ inf_q` of the functional, up to `K / √N`. The constants do not depend on the
potentials. -/
theorem exists_free_energy_minimax_bounds (κ₀ κ₁ h₀ D a : ℝ) (hκ₀ : 0 < κ₀) (ha : a < 1) :
    ∃ (K Q : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 ≤ Q ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ a * N →
      (∀ j, IsConstraintPotential D (u j)) →
      ∀ F : ℝ, F = (N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
          (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
        Real.log (2 * π * Real.exp 1) / 2 →
      (∃ ρ, 0 < ρ ∧ ρ ≤ Q ∧ ∀ q, 0 ≤ q → q < ρ →
        F ≤ rsFunctional[N, κ, h, u, ρ, q] + K / √N) ∧
      ∀ ρ, 0 < ρ → ∃ q, 0 ≤ q ∧ q < ρ ∧ rsFunctional[N, κ, h, u, ρ, q] ≤ F + K / √N := by
  obtain ⟨K₁, N₁, hK₁, hN₁, h1⟩ := exists_abs_free_energy_sub_rsFunctional_le κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K₂, c, Q, N₂, hK₂, hc, hQ, hN₂, h2⟩ := exists_abs_gradient_functional_le κ₀ κ₁ h₀ D hκ₀
  have hb : 0 < 1 - a := sub_pos.2 ha
  -- the constants of the estimate on the line and on the ray
  let E : ℝ := 4 * Q ^ 2 * K₂
  let m₀ : ℝ := (2 * Q / c + 1) * K₂
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge ((2 * E / ((1 - a) * c) + 4 * (m₀ * Q) / (1 - a)) ^ 2)
  have hE : 0 ≤ E := by positivity
  have hm₀ : 0 ≤ m₀ := by positivity
  refine ⟨K₁ + 2 * E / c ^ 2 * Q + m₀ * Q, Q, max N₁ (max N₂ N₃), by positivity, hQ,
    hN₁.trans_le (le_max_left _ _), fun N M κ h u hN hκ hκ' hh hM hu F hF => ?_⟩
  obtain ⟨hNa, hNb, hNc⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N := by simpa only [max_le_iff] using hN
  have hNp : 0 < N := hN₁.trans_le hNa
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNp
  have hs0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hM10 : M ≤ 10 * N := by
    have : (M : ℝ) ≤ 10 * N := hM.trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hN0.le)
    exact_mod_cast this
  have hsN : 2 * E / ((1 - a) * c) + 4 * (m₀ * Q) / (1 - a) ≤ √(N : ℝ) :=
    Real.le_sqrt_of_sq_le (hN₃.trans (by exact_mod_cast hNc))
  obtain ⟨hs1, hs2⟩ := div_le_and_div_mul_le_of_add_le hE (by positivity) hb hc hs0 hsN
  rw [mul_div_right_comm] at hs2
  set ρ₀ := selfOverlap[N, M, κ, h, u] with hρ₀
  set q₀ := overlap[N, M, κ, h, u] with hq₀
  obtain ⟨p1, p2, p3, p4, p5⟩ := h2 N M κ h u hNb hκ hκ' hh hM10 hu ρ₀ q₀ hρ₀ hq₀
  have hq₀ρ : q₀ < ρ₀ := sub_pos.1 (hc.trans_le p3)
  have h3 := h1 N M κ h u hNa hκ hκ' hh hM10 hu ρ₀ q₀ hρ₀ hq₀
  have hFa : |F - rsFunctional[N, κ, h, u, ρ₀, q₀]| ≤ K₁ / √N := by
    rw [hF]
    refine le_of_eq_of_le (congrArg _ ?_) h3
    ring
  obtain ⟨F1, F2⟩ := abs_le.1 hFa
  have eK : (K₁ + 2 * E / c ^ 2 * Q + m₀ * Q) / √N =
      K₁ / √N + 2 * (E / √N) / c ^ 2 * Q + m₀ / √N * Q := by
    field_simp
  rw [eK]
  constructor
  · refine ⟨ρ₀, p1.trans_lt hq₀ρ, p2, fun q hq hqρ => ?_⟩
    have e : 4 * Q ^ 2 * (K₂ / √N) = E / √N := by simp only [E]; ring
    have key := rsFunctional_le_on_line (κ := κ) (h := h) hNp hu ha hM hc p1 p2 p3 p4 p5
      (by rw [e]; exact hs1) hq hqρ
    rw [e] at key
    linarith only [key, F2, (by positivity : 0 ≤ m₀ / √N * Q)]
  · intro ρ hρ
    have e : (2 * Q / c + 1) * (K₂ / √N) = m₀ / √N := by simp only [m₀]; ring
    obtain ⟨q, h0, h1, key⟩ := exists_rsFunctional_le_on_ray (h := h) hNp hu ha hM hc p1 p2 p3 p4 p5
      (hκ₀.le.trans hκ) (by rw [e]; exact hs2) hρ
    rw [e] at key
    exact ⟨q, h0, h1, by
      linarith only [key, F1, (by positivity : 0 ≤ 2 * (E / √N) / c ^ 2 * Q)]⟩

end SpinGlasses

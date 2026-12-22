/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.StationaryEnvelope
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FerromagneticCavity
public import Mathlib.Dynamics.FixedPoints.Topology

/-!
# The Bethe free entropy of the ferromagnet on a regular graph

On a `d`-regular graph the belief propagation messages of the ferromagnetic Ising model with field
`B > 0` and coupling `J > 0` are uniform: the message a coupling sends from a cavity field `h` is
`u = artanh (tanh J tanh h)`, and `h = B + (d - 1) u`.  We solve this scalar equation and study the
Bethe free entropy per vertex as a function of `B` and `h`.

## Main results

* `Real.exists_isFixedPt_regularCavity`: the map `u ↦ artanh (tanh J tanh (B + a u))`, `a ≥ 0`,
  has a fixed point `u ∈ (0, J]` towards which it contracts on `[0, ∞)`, so that the iteration
  converges to it from every nonnegative start;
* `Real.regularBethe`: the Bethe free entropy per vertex;
* `Real.hasDerivAt_regularBethe`: along the solution `h B` its derivative in `B` is the
  magnetization `tanh (B + d u)`: the free entropy is stationary in `h`;
* `Real.tendsto_regularBethe_sub_atTop`: `Φ(B) - B → d J / 2` as `B → ∞`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

variable {J B a d : ℝ}

/-- **The cavity equation of a regular ferromagnet in a positive field**: for `a ≥ 0` the map
`u ↦ artanh (tanh J tanh (B + a u))` has a fixed point `u ∈ (0, J]`, it contracts towards `u` with a
factor `1 - r < 1` on `[0, ∞)`, and its iterates converge to `u` from every `b ≥ 0`.

Informal proof: the map is increasing, concave on `[0, ∞)`, bounded by `J` and positive at `0`.  Its
iterates from `0` increase to a fixed point `u`.  By concavity the slope of the chord from `u` to
`y ≥ 0` is at most the one from `u` to `0`, which is `1 - T 0 / u ≤ 1 - T 0 / J`. -/
theorem exists_isFixedPt_regularCavity (hJ : 0 < J) (hB : 0 < B) (ha : 0 ≤ a) :
    ∃ u ∈ Ioc 0 J, artanh (tanh J * tanh (B + a * u)) = u ∧
      (∃ r ∈ Ioc (0 : ℝ) 1, ∀ y, 0 ≤ y →
        |artanh (tanh J * tanh (B + a * y)) - u| ≤ (1 - r) * |y - u|) ∧
      ∀ b, 0 ≤ b →
        Tendsto (fun n => (fun y => artanh (tanh J * tanh (B + a * y)))^[n] b) atTop (𝓝 u) := by
  set T : ℝ → ℝ := fun y => artanh (tanh J * tanh (B + a * y)) with hT
  have htJ : 0 ≤ tanh J := tanh_nonneg_iff.2 hJ.le
  have htJ1 : tanh J ≤ 1 := (abs_lt.1 (abs_tanh_lt_one _)).2.le
  have htabs : |tanh J| ≤ 1 := (abs_tanh_lt_one _).le
  have hmono : Monotone T := (monotone_artanh_mul_tanh htJ htJ1).comp
    ((monotone_id.const_mul ha).const_add B)
  have hcont : Continuous T := (lipschitzWith_artanh_mul_tanh htabs).continuous.comp
    (by fun_prop)
  have hmem (y : ℝ) (hy : 0 ≤ y) : T y ∈ Icc 0 J :=
    artanh_tanh_mul_tanh_mem_Icc hJ.le (add_nonneg hB.le (mul_nonneg ha hy))
  have hT0 : 0 < T 0 := MeasureTheory.artanh_tanh_mul_tanh_pos hJ (by simpa using hB)
  have hiter (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : 0 ≤ T^[n] b := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hmem _ ih).1
  -- the iterates from `0` increase to the fixed point
  have hseq : Monotone fun n => T^[n] 0 := hmono.monotone_iterate_of_le_map hT0.le
  have hle (n : ℕ) : T^[n] 0 ≤ J := by
    cases n with
    | zero => exact hJ.le
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact (hmem _ (hiter 0 le_rfl n)).2
  have hbdd : BddAbove (range fun n => T^[n] 0) := ⟨J, forall_mem_range.2 hle⟩
  set u := ⨆ n, T^[n] 0 with hu
  have hlim : Tendsto (fun n => T^[n] 0) atTop (𝓝 u) := tendsto_atTop_ciSup hseq hbdd
  have hfix : T u = u := isFixedPt_of_tendsto_iterate hlim hcont.continuousAt
  have hu0 : 0 < u := hT0.trans_le (le_ciSup hbdd 1)
  have huJ : u ≤ J := ciSup_le hle
  -- concavity gives the contraction towards `u`
  have hconc : ConcaveOn ℝ (Ici 0) T := by
    have h := (concaveOn_artanh_mul_tanh htJ htJ1).comp_affineMap (AffineMap.lineMap B (B + a))
    have hline (y : ℝ) : AffineMap.lineMap B (B + a) y = B + a * y := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_eq_mul, mul_comm, add_comm]
    refine (h.subset (fun y hy => ?_) (convex_Ici 0)).congr fun y _ => by
      simp only [Function.comp_apply, hline, hT]
    rw [mem_preimage, hline]
    exact add_nonneg hB.le (mul_nonneg ha hy)
  set r := T 0 / J with hr
  have hr0 : 0 < r := div_pos hT0 hJ
  have hr1 : r ≤ 1 := (div_le_one hJ).2 (hmem 0 le_rfl).2
  have hcontr (y : ℝ) (hy : 0 ≤ y) : |T y - u| ≤ (1 - r) * |y - u| := by
    rcases eq_or_ne y u with rfl | hne
    · simp [hfix]
    have hanti := hconc.slope_anti (x := u) hu0.le
    have hslope : slope T u y ≤ slope T u 0 :=
      hanti ⟨self_mem_Ici, hu0.ne⟩ ⟨hy, hne⟩ hy
    have h0 : slope T u 0 ≤ 1 - r := by
      have h1 : r ≤ T 0 / u := div_le_div_of_nonneg_left hT0.le hu0 huJ
      have h2 : slope T u 0 = 1 - T 0 / u := by
        rw [slope_def_field, hfix, zero_sub, div_neg, ← neg_div, neg_sub, sub_div,
          div_self hu0.ne']
      rw [h2]
      linarith
    have hnonneg : 0 ≤ slope T u y := by
      rw [slope_def_field, hfix]
      rcases hne.lt_or_gt with h | h
      · exact div_nonneg_of_nonpos (sub_nonpos.2 (hfix ▸ hmono h.le)) (sub_neg.2 h).le
      · exact div_nonneg (sub_nonneg.2 (hfix ▸ hmono h.le)) (sub_pos.2 h).le
    have heq : T y - u = slope T u y * (y - u) := by
      rw [slope_def_field, hfix, div_mul_cancel₀ _ (sub_ne_zero.2 hne)]
    rw [heq, abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right (hslope.trans h0) (abs_nonneg _)
  refine ⟨u, ⟨hu0, huJ⟩, hfix, ⟨r, ⟨hr0, hr1⟩, hcontr⟩, fun b hb => ?_⟩
  have hgeom (n : ℕ) : |T^[n] b - u| ≤ (1 - r) ^ n * |b - u| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hcontr _ (hiter b hb n)).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hr1))
  have h0 : Tendsto (fun n => (1 - r) ^ n * |b - u|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hr1)
      (sub_lt_self 1 hr0)).mul_const |b - u|
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => by
    rw [norm_eq_abs]; exact hgeom n) h0)

/-- **The Bethe free entropy per vertex of the `d`-regular ferromagnet** at field `B` and uniform
cavity field `h`: with `u = artanh (tanh J tanh h)` the message sent through a coupling, the vertex
term `log (2 cosh (B + d u)) + d log (cosh J / cosh u)` minus `d / 2` edge terms
`log (cosh J (1 + tanh J tanh² h))`. -/
noncomputable def regularBethe (J d B h : ℝ) : ℝ :=
  log (2 * cosh (B + d * artanh (tanh J * tanh h))) -
    d * log (cosh (artanh (tanh J * tanh h))) + d / 2 * log (cosh J) -
    d / 2 * log (1 + tanh J * tanh h ^ 2)

theorem one_add_tanh_mul_sq_pos (J h : ℝ) : 0 < 1 + tanh J * tanh h ^ 2 := by
  have h1 := abs_lt.1 (abs_tanh_lt_one J)
  have h2 : tanh h ^ 2 < 1 := by
    rw [← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) (abs_tanh_lt_one h) two_ne_zero
  nlinarith [sq_nonneg (tanh h)]

/-- The Bethe free entropy of the regular tree is continuous in the field and the cavity field. -/
theorem continuous_regularBethe (J d : ℝ) :
    Continuous fun p : ℝ × ℝ => regularBethe J d p.1 p.2 := by
  have hg : Continuous fun p : ℝ × ℝ => artanh (tanh J * tanh p.2) :=
    (lipschitzWith_artanh_mul_tanh (abs_tanh_lt_one J).le).continuous.comp continuous_snd
  unfold regularBethe
  refine (((Continuous.log (by fun_prop) fun p => ?_).sub
    (continuous_const.mul (Continuous.log (by fun_prop) fun p => (cosh_pos _).ne'))).add
    continuous_const).sub
    (continuous_const.mul
      (Continuous.log (by fun_prop) fun p => (one_add_tanh_mul_sq_pos J p.2).ne'))
  exact (mul_pos two_pos (cosh_pos _)).ne'

/-- **The Bethe free entropy is stationary in the cavity field**: if `h B ≥ 0` solves
`h = B + (d - 1) artanh (tanh J tanh h)` for every `B > 0`, then
`d/dB Φ(B, h B) = tanh (B + d u)`, the magnetization, where `u = artanh (tanh J tanh (h B))`.

Informal proof: the solution is Lipschitz in `B` by the contraction of
`exists_isFixedPt_regularCavity`; the partial derivative of `Φ` in `h` vanishes at the solution,
since
`tanh (B + d u) = tanh (h + u) = (tanh h + tanh u) / (1 + tanh h tanh u)`; apply
`hasDerivAt_comp_prodMk_of_stationary`. -/
theorem hasDerivAt_regularBethe (hJ : 0 < J) (hd : 1 ≤ d) {h : ℝ → ℝ}
    (hh : ∀ B, 0 < B → h B = B + (d - 1) * artanh (tanh J * tanh (h B)))
    (hh0 : ∀ B, 0 < B → 0 ≤ artanh (tanh J * tanh (h B))) (hB : 0 < B) :
    HasDerivAt (fun B => regularBethe J d B (h B))
      (tanh (B + d * artanh (tanh J * tanh (h B)))) B := by
  set g : ℝ → ℝ := fun x => artanh (tanh J * tanh x) with hg
  have ha : 0 ≤ d - 1 := sub_nonneg.2 hd
  have htabs : |tanh J| ≤ 1 := (abs_tanh_lt_one _).le
  have hglip (x y : ℝ) : |g x - g y| ≤ |x - y| := by
    have h1 := (lipschitzWith_artanh_mul_tanh htabs).dist_le_mul x y
    rw [dist_eq, dist_eq, coe_nnNorm, norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_left (abs_nonneg _) htabs)
  -- the cavity bias is Lipschitz in the field
  obtain ⟨u, -, -, ⟨r, ⟨hr0, -⟩, hcontr⟩, -⟩ := exists_isFixedPt_regularCavity hJ hB ha
  have hfix (B' : ℝ) (hB' : 0 < B') : g (B' + (d - 1) * g (h B')) = g (h B') := by
    rw [← hh B' hB']
  have hu : g (h B) = u := by
    have h1 := hcontr (g (h B)) (hh0 B hB)
    rw [show artanh (tanh J * tanh (B + (d - 1) * g (h B))) = g (h B) from hfix B hB] at h1
    have h2 : |g (h B) - u| ≤ 0 := by
      by_contra hc
      push Not at hc
      exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left hc (sub_lt_self 1 hr0)))
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  have hlip (B' : ℝ) (hB' : 0 < B') : |g (h B') - g (h B)| ≤ r⁻¹ * |B' - B| := by
    have h1 := hcontr (g (h B')) (hh0 B' hB')
    have h2 : |g (h B') - g (B + (d - 1) * g (h B'))| ≤ |B' - B| := by
      calc |g (h B') - g (B + (d - 1) * g (h B'))|
          = |g (B' + (d - 1) * g (h B')) - g (B + (d - 1) * g (h B'))| := by rw [hfix B' hB']
        _ ≤ |B' - B| := (hglip _ _).trans_eq (by rw [add_sub_add_right_eq_sub])
    have h3 : |g (h B') - u| ≤ |B' - B| + (1 - r) * |g (h B') - u| :=
      (abs_sub_le _ (g (B + (d - 1) * g (h B'))) _).trans (add_le_add h2 h1)
    rw [hu, inv_mul_eq_div, le_div_iff₀ hr0]
    linarith
  have hbig : (fun B' => h B' - h B) =O[𝓝 B] fun B' => B' - B := by
    refine Asymptotics.IsBigO.of_bound (1 + (d - 1) * r⁻¹) ?_
    filter_upwards [eventually_gt_nhds hB] with B' hB'
    rw [norm_eq_abs, norm_eq_abs, hh B' hB', hh B hB,
      show B' + (d - 1) * artanh (tanh J * tanh (h B')) -
          (B + (d - 1) * artanh (tanh J * tanh (h B))) =
        (B' - B) + (d - 1) * (g (h B') - g (h B)) by simp only [hg]; ring,
      add_mul, one_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hlip B' hB') ha
  -- the derivative of `Φ` in `(B, h)`
  set t := tanh (h B) with ht
  set s := tanh J * t with hs
  have hsm : s ∈ Ioo (-1 : ℝ) 1 := mul_tanh_mem_Ioo htabs _
  have htg : tanh (g (h B)) = s := tanh_artanh hsm
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hsm.1, hsm.2]
  have hQ : 0 < 1 + tanh J * t ^ 2 := one_add_tanh_mul_sq_pos J (h B)
  have hgd : HasDerivAt g ((1 - s ^ 2)⁻¹ * (tanh J * (1 - t ^ 2))) (h B) :=
    hasDerivAt_artanh_mul_tanh htabs (h B)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => g p.2)
      (((1 - s ^ 2)⁻¹ * (tanh J * (1 - t ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (B, h B) :=
    hgd.comp_hasFDerivAt_of_eq (B, h B) hasFDerivAt_snd rfl
  have hF1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (B, h B))).add (h2.const_mul d)).cosh.const_mul
    2).log (by positivity)
  have hF2 := ((h2.cosh).log (cosh_pos _).ne').const_mul d
  have htanh : HasFDerivAt (fun p : ℝ × ℝ => tanh p.2)
      ((1 - t ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (B, h B) :=
    (hasDerivAt_tanh_one_sub_sq (h B)).comp_hasFDerivAt_of_eq (B, h B) hasFDerivAt_snd rfl
  have hF4 := ((((htanh.pow 2).const_mul (tanh J)).const_add 1).log hQ.ne').const_mul (d / 2)
  have hΦ := ((hF1.sub hF2).add_const (d / 2 * log (cosh J))).sub hF4
  -- the magnetization, by the addition formula of `tanh`
  have hm : tanh (B + d * g (h B)) = (t + s) / (1 + tanh J * t ^ 2) := by
    have hBd : B + d * g (h B) = h B + g (h B) := by
      have := hh B hB
      simp only [hg]
      linear_combination (-1 : ℝ) * this
    rw [hBd, tanh_add, ← ht, htg, show t * s = tanh J * t ^ 2 by rw [hs]; ring]
  have hsinh (x : ℝ) : sinh x = tanh x * cosh x := by
    rw [tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (cosh_pos x).ne']
  refine (hasDerivAt_comp_prodMk_of_stationary (Φ := fun p : ℝ × ℝ => regularBethe J d p.1 p.2)
    hΦ (fun v => ?_) hbig).congr_deriv ?_
  · have hc1 := (cosh_pos (B + d * g (h B))).ne'
    have hc2 := (cosh_pos (g (h B))).ne'
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.add_apply, zero_add]
    rw [hsinh (B + d * g (h B)), hsinh (g (h B)), htg, hm, ← ht]
    have hQ' : 1 + tanh J * t ^ 2 ≠ 0 := hQ.ne'
    have hs2' : 1 - tanh J ^ 2 * t ^ 2 ≠ 0 := by rw [← mul_pow]; exact hs ▸ hs2.ne'
    rw [hs, mul_pow]
    generalize tanh J = k at hQ' hs2' ⊢
    have hp := inv_mul_cancel₀ hQ'
    have hq := inv_mul_cancel₀ hs2'
    generalize (1 + k * t ^ 2)⁻¹ = p at hp ⊢
    generalize (1 - k ^ 2 * t ^ 2)⁻¹ = q at hq ⊢
    field_simp
    have hQ'' : 1 + t ^ 2 * k ≠ 0 := by rwa [mul_comm]
    have key : (1 + k) / (1 + t ^ 2 * k) - k = (1 - k ^ 2 * t ^ 2) * p := by
      rw [eq_inv_of_mul_eq_one_left hp, mul_comm k, ← div_eq_mul_inv]
      field_simp
      ring
    rw [key, nsmul_eq_mul, Nat.cast_ofNat, show t ^ (2 - 1) = t by ring]
    linear_combination (2 * d * k * t * (1 - t ^ 2) * v * p) * hq
  · have hc1 := (cosh_pos (B + d * g (h B))).ne'
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.add_apply, mul_zero, add_zero, sub_zero]
    rw [hsinh (B + d * g (h B))]
    field_simp
    rfl

/-- **The Bethe free entropy at large field**: along cavity fields `h B ≥ B`,
`Φ(B, h B) - B → d J / 2`, the energy per vertex of the configuration with all spins up. -/
theorem tendsto_regularBethe_sub_atTop (hJ : 0 ≤ J) (hd : 0 ≤ d) {h : ℝ → ℝ}
    (hh : ∀ᶠ B in atTop, B ≤ h B) :
    Tendsto (fun B => regularBethe J d B (h B) - B) atTop (𝓝 (d * J / 2)) := by
  set g : ℝ → ℝ := fun x => artanh (tanh J * tanh x) with hg
  have htabs : |tanh J| ≤ 1 := (abs_tanh_lt_one _).le
  have hhtop : Tendsto h atTop atTop := tendsto_atTop_mono' _ hh tendsto_id
  have htanh : Tendsto (fun B => tanh (h B)) atTop (𝓝 1) := tendsto_tanh_atTop.comp hhtop
  have hmem : tanh J ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (abs_tanh_lt_one _)
  have hgJ : Tendsto (fun B => g (h B)) atTop (𝓝 J) := by
    have h1 : Tendsto (fun B => tanh J * tanh (h B)) atTop (𝓝 (tanh J)) := by
      simpa using htanh.const_mul (tanh J)
    have h2 := (continuousOn_artanh.continuousAt (Ioo_mem_nhds hmem.1 hmem.2)).tendsto.comp h1
    rwa [artanh_tanh] at h2
  have hg0 : ∀ᶠ B in atTop, 0 ≤ g (h B) := by
    filter_upwards [hh, eventually_ge_atTop 0] with B hB hB0
    exact (artanh_tanh_mul_tanh_mem_Icc hJ (hB0.trans hB)).1
  -- `log (2 cosh x) - x → 0`
  have hlog : Tendsto (fun x => log (2 * cosh x) - x) atTop (𝓝 0) := by
    have heq (x : ℝ) : log (2 * cosh x) - x = log (1 + exp (-(2 * x))) := by
      have h1 : 2 * cosh x = exp x * (1 + exp (-(2 * x))) := by
        rw [cosh_eq, mul_add, mul_one, ← exp_add, show x + -(2 * x) = -x by ring]
        ring
      rw [h1, log_mul (exp_pos _).ne' (by positivity), log_exp, add_sub_cancel_left]
    have h2 : Tendsto (fun x : ℝ => 1 + exp (-(2 * x))) atTop (𝓝 1) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop two_pos)).const_add 1
    simpa only [heq, log_one, Function.comp_def] using
      (continuousAt_log one_ne_zero).tendsto.comp h2
  have hfield : Tendsto (fun B => B + d * g (h B)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [hg0] with B hB
    exact le_add_of_nonneg_right (mul_nonneg hd hB)
  have h1 := (hlog.comp hfield).add (hgJ.const_mul d)
  have h2 : Tendsto (fun B => d * log (cosh (g (h B)))) atTop (𝓝 (d * log (cosh J))) :=
    ((continuous_cosh.continuousAt.tendsto.comp hgJ).log (cosh_pos J).ne').const_mul d
  have h3 : Tendsto (fun B => d / 2 * log (1 + tanh J * tanh (h B) ^ 2)) atTop
      (𝓝 (d / 2 * log (1 + tanh J))) := by
    have h31 : Tendsto (fun B => 1 + tanh J * tanh (h B) ^ 2) atTop (𝓝 (1 + tanh J)) := by
      simpa using ((htanh.pow 2).const_mul (tanh J)).const_add 1
    exact (h31.log (by linarith [hmem.1])).const_mul _
  have hlim := ((h1.sub h2).add_const (d / 2 * log (cosh J))).sub h3
  -- `cosh J (1 + tanh J) = exp J`
  have hexp : log (cosh J) + log (1 + tanh J) = J := by
    rw [← log_mul (cosh_pos J).ne' (by linarith [hmem.1]), mul_add, mul_one,
      tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (cosh_pos J).ne', cosh_add_sinh, log_exp]
  have hval : 0 + d * J - d * log (cosh J) + d / 2 * log (cosh J) -
      d / 2 * log (1 + tanh J) = d * J / 2 := by
    linear_combination (-(d / 2)) * hexp
  rw [hval] at hlim
  refine hlim.congr fun B => ?_
  simp only [Function.comp_apply, regularBethe, hg]
  ring

end Real

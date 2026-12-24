/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.StationaryEnvelope
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid
public import LeanMachineLearning.ForMathlib.Dynamics.FixedPoints.ConcaveHalfLine
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FerromagneticCavity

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
* `Real.hasFDerivAt_regularBethe`: its derivative in the field and the cavity field;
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

The map is concave on `[0, ∞)`, has values in `[0, J]` and is positive at `0`, so this is a case of
`ConcaveOn.exists_isFixedPt_of_mapsTo_Icc`. -/
theorem exists_isFixedPt_regularCavity (hJ : 0 < J) (hB : 0 < B) (ha : 0 ≤ a) :
    ∃ u ∈ Ioc 0 J, artanh (tanh J * tanh (B + a * u)) = u ∧
      (∃ r ∈ Ioc (0 : ℝ) 1, ∀ y, 0 ≤ y →
        |artanh (tanh J * tanh (B + a * y)) - u| ≤ (1 - r) * |y - u|) ∧
      ∀ b, 0 ≤ b →
        Tendsto (fun n => (fun y => artanh (tanh J * tanh (B + a * y)))^[n] b) atTop (𝓝 u) := by
  have hpos (y : ℝ) (hy : 0 ≤ y) : 0 ≤ B + a * y := add_nonneg hB.le (mul_nonneg ha hy)
  refine ConcaveOn.exists_isFixedPt_of_mapsTo_Icc ?_
    (fun y hy => artanh_tanh_mul_tanh_mem_Icc hJ.le (hpos y hy))
    (MeasureTheory.artanh_tanh_mul_tanh_pos hJ (by simpa using hB))
  have h := (concaveOn_artanh_mul_tanh (tanh_nonneg_iff.2 hJ.le)
    (abs_lt.1 (abs_tanh_lt_one _)).2.le).comp_affineMap (AffineMap.lineMap B (B + a))
  have hline (y : ℝ) : AffineMap.lineMap B (B + a) y = B + a * y := by
    simp only [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_eq_mul]
    ring
  refine (h.subset (fun y hy => ?_) (convex_Ici 0)).congr fun y _ => by
    simp only [Function.comp_apply, hline]
  rw [mem_preimage, hline]
  exact hpos y hy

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

/-- The derivative of the Bethe free entropy in the field `B` and the cavity field `h`: with
`u = artanh (tanh J tanh h)`, the derivative in `B` is the magnetization `tanh (B + d u)`, and the
one in `h` is
`d tanh J (1 - tanh² h) (A - tanh h / (1 + tanh J tanh² h))`,
with `A = (tanh (B + d u) - tanh u) / (1 - tanh² u)`,
where `tanh u = tanh J tanh h`. -/
theorem hasFDerivAt_regularBethe (J d B h : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => regularBethe J d p.1 p.2)
      (tanh (B + d * artanh (tanh J * tanh h)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (d * (tanh J * (1 - tanh h ^ 2)) *
          ((tanh (B + d * artanh (tanh J * tanh h)) - tanh J * tanh h) /
              (1 - (tanh J * tanh h) ^ 2) - tanh h / (1 + tanh J * tanh h ^ 2))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (B, h) := by
  have htabs : |tanh J| ≤ 1 := (abs_tanh_lt_one _).le
  have hQ := one_add_tanh_mul_sq_pos J h
  have hsinh (x : ℝ) : sinh x = tanh x * cosh x := by
    rw [tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (cosh_pos x).ne']
  have htu : tanh (artanh (tanh J * tanh h)) = tanh J * tanh h :=
    tanh_artanh (mul_tanh_mem_Ioo htabs _)
  have hu : HasFDerivAt (fun p : ℝ × ℝ => artanh (tanh J * tanh p.2))
      (((1 - (tanh J * tanh h) ^ 2)⁻¹ * (tanh J * (1 - tanh h ^ 2))) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (B, h) :=
    (hasDerivAt_artanh_mul_tanh htabs h).comp_hasFDerivAt_of_eq (B, h) hasFDerivAt_snd rfl
  have hF1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (B, h))).add (hu.const_mul d)).cosh.const_mul
    2).log (by positivity)
  have hF2 := (hu.cosh.log (cosh_pos _).ne').const_mul d
  have htanh : HasFDerivAt (fun p : ℝ × ℝ => tanh p.2)
      ((1 - tanh h ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (B, h) :=
    (hasDerivAt_tanh_one_sub_sq h).comp_hasFDerivAt_of_eq (B, h) hasFDerivAt_snd rfl
  have hF4 := ((((htanh.pow 2).const_mul (tanh J)).const_add 1).log hQ.ne').const_mul (d / 2)
  refine (((hF1.sub hF2).add_const (d / 2 * log (cosh J))).sub hF4).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  have hc1 := (cosh_pos (B + d * artanh (tanh J * tanh h))).ne'
  have hc2 := (cosh_pos (artanh (tanh J * tanh h))).ne'
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.add_apply, hsinh, htu]
  field_simp
  ring

/-- The solution `h B` of the cavity equation `h = B + (d - 1) artanh (tanh J tanh h)` is Lipschitz
at every `B > 0`, by the contraction of `exists_isFixedPt_regularCavity`. -/
theorem isBigO_sub_of_regularCavity_eq (hJ : 0 < J) (hd : 1 ≤ d) {h : ℝ → ℝ}
    (hh : ∀ B, 0 < B → h B = B + (d - 1) * artanh (tanh J * tanh (h B)))
    (hh0 : ∀ B, 0 < B → 0 ≤ artanh (tanh J * tanh (h B))) (hB : 0 < B) :
    (fun B' => h B' - h B) =O[𝓝 B] fun B' => B' - B := by
  let g (x : ℝ) : ℝ := artanh (tanh J * tanh x)
  have ha : 0 ≤ d - 1 := sub_nonneg.2 hd
  have hglip (x y : ℝ) : |g x - g y| ≤ |x - y| := by
    have h1 := (lipschitzWith_artanh_mul_tanh (abs_tanh_lt_one J).le).dist_le_mul x y
    rw [dist_eq, dist_eq, coe_nnNorm, norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_lt_one J).le)
  obtain ⟨u, -, -, ⟨r, ⟨hr0, -⟩, hcontr⟩, -⟩ := exists_isFixedPt_regularCavity hJ hB ha
  have hfix (B' : ℝ) (hB' : 0 < B') : g (B' + (d - 1) * g (h B')) = g (h B') := by
    rw [← hh B' hB']
  -- the distance of the message to the fixed point `u` at `B`
  have hdist (B' : ℝ) (hB' : 0 < B') : |g (h B') - u| ≤ r⁻¹ * |B' - B| := by
    have h1 := hcontr (g (h B')) (hh0 B' hB')
    have h2 : |g (h B') - g (B + (d - 1) * g (h B'))| ≤ |B' - B| := by
      nth_rw 1 [← hfix B' hB']
      exact (hglip _ _).trans_eq (by rw [add_sub_add_right_eq_sub])
    have h3 := (abs_sub_le _ (g (B + (d - 1) * g (h B'))) u).trans (add_le_add h2 h1)
    rw [inv_mul_eq_div, le_div_iff₀ hr0]
    linarith
  have hu : g (h B) = u := by simpa [sub_eq_zero] using hdist B hB
  refine Asymptotics.IsBigO.of_bound (1 + (d - 1) * r⁻¹) ?_
  filter_upwards [eventually_gt_nhds hB] with B' hB'
  have hsub : h B' - h B = (B' - B) + (d - 1) * (g (h B') - u) := by
    rw [← hu]
    linear_combination hh B' hB' - hh B hB
  calc ‖h B' - h B‖ ≤ |B' - B| + (d - 1) * |g (h B') - u| := by
        rw [norm_eq_abs, hsub]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg ha])
    _ ≤ |B' - B| + (d - 1) * (r⁻¹ * |B' - B|) := by gcongr; exact hdist B' hB'
    _ = (1 + (d - 1) * r⁻¹) * ‖B' - B‖ := by rw [norm_eq_abs]; ring

/-- **The Bethe free entropy is stationary in the cavity field**: if `h B ≥ 0` solves
`h = B + (d - 1) artanh (tanh J tanh h)` for every `B > 0`, then
`d/dB Φ(B, h B) = tanh (B + d u)`, the magnetization, where `u = artanh (tanh J tanh (h B))`.

Informal proof: the solution is Lipschitz in `B` (`isBigO_sub_of_regularCavity_eq`); the partial
derivative of `Φ` in `h` (`hasFDerivAt_regularBethe`) vanishes at the solution, since
`tanh (B + d u) = tanh (h + u) = (tanh h + tanh u) / (1 + tanh h tanh u)`; apply
`hasDerivAt_comp_prodMk_of_stationary`. -/
theorem hasDerivAt_regularBethe (hJ : 0 < J) (hd : 1 ≤ d) {h : ℝ → ℝ}
    (hh : ∀ B, 0 < B → h B = B + (d - 1) * artanh (tanh J * tanh (h B)))
    (hh0 : ∀ B, 0 < B → 0 ≤ artanh (tanh J * tanh (h B))) (hB : 0 < B) :
    HasDerivAt (fun B => regularBethe J d B (h B))
      (tanh (B + d * artanh (tanh J * tanh (h B)))) B := by
  refine (hasDerivAt_comp_prodMk_of_stationary (hasFDerivAt_regularBethe J d B (h B)) (fun v => ?_)
    (isBigO_sub_of_regularCavity_eq hJ hd hh hh0 hB)).congr_deriv (by simp)
  have hsm : tanh J * tanh (h B) ∈ Ioo (-1 : ℝ) 1 := mul_tanh_mem_Ioo (abs_tanh_lt_one _).le _
  -- the magnetization, by the addition formula of `tanh`
  have hm : tanh (B + d * artanh (tanh J * tanh (h B))) =
      (tanh (h B) + tanh J * tanh (h B)) / (1 + tanh J * tanh (h B) ^ 2) := by
    rw [show B + d * artanh (tanh J * tanh (h B)) = h B + artanh (tanh J * tanh (h B)) by
      linear_combination -hh B hB, tanh_add, tanh_artanh hsm]
    ring_nf
  have hs2 : 1 - (tanh J * tanh (h B)) ^ 2 ≠ 0 := by nlinarith [hsm.1, hsm.2]
  have hQ := (one_add_tanh_mul_sq_pos J (h B)).ne'
  have hstat : (tanh (B + d * artanh (tanh J * tanh (h B))) - tanh J * tanh (h B)) /
      (1 - (tanh J * tanh (h B)) ^ 2) = tanh (h B) / (1 + tanh J * tanh (h B) ^ 2) := by
    rw [hm, div_sub' hQ, div_div, div_eq_div_iff (mul_ne_zero hQ hs2) hQ]
    ring
  simp [hstat]

/-- `cosh x (1 + tanh x) = exp x`, in logarithmic form. -/
private theorem log_cosh_add_log_one_add_tanh (x : ℝ) : log (cosh x) + log (1 + tanh x) = x := by
  have h : 1 + tanh x = exp x / cosh x := by
    rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh, add_div, div_self (cosh_pos x).ne']
  rw [h, log_div (exp_pos x).ne' (cosh_pos x).ne', log_exp, add_sub_cancel]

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
        have h : exp x * exp (-(2 * x)) = exp (-x) := by rw [← exp_add]; ring_nf
        rw [cosh_eq]
        linear_combination -h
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
  have hexp := log_cosh_add_log_one_add_tanh J
  have hval : 0 + d * J - d * log (cosh J) + d / 2 * log (cosh J) -
      d / 2 * log (1 + tanh J) = d * J / 2 := by
    linear_combination (-(d / 2)) * hexp
  rw [hval] at hlim
  refine hlim.congr fun B => ?_
  simp only [Function.comp_apply, regularBethe, hg]
  ring

end Real

/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.SecondTraceOfFirst
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TwoPointSlope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Spectral statistics at the effective ridge

Let `M` be random positive semidefinite matrices of size `d`, `N > 0` a number of samples with
`d / N → α > 0`, and suppose that `tr (M (M + t)⁻¹) / d → g t` in probability for the ridges `t`
near `ν`, with `g` differentiable at `ν` and `ν (1 - α g ν) = λ`. Then every root `t` of the
effective ridge equation `t - λ = t tr (M (M + t)⁻¹) / N` concentrates at `ν`, and any function of
`t`, `d / N` and the first two normalised traces at `t` which is continuous at the limit
concentrates at its value there. Nothing else is assumed of the law of `M`.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ridgeRoot_statistic`
* `MeasureTheory.tendsto_lintegral_of_root`

## References

* The effective ridge equation is the standard one of the proportional regime, see F. Bach,
  *High-dimensional analysis of double descent for linear regression with random projections*,
  SIAM Journal on Mathematics of Data Science 6 (2024). The concentration argument from the
  convergence of the first trace is not taken from a source.
-/

public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator ENNReal

namespace ProbabilityTheory

set_option quotPrecheck false

local notation "𝐅[" M ", " t "]" => (M * (M + t • 1)⁻¹)

/-- **Concentration of the effective ridge.** If the normalised traces at `ν - δ` and `ν + δ` are
within `τ` of their limits `g`, and `t (1 - a g t)` crosses `λ` between these points with a margin,
then every root `t` of `t - λ = t tr (M (M + t)⁻¹) / n` lies between them. -/
private lemma ridgeRoot_mem_Icc {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}
    (hM : M.PosSemidef) {t lam a b n : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b) (hn : 0 < n)
    (heq : t - lam = t * 𝐅[M, t].trace / n) (hlam : 0 < lam)
    (hlo : a * (1 - 𝐅[M, a].trace / n) < lam) (hhi : lam < b * (1 - 𝐅[M, b].trace / n)) :
    t ∈ Set.Icc a b := by
  have ht' : t * (1 - 𝐅[M, t].trace / n) = lam := by
    rw [mul_sub, mul_one, ← mul_div_assoc]
    linarith
  have hpos : 0 < 1 - 𝐅[M, t].trace / n := pos_of_mul_pos_right (ht' ▸ hlam) ht.le
  have hanti {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) : 𝐅[M, u].trace / n ≤ 𝐅[M, s].trace / n := by
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact hM.antitoneOn_trace_mul_inv_add_smul_one hs (hs.trans_le hsu) hsu
  constructor <;> by_contra h <;> rw [not_le] at h
  · refine (lt_irrefl lam) (lt_of_le_of_lt ?_ hlo)
    rw [← ht']
    exact mul_le_mul h.le (sub_le_sub_left (hanti ht h.le) 1) hpos.le ha.le
  · have hb : 0 < b := ha.trans_le hab
    refine (lt_irrefl lam) (hhi.trans_le ?_)
    rw [← ht']
    exact mul_le_mul h.le (sub_le_sub_left (hanti hb h.le) 1)
      (pos_of_mul_pos_right (hlam.trans hhi) hb.le).le ht.le

/-- The margins on both sides of `λ` survive a small change of the aspect ratio and of the two
traces. -/
private lemma exists_margin_tolerance {a b α ga gb lam : ℝ} (ha : a * (1 - α * ga) < lam)
    (hb : lam < b * (1 - α * gb)) : ∃ θ : ℝ, 0 < θ ∧ ∀ r x y : ℝ, |r - α| < θ → |x - ga| < θ →
      |y - gb| < θ → a * (1 - r * x) < lam ∧ lam < b * (1 - r * y) := by
  have h : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (α, ga, gb),
      a * (1 - q.1 * q.2.1) < lam ∧ lam < b * (1 - q.1 * q.2.2) :=
    (((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => a * (1 - q.1 * q.2.1)).tendsto
        _).eventually_lt_const ha).and
      (((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => b * (1 - q.1 * q.2.2)).tendsto
        _).eventually_const_lt hb)
  obtain ⟨θ, hθ, hθm⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨θ, hθ, fun r x y hr hx hy => hθm (y := (r, x, y)) ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_lt hr (max_lt hx hy)

/-- Two ridges `a ≤ ν ≤ b` near `ν` with the property `P`, at which `t (1 - α g t)` is on either
side of `λ`, when this function increases at `ν`. -/
private lemma exists_ridge_bracket {g : ℝ → ℝ} {g' α lam ν η : ℝ} {P : ℝ → Prop} (hν : 0 < ν)
    (hg : HasDerivAt g g' ν) (hslope : 0 < 1 - α * (g ν + ν * g')) (hνlam : ν * (1 - α * g ν) = lam)
    (hP : ∀ᶠ t in 𝓝 ν, P t) (hη : 0 < η) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ |a - ν| < η ∧ |b - ν| < η ∧ P a ∧ P b ∧
      a * (1 - α * g a) < lam ∧ lam < b * (1 - α * g b) := by
  have hf : HasDerivAt (fun t => t * (1 - α * g t)) (1 - α * (g ν + ν * g')) ν := by
    refine ((hasDerivAt_id ν).fun_mul ((hg.const_mul α).const_sub 1)).congr_deriv ?_
    rw [id_eq]
    ring
  have hnear : ∀ᶠ t in 𝓝 ν, |t - ν| < η ∧ 0 < t ∧ P t := by
    filter_upwards [Metric.ball_mem_nhds ν hη, eventually_gt_nhds hν, hP] with t h1 h2 h3
    exact ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using h1, h2, h3⟩
  have hlim (s : ℝ) := hf.tendsto_inv_smul_sub_two_points s 0 (nhdsGT_le_nhdsNE 0)
  have hmove (s : ℝ) : Tendsto (fun δ : ℝ => ν + s * δ) (𝓝[>] 0) (𝓝 ν) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using ((continuous_const_mul s).tendsto (0 : ℝ)).const_add ν
  have h1 := (hlim (-1)).eventually_lt_const (u := 0) (by
    simp only [sub_zero, neg_smul, one_smul]; linarith)
  have h2 := (hlim 1).eventually_const_lt (u := 0) (by
    simp only [sub_zero, one_smul]; exact hslope)
  obtain ⟨δ, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hδ⟩ := ((((h1.and h2).and ((hmove (-1)).eventually hnear)).and
    ((hmove 1).eventually hnear)).and (eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0))).exists
  rw [Set.mem_Ioi] at hδ
  simp only [smul_eq_mul, zero_mul, add_zero, hνlam] at h1 h2
  have h1' := neg_of_mul_neg_right h1 (inv_nonneg.2 hδ.le)
  have h2' := pos_of_mul_pos_right h2 (inv_nonneg.2 hδ.le)
  exact ⟨ν + -1 * δ, ν + 1 * δ, h3.2.1, by linarith, h3.1, h4.1, h3.2.2, h4.2.2,
    by linarith, by linarith⟩

/-- A limit in probability of the second normalised trace is at most that of the first. -/
private lemma secondTrace_limit_le {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {M : ∀ i, Ω i → Matrix (d i) (d i) ℝ} (hM : ∀ i ω, (M i ω).PosSemidef) {t x y : ℝ}
    (ht : 0 < t)
    (h1 : ∀ τ, 0 < τ → Tendsto (fun i => (μ i).real
      {ω | τ ≤ |𝐅[M i ω, t].trace / Fintype.card (d i) - x|}) l (𝓝 0))
    (h2 : ∀ τ, 0 < τ → Tendsto (fun i => (μ i).real
      {ω | τ ≤ |(𝐅[M i ω, t] ^ 2).trace / Fintype.card (d i) - y|}) l (𝓝 0)) : y ≤ x := by
  by_contra hxy
  have hτ : 0 < (y - x) / 2 := half_pos (sub_pos.2 (not_le.1 hxy))
  have hsum := (h1 _ hτ).add (h2 _ hτ)
  rw [add_zero] at hsum
  obtain ⟨i, hi⟩ := (hsum.eventually_lt_const one_pos).exists
  refine hi.not_ge ?_
  refine le_trans ?_ (measureReal_union_le _ _)
  rw [← probReal_univ (μ := μ i)]
  refine measureReal_mono fun ω _ => ?_
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hcon
  have hle := div_le_div_of_nonneg_right ((hM i ω).trace_mul_inv_add_smul_one_sq_bounds ht).2.1
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (d i)))
  have a := abs_lt.1 hcon.1
  have b := abs_lt.1 hcon.2
  linarith [a.2, b.1]

/-- The first two normalised traces of `F = M (M + t)⁻¹` are Lipschitz in the ridge `t`. -/
private lemma abs_trace_pow_div_sub_le {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}
    (hM : M.PosSemidef) {ν t : ℝ} (hν : 0 < ν) (ht : |t - ν| ≤ ν / 2) :
    |𝐅[M, t].trace / Fintype.card d - 𝐅[M, ν].trace / Fintype.card d| ≤ 8 / ν * |t - ν| ∧
      |(𝐅[M, t] ^ 2).trace / Fintype.card d - (𝐅[M, ν] ^ 2).trace / Fintype.card d| ≤
        8 / ν * |t - ν| := by
  have ht' : ν / 2 ≤ t := by linarith [(abs_le.1 ht).1]
  have hlip := hM.norm_mul_inv_add_smul_one_sub_le hM (half_pos hν) ht' (half_le_self hν.le)
  rw [sub_self, norm_zero, zero_add] at hlip
  replace hlip : ‖𝐅[M, t] - 𝐅[M, ν]‖ ≤ 4 / ν * |t - ν| := hlip.trans_eq (by ring)
  have hone (u : ℝ) (hu : 0 < u) : ‖𝐅[M, u]‖ ≤ 1 := hM.norm_mul_inv_add_smul_one_le_one hu
  have htr (A B : Matrix d d ℝ) {r : ℝ} (hr : 0 ≤ r) (h : ‖A - B‖ ≤ r) :
      |A.trace / Fintype.card d - B.trace / Fintype.card d| ≤ r := by
    rw [← sub_div, ← trace_sub, abs_div, Nat.abs_cast]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hr ?_
    rw [mul_comm]
    exact (abs_trace_le _).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have h8 : 4 / ν * |t - ν| + 4 / ν * |t - ν| = 8 / ν * |t - ν| := by ring
  have h0 : 0 ≤ 4 / ν * |t - ν| := by positivity
  refine ⟨htr _ _ (by positivity) (hlip.trans (by linarith)), htr _ _ (by positivity) ?_⟩
  set X := 𝐅[M, t]
  set Y := 𝐅[M, ν]
  rw [show X ^ 2 - Y ^ 2 = X * (X - Y) + (X - Y) * Y by
    rw [sq, sq, mul_sub, sub_mul]; abel, ← h8]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (hone t (by linarith))).trans hlip)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hone ν hν)).trans hlip)

/-- The deterministic step: if the first traces at `a` and `b` and both traces at `ν` are close to
their limits, then at every root of the ridge equation the statistic is close to its limit. -/
private lemma abs_statistic_sub_lt_of_mem_Icc {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosSemidef) {Ψ : ℝ × ℝ × ℝ × ℝ → ℝ} {ν α x y ε ρ η t r a b : ℝ}
    (hΨρ : ∀ q : ℝ × ℝ × ℝ × ℝ, dist q (ν, α, x, y) < ρ → dist (Ψ q) (Ψ (ν, α, x, y)) < ε)
    (hν : 0 < ν) (hη : 0 < η) (hην : η ≤ ν / 2) (hηρ : (8 / ν + 1) * η < ρ) (hr : |r - α| < η)
    (haν : |a - ν| < η) (hbν : |b - ν| < η) (hmem : t ∈ Set.Icc a b)
    (h1 : |𝐅[M, ν].trace / Fintype.card d - x| < η)
    (h2 : |(𝐅[M, ν] ^ 2).trace / Fintype.card d - y| < η) :
    |Ψ (t, r, 𝐅[M, t].trace / Fintype.card d, (𝐅[M, t] ^ 2).trace / Fintype.card d) -
      Ψ (ν, α, x, y)| < ε := by
  have htν : |t - ν| < η := by
    rw [abs_lt] at haν hbν ⊢
    constructor <;> linarith [hmem.1, hmem.2]
  obtain ⟨l1, l2⟩ := abs_trace_pow_div_sub_le hM hν (htν.le.trans hην)
  have htr (u v w : ℝ) (h1 : |u - v| ≤ 8 / ν * |t - ν|) (h2 : |v - w| < η) : |u - w| < ρ := by
    refine ((abs_sub_le u v w).trans_lt (add_lt_add_of_le_of_lt
      (h1.trans (mul_le_mul_of_nonneg_left htν.le (by positivity))) h2)).trans_le ?_
    rw [← add_one_mul]
    exact hηρ.le
  have hηρ' : η < ρ := lt_of_le_of_lt (le_mul_of_one_le_left hη.le
    (le_add_of_nonneg_left (by positivity))) hηρ
  rw [← Real.dist_eq]
  refine hΨρ _ ?_
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_lt (htν.trans hηρ') (max_lt (hr.trans hηρ')
    (max_lt (htr _ _ _ l1 h1) (htr _ _ _ l2 h2)))

/-- **Concentration of the spectral statistics at the effective ridge**: any function of the ridge
`t`, the aspect ratio and the two normalised traces at `t` which is continuous at the limit is close
to its value there, uniformly over the roots `t` of the ridge equation. The second trace tends to
`g ν + ν g'`. -/
theorem tendsto_measureReal_ridgeRoot_statistic {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {M : ∀ i, Ω i → Matrix (d i) (d i) ℝ} (hM : ∀ i ω, (M i ω).PosSemidef)
    {N : ι → ℝ} (hN : ∀ᶠ i in l, 0 < N i) {α : ℝ} (hα : 0 < α)
    (hratio : Tendsto (fun i => (Fintype.card (d i) : ℝ) / N i) l (𝓝 α))
    {g : ℝ → ℝ} {g' lam ν ε : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hαg : α * g ν < 1)
    (hνlam : ν * (1 - α * g ν) = lam) (hg : HasDerivAt g g' ν)
    (hfirst : ∀ᶠ t in 𝓝 ν, ∀ τ, 0 < τ → Tendsto (fun i => (μ i).real
      {ω | τ ≤ |𝐅[M i ω, t].trace / Fintype.card (d i) - g t|}) l (𝓝 0))
    {Ψ : ℝ × ℝ × ℝ × ℝ → ℝ} (hΨ : ContinuousAt Ψ (ν, α, g ν, g ν + ν * g')) (hε : 0 < ε) :
    Tendsto (fun i => (μ i).real {ω | ∃ t : ℝ, 0 < t ∧ t - lam = t * 𝐅[M i ω, t].trace / N i ∧
      ε ≤ |Ψ (t, Fintype.card (d i) / N i, 𝐅[M i ω, t].trace / Fintype.card (d i),
        (𝐅[M i ω, t] ^ 2).trace / Fintype.card (d i)) - Ψ (ν, α, g ν, g ν + ν * g')|})
      l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hcard : ∀ᶠ i in l, 0 < (Fintype.card (d i) : ℝ) := by
    filter_upwards [hN, hratio.eventually_const_lt hα] with i hNi h
    have := mul_pos h hNi
    rwa [div_mul_cancel₀ _ hNi.ne'] at this
  set σ := g ν + ν * g' with hσ
  have hsecond (τ : ℝ) (hτ : 0 < τ) : Tendsto (fun i => (μ i).real
      {ω | τ ≤ |(𝐅[M i ω, ν] ^ 2).trace / Fintype.card (d i) - σ|}) l (𝓝 0) :=
    tendsto_measureReal_secondTrace_of_trace μ hM hcard hν hg hfirst hτ
  have hσle : σ ≤ g ν := secondTrace_limit_le μ hM hν hfirst.self_of_nhds hsecond
  have hslope : 0 < 1 - α * σ := by linarith [mul_le_mul_of_nonneg_left hσle hα.le]
  obtain ⟨ρ, hρ, hΨρ⟩ := Metric.continuousAt_iff.1 hΨ ε hε
  set η := min (ν / 2) (ρ / (2 * (8 / ν + 1))) with hηdef
  have hη : 0 < η := lt_min (half_pos hν) (by positivity)
  have hηρ : (8 / ν + 1) * η < ρ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (ν / 2) (ρ / (2 * (8 / ν + 1))))
      (show 0 ≤ 8 / ν + 1 by positivity)
    rw [← hηdef, show (8 / ν + 1) * (ρ / (2 * (8 / ν + 1))) = ρ / 2 by field_simp] at h
    linarith
  obtain ⟨a, b, ha, hab, haν, hbν, hPa, hPb, hfa, hfb⟩ :=
    exists_ridge_bracket hν hg hslope hνlam hfirst hη
  obtain ⟨θ, hθ, hθm⟩ := exists_margin_tolerance hfa hfb
  have hτ : 0 < min θ η := lt_min hθ hη
  have hsum := (((hPa _ hτ).add (hPb _ hτ)).add (hfirst.self_of_nhds η hη)).add (hsecond η hη)
  simp only [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hN, hcard, Metric.tendsto_nhds.1 hratio _ hτ] with i hNi hci hr
  refine (measureReal_mono ?_).trans <| (measureReal_union_le _ _).trans <| add_le_add_left
    ((measureReal_union_le _ _).trans <| add_le_add_left (measureReal_union_le _ _) _) _
  rintro ω ⟨t, ht, hroot, hfar⟩
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hcon
  obtain ⟨⟨⟨a1, b1⟩, e1⟩, e2⟩ := hcon
  rw [Real.dist_eq] at hr
  obtain ⟨hlo, hhi⟩ := hθm _ _ _ (hr.trans_le (min_le_left _ _)) (a1.trans_le (min_le_left _ _))
    (b1.trans_le (min_le_left _ _))
  have hfrac (u : ℝ) : (Fintype.card (d i) : ℝ) / N i *
      (𝐅[M i ω, u].trace / Fintype.card (d i)) = 𝐅[M i ω, u].trace / N i := by
    have := hci.ne'
    field_simp
  simp only [hfrac] at hlo hhi
  have hmem := ridgeRoot_mem_Icc (hM i ω) ht ha hab hNi hroot hlam hlo hhi
  exact hfar.not_gt (abs_statistic_sub_lt_of_mem_Icc (hM i ω) (fun q h => hΨρ h) hν hη
    (min_le_left _ _) hηρ (hr.trans_le (min_le_right _ _)) haν hbν hmem e1 e2)

/-- If a quantity is close to a function `e` of the environment and of a root `t` of an equation,
and `e` at every root is close to `v`, then the quantity is close to `v`. -/
theorem _root_.MeasureTheory.tendsto_lintegral_of_root {ι : Type*} {l : Filter ι}
    {Ω Z : ι → Type*} [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (Z k)]
    {μ : ∀ k, Measure (Ω k)} {ρ : ∀ k, Ω k → Measure (Z k)}
    (hρ : ∀ k ω (B : Set (Z k)), ρ k ω B ≤ 1) {R : ∀ k, Ω k → ℝ → Prop}
    (hR : ∀ k ω, ∃ t, R k ω t) {f : ∀ k, Ω k → Z k → ℝ} {e : ∀ k, Ω k → ℝ → ℝ} {v ε : ℝ}
    (hf : Tendsto (fun k => ∫⁻ ω, ρ k ω {z | ∃ t, R k ω t ∧ ε / 2 ≤ |f k ω z - e k ω t|} ∂μ k)
      l (𝓝 0))
    (he : Tendsto (fun k => μ k {ω | ∃ t, R k ω t ∧ ε / 2 ≤ |e k ω t - v|}) l (𝓝 0)) :
    Tendsto (fun k => ∫⁻ ω, ρ k ω {z | ε ≤ |f k ω z - v|} ∂μ k) l (𝓝 0) := by
  have hsum := hf.add he
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun k => ?_
  set bad := toMeasurable (μ k) {ω | ∃ t, R k ω t ∧ ε / 2 ≤ |e k ω t - v|} with hbad
  calc ∫⁻ ω, ρ k ω {z | ε ≤ |f k ω z - v|} ∂μ k
      ≤ ∫⁻ ω, ρ k ω {z | ∃ t, R k ω t ∧ ε / 2 ≤ |f k ω z - e k ω t|} +
          bad.indicator 1 ω ∂μ k := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ bad
        · rw [Set.indicator_of_mem hω]
          exact (hρ k ω _).trans le_add_self
        refine le_trans (measure_mono fun z hz => ?_) le_self_add
        obtain ⟨t, ht⟩ := hR k ω
        have hclose : |e k ω t - v| < ε / 2 := by
          by_contra h
          exact hω (subset_toMeasurable _ _ ⟨t, ht, not_lt.1 h⟩)
        have hz' : ε ≤ |f k ω z - v| := hz
        have := abs_sub_le (f k ω z) (e k ω t) v
        exact ⟨t, ht, by linarith⟩
    _ = _ := by
        rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_toMeasurable _ _)),
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]

end ProbabilityTheory

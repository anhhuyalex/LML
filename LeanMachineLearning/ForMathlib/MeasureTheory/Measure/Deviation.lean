/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Deviations of a sum of two statistics

If `A` is within `ε/2` of `a₀` and `B` within `ε / (2 (|σ| + 1))` of `b₀`, then `A + σ B` is within
`ε` of `a₀ + σ b₀`. Hence the event `{ε ≤ |A + σ B - (a₀ + σ b₀)|}` is contained in the union of the
two individual deviation events. This is how bias and variance convergence in probability combine
into convergence of the risk.

The statements hold for statistics valued in a real normed space (`measureReal_norm_sub_ge_le`,
`measure_add_smul_deviation_le`, `tendsto_measure_add_smul_deviation`); the real versions with
`|·|` and `*` are corollaries.
-/

@[expose] public section

namespace MeasureTheory

open Filter Topology

/-- A large deviation of a difference forces a deviation of at least one term (for functions
valued in a seminormed group). -/
theorem measureReal_norm_sub_ge_le {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    (μ : Measure α) [IsFiniteMeasure μ] (X Y : α → E) (t : ℝ) :
    μ.real {x | t ≤ ‖X x - Y x‖} ≤
      μ.real {x | t / 2 ≤ ‖X x‖} + μ.real {x | t / 2 ≤ ‖Y x‖} := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
  by_cases hX : t / 2 ≤ ‖X x‖
  · exact Or.inl hX
  right
  by_contra hY
  have htri := norm_sub_le (X x) (Y x)
  linarith [not_le.mp hX, not_le.mp hY]

/-- A large deviation of a difference forces a deviation of at least one term. The real case of
`measureReal_norm_sub_ge_le`. -/
theorem measureReal_abs_sub_ge_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (X Y : α → ℝ) (t : ℝ) :
    μ.real {x | t ≤ |X x - Y x|} ≤
      μ.real {x | t / 2 ≤ |X x|} + μ.real {x | t / 2 ≤ |Y x|} := by
  simpa only [Real.norm_eq_abs] using measureReal_norm_sub_ge_le μ X Y t

/-- **A deviation of `A + σ • B` is a deviation of `A` or of `B`**, for statistics valued in a
real normed space. No sign condition on `ε` is needed: for `ε ≤ 0` the first event on the right is
the whole space. -/
theorem measure_add_smul_deviation_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (A B : α → E) (σ : ℝ) (a₀ b₀ : E) (ε : ℝ) :
    μ {x | ε ≤ ‖A x + σ • B x - (a₀ + σ • b₀)‖} ≤
      μ {x | ε / 2 ≤ ‖A x - a₀‖} + μ {x | ε / (2 * (|σ| + 1)) ≤ ‖B x - b₀‖} := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x hx
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
  by_contra hnot
  simp only [not_or, not_le] at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hσ : 0 < |σ| + 1 := by positivity
  have h3 : |σ| * ‖B x - b₀‖ < ε / 2 := by
    have : |σ| * ‖B x - b₀‖ ≤ (|σ| + 1) * ‖B x - b₀‖ := by
      nlinarith [norm_nonneg (B x - b₀), abs_nonneg σ]
    have h4 : (|σ| + 1) * ‖B x - b₀‖ < ε / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have := mul_lt_mul_of_pos_left h2 hσ
      have e : (|σ| + 1) * (ε / (2 * (|σ| + 1))) = ε / 2 := by field_simp
      linarith
    linarith
  have : ‖A x + σ • B x - (a₀ + σ • b₀)‖ ≤ ‖A x - a₀‖ + |σ| * ‖B x - b₀‖ := by
    calc _ = ‖(A x - a₀) + σ • (B x - b₀)‖ := by rw [smul_sub]; abel_nf
      _ ≤ ‖A x - a₀‖ + ‖σ • (B x - b₀)‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]
  linarith

/-- **A deviation of `A + σ B` is a deviation of `A` or of `B`.** The real case of
`measure_add_smul_deviation_le`. -/
theorem measure_add_mul_deviation_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : α → ℝ) (σ a₀ b₀ : ℝ) (ε : ℝ) :
    μ {x | ε ≤ |A x + σ * B x - (a₀ + σ * b₀)|} ≤
      μ {x | ε / 2 ≤ |A x - a₀|} + μ {x | ε / (2 * (|σ| + 1)) ≤ |B x - b₀|} := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using measure_add_smul_deviation_le μ A B σ a₀ b₀ ε

/-- **Convergence in probability of `A + σ • B`.** If `A_k → a₀` and `B_k → b₀` in probability
(statistics valued in a real normed space), the sum `R_k = A_k + σ • B_k` converges to
`a₀ + σ • b₀` in probability. -/
theorem tendsto_measure_add_smul_deviation {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ k, Measure (α k)) (R A B : ∀ k, α k → E) (σ : ℝ) (a₀ b₀ : E)
    (hR : ∀ k x, R k x = A k x + σ • B k x)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun k => μ k {x | ε ≤ ‖A k x - a₀‖}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun k => μ k {x | ε ≤ ‖B k x - b₀‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => μ k {x | ε ≤ ‖R k x - (a₀ + σ • b₀)‖}) atTop (𝓝 0) := by
  have hsum := (hA (ε / 2) (half_pos hε)).add (hB (ε / (2 * (|σ| + 1))) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  have h := measure_add_smul_deviation_le (μ k) (A k) (B k) σ a₀ b₀ ε
  simpa only [hR] using h

/-- **Convergence in probability of `A + σ B`.** If `A_k → a₀` and `B_k → b₀` in probability, the
sum `R_k = A_k + σ B_k` converges to `a₀ + σ b₀` in probability. The real case of
`tendsto_measure_add_smul_deviation`. -/
theorem tendsto_measure_add_mul_deviation {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (μ : ∀ k, Measure (α k)) (R A B : ∀ k, α k → ℝ) (σ a₀ b₀ : ℝ)
    (hR : ∀ k x, R k x = A k x + σ * B k x)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun k => μ k {x | ε ≤ |A k x - a₀|}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun k => μ k {x | ε ≤ |B k x - b₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => μ k {x | ε ≤ |R k x - (a₀ + σ * b₀)|}) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    tendsto_measure_add_smul_deviation μ R A B σ a₀ b₀ (by simpa only [smul_eq_mul] using hR)
      (by simpa only [Real.norm_eq_abs] using hA) (by simpa only [Real.norm_eq_abs] using hB) hε

section SymmDiffTails

open scoped ENNReal NNReal symmDiff

/-- A measure dominated by a multiple of a second measure changes by at most that multiple
of the second measure of the symmetric difference. `μ` need not be finite: as `μ (s ∆ t) < ∞`,
either both `μ s` and `μ t` are finite or both are infinite (and then both real parts are `0`). -/
theorem abs_measureReal_sub_le_mul_measureReal_symmDiff {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {C : ℝ≥0} (hμ : μ ≤ C • ν) {s t : Set α}
    (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ) (h : ν (s ∆ t) ≠ ∞) :
    |μ.real s - μ.real t| ≤ C * ν.real (s ∆ t) := by
  have hle := hμ (s ∆ t)
  rw [smul_apply] at hle
  have hst : μ (s ∆ t) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h) hle
  have htop : ∀ {u v : Set α}, μ (u ∆ v) ≠ ∞ → μ u = ∞ → μ v = ∞ := fun {u v} huv hu => by
    by_contra hv
    refine hu.not_lt ((measure_mono (fun x hx => ?_)).trans_lt
      ((measure_union_le v (u ∆ v)).trans_lt (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hv,
        lt_top_iff_ne_top.2 huv⟩)))
    by_cases hxv : x ∈ v
    · exact Or.inl hxv
    · exact Or.inr (Or.inl ⟨hx, hxv⟩)
  by_cases hs' : μ s = ∞
  · have ht' : μ t = ∞ := htop hst hs'
    simp only [measureReal_def, hs', ht', ENNReal.toReal_top, sub_self, abs_zero]
    positivity
  have ht' : μ t ≠ ∞ := fun ht' => hs' (htop (by rwa [symmDiff_comm]) ht')
  refine (abs_measureReal_sub_le_measureReal_symmDiff' hs ht hs' ht').trans ?_
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top h) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]

/-- A measure on `ℝ` bounded by `C • volume` has `C`-Lipschitz upper tails (no finiteness is
needed; an infinite tail is infinite at every level and has real part `0`). -/
theorem abs_measureReal_Ici_sub_le {μ : Measure ℝ} {C : ℝ≥0}
    (hμ : μ ≤ C • volume) (s t : ℝ) :
    |μ.real (Set.Ici s) - μ.real (Set.Ici t)| ≤ C * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this t s (le_of_not_ge hst)
  have hd : Set.Ici s ∆ Set.Ici t = Set.Ico s t := by
    rw [Set.symmDiff_def, Set.sdiff_eq_empty.2 (Set.Ici_subset_Ici.2 hst), Set.union_empty,
      Set.Ici_sdiff_Ici]
  refine (abs_measureReal_sub_le_mul_measureReal_symmDiff hμ
    measurableSet_Ici.nullMeasurableSet measurableSet_Ici.nullMeasurableSet
    (by rw [hd]; exact (measure_Ico_lt_top (μ := volume)).ne)).trans_eq ?_
  rw [hd, Real.volume_real_Ico_of_le hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]

end SymmDiffTails

end MeasureTheory

end

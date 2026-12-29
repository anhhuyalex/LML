/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingPlusBoundary
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
public import TauCeti.Probability.Gibbs.Ising.PlusState

/-!
# The two sides of the Ising critical temperature

For `β ≥ 0` the zero-field Ising model on `ℤ^d` has exactly one Gibbs measure if and only if the
plus state has no magnetization, and the magnetization of the plus state is nondecreasing in `β`
and in the field. Hence the Gibbs measure is unique at every `β` below Tau Ceti's
`isingCriticalBeta d`, and the spontaneous magnetization is positive at every `β` above it.

The criterion holds at any field: the minus and plus states bracket every Gibbs measure, and
`∑_{i ∈ A} 1_{σ_i = 1} - 1_{σ_A = 1}` is nondecreasing in the spins, so two ordered states with
the same one-site marginals agree. Monotonicity is Ginibre's comparison inequality, applied to the
finite volume with plus boundary condition, which is the Ising model on the induced graph with an
extra field `β` for each neighbour outside the volume.

## Main results

* `TauCeti.existsUnique_isIsingGibbs_iff`: uniqueness if and only if the plus and minus states
  agree at one site.
* `TauCeti.IsPlusState.integral_spin_mono`: the magnetization is monotone in `β` and `h`.
* `TauCeti.existsUnique_isIsingGibbs_of_lt_criticalBeta`: uniqueness below `β_c(d)`.
* `TauCeti.IsPlusState.integral_spin_pos_of_criticalBeta_lt`: positive magnetization above it.

## References

* J. L. Lebowitz, A. Martin-Löf, Comm. Math. Phys. 25 (1972), 276–282.
* J. Ginibre, Comm. Math. Phys. 16 (1970), 310–328.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Theorems 3.25 and 3.28.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function
open scoped Topology ENNReal

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : ↥Δ → Site d) (latticeGraph d))

/-- The number of neighbours of `v` outside `Δ`. -/
local notation "∂#[" Δ ", " v "]" =>
  (Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v \ Δ))

/-- The configuration equal to `σ` in `Δ` and plus outside. -/
local notation "X[" Δ ", " σ "]" =>
  (updateFinset (⊥ : Site d → Bool) Δ fun v ↦ decide (σ v = -1))

/-- Ginibre's comparison in finite volume: with plus boundary condition the magnetization is
nonnegative and nondecreasing in `β` and in the field. -/
private lemma abs_integral_spin_gibbsDistribution_le {β₁ β₂ h₁ h₂ : ℝ} (hβ : 0 ≤ β₁)
    (hββ : β₁ ≤ β₂) (hh : 0 ≤ h₁) (hhh : h₁ ≤ h₂) {Δ : Finset (Site d)} (h0 : (0 : Site d) ∈ Δ) :
    |∫ x, spin x 0 ∂(isingPotential d β₁ h₁).gibbsDistribution Δ ⊥| ≤
      ∫ x, spin x 0 ∂(isingPotential d β₂ h₂).gibbsDistribution Δ ⊥ := by
  classical
  have hspin (σ : Δ → ℤˣ) : spin X[Δ, σ] 0 = (σ ⟨0, h0⟩ : ℤ) := by
    rw [spin_def, updateFinset_def]
    beta_reduce
    rw [dite_eq_left h0]
    rcases Int.units_eq_one_or (σ ⟨0, h0⟩) with h | h <;>
      simp [h, show (1 : ℤˣ) ≠ -1 by decide]
  simp only [integral_gibbsDistribution_isingPotential_bot, hspin]
  refine abs_integral_tilted_isingEnergy_le (G := 𝔾[Δ]) (G' := 𝔾[Δ]) le_rfl (fun v ↦ ?_)
    (fun _ _ ↦ hβ.trans hββ) (fun _ _ ↦ (abs_of_nonneg hβ).trans_le hββ)
    (Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨0, h0⟩)
  rw [abs_of_nonneg (add_nonneg hh (mul_nonneg hβ (Nat.cast_nonneg _)))]
  exact add_le_add hhh (mul_le_mul_of_nonneg_right hββ (Nat.cast_nonneg _))

/-- The spin at a site in terms of the indicator of the event that it is `+1`. -/
theorem spin_eq_indicator_plusOn (ω : IsingConfig d) (i : Site d) :
    spin ω.val i = 2 * (plusOn {i}).indicator 1 ω - 1 := by
  rw [spin_def]
  by_cases h : ω ∈ plusOn ({i} : Finset (Site d))
  · rw [Set.indicator_of_mem h, mem_plusOn.1 h i (mem_singleton_self _)]
    norm_num
  · have h' : ω.val i = true := by
      rw [mem_plusOn] at h
      simpa using h
    rw [Set.indicator_of_notMem h, h']
    norm_num

/-- The expectation of the spin at a site is `2 P(σ_i = +1) - 1`. -/
theorem integral_spin_eq_two_mul_sub_one (μ : Measure (IsingConfig d)) [IsProbabilityMeasure μ]
    (i : Site d) : ∫ ω, spin ω.val i ∂μ = 2 * μ.real (plusOn {i}) - 1 := by
  simp_rw [spin_eq_indicator_plusOn _ i]
  rw [integral_sub (((integrable_const _).indicator (measurableSet_plusOn _)).const_mul 2)
    (integrable_const _), integral_const_mul, integral_indicator_one (measurableSet_plusOn _),
    integral_const, probReal_univ, one_smul]

/-- The finite-volume magnetizations with plus boundary condition converge to those of the plus
state. -/
theorem IsPlusState.tendsto_integral_spin {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) {Δ : ℕ → Finset (Site d)}
    (hΔ : Tendsto Δ atTop atTop) (i : Site d) :
    Tendsto (fun n ↦ ∫ x, spin x i ∂(isingPotential d β h).gibbsDistribution (Δ n) ⊥) atTop
      (𝓝 (∫ ω, spin ω.val i ∂μ)) := by
  have := hμ.isProbabilityMeasure
  have hA : plusOn ({i} : Finset (Site d)) =
      Subtype.val ⁻¹' (cylinder (α := fun _ : Site d ↦ Bool) {i} {fun _ ↦ false}) := by
    ext ω
    simp [mem_plusOn, funext_iff]
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ((isPlusState_def.1 hμ).2 Δ hΔ _
    (cylinder_mem_measurableCylinders (α := fun _ : Site d ↦ Bool) {i} {fun _ ↦ false}
      (Set.toFinite _).measurableSet))
  rw [← hA] at hlim
  rw [integral_spin_eq_two_mul_sub_one]
  refine ((hlim.const_mul 2).sub_const 1).congr fun n ↦ ?_
  have h1 := integral_isingKernel (β := β) (h := h) (Δ n) (plusConfig d)
    (fun ω ↦ spin ω.val i)
  rw [plusConfig_val, integral_spin_eq_two_mul_sub_one] at h1
  exact h1

/-- **The magnetization of the plus state is the least one**: it is at most the magnetization at
any site of any volume with plus boundary condition. -/
theorem IsPlusState.integral_spin_le_integral_gibbsDistribution (hβ : 0 ≤ β)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) (Δ : Finset (Site d)) (x : Site d) :
    ∫ ω, spin ω.val 0 ∂μ ≤ ∫ ω, spin ω x ∂(isingPotential d β h).gibbsDistribution Δ ⊥ := by
  have := hμ.isProbabilityMeasure
  have hsite : ∫ ω, spin ω.val 0 ∂μ = ∫ ω, spin ω.val x ∂μ := by
    have hx : μ.real (plusOn {x}) = μ.real (plusOn {0}) := by
      conv_rhs => rw [← hμ.map_translate x]
      rw [map_measureReal_apply (measurable_translate x) (measurableSet_plusOn _)]
      congr 1
      ext ω
      simp [mem_plusOn]
    rw [integral_spin_eq_two_mul_sub_one, integral_spin_eq_two_mul_sub_one, hx]
  have hvol (Δ' : Finset (Site d)) : ∫ ω, spin ω x ∂(isingPotential d β h).gibbsDistribution Δ' ⊥ =
      2 * ∫ ω, (plusOn {x}).indicator 1 ω ∂isingKernel d β h Δ' (plusConfig d) - 1 := by
    have h1 := integral_isingKernel (β := β) (h := h) Δ' (plusConfig d) fun ω ↦ spin ω.val x
    rw [plusConfig_val, integral_spin_eq_two_mul_sub_one] at h1
    rw [integral_indicator_one (measurableSet_plusOn _)]
    exact h1.symm
  obtain ⟨V, hV⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  rw [hsite]
  refine le_of_tendsto (hμ.tendsto_integral_spin hV x) ?_
  filter_upwards [hV.eventually_ge_atTop Δ] with n hn
  rw [hvol, hvol]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (isingKernel_plus_antitone hβ h hn (antitone_indicator_plusOn {x})) zero_le_two) _

/-- **The magnetization of the plus state is nondecreasing in `β` and in the field.** -/
theorem IsPlusState.integral_spin_mono {β₁ β₂ h₁ h₂ : ℝ} (hβ : 0 ≤ β₁) (hββ : β₁ ≤ β₂)
    (hh : 0 ≤ h₁) (hhh : h₁ ≤ h₂) {μ₁ μ₂ : Measure (IsingConfig d)}
    (hμ₁ : IsPlusState d β₁ h₁ μ₁) (hμ₂ : IsPlusState d β₂ h₂ μ₂) :
    ∫ ω, spin ω.val 0 ∂μ₁ ≤ ∫ ω, spin ω.val 0 ∂μ₂ := by
  obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine le_of_tendsto_of_tendsto (hμ₁.tendsto_integral_spin hΔ 0)
    (hμ₂.tendsto_integral_spin hΔ 0) ?_
  filter_upwards [hΔ.eventually_ge_atTop {0}] with n hn
  exact (le_abs_self _).trans
    (abs_integral_spin_gibbsDistribution_le hβ hββ hh hhh (singleton_subset_iff.1 hn))

/-- With nonnegative field the magnetization of the plus state is nonnegative. -/
theorem IsPlusState.integral_spin_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) :
    0 ≤ ∫ ω, spin ω.val 0 ∂μ := by
  obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine ge_of_tendsto (hμ.tendsto_integral_spin hΔ 0) ?_
  filter_upwards [hΔ.eventually_ge_atTop {0}] with n hn
  exact (abs_nonneg _).trans (abs_integral_spin_gibbsDistribution_le hβ le_rfl hh le_rfl
    (singleton_subset_iff.1 hn))

/-- The masses of the one-site events in a translation-invariant measure are all equal. -/
private lemma real_plusOn_singleton {μ : Measure (IsingConfig d)}
    (hμ : ∀ a : Site d, μ.map (translate a) = μ) (i : Site d) :
    μ.real (plusOn {i}) = μ.real (plusOn {0}) := by
  conv_rhs => rw [← hμ i]
  rw [map_measureReal_apply (measurable_translate i) (measurableSet_plusOn _)]
  congr 1
  ext ω
  simp [mem_plusOn]

/-- `∑_{i ∈ A} 1_{σ_i = 1} - 1_{σ_A = 1}`, which is nondecreasing in the spins. -/
local notation "γ[" A "]" =>
  (fun ω ↦ (∑ i ∈ A, Set.indicator (plusOn (Singleton.singleton i)) (1 : IsingConfig d → ℝ) ω) -
    Set.indicator (plusOn A) (1 : IsingConfig d → ℝ) ω)

private lemma antitone_sum_indicator_sub (A : Finset (Site d)) : Antitone γ[A] := fun ω ω' hω ↦ by
  have hmono (i : Site d) : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω' ≤
      (plusOn {i}).indicator 1 ω := antitone_indicator_plusOn {i} hω
  have hsum := sum_le_sum fun i (_ : i ∈ A) ↦ hmono i
  by_cases hA : ω' ∈ plusOn A
  · have hA' : ω ∈ plusOn A := mem_plusOn_of_le hω hA
    simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hA']
    exact sub_le_sub_right hsum _
  by_cases hA' : ω ∈ plusOn A
  · obtain ⟨i, hi, hi'⟩ : ∃ i ∈ A, ω'.val i ≠ false := by
      simpa only [mem_plusOn, not_forall, exists_prop] using hA
    have h0 : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω' = 0 :=
      Set.indicator_of_notMem (fun h ↦ hi' (mem_plusOn.1 h i (mem_singleton_self i))) _
    have h1 : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω = 1 :=
      Set.indicator_of_mem (mem_plusOn.2 fun j hj ↦
        mem_singleton.1 hj ▸ mem_plusOn.1 hA' i hi) _
    have key : (1 : ℝ) ≤ ∑ j ∈ A, ((plusOn {j}).indicator (1 : IsingConfig d → ℝ) ω -
        (plusOn {j}).indicator 1 ω') := by
      refine le_trans (by rw [h0, h1, sub_zero]) (single_le_sum
        (f := fun j ↦ (plusOn {j}).indicator (1 : IsingConfig d → ℝ) ω -
          (plusOn {j}).indicator 1 ω') (fun j _ ↦ sub_nonneg.2 (hmono j)) hi)
    rw [sum_sub_distrib] at key
    simp only [Set.indicator_of_notMem hA, Set.indicator_of_mem hA', Pi.one_apply]
    linarith
  · simp only [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA']
    exact sub_le_sub_right hsum _

private lemma isLocal_sum_indicator_sub (A : Finset (Site d)) : IsLocal γ[A] :=
  isLocal_def.2 ⟨A, fun ω ω' hω ↦ by
    have hmem (B : Finset (Site d)) (hB : B ⊆ A) : ω ∈ plusOn B ↔ ω' ∈ plusOn B := by
      simp only [mem_plusOn]
      exact forall₂_congr fun i hi ↦ by rw [hω i (hB hi)]
    have hind (B : Finset (Site d)) (hB : B ⊆ A) :
        (plusOn B).indicator (1 : IsingConfig d → ℝ) ω = (plusOn B).indicator 1 ω' := by
      by_cases h : ω ∈ plusOn B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem B hB).1 h), Pi.one_apply,
          Pi.one_apply]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem B hB).2 h)]
    exact congrArg₂ (· - ·) (sum_congr rfl fun i hi ↦ hind _ (singleton_subset_iff.2 hi))
      (hind A subset_rfl)⟩

/-- A Gibbs measure with the one-site marginals of the plus state is the plus state. -/
private lemma eq_of_real_plusOn_singleton_eq (hβ : 0 ≤ β) {μ ν : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) (hν : IsIsingGibbs d β h ν)
    (h1 : ∀ i : Site d, ν.real (plusOn {i}) = μ.real (plusOn {i})) : ν = μ := by
  have := hμ.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  refine measure_ext_of_plusOn fun A ↦ le_antisymm (hν.measure_plusOn_le hβ hμ A) ?_
  have hint (ρ : Measure (IsingConfig d)) [IsProbabilityMeasure ρ] :
      ∫ ω, γ[A] ω ∂ρ = (∑ i ∈ A, ρ.real (plusOn {i})) - ρ.real (plusOn A) := by
    have hi (B : Finset (Site d)) : Integrable ((plusOn B).indicator (1 : IsingConfig d → ℝ)) ρ :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_plusOn B)
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hi _) (hi A),
      integral_finsetSum _ fun i _ ↦ hi _, integral_indicator_one (measurableSet_plusOn _)]
    simp only [integral_indicator_one (measurableSet_plusOn _)]
  have hle := hν.integral_le_of_isPlusState hβ hμ (antitone_sum_indicator_sub A)
    (isLocal_sum_indicator_sub A)
  rw [hint, hint, sum_congr rfl fun i _ ↦ h1 i, sub_le_sub_iff_left] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hle

/-- **The uniqueness criterion.** For `β ≥ 0` there is exactly one Gibbs measure if and only if
the plus and minus states give the same probability to the spin at the origin being `+1`. -/
theorem existsUnique_isIsingGibbs_iff (hβ : 0 ≤ β) {μp μm : Measure (IsingConfig d)}
    (hp : IsPlusState d β h μp) (hm : IsMinusState d β h μm) :
    (∃! ν, IsIsingGibbs d β h ν) ↔ μp.real (plusOn {0}) = μm.real (plusOn {0}) := by
  refine ⟨fun huniq ↦ by rw [huniq.unique hp.isIsingGibbs hm.isIsingGibbs], fun heq ↦
    ⟨μp, hp.isIsingGibbs, fun ν hν ↦ eq_of_real_plusOn_singleton_eq hβ hp hν fun i ↦ ?_⟩⟩
  have := hp.isProbabilityMeasure
  have := hm.isProbabilityMeasure
  have := (isIsingGibbs_def.1 hν).1
  have hbr := hν.integral_between hβ h hp hm (antitone_indicator_plusOn {i})
    (isLocal_indicator_plusOn {i})
  simp only [integral_indicator_one (measurableSet_plusOn _)] at hbr
  have htm : ∀ a : Site d, μm.map (translate a) = μm := by
    obtain ⟨μ', hμ', -, ht⟩ := exists_isPlusState (d := d) hβ (-h)
    have hμm := hμ'.isMinusState_map_spinFlip
    rw [neg_neg] at hμm
    exact fun a ↦ hm.unique hμm ▸ hμm.map_translate a
  have hpi := real_plusOn_singleton hp.map_translate i
  have hmi := real_plusOn_singleton htm i
  exact le_antisymm hbr.2 (by rw [hpi, heq, ← hmi]; exact hbr.1)

/-- At zero field there is exactly one Gibbs measure if and only if the plus state has no
magnetization. -/
theorem existsUnique_isIsingGibbs_iff_integral_spin_eq_zero (hβ : 0 ≤ β)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) :
    (∃! ν, IsIsingGibbs d β 0 ν) ↔ ∫ ω, spin ω.val 0 ∂μ = 0 := by
  have := hμ.isProbabilityMeasure
  have hm := hμ.isMinusState_map_spinFlip
  rw [neg_zero] at hm
  have hflip : (μ.map spinFlip).real (plusOn {0}) = 1 - μ.real (plusOn {0}) := by
    rw [map_measureReal_apply measurable_spinFlip (measurableSet_plusOn _),
      ← probReal_compl_eq_one_sub (measurableSet_plusOn _)]
    congr 1
    ext ω
    simp [mem_plusOn, spinFlip_apply]
  rw [existsUnique_isIsingGibbs_iff hβ hμ hm, hflip, integral_spin_eq_two_mul_sub_one]
  constructor <;> intro h <;> linarith

/-- **Uniqueness below the critical temperature.** -/
theorem existsUnique_isIsingGibbs_of_lt_criticalBeta (hβ : 0 ≤ β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) : ∃! ν, IsIsingGibbs d β 0 ν := by
  rw [isingCriticalBeta_def] at hc
  simp only [lt_iSup_iff] at hc
  obtain ⟨β', hβ', huniq, hlt⟩ := hc
  have hle : β ≤ β' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ 0
  obtain ⟨μ', hμ', -⟩ := exists_isPlusState (d := d) hβ' 0
  rw [existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ]
  refine le_antisymm ?_ (hμ.integral_spin_nonneg hβ le_rfl)
  exact (IsPlusState.integral_spin_mono hβ hle le_rfl le_rfl hμ hμ').trans_eq
    ((existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ' hμ').1 huniq)

/-- **Spontaneous magnetization above the critical temperature.** -/
theorem IsPlusState.integral_spin_pos_of_criticalBeta_lt
    (hc : isingCriticalBeta d < ENNReal.ofReal β) {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β 0 μ) : 0 < ∫ ω, spin ω.val 0 ∂μ := by
  have hβ : 0 ≤ β := (ENNReal.ofReal_pos.1 (pos_of_gt hc)).le
  refine (hμ.integral_spin_nonneg hβ le_rfl).lt_of_ne fun h ↦ ?_
  exact not_existsUnique_isIsingGibbs hc
    ((existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ).2 h.symm)

end TauCeti

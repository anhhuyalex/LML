/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
public import LeanMachineLearning.ForMathlib.Probability.RandomCluster.Ising

/-!
# The Ising critical point is the random-cluster critical point

In a finite volume `Δ ⊆ ℤ^d` with wired boundary the random-cluster model has the bonds of `Δ`,
open with weight `p`, and one bond from each site `v` to a ghost, which stands for the `n` bonds
leaving `Δ` at `v` and is open with weight `1 - (1 - p) ^ n`. The probability that the origin is
connected to the ghost is the magnetization of the Ising model with plus boundary at inverse
temperature `β`, where `p = 1 - exp (-2 β)`. Its limit `θ (p)` over the volumes is the wired
percolation density, and `p_c = sup {p | θ (p) = 0}` satisfies `β_c = -log (1 - p_c) / 2`.

## Main results

* `TauCeti.integral_spin_gibbsDistribution_eq_wiredConnectionProb`: Edwards-Sokal in a volume.
* `TauCeti.IsPlusState.tendsto_wiredConnectionProb`: the limit over the volumes is the
  magnetization of the plus state.
* `TauCeti.isingCriticalBeta_eq_neg_log_one_sub_randomClusterCriticalPoint`: the two critical
  points agree for `d ≥ 2`.

## References

* C. M. Fortuin, P. W. Kasteleyn, *On the random-cluster model. I*, Physica 57 (1972), 536-564.
* M. Aizenman, J. T. Chayes, L. Chayes, C. M. Newman, *Discontinuity of the magnetization in
  one-dimensional `1/|x-y|²` Ising and Potts models*, J. Stat. Phys. 50 (1988), 1-40.
* G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapters 4 and 5.
* H. Duminil-Copin, *Lectures on the Ising and Potts models on the hypercubic lattice* (2017).

Atlas states the identity of the critical points as `isingBetaC_eq_fkPc_of_two_le`; the proof here
is independent of it.
-/

public section

open Finset Filter MeasureTheory Real SimpleGraph TauCeti
open scoped Topology

namespace TauCeti

variable {d : ℕ} {β : ℝ}

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : ↥Δ → Site d) (latticeGraph d))

/-- The number of neighbours of `v` outside `Δ`. -/
local notation "∂#[" Δ ", " v "]" =>
  (Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v \ Δ))

/-- The bonds of the volume `Δ` with wired boundary. -/
local notation "E[" Δ "]" =>
  (Sum.elim (fun e : SimpleGraph.edgeSet 𝔾[Δ] ↦ Sym2.map some (Subtype.val e))
    fun v : ↥Δ ↦ s(none, some v))

/-- The weights of the bonds with wired boundary. -/
local notation "P[" Δ ", " p "]" =>
  (Sum.elim (fun _ : SimpleGraph.edgeSet 𝔾[Δ] ↦ p)
    fun v : ↥Δ ↦ 1 - (1 - p) ^ ∂#[Δ, Subtype.val v])

open scoped Classical in
/-- The probability that `x` is connected to the boundary in the random-cluster model with two
colours in the volume `Δ` with wired boundary. It is `1` for `x` outside `Δ`. -/
noncomputable def wiredConnectionProb (p : ℝ) (Δ : Finset (Site d)) (x : Site d) : ℝ :=
  if hx : x ∈ Δ then
    (∑ A with (SimpleGraph.fromEdgeSet (E[Δ] '' SetLike.coe A)).Reachable (some ⟨x, hx⟩) none,
      RandomCluster.weight E[Δ] P[Δ, p] 2 A) / ∑ A, RandomCluster.weight E[Δ] P[Δ, p] 2 A
  else 1

/-- **Edwards-Sokal with wired boundary**: the magnetization with plus boundary is the probability
of a connection to the boundary. -/
theorem integral_spin_gibbsDistribution_eq_wiredConnectionProb (β : ℝ) {Δ : Finset (Site d)}
    {x : Site d} (hx : x ∈ Δ) :
    ∫ ω, spin ω x ∂(isingPotential d β 0).gibbsDistribution Δ ⊥ =
      wiredConnectionProb (1 - exp (-2 * β)) Δ x := by
  classical
  have hspin (σ : Δ → ℤˣ) :
      spin (Function.updateFinset ⊥ Δ fun v ↦ decide (σ v = -1)) x = (σ ⟨x, hx⟩ : ℤ) := by
    rw [spin_def, Function.updateFinset_def]
    beta_reduce
    rw [dite_eq_left hx]
    rcases Int.units_eq_one_or (σ ⟨x, hx⟩) with h | h <;>
      simp [h, show (1 : ℤˣ) ≠ -1 by decide]
  have hP : (Sum.elim (fun e : (𝔾[Δ]).edgeSet ↦ 1 - exp (-2 * (fun _ ↦ β) e.val))
      fun v : Δ ↦ 1 - exp (-2 * (0 + β * ∂#[Δ, v.val]))) = P[Δ, 1 - exp (-2 * β)] := by
    refine congrArg (Sum.elim _) (funext fun v ↦ ?_)
    rw [sub_sub_cancel, ← exp_natCast_mul]
    ring_nf
  rw [integral_gibbsDistribution_isingPotential_bot, wiredConnectionProb, dite_eq_left hx]
  simp only [hspin]
  rw [RandomCluster.integral_spin_tilted_isingEnergy, hP]

/-- **The limit of the wired connection probabilities is the magnetization** of the plus state. -/
theorem IsPlusState.tendsto_wiredConnectionProb {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β 0 μ) (x : Site d) :
    Tendsto (fun Δ : Finset (Site d) ↦ wiredConnectionProb (1 - exp (-2 * β)) Δ x) atTop
      (𝓝 (∫ ω, spin ω.val x ∂μ)) := by
  refine tendsto_of_seq_tendsto fun Δ hΔ ↦ (hμ.tendsto_integral_spin hΔ x).congr' ?_
  filter_upwards [hΔ.eventually_ge_atTop {x}] with n hn
  exact integral_spin_gibbsDistribution_eq_wiredConnectionProb β (singleton_subset_iff.1 hn)

/-- The wired percolation density: the limit of the probabilities that the origin is connected to
the boundary. -/
noncomputable def wiredPercolationDensity (d : ℕ) (p : ℝ) : ℝ :=
  limUnder atTop fun Δ : Finset (Site d) ↦ wiredConnectionProb p Δ 0

/-- The critical point of the random-cluster model with two colours on `ℤ^d`. -/
noncomputable def randomClusterCriticalPoint (d : ℕ) : ℝ :=
  sSup {p ∈ Set.Ico 0 1 | wiredPercolationDensity d p = 0}

/-- At zero field there is one Gibbs measure if and only if the wired measure does not
percolate. -/
theorem existsUnique_isIsingGibbs_iff_wiredPercolationDensity_eq_zero (hβ : 0 ≤ β) :
    (∃! ν, IsIsingGibbs d β 0 ν) ↔ wiredPercolationDensity d (1 - exp (-2 * β)) = 0 := by
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ 0
  rw [existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ, wiredPercolationDensity,
    (hμ.tendsto_wiredConnectionProb 0).limUnder_eq]

/-- **The critical point of the Ising model is that of the random-cluster model**:
`β_c = -log (1 - p_c) / 2` for `d ≥ 2`. -/
theorem isingCriticalBeta_eq_neg_log_one_sub_randomClusterCriticalPoint (hd : 2 ≤ d) :
    isingCriticalBeta d = ENNReal.ofReal (-log (1 - randomClusterCriticalPoint d) / 2) := by
  set U : Set ℝ := {β | 0 ≤ β ∧ ∃! ν, IsIsingGibbs d β 0 ν} with hU
  set f : ℝ → ℝ := fun β ↦ 1 - exp (-2 * β) with hf
  have hfm : Monotone f := fun a b hab ↦ by
    simp only [hf]
    gcongr 1 - exp ?_
    linarith
  have htop := (isingCriticalBeta_lt_top (d := d) hd).ne
  have hle {β : ℝ} (hβ : β ∈ U) : ENNReal.ofReal β ≤ isingCriticalBeta d := by
    rw [isingCriticalBeta_def]
    exact le_iSup_of_le β (le_iSup₂_of_le hβ.1 hβ.2 le_rfl)
  have hbdd : BddAbove U := ⟨(isingCriticalBeta d).toReal,
    fun β hβ ↦ (ENNReal.ofReal_le_iff_le_toReal htop).1 (hle hβ)⟩
  have hne : U.Nonempty := ⟨0, le_rfl, existsUnique_isIsingGibbs_of_lt_criticalBeta le_rfl
    (by rw [ENNReal.ofReal_zero]; exact isingCriticalBeta_pos d)⟩
  have hsup : isingCriticalBeta d = ENNReal.ofReal (sSup U) := by
    refine le_antisymm ?_ ?_
    · refine (isingCriticalBeta_le_iff).2 fun β hβ h ↦ ?_
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨hβ, h⟩)
    refine (ENNReal.ofReal_le_iff_le_toReal htop).2 (csSup_le hne fun β hβ ↦ ?_)
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 (hle hβ)
  have himage : {p ∈ Set.Ico 0 1 | wiredPercolationDensity d p = 0} = f '' U := by
    ext p
    constructor
    · rintro ⟨⟨hp0, hp1⟩, hθ⟩
      have hβ : 0 ≤ -log (1 - p) / 2 := by
        have := log_nonpos (sub_nonneg.2 hp1.le) (sub_le_self 1 hp0)
        linarith
      have hfp : f (-log (1 - p) / 2) = p := by
        simp only [hf]
        rw [show -2 * (-log (1 - p) / 2) = log (1 - p) by ring, exp_log (sub_pos.2 hp1),
          sub_sub_cancel]
      refine ⟨_, ⟨hβ, ?_⟩, hfp⟩
      rw [existsUnique_isIsingGibbs_iff_wiredPercolationDensity_eq_zero hβ]
      exact (congrArg _ hfp).trans hθ
    · rintro ⟨β, ⟨hβ, huniq⟩, rfl⟩
      refine ⟨⟨?_, sub_lt_self 1 (exp_pos _)⟩,
        (existsUnique_isIsingGibbs_iff_wiredPercolationDensity_eq_zero hβ).1 huniq⟩
      have := exp_le_one_iff.2 (show -2 * β ≤ 0 by linarith)
      exact sub_nonneg.2 this
  have hpc : randomClusterCriticalPoint d = f (sSup U) := by
    rw [randomClusterCriticalPoint, himage]
    exact (hfm.map_csSup_of_continuousAt (by fun_prop) hne hbdd).symm
  rw [hsup, hpc]
  simp only [hf, sub_sub_cancel, log_exp]
  congr 1
  ring

end TauCeti

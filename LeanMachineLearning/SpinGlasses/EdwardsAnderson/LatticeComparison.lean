/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BoxPi
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.LatticeCube
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CartesianProduct
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.Superadditivity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The Edwards–Anderson model on `ℤ^d` in large dimension

The free energy of the Edwards–Anderson model on a discrete torus of dimension `d` is close to the
free energy of the Sherrington–Kirkpatrick model, uniformly in the side lengths. A cube of `ℤ^d`
with free boundary conditions misses only a small proportion of the edges of the torus. So the bound
also holds for the limit of the free energies on large cubes.

## Main results

* `SpinGlasses.abs_edwardsAndersonFreeEnergy_torus_sub_top_le`: the bound for tori.
* `SpinGlasses.abs_edwardsAndersonFreeEnergy_torus_sub_cube_le`: tori and cubes.
* `SpinGlasses.abs_sub_le_of_tendsto_edwardsAndersonFreeEnergy_latticeGraph`: the bound in infinite
  volume.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], Theorem 1.1. There the limit of the Sherrington–Kirkpatrick model is
  written as the Parisi formula.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace SpinGlasses

/-- **The Edwards–Anderson model on a torus,** possibly with sides `L i ≥ 3` of different lengths:
in dimension `D ≥ 3` its free energy at `β / √(2 D)` differs from the free energy of the
Sherrington–Kirkpatrick model with the same number of spins by at most `(1 + 6 β²) √(log D / D)`. -/
theorem abs_edwardsAndersonFreeEnergy_torus_sub_top_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 3 ≤ Fintype.card ι) {L : ι → ℕ} (hL : ∀ i, 3 ≤ L i)
    [Fintype (SimpleGraph.boxPi fun i => SimpleGraph.cycleGraph (L i)).edgeSet] (β : ℝ) :
    |edwardsAndersonFreeEnergy (SimpleGraph.boxPi fun i => SimpleGraph.cycleGraph (L i))
        (gaussianReal 0 1) (β / √(2 * Fintype.card ι)) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph (∀ i, Fin (L i))) (gaussianReal 0 1)
        (β / √(Fintype.card (∀ i, Fin (L i))))| ≤
        (1 + 6 * β ^ 2) * √(log (Fintype.card ι) / Fintype.card ι) := by
  have (i : ι) : NeZero (L i) := ⟨by have := hL i; omega⟩
  rw [mul_comm (2 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 2)]
  exact abs_edwardsAndersonFreeEnergy_boxPi_sub_top_le hι
    (fun i => TauCeti.isVertexTransitive_cycleGraph (L i))
    (fun i => SimpleGraph.isRegularOfDegree_cycleGraph (hL i)) two_pos β

/-- **The boundary conditions matter little.** For couplings with the mean zero, the free energies
of the Edwards–Anderson model on the torus of side `n ≥ 3` and on the cube of side `n` in `ℤ^d` with
free boundary conditions differ by at most `(d / n) |t| 𝔼 |g|`. -/
theorem abs_edwardsAndersonFreeEnergy_torus_sub_cube_le {d n : ℕ} (hn : 3 ≤ n)
    [Fintype (SimpleGraph.boxPi fun _ : Fin d => SimpleGraph.cycleGraph n).edgeSet]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun x => x) μ)
    (h0 : ∫ x, x ∂μ = 0) (t : ℝ) :
    |edwardsAndersonFreeEnergy (SimpleGraph.boxPi fun _ : Fin d => SimpleGraph.cycleGraph n) μ t -
      edwardsAndersonFreeEnergy (SimpleGraph.comap
        (Subtype.val : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) → Fin d → ℤ)
        (TauCeti.latticeGraph d)) μ t| ≤ d / n * (|t| * ∫ x, |x| ∂μ) := by
  classical
  obtain ⟨e, hle⟩ := SimpleGraph.exists_equiv_cube_le_comap_boxPi_cycleGraph d n
  set T := SimpleGraph.boxPi fun _ : Fin d => SimpleGraph.cycleGraph n
  have hcongr := edwardsAndersonFreeEnergy_congr (SimpleGraph.Iso.comap e T) μ t
  have hcT : (T.comap e).edgeFinset.card = d * n ^ d := by
    rw [(SimpleGraph.Iso.comap e T).card_edgeFinset_eq]
    exact SimpleGraph.card_edgeFinset_boxPi_cycleGraph hn
  have h1 := edwardsAndersonFreeEnergy_le_add_of_le hμ hle t
  have h2 := edwardsAndersonFreeEnergy_anti hμ h0 hle t
  have h3 := SimpleGraph.card_edgeFinset_cube_add d (n := n) (by omega)
  have h4 : ((T.comap e).edgeFinset.card - (SimpleGraph.comap (Subtype.val :
      (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) → Fin d → ℤ)
        (TauCeti.latticeGraph d)).edgeFinset.card : ℝ) /
      Fintype.card (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) = d / n := by
    rw [← hcT] at h3
    rw [← h3]
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    · have h5 : (n : ℝ) ^ d = n ^ (d - 1) * n := by rw [← pow_succ, Nat.sub_add_cancel hd]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp only [Fintype.card_coe, Fintype.card_piFinset_const, Int.card_Ico, sub_zero,
        Int.toNat_natCast]
      push_cast
      rw [h5]
      field_simp
      ring
  rw [h4] at h1
  have h5 : 0 ≤ d / n * (|t| * ∫ x, |x| ∂μ) := by positivity
  convert (abs_le.2 ⟨by linarith, by linarith⟩ :
    |edwardsAndersonFreeEnergy (T.comap e) μ t - edwardsAndersonFreeEnergy (SimpleGraph.comap
      (Subtype.val : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) → Fin d → ℤ)
        (TauCeti.latticeGraph d)) μ t| ≤ d / n * (|t| * ∫ x, |x| ∂μ)) using 3
  convert hcongr

/-- **The Edwards–Anderson model on `ℤ^d` in infinite volume is close to the Sherrington–Kirkpatrick
model in large dimension.** Let `d ≥ 3`. Let `F` be the limit of the free energies of the
Edwards–Anderson model at `β / √(2 d)` on the cubes of `ℤ^d`, and let `F'` be the limit of the free
energies of the Sherrington–Kirkpatrick model at `β`. Then
`|F - F'| ≤ (1 + 6 β²) √(log d / d)`. The first limit exists by
`SpinGlasses.exists_tendsto_edwardsAndersonFreeEnergy_latticeGraph`. -/
theorem abs_sub_le_of_tendsto_edwardsAndersonFreeEnergy_latticeGraph {d : ℕ} (hd : 3 ≤ d)
    {β F F' : ℝ}
    (hF : Tendsto (fun n : ℕ => edwardsAndersonFreeEnergy (SimpleGraph.comap
        (Subtype.val : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) → Fin d → ℤ)
        (TauCeti.latticeGraph d)) (gaussianReal 0 1) (β / √(2 * d))) atTop (𝓝 F))
    (hF' : Tendsto (fun N : ℕ => edwardsAndersonFreeEnergy (⊤ : SimpleGraph (Fin N))
      (gaussianReal 0 1) (β / √N)) atTop (𝓝 F')) :
    |F - F'| ≤ (1 + 6 * β ^ 2) * √(log d / d) := by
  classical
  have hμ : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : Tendsto (fun n : ℕ => n ^ d) atTop atTop := tendsto_pow_atTop (by omega)
  have h2 : Tendsto (fun n : ℕ => (d : ℝ) / n * (|β / √(2 * d)| * ∫ x, |x| ∂gaussianReal 0 1) +
      (1 + 6 * β ^ 2) * √(log d / d)) atTop (𝓝 (0 * (|β / √(2 * d)| * ∫ x, |x| ∂gaussianReal 0 1) +
        (1 + 6 * β ^ 2) * √(log d / d))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mul_const _).add_const _
  rw [zero_mul, zero_add] at h2
  refine le_of_tendsto_of_tendsto (hF.sub (hF'.comp h1)).abs h2 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h3 := abs_edwardsAndersonFreeEnergy_torus_sub_cube_le (d := d) hn hμ
    integral_id_gaussianReal (β / √(2 * d))
  have h4 := abs_edwardsAndersonFreeEnergy_torus_sub_top_le (ι := Fin d) (by simpa using hd)
    (fun _ => hn) β
  have hc : Fintype.card (Fin d → Fin n) = n ^ d := by simp
  have h5 := edwardsAndersonFreeEnergy_congr (SimpleGraph.Iso.completeGraph
    (Fintype.equivFinOfCardEq hc)) (gaussianReal 0 1) (β / √((n ^ d : ℕ) : ℝ))
  simp only [hc, Fintype.card_fin] at h4
  rw [← h5] at h4
  rw [abs_sub_comm] at h3
  exact (abs_sub_le _ _ _).trans (add_le_add h3 h4)

end SpinGlasses

/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.FiniteAtomsBelow
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalConvexity
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathMinimax
import Mathlib.Algebra.Order.Floor.Extended

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalThresholdLaw
public import Mathlib.Analysis.Convex.Basic

/-!
# The infimum over the overlap is concave in the radius, for loads less than two

Let `Φ q ρ` be the replica-symmetric functional of hard constraints with the law `ν` of thresholds.
Its infimum over `q ∈ [0, ρ)` can be `-∞`, so concavity in `ρ` is stated as convexity of the set of
the pairs `(ρ, y)` with `y ≤ Φ q ρ` for all `q`.

For a load at most one this follows from the concavity of the functional along the rays
`√q = c (ρ - q)`. For larger loads the functional is not concave along these rays. The proof here
uses the model instead. For soft constraints with a prescribed self-overlap `ρ`, the infimum over
`q` is up to `O(N^{-1/2})` the minimum over the confinement `κ` of `F(κ) + κ ρ`, and a minimum of
affine functions of `ρ` is concave. The error vanishes if every constraint is repeated many times.
Then the penalties become steep, and a general law is approximated by finitely many atoms. We found
no source for this argument.

## Main results

* `SpinGlasses.antitone_rowHard`: the term of one constraint is nonincreasing in the threshold.
* `SpinGlasses.convex_setOf_forall_le_thresholdLawHardFunctional`: the concavity.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The mean logarithm of the Gaussian tail is nonincreasing in the threshold. -/
theorem antitone_rowHard (q v : ℝ) : Antitone fun t => rowHard[t, q, v] := fun t t' h =>
  integral_mono (integrable_log_gaussianTail t' q v) (integrable_log_gaussianTail t q v) fun _ =>
    Real.log_le_log (measureReal_gaussianReal_Ici_pos _) (measureReal_mono (Ici_subset_Ici.2
      (div_le_div_of_nonneg_right (sub_le_sub_right h _) (Real.sqrt_nonneg v))))

/-- The terms of the functional without the constraints and the confinement. -/
local notation "entropy[" h ", " ρ ", " q "]" =>
  q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 + h ^ 2 * (ρ - q) / 2

/-- **Concavity for soft constraints with multiplicities, in finite dimension.** The potentials
`u i` occur `n i` times each in a system of `N` spins. Lower bounds for the functional at the radii
`x` and `y` give a lower bound at a point of the segment, up to `2 K / √N`. -/
private theorem exists_soft_segment_bound {ι : Type*} [Fintype ι] {a D : ℝ} (ha : a < 2)
    (hD : 0 ≤ D) (h : ℝ) {x y α β : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {u : ι → ℝ → ℝ} (hu : ∀ i, IsConstraintPotential D (u i))
    (hu0 : ∀ i z, 0 ≤ z → -D ≤ u i z) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 < N₀ ∧ ∀ (N : ℕ) (n : ι → ℕ), N₀ ≤ N → (∑ i, n i : ℝ) ≤ a * N →
      ∀ m₁ m₂ : ℝ,
      (∀ q, 0 ≤ q → q < x →
        m₁ ≤ (N : ℝ)⁻¹ * ∑ i, n i * rowFree[u i, q, (x - q)] + entropy[h, x, q]) →
      (∀ q, 0 ≤ q → q < y →
        m₂ ≤ (N : ℝ)⁻¹ * ∑ i, n i * rowFree[u i, q, (y - q)] + entropy[h, y, q]) →
      ∀ q, 0 ≤ q → q < α * x + β * y → α * m₁ + β * m₂ ≤
        (N : ℝ)⁻¹ * ∑ i, n i * rowFree[u i, q, (α * x + β * y - q)] +
          entropy[h, (α * x + β * y), q] + 2 * (K / √N) := by
  obtain ⟨K, N₀, hK, hN₀, H⟩ := exists_confined_free_energy_bounds ha hD |h| (max x y)
    (lt_min hx hy)
  refine ⟨K, N₀, hN₀, fun N n hN hn m₁ m₂ h₁ h₂ q hq hqz => ?_⟩
  -- the family of the constraints, with repetitions
  set M := Fintype.card (Σ i, Fin (n i)) with hM
  let e : Fin M ≃ Σ i, Fin (n i) := (Fintype.equivFin _).symm
  let w (k : Fin M) : ℝ → ℝ := u (e k).1
  have hMn : (M : ℝ) ≤ a * N := by
    rw [hM, Fintype.card_sigma]
    simpa using hn
  have hsum (f : ι → ℝ) : ∑ k, f (e k).1 = ∑ i, n i * f i := by
    rw [e.sum_comp fun p => f p.1, Fintype.sum_sigma]
    simp
  have hrs (ρ q : ℝ) : rsFunctional[N, 0, h, w, ρ, q] =
      (N : ℝ)⁻¹ * ∑ i, n i * rowFree[u i, q, (ρ - q)] + entropy[h, ρ, q] := by
    rw [hsum fun i => rowFree[u i, q, (ρ - q)]]
    ring
  have hconf (ρ : ℝ) (hρ : ρ ∈ Icc (min x y) (max x y)) := H N M h ρ w _ hN hMn le_rfl hρ
    (fun k => (hu _).concaveOn) (fun k => (hu _).isSoftPotential)
    (.inr fun k => .inl (hu0 _)) (fun k => (hu _).deriv_bounds.1.continuous) fun _ => rfl
  have hz : α * x + β * y ∈ Icc (min x y) (max x y) := by
    have := convex_Icc (min x y) (max x y) ⟨min_le_left x y, le_max_left x y⟩
      ⟨min_le_right x y, le_max_right x y⟩ hα hβ hαβ
    simpa using this
  obtain ⟨κ, hκ, -, hup, -⟩ := hconf _ hz
  obtain ⟨κ₁, -, hmin₁, -, q₁, hq₁, hq₁x, hlow₁⟩ := hconf x ⟨min_le_left x y, le_max_left x y⟩
  obtain ⟨κ₂, -, hmin₂, -, q₂, hq₂, hq₂y, hlow₂⟩ := hconf y ⟨min_le_right x y, le_max_right x y⟩
  have h3 := hup q hq hqz
  have h4 := (h₁ q₁ hq₁ hq₁x).trans (((hrs x q₁).ge.trans hlow₁).trans
    (add_le_add_left (hmin₁ κ hκ) _))
  have h5 := (h₂ q₂ hq₂ hq₂y).trans (((hrs y q₂).ge.trans hlow₂).trans
    (add_le_add_left (hmin₂ κ hκ) _))
  rw [hrs] at h3
  have h6 := add_le_add (mul_le_mul_of_nonneg_left h4 hα) (mul_le_mul_of_nonneg_left h5 hβ)
  refine (h6.trans_eq ?_).trans (add_le_add_left h3 (K / √N)) |>.trans_eq (by ring)
  obtain rfl : β = 1 - α := by linarith only [hαβ]
  ring

/-- Replace the mass `p i` by `⌊p i N⌋ / N`, and the constraint by the weaker penalty `u i`. Since
the terms are at most zero, both steps increase the sum. -/
private theorem sum_mul_rowHard_le {ι : Type*} [Fintype ι] {t p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {u : ι → ℝ → ℝ} (hu : ∀ i, Measurable (u i)) (hu0 : ∀ i y, u i y ≤ 0)
    (hut : ∀ i y, t i ≤ y → u i y = 0) {N : ℕ} (hN : 0 < N) (q : ℝ) {v : ℝ} (hv : 0 < v) :
    ∑ i, p i * rowHard[t i, q, v] ≤
      (N : ℝ)⁻¹ * ∑ i, (⌊p i * N⌋₊ : ℝ) * rowFree[u i, q, v] := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := rowHard_le_rowFree (hu i) (hu0 i) (hut i) q hv
  have h2 := integral_log_gaussianTail_nonpos (t i) q v
  have h3 : (N : ℝ)⁻¹ * ⌊p i * N⌋₊ ≤ p i := by
    rw [inv_mul_le_iff₀ hN0]
    exact (Nat.floor_le (mul_nonneg (hp i) N.cast_nonneg)).trans_eq (mul_comm _ _)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonpos_right h3 h2).trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- **Concavity for a law with finitely many atoms.** -/
private theorem segment_bound_of_finite {ι : Type*} [Fintype ι] {t p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp2 : ∑ i, p i < 2) (h : ℝ) {x y α β m₁ m₂ : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (h₁ : ∀ q, 0 ≤ q → q < x → m₁ ≤ ∑ i, p i * rowHard[t i, q, (x - q)] + entropy[h, x, q])
    (h₂ : ∀ q, 0 ≤ q → q < y → m₂ ≤ ∑ i, p i * rowHard[t i, q, (y - q)] + entropy[h, y, q])
    {q : ℝ} (hq : 0 ≤ q) (hqz : q < α * x + β * y) :
    α * m₁ + β * m₂ ≤ ∑ i, p i * rowHard[t i, q, (α * x + β * y - q)] +
      entropy[h, (α * x + β * y), q] := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hv : 0 < α * x + β * y - q := sub_pos.2 hqz
  obtain ⟨δ, hδ, hpen⟩ :=
    exists_isConstraintPotential_rowFree_sub_le (∑ i, |t i|) q hv (half_pos hη)
  obtain ⟨D, hD⟩ := hpen δ hδ le_rfl
  choose u hu hum hut _ hge using fun i => hD (t i)
    (Finset.single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hD' : 0 ≤ |D| := abs_nonneg D
  have hu' (i) : IsConstraintPotential |D| (u i) := by
    rw [abs_of_nonneg (hu i).bound_nonneg]
    exact hu i
  obtain ⟨K, N₀, hN₀, H⟩ := exists_soft_segment_bound hp2 hD' h hx hy hα hβ hαβ hu'
    fun i z hz => (hu' i).neg_le_of_nonneg (hum i) hz
  -- each atom occurs `⌊p i * N⌋` times
  have hlow (N : ℕ) (hN : 0 < N) (ρ q : ℝ) (hqρ : q < ρ) := sum_mul_rowHard_le hp
    (fun i => (hu i).measurable) (fun i => (hu i).nonpos) hut hN q (sub_pos.2 hqρ)
  have hev : ∀ᶠ N : ℕ in atTop, α * m₁ + β * m₂ ≤
      ∑ i, (⌊p i * N⌋₊ : ℝ) / N * rowFree[u i, q, (α * x + β * y - q)] +
        entropy[h, (α * x + β * y), q] + 2 * (K / √N) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN' : 0 < N := hN₀.trans_le hN
    refine (H N (fun i => ⌊p i * N⌋₊) hN ?_ m₁ m₂
      (fun q hq hqx => (h₁ q hq hqx).trans (add_le_add_left (hlow N hN' x q hqx) _))
      (fun q hq hqy => (h₂ q hq hqy).trans (add_le_add_left (hlow N hN' y q hqy) _)) q hq
      hqz).trans_eq ?_
    · rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (hp i) N.cast_nonneg)
    · rw [Finset.mul_sum]
      simp only [div_eq_inv_mul, mul_assoc]
  have hlim : Tendsto (fun N : ℕ =>
      ∑ i, (⌊p i * N⌋₊ : ℝ) / N * rowFree[u i, q, (α * x + β * y - q)] +
        entropy[h, (α * x + β * y), q] + 2 * (K / √N)) atTop
      (𝓝 (∑ i, p i * rowFree[u i, q, (α * x + β * y - q)] +
        entropy[h, (α * x + β * y), q] + 2 * 0)) := by
    refine ((tendsto_finsetSum _ fun i _ => ((tendsto_nat_floor_mul_div_atTop (hp i)).comp
      tendsto_natCast_atTop_atTop).mul_const _).add_const _).add
        (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop K).const_mul 2)
  refine (ge_of_tendsto hlim hev).trans ?_
  have h6 : ∑ i, p i * rowFree[u i, q, (α * x + β * y - q)] ≤
      ∑ i, p i * rowHard[t i, q, (α * x + β * y - q)] + η := by
    have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hge i q _ le_rfl le_rfl) (hp i)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h7
    linarith only [h7, mul_le_mul_of_nonneg_right hp2.le (half_pos hη).le]
  linarith only [h6]

/-- **The infimum over the overlap is a concave function of the radius**, for every law of
thresholds of load less than two. The infimum can be `-∞`, so this is stated as the convexity of the
set of the pairs `(ρ, y)` such that `y` is a lower bound of the functional at the radius `ρ`. -/
theorem convex_setOf_forall_le_thresholdLawHardFunctional {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν2 : ν.real univ < 2) (hν : Integrable (fun t => max t 0 ^ 2) ν) (κ h : ℝ) :
    Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧
      ∀ q, 0 ≤ q → q < p.1 → p.2 ≤ thresholdLawHardFunctional ν κ h q p.1} := by
  rintro ⟨x, m₁⟩ ⟨hx, h₁⟩ ⟨y, m₂⟩ ⟨hy, h₂⟩ α β hα hβ hαβ
  dsimp only at hx h₁ hy h₂
  have hz : 0 < α * x + β * y := convex_Ioi (0 : ℝ) hx hy hα hβ hαβ
  refine ⟨hz, fun q hq hqz => le_of_forall_pos_le_add fun η hη => ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hqz ⊢
  have hv : 0 < α * x + β * y - q := sub_pos.2 hqz
  obtain ⟨s, p, hp, hps, hle, hs⟩ := exists_finset_integral_le_sum_and_sum_le
    (continuous_integral_log_gaussianTail q hv) (antitone_rowHard q _)
    (fun t => integral_log_gaussianTail_nonpos t q _)
    (integrable_integral_log_gaussianTail hν hq hv) hη
  have key (ρ m : ℝ) (H : ∀ q, 0 ≤ q → q < ρ → m ≤ thresholdLawHardFunctional ν κ h q ρ) (q : ℝ)
      (hq : 0 ≤ q) (hqρ : q < ρ) : m + κ * ρ ≤
        ∑ i : s, p i * rowHard[(i : ℝ), q, (ρ - q)] + entropy[h, ρ, q] := by
    have h3 := hle _ (antitone_rowHard q (ρ - q)) (fun t => integral_log_gaussianTail_nonpos t q _)
      (integrable_integral_log_gaussianTail hν hq (sub_pos.2 hqρ))
    rw [← Finset.sum_coe_sort s] at h3
    have h4 := H q hq hqρ
    rw [thresholdLawHardFunctional_def] at h4
    linarith only [h3, h4]
  have h5 := segment_bound_of_finite (t := fun i : s => (i : ℝ)) (p := fun i => p i) (fun i => hp i)
    (by rw [Finset.sum_coe_sort s p]; exact hps.trans_lt hν2) h hx hy hα hβ hαβ
    (key x m₁ h₁) (key y m₂ h₂) hq hqz
  rw [Finset.sum_coe_sort s fun i => p i * rowHard[i, q, (α * x + β * y - q)]] at h5
  rw [thresholdLawHardFunctional_def]
  linarith only [h5, hs]

end SpinGlasses

/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingYang
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingPlusState
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSpontaneousMagnetization
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure

/-!
# The plus magnetization is the right derivative of the pressure

For translation invariant ferromagnetic couplings `J` on `ℤ^d`, in every dimension and with
different strengths in different directions, let `p h` be the limit of `log Z(Λ, h) / |Λ|` along
cubes, with free boundary condition and field `h ≥ 0`. Then the right derivative of
`p` at `0` is the limit of the magnetization at the centre of large boxes with plus boundary
condition. With Yang's theorem this identifies the spontaneous magnetization of the square lattice
with unequal couplings.

## Main results

* `TauCeti.hasDerivWithinAt_pressure_of_tendsto_plus_magnetization`.
* `TauCeti.exists_hasDerivWithinAt_pressure_nearestNeighbour`: in every dimension, the pressure and
  the spontaneous magnetization exist for unequal nearest-neighbour couplings.
* `TauCeti.exists_hasDerivWithinAt_pressure_square`: Yang's formula for the right derivative.
* `TauCeti.exists_plusState_hasDerivWithinAt_pressure`: the right derivative is the magnetization of
  the infinite volume plus state.
* `TauCeti.exists_plusState_square_yang`: Yang's formula in the infinite volume plus state.

## References

* C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952), 808–816; C. H. Chang, *The spontaneous magnetization of a two-dimensional rectangular
  Ising model*, Phys. Rev. 88 (1952), 1422.
* J. L. Lebowitz and A. Martin-Löf, *On the uniqueness of the equilibrium state for Ising spin
  systems*, Comm. Math. Phys. 25 (1972), 276–282.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Section 3.7.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function TauCeti.LatticeFieldTheory
open scoped Topology

namespace TauCeti

variable {d : ℕ} {J : Sym2 (Site d) → ℝ}

/-- The box of radius `n` around the origin. -/
local notation "Λ[" n "]" =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ))

/-- The cube of side `n` with a corner at the origin. -/
local notation "C[" n "]" =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : Δ → Site d) (latticeGraph d))

/-- The total coupling of `v` to its neighbours outside `Δ`. -/
local notation "∂J[" Δ ", " v "]" =>
  (∑ w ∈ SimpleGraph.neighborFinset (latticeGraph d) v \ Δ, J s(v, w))

/-- The energy with free boundary condition and field `h`. -/
local notation "H⁰[" Δ ", " h "]" =>
  (SimpleGraph.isingEnergy 𝔾[Δ] (fun _ ↦ (h : ℝ)) fun f ↦ J (Sym2.map Subtype.val f))

/-- The energy with plus boundary condition and field `h`. -/
local notation "H⁺[" Δ ", " h "]" =>
  (SimpleGraph.isingEnergy 𝔾[Δ] (fun v ↦ ∂J[Δ, Subtype.val v] + h)
    fun f ↦ J (Sym2.map Subtype.val f))

/-- The spin at `v`. -/
local notation "s[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/-- Raising the field changes `log Z` by at least the magnetization before, and at most the
magnetization after. -/
private lemma mul_sum_integral_spin_le_log_sub {Δ : Finset (Site d)} (a : Δ → ℝ) (K : Sym2 Δ → ℝ)
    (h g : ℝ) :
    g * ∑ v, ∫ σ, s[σ, v] ∂Measure.count.tilted (𝔾[Δ].isingEnergy (fun v ↦ a v + h) K) ≤
      log (∑ σ, exp (𝔾[Δ].isingEnergy (fun v ↦ a v + (h + g)) K σ)) -
        log (∑ σ, exp (𝔾[Δ].isingEnergy (fun v ↦ a v + h) K σ)) := by
  have hadd (σ : Δ → ℤˣ) : 𝔾[Δ].isingEnergy (fun v ↦ a v + (h + g)) K σ =
      𝔾[Δ].isingEnergy (fun v ↦ a v + h) K σ + g * ∑ v, s[σ, v] := by
    simp only [isingEnergy_apply, ← add_assoc, add_mul _ g, sum_add_distrib, mul_sum]
    ring
  simp only [hadd]
  refine le_trans (le_of_eq ?_) (sum_exp_div_mul_le_log_sum_exp_add_sub
    (fun σ ↦ 𝔾[Δ].isingEnergy (fun v ↦ a v + h) K σ) fun σ ↦ g * ∑ v, s[σ, v])
  simp only [integral_count_tilted_smul, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun v _ ↦ by ring

/-- The plus boundary condition changes `log Z` by at most the couplings across the boundary. -/
private lemma abs_log_plus_sub_free_le (hJ : ∀ f, 0 ≤ J f) (Δ : Finset (Site d)) (h : ℝ) :
    |log (∑ σ, exp (H⁺[Δ, h] σ)) - log (∑ σ, exp (H⁰[Δ, h] σ))| ≤ ∑ v ∈ Δ, ∂J[Δ, v] := by
  have hle (σ : Δ → ℤˣ) : |(∑ v : Δ, ∂J[Δ, v.val] * s[σ, v]) - 0| ≤ ∑ v ∈ Δ, ∂J[Δ, v] := by
    rw [sub_zero, ← sum_coe_sort Δ]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sum_nonneg fun _ _ ↦ hJ _),
      show |s[σ, v]| = 1 by rcases Int.units_eq_one_or (σ v) with h | h <;> simp [h], mul_one]
  have hsplit (σ : Δ → ℤˣ) :
      H⁺[Δ, h] σ = (∑ v : Δ, ∂J[Δ, v.val] * s[σ, v]) + H⁰[Δ, h] σ := by
    simp only [isingEnergy_apply, add_mul, sum_add_distrib]
    ring
  have h1 := abs_log_sum_exp_sub_le_of_forall (fun σ ↦ H⁰[Δ, h] σ)
    (fun σ ↦ ∑ v : Δ, ∂J[Δ, v.val] * s[σ, v]) (fun _ ↦ 0) hle
  simp only [zero_add] at h1
  simpa only [hsplit] using h1

/-- The couplings across the boundary of the cubes are negligible against their volume. -/
private lemma tendsto_sum_boundary_div
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f) :
    Tendsto (fun n : ℕ ↦ (∑ v ∈ C[n], ∂J[(C[n] : Finset (Site d)), v]) /
      #(C[n] : Finset (Site d))) atTop (𝓝 0) := by
  have h := tendsto_finsetSum ((latticeGraph d).neighborFinset 0) fun a _ ↦
    (tendsto_card_filter_add_notMem_div a).const_mul (J s(0, a))
  simp only [mul_zero, sum_const_zero] at h
  refine h.congr fun n ↦ ?_
  rw [sum_sum_sdiff_eq hJu, sum_div]
  exact sum_congr rfl fun a _ ↦ (mul_div_assoc _ _ _).symm

set_option quotPrecheck false in
/-- The origin, as a site of the box of radius `r`. -/
local notation "o[" r "]" =>
  (⟨0, Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)⟩ : ↥(Λ[r]))

set_option quotPrecheck false in
/-- The magnetization at the origin of the box of radius `r`, with plus boundary condition and field
`g`. -/
local notation "M[" r ", " g "]" =>
  (∫ σ, s[σ, o[r]] ∂Measure.count.tilted (H⁺[Λ[r], g]))

/-- Plus magnetizations decrease with the volume and do not move under translations. -/
private lemma integral_spin_le_of_subset_map (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f) {g : ℝ} (hg : 0 ≤ g)
    {S : Finset (Site d)} {r : ℕ} (a : S) (hS : S ⊆ (Λ[r]).map (addRightEmbedding a.val)) :
    M[r, g] ≤ ∫ σ, s[σ, a] ∂Measure.count.tilted (H⁺[S, g]) := by
  have ht := integral_spin_plus_translate (β := 1) a.val (hJu a.val) g o[r]
  have ha := integral_spin_plus_anti (β := 1) zero_le_one hJ hg hS a
  have h0 : (⟨(o[r]).val + a.val, mem_map_of_mem (addRightEmbedding a.val) (o[r]).property⟩ :
      (Λ[r]).map (addRightEmbedding a.val)) = ⟨a.val, hS a.property⟩ :=
    Subtype.ext (zero_add _)
  rw [h0] at ht
  simp only [one_mul] at ht ha
  exact ht.trans_le ha

/-- A box of radius `r` around a site of a volume contains the volume's sites that it should. -/
private lemma integral_spin_le_of_map_subset (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f) {g : ℝ} (hg : 0 ≤ g)
    {S : Finset (Site d)} {r : ℕ} (a : S) (hS : (Λ[r]).map (addRightEmbedding a.val) ⊆ S) :
    ∫ σ, s[σ, a] ∂Measure.count.tilted (H⁺[S, g]) ≤ M[r, g] := by
  have ht := integral_spin_plus_translate (β := 1) a.val (hJu a.val) g o[r]
  have hmem : a.val ∈ (Λ[r]).map (addRightEmbedding a.val) :=
    mem_map.2 ⟨0, (o[r]).property, zero_add _⟩
  have ha := integral_spin_plus_anti (β := 1) zero_le_one hJ hg hS ⟨a.val, hmem⟩
  have h0 : (⟨(o[r]).val + a.val, mem_map_of_mem (addRightEmbedding a.val) (o[r]).property⟩ :
      (Λ[r]).map (addRightEmbedding a.val)) = ⟨a.val, hmem⟩ :=
    Subtype.ext (zero_add _)
  rw [h0] at ht
  simp only [one_mul] at ht ha
  exact ha.trans_eq ht.symm

/-- The limit of the plus magnetizations is a lower bound in every cube. -/
private lemma le_integral_spin_cube (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f) {m : ℝ}
    (hm : Tendsto (fun r ↦ M[r, 0]) atTop (𝓝 m)) (n : ℕ) (a : (C[n] : Finset (Site d))) :
    m ≤ ∫ σ, s[σ, a] ∂Measure.count.tilted (H⁺[C[n], 0]) := by
  refine le_of_tendsto hm ((eventually_ge_atTop n).mono fun r hr ↦ ?_)
  refine integral_spin_le_of_subset_map hJ hJu le_rfl a fun x hx ↦ ?_
  refine mem_map.2 ⟨x - a.val, Fintype.mem_piFinset.2 fun i ↦ ?_, sub_add_cancel _ _⟩
  have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
  have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 a.property i)
  exact Finset.mem_Icc.2 (by simp only [Pi.sub_apply]; omega)

/-- The magnetizations of a cube add up to at most `M[r, g]` per site, up to the sites near the
boundary. -/
private lemma sum_integral_spin_cube_le (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f) {g : ℝ} (hg : 0 ≤ g)
    (r n : ℕ) :
    ∑ a : (C[n] : Finset (Site d)), ∫ σ, s[σ, a] ∂Measure.count.tilted (H⁺[C[n], g]) ≤
      #(C[n] : Finset (Site d)) * M[r, g] +
        2 * ∑ u ∈ Λ[r], (#{x ∈ C[n] | x + u ∉ C[n]} : ℝ) := by
  classical
  have hspin {Δ : Finset (Site d)} (a : Δ) :
      |∫ σ, s[σ, a] ∂Measure.count.tilted (H⁺[Δ, g])| ≤ 1 := abs_integral_spin_le_one _ a
  have hle (a : (C[n] : Finset (Site d))) :
      ∫ σ, s[σ, a] ∂Measure.count.tilted (H⁺[C[n], g]) ≤
        M[r, g] + 2 * ∑ u ∈ Λ[r], if a.val + u ∈ C[n] then 0 else 1 := by
    by_cases h : ∀ u ∈ Λ[r], a.val + u ∈ C[n]
    · rw [sum_eq_zero fun u hu ↦ ite_eq_left (h u hu), mul_zero, add_zero]
      refine integral_spin_le_of_map_subset hJ hJu hg a fun x hx ↦ ?_
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      rw [addRightEmbedding_apply, add_comm]
      exact h u hu
    push Not at h
    obtain ⟨u, hu, hau⟩ := h
    have h1 : (1 : ℝ) ≤ ∑ u ∈ Λ[r], if a.val + u ∈ C[n] then 0 else 1 :=
      le_trans (by rw [ite_eq_right hau])
        (single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num) hu)
    linarith [(abs_le.1 (hspin a)).2, (abs_le.1 (hspin o[r])).1]
  refine (sum_le_sum fun a _ ↦ hle a).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_sum,
    sum_comm]
  refine congrArg (_ + 2 * ·) (sum_congr rfl fun u _ ↦ ?_)
  rw [sum_coe_sort (C[n]) fun x ↦ if x + u ∈ C[n] then (0 : ℝ) else 1, natCast_card_filter]
  exact sum_congr rfl fun x _ ↦ (ite_not _ _ _).symm

/-- The plus magnetizations at the centre of the boxes converge. -/
private lemma exists_tendsto_plus_magnetization (hJ : ∀ f, 0 ≤ J f) :
    ∃ m, Tendsto (fun r ↦ M[r, 0]) atTop (𝓝 m) := by
  have hanti : Antitone fun r ↦ M[r, 0] := fun r r' hr ↦ by
    have hsub : Λ[r] ⊆ Λ[r'] := Fintype.piFinset_subset _ _ fun _ ↦
      Finset.Icc_subset_Icc (by omega) (by omega)
    have h := integral_spin_plus_anti (β := 1) zero_le_one hJ le_rfl hsub o[r]
    simp only [one_mul] at h
    exact h
  refine ⟨_, tendsto_atTop_ciInf hanti ⟨-1, ?_⟩⟩
  rintro x ⟨r, rfl⟩
  exact (abs_le.1 (abs_integral_spin_le_one _ o[r])).1

variable {p : ℝ → ℝ}

/-- The pressure rises at least at the rate of the spontaneous magnetization. -/
private lemma mul_le_pressure_sub (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hp : ∀ h, 0 ≤ h → Tendsto (fun n : ℕ ↦ log (∑ σ, exp (H⁰[C[n], h] σ)) /
      #(C[n] : Finset (Site d))) atTop (𝓝 (p h)))
    {m : ℝ} (hm : Tendsto (fun r ↦ M[r, 0]) atTop (𝓝 m)) {h : ℝ} (hh : 0 ≤ h) :
    h * m ≤ p h - p 0 := by
  have hlim := (tendsto_sum_boundary_div hJu).const_mul 2
  have h0 := (tendsto_const_nhds (x := h * m)).sub hlim
  rw [mul_zero, sub_zero] at h0
  refine le_of_tendsto_of_tendsto h0 ((hp h hh).sub (hp 0 le_rfl))
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hC : (0 : ℝ) < #(C[n] : Finset (Site d)) := by
    rw [Fintype.card_piFinset]; exact_mod_cast prod_pos fun _ _ ↦ by simpa using hn
  dsimp only
  have h1 := mul_sum_integral_spin_le_log_sub
    (fun v : (C[n] : Finset (Site d)) ↦ ∂J[(C[n] : Finset (Site d)), v.val])
    (fun f ↦ J (Sym2.map Subtype.val f)) 0 h
  have h2 : (#(C[n] : Finset (Site d)) : ℝ) * m ≤
      ∑ a : (C[n] : Finset (Site d)), ∫ σ, s[σ, a] ∂Measure.count.tilted (H⁺[C[n], 0]) := by
    have := card_nsmul_le_sum univ _ m fun a _ ↦ le_integral_spin_cube hJ hJu hm n a
    rwa [card_univ, Fintype.card_coe, nsmul_eq_mul] at this
  have h3 := abs_le.1 (abs_log_plus_sub_free_le hJ (C[n]) h)
  have h4 := abs_le.1 (abs_log_plus_sub_free_le hJ (C[n]) 0)
  simp only [zero_add] at h1
  rw [← mul_div_assoc, div_sub_div_same, le_div_iff₀ hC, sub_mul, div_mul_cancel₀ _ hC.ne']
  nlinarith [mul_le_mul_of_nonneg_left h2 hh]

/-- The pressure rises at most at the rate of the plus magnetization in a box. -/
private lemma pressure_sub_le_mul (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hp : ∀ h, 0 ≤ h → Tendsto (fun n : ℕ ↦ log (∑ σ, exp (H⁰[C[n], h] σ)) /
      #(C[n] : Finset (Site d))) atTop (𝓝 (p h)))
    (r : ℕ) {h : ℝ} (hh : 0 ≤ h) : p h - p 0 ≤ h * M[r, h] := by
  have hbad := (tendsto_finsetSum (Λ[r]) fun u _ ↦
    tendsto_card_filter_add_notMem_div u).const_mul (2 * h)
  have h0 := (tendsto_const_nhds (x := h * M[r, h])).add
    (hbad.add ((tendsto_sum_boundary_div hJu).const_mul 2))
  simp only [sum_const_zero, mul_zero, add_zero] at h0
  refine le_of_tendsto_of_tendsto ((hp h hh).sub (hp 0 le_rfl)) h0
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hC : (0 : ℝ) < #(C[n] : Finset (Site d)) := by
    rw [Fintype.card_piFinset]; exact_mod_cast prod_pos fun _ _ ↦ by simpa using hn
  have h1 := mul_sum_integral_spin_le_log_sub
    (fun v : (C[n] : Finset (Site d)) ↦ ∂J[(C[n] : Finset (Site d)), v.val])
    (fun f ↦ J (Sym2.map Subtype.val f)) h (-h)
  dsimp only
  have h2 := sum_integral_spin_cube_le hJ hJu hh r n
  have h3 := abs_le.1 (abs_log_plus_sub_free_le hJ (C[n]) h)
  have h4 := abs_le.1 (abs_log_plus_sub_free_le hJ (C[n]) 0)
  simp only [add_neg_cancel, neg_mul] at h1
  rw [← sum_div, div_sub_div_same, div_le_iff₀ hC]
  simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hC.ne']
  nlinarith [mul_le_mul_of_nonneg_left h2 hh]

/-- **The spontaneous magnetization is the right derivative of the pressure.** For translation
invariant ferromagnetic couplings on `ℤ^d`, if the plus magnetizations at the centre of the boxes
tend to `m`, then the pressure has right derivative `m` at zero field. -/
theorem hasDerivWithinAt_pressure_of_tendsto_plus_magnetization (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hp : ∀ h, 0 ≤ h → Tendsto (fun n : ℕ ↦ log (∑ σ, exp (H⁰[C[n], h] σ)) /
      #(C[n] : Finset (Site d))) atTop (𝓝 (p h)))
    {m : ℝ} (hm : Tendsto (fun r ↦ M[r, 0]) atTop (𝓝 m)) :
    HasDerivWithinAt p m (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  have hlow : ∀ h ∈ Set.Ioi (0 : ℝ), m ≤ slope p 0 h := fun h (hh : 0 < h) ↦ by
    rw [slope_def_field, sub_zero, le_div_iff₀ hh, mul_comm]
    exact mul_le_pressure_sub hJ hJu hp hm hh.le
  refine tendsto_order.2 ⟨fun a ha ↦ eventually_nhdsWithin_of_forall fun h hh ↦
    ha.trans_le (hlow h hh), fun b hb ↦ ?_⟩
  obtain ⟨r, hr⟩ := (hm.eventually_lt_const hb).exists
  have hc : Continuous fun h : ℝ ↦ M[r, h] :=
    continuous_integral_tilted_isingEnergy _ (by fun_prop) continuous_const _
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hc.continuousAt.eventually_lt_const hr)] with h (hh : 0 < h) hlt
  refine lt_of_le_of_lt ?_ hlt
  rw [slope_def_field, sub_zero, div_le_iff₀ hh, mul_comm]
  exact pressure_sub_le_mul hJ hJu hp r hh.le

/-- Bonds between sites that are not nearest neighbours carry no nearest-neighbour coupling. -/
private lemma nearestNeighbourCoupling_eq_zero_of_not_adj (K : Fin d → ℝ) {x y : Site d}
    (h : ¬ (latticeGraph d).Adj x y) : nearestNeighbourCoupling K s(x, y) = 0 := by
  rw [nearestNeighbourCoupling_apply]
  refine sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ h (latticeGraph_adj_iff_exists.2 ⟨i, ?_⟩)
  rcases hi with hi | hi
  · exact Or.inl (by rw [← hi, add_sub_cancel])
  · exact Or.inr (by rw [← hi, sub_sub_cancel])

/-- The energy on the induced lattice graph is the energy on all pairs of sites of the volume. -/
private lemma isingEnergy_nearestNeighbour (K : Fin d → ℝ) (Δ : Finset (Site d)) (h : ℝ)
    (σ : Δ → ℤˣ) :
    (𝔾[Δ].isingEnergy (fun _ ↦ h)
        fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) σ =
      ∑ e ∈ univ.filter (fun e : Sym2 Δ ↦ ¬ e.IsDiag),
        nearestNeighbourCoupling K (e.map Subtype.val) *
          Sym2.mul (e.map fun x ↦ ((σ x : ℤ) : ℝ)) + h * ∑ x, ((σ x : ℤ) : ℝ) := by
  classical
  rw [isingEnergy_apply, add_comm, mul_sum]
  refine congrArg (· + _) (sum_subset (fun e he ↦ ?_) fun e he hne ↦ ?_)
  · exact mem_filter.2 ⟨mem_univ _, (𝔾[Δ]).not_isDiag_of_mem_edgeFinset he⟩
  · induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, comap_adj] at hne
      rw [Sym2.map_mk, nearestNeighbourCoupling_eq_zero_of_not_adj K hne, zero_mul]

/-- **The pressure and the spontaneous magnetization of the nearest-neighbour ferromagnet**, in
every dimension and with a different coupling in each direction. The pressure along cubes exists,
the plus magnetizations at the centre of the boxes converge, and their limit is the right
derivative of the pressure at zero field. -/
theorem exists_hasDerivWithinAt_pressure_nearestNeighbour {K : Fin d → ℝ} (hK : ∀ i, 0 ≤ K i) :
    ∃ (p : ℝ → ℝ) (m : ℝ), 0 ≤ m ∧
      (∀ h, Tendsto (fun n : ℕ ↦ log (∑ σ, exp ((𝔾[C[n]].isingEnergy (fun _ ↦ h)
        fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) σ)) /
          #(C[n] : Finset (Site d))) atTop (𝓝 (p h))) ∧
      Tendsto (fun r ↦ ∫ σ, (((σ ⟨0, Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)⟩ :
          ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (𝔾[Λ[r]].isingEnergy
            (fun v ↦ ∑ w ∈ (latticeGraph d).neighborFinset v.val \ Λ[r],
              nearestNeighbourCoupling K s(v.val, w))
            fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val))) atTop (𝓝 m) ∧
      HasDerivWithinAt p m (Set.Ici 0) 0 := by
  have hJ := nearestNeighbourCoupling_nonneg K hK
  have hJu := nearestNeighbourCoupling_map_add_right K
  have hsum : Summable fun v : Site d ↦ nearestNeighbourCoupling K s(0, v) :=
    summable_of_hasFiniteSupport <| ((latticeGraph d).neighborFinset 0).finite_toSet.subset
      fun v hv ↦ by
        by_contra h
        exact hv (nearestNeighbourCoupling_eq_zero_of_not_adj K (by simpa using h))
  obtain ⟨-, -, p, m, hm0, -, hp, -, hd, -⟩ :=
    Ising.exists_spontaneous_magnetization (nearestNeighbourCoupling K) hJu hsum hJ
  have hcube : Tendsto (fun (n : ℕ) (_ : Fin d) ↦ n) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (univ.sup b)).mono fun n hn i ↦
      (Finset.le_sup (mem_univ i)).trans hn
  have hp' (h : ℝ) : Tendsto (fun n : ℕ ↦ log (∑ σ, exp ((𝔾[C[n]].isingEnergy (fun _ ↦ h)
      fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) σ)) /
        #(C[n] : Finset (Site d))) atTop (𝓝 (p h)) := by
    refine ((hp h).comp hcube).congr fun n ↦ ?_
    simp only [Function.comp_apply, Fintype.card_coe, isingEnergy_nearestNeighbour]
  obtain ⟨m', hm'⟩ := exists_tendsto_plus_magnetization hJ
  have hd' := hasDerivWithinAt_pressure_of_tendsto_plus_magnetization hJ hJu (fun h _ ↦ hp' h) hm'
  obtain rfl : m' = m := (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici).eq_deriv _ hd' hd
  refine ⟨p, m', hm0, hp', ?_, hd⟩
  simpa only [add_zero] using hm'

/-- **Yang's spontaneous magnetization is the right derivative of the pressure**, for the square
lattice with unequal couplings below the critical temperature. -/
theorem exists_hasDerivWithinAt_pressure_square {K : Fin 2 → ℝ} (hK : ∀ i, 0 < K i)
    (hs : 1 < sinh (2 * K 0) * sinh (2 * K 1)) :
    ∃ p : ℝ → ℝ,
      (∀ h, Tendsto (fun n : ℕ ↦ log (∑ σ, exp
        (((SimpleGraph.comap (Subtype.val : (Fintype.piFinset fun _ : Fin 2 ↦
          Finset.Ico (0 : ℤ) n) → Site 2) (latticeGraph 2)).isingEnergy (fun _ ↦ h)
            fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) σ)) /
          #(Fintype.piFinset fun _ : Fin 2 ↦ Finset.Ico (0 : ℤ) n)) atTop (𝓝 (p h))) ∧
      HasDerivWithinAt p ((1 - ((sinh (2 * K 0) * sinh (2 * K 1)) ^ 2)⁻¹) ^ (1 / 8 : ℝ))
        (Set.Ici 0) 0 := by
  obtain ⟨p, m, hm0, hp, hm, hd⟩ :=
    exists_hasDerivWithinAt_pressure_nearestNeighbour fun i ↦ (hK i).le
  have hY : Tendsto (fun r ↦ squareBoxMagnetization K r) atTop (𝓝 m) := by
    simpa only [squareBoxMagnetization_def] using hm
  have hsq := tendsto_nhds_unique (hY.pow 2) (tendsto_sq_squareBoxMagnetization hK hs)
  have hY : (0 : ℝ) ≤ 1 - ((sinh (2 * K 0) * sinh (2 * K 1)) ^ 2)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hs.le))
  refine ⟨p, hp, ?_⟩
  convert hd
  refine (pow_left_inj₀ (rpow_nonneg hY _) hm0 two_ne_zero).1 ?_
  rw [hsq, ← rpow_natCast, ← rpow_mul hY]
  norm_num

/-- **The infinite volume plus state of the nearest-neighbour ferromagnet**, in every dimension and
with a different coupling in each direction: the plus finite volume measures converge to it, and its
magnetization at the origin is the right derivative of the pressure at zero field. -/
theorem exists_plusState_hasDerivWithinAt_pressure {K : Fin d → ℝ} (hK : ∀ i, 0 ≤ K i) :
    ∃ (p : ℝ → ℝ) (μ : ProbabilityMeasure (Site d → ℤˣ)),
      (∀ h, Tendsto (fun n : ℕ ↦ log (∑ σ, exp ((𝔾[C[n]].isingEnergy (fun _ ↦ h)
        fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) σ)) /
          #(C[n] : Finset (Site d))) atTop (𝓝 (p h))) ∧
      Tendsto (fun Δ : Finset (Site d) ↦ ⟨(Measure.count.tilted (𝔾[Δ].isingEnergy
          (fun v ↦ 0 + ∑ w ∈ (latticeGraph d).neighborFinset v.val \ Δ,
            nearestNeighbourCoupling K s(v.val, w))
          fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val))).map
            fun σ v ↦ if hv : v ∈ Δ then σ ⟨v, hv⟩ else 1,
        have := isProbabilityMeasure_tilted (μ := Measure.count) (f := 𝔾[Δ].isingEnergy
          (fun v ↦ 0 + ∑ w ∈ (latticeGraph d).neighborFinset v.val \ Δ,
            nearestNeighbourCoupling K s(v.val, w))
          fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) .of_finite
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 this⟩)
        atTop (𝓝 μ) ∧
      HasDerivWithinAt p (∫ σ, (((σ 0 : ℤˣ) : ℤ) : ℝ) ∂(μ : Measure (Site d → ℤˣ)))
        (Set.Ici 0) 0 := by
  obtain ⟨p, m, -, hp, hm, hd⟩ := exists_hasDerivWithinAt_pressure_nearestNeighbour hK
  obtain ⟨μ, hμ⟩ := (latticeGraph d).exists_tendsto_plusMeasure (h := fun _ ↦ 0)
    (J := nearestNeighbourCoupling K) (fun _ ↦ le_rfl) (nearestNeighbourCoupling_nonneg K hK)
  refine ⟨p, μ, hp, hμ, ?_⟩
  suffices ∫ σ, (((σ 0 : ℤˣ) : ℤ) : ℝ) ∂(μ : Measure (Site d → ℤˣ)) = m by rwa [this]
  let F : BoundedContinuousFunction (Site d → ℤˣ) ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun σ ↦ (((σ 0 : ℤˣ) : ℤ) : ℝ),
        (continuous_of_discreteTopology (f := fun u : ℤˣ ↦ ((u : ℤ) : ℝ))).comp
          (continuous_apply 0)⟩
  have hbox : Tendsto (fun r : ℕ ↦ (Λ[r] : Finset (Site d))) atTop atTop := by
    refine tendsto_atTop.2 fun s ↦ ?_
    refine (eventually_ge_atTop (s.sup fun x ↦ univ.sup fun i ↦ (x i).natAbs)).mono
      fun r hr x hx ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_
    have h1 : (x i).natAbs ≤ r :=
      (Finset.le_sup (f := fun i ↦ (x i).natAbs) (mem_univ i)).trans
        ((Finset.le_sup (f := fun x : Site d ↦ univ.sup fun i ↦ (x i).natAbs) hx).trans hr)
    omega
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ F).comp hbox
  refine tendsto_nhds_unique (h.congr fun r ↦ ?_) hm
  simp only [Function.comp_apply, F, ProbabilityMeasure.coe_mk, zero_add]
  rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun σ ↦ ?_)
  have h0 : (0 : Site d) ∈ Λ[r] :=
    Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_Icc.2 (by simp)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, dite_eq_left h0]

/-- **Yang's spontaneous magnetization in the infinite volume plus state** of the square
lattice with
unequal couplings below the critical temperature. -/
theorem exists_plusState_square_yang {K : Fin 2 → ℝ} (hK : ∀ i, 0 < K i)
    (hs : 1 < sinh (2 * K 0) * sinh (2 * K 1)) :
    ∃ μ : ProbabilityMeasure (Site 2 → ℤˣ),
      Tendsto (fun Δ : Finset (Site 2) ↦ ⟨(Measure.count.tilted
          (((latticeGraph 2).comap (Subtype.val : Δ → Site 2)).isingEnergy
            (fun v ↦ 0 + ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Δ,
              nearestNeighbourCoupling K s(v.val, w))
            fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val))).map
              fun σ v ↦ if hv : v ∈ Δ then σ ⟨v, hv⟩ else 1,
          have := isProbabilityMeasure_tilted (μ := Measure.count)
            (f := ((latticeGraph 2).comap (Subtype.val : Δ → Site 2)).isingEnergy
              (fun v ↦ 0 + ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Δ,
                nearestNeighbourCoupling K s(v.val, w))
              fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) .of_finite
          (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 this⟩)
          atTop (𝓝 μ) ∧
        ∫ σ, (((σ 0 : ℤˣ) : ℤ) : ℝ) ∂(μ : Measure (Site 2 → ℤˣ)) =
          (1 - ((sinh (2 * K 0) * sinh (2 * K 1)) ^ 2)⁻¹) ^ (1 / 8 : ℝ) := by
  obtain ⟨p, μ, hp, hμ, hd⟩ :=
    exists_plusState_hasDerivWithinAt_pressure fun i ↦ (hK i).le
  obtain ⟨p', hp', hd'⟩ := exists_hasDerivWithinAt_pressure_square hK hs
  obtain rfl : p = p' := funext fun h ↦ tendsto_nhds_unique (hp h) (hp' h)
  exact ⟨μ, hμ, (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici).eq_deriv _ hd hd'⟩

end TauCeti

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingPressureDerivative
public import TauCeti.Probability.Gibbs.Ising.PlusState
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpness
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniquenessField
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
import LeanMachineLearning.ForMathlib.Analysis.Calculus.EvenKink
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingVolume

/-!
# Sharpness of the phase transition of the Ising model on `ℤ^d`

Let the flux of a finite set `S ∋ 0` be `φ_β(S) = ∑_{x ∈ S} ∑_{y ∈ N x \\ S} β ⟨σ_0 σ_x⟩_S`.
Below the critical inverse temperature some finite set has flux below `1`, so the pair
correlations of every finite volume decay exponentially. The two magnetization bounds of
`IsingSharpness.lean` are turned into bounds of the pressure `p` by the gradient inequality: if one
flux is below `1`, then `p h - p 0 ≤ C h²` and the Gibbs measure is unique; if every flux is at
least `1`, then `p h - p 0 ≥ c |h|` and it is not. Since uniqueness at `β` implies uniqueness at
every smaller inverse temperature, this locates the critical point.

## Main results

* `TauCeti.existsUnique_isIsingGibbs_of_flux_lt_one`: a flux below `1` gives uniqueness.
* `TauCeti.not_existsUnique_isIsingGibbs_of_one_le_flux`: fluxes at least `1` at `β₁` give
  non-uniqueness above `β₁`.
* `TauCeti.existsUnique_isIsingGibbs_of_forall_integral_spin_mul_spin_le`: exponential decay of
  the two-point function gives uniqueness, the converse of sharpness.
* `TauCeti.exists_flux_lt_one_of_lt_criticalBeta`: below the critical point some flux is below `1`.
* `TauCeti.exists_integral_spin_mul_spin_le_pow_of_lt_criticalBeta`: **sharpness**, exponential
  decay below the critical point.
* `TauCeti.IsPlusState.sqrt_le_integral_spin_of_criticalBeta_lt`: **the mean-field lower bound**
  on the spontaneous magnetization above the critical point.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745.
* M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of Ising-type
  models is sharp*, J. Stat. Phys. 47 (1987), 343–374.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory
open scoped Topology

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- The cube `{0, …, n - 1}^d`. -/
local notation "C[" n "]" => Fintype.piFinset fun _ : Fin d ↦ Ico (0 : ℤ) (n : ℕ)

/-- The model on the vertices of `S` with field `h` and coupling `β`. -/
local notation "μ[" S ", " β ", " h "]" =>
  Measure.count.tilted (SimpleGraph.isingEnergy
    (SimpleGraph.induce (SetLike.coe (S : Finset (Fin d → ℤ))) (latticeGraph d))
    (fun _ ↦ h) fun _ ↦ β)

/-- The partition function of `S`. -/
local notation "Z[" S ", " β ", " h "]" =>
  ∫ s, exp (SimpleGraph.isingEnergy
    (SimpleGraph.induce (SetLike.coe (S : Finset (Fin d → ℤ))) (latticeGraph d))
    (fun _ ↦ h) (fun _ ↦ β) s) ∂Measure.count

/-- The flux of `S` around the origin at the coupling `β`. -/
local notation "φ[" β "] " S:max ho:max =>
  ∑ x : (SetLike.coe (S : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)),
    (∑ _y ∈ SimpleGraph.neighborFinset (latticeGraph d) x \ S, (β : ℝ)) *
    ∫ z, (((z ⟨0, ho⟩ : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      (SimpleGraph.isingEnergy
        (SimpleGraph.induce (SetLike.coe (S : Finset (Fin d → ℤ))) (latticeGraph d))
        0 fun _ ↦ β)

/-- The translations are automorphisms of `ℤ^d`, so the lattice is vertex-transitive. -/
private lemma exists_iso_apply_zero (a : Fin d → ℤ) :
    ∃ ψ : latticeGraph d ≃g latticeGraph d, ψ 0 = a :=
  ⟨⟨Equiv.addRight a, by simp [latticeGraph_adj]⟩, zero_add a⟩

/-- The magnetizations are nonnegative in a nonnegative field. -/
private lemma integral_spin_nonneg (Λ : Finset (Fin d → ℤ)) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (a : Set.Elem (SetLike.coe Λ : Set (Fin d → ℤ))) :
    0 ≤ ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) ∂μ[Λ, β, h] :=
  (abs_nonneg _).trans <|
    ((latticeGraph d).induce (SetLike.coe Λ : Set (Fin d → ℤ))).abs_integral_tilted_isingEnergy_le
      le_rfl (h := fun _ ↦ h) (h' := fun _ ↦ h) (J := fun _ ↦ β) (J' := fun _ ↦ β)
      (fun _ ↦ (abs_of_nonneg hh).le) (fun _ _ ↦ hβ) (fun _ _ ↦ (abs_of_nonneg hβ).le)
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) a)

/-- The gradient inequality: the total magnetization at `h` bounds the increase of `log Z`. -/
private lemma mul_sum_integral_spin_le (Λ : Finset (Fin d → ℤ)) (β h h' : ℝ) :
    (h' - h) * ∑ a, ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) ∂μ[Λ, β, h] ≤
      log Z[Λ, β, h'] - log Z[Λ, β, h] := by
  refine le_trans (le_of_eq ?_) (integral_tilted_sub_le_log_integral_exp_sub
    (μ := Measure.count) .of_finite .of_finite .of_finite)
  have : IsProbabilityMeasure (μ[Λ, β, h]) := isProbabilityMeasure_tilted .of_finite
  rw [mul_sum]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Pi.sub_apply, isingEnergy_apply, add_sub_add_right_eq_sub, ← sum_sub_distrib, sub_mul]

/-- The partition function is even in the field. -/
private lemma partition_neg_field (Λ : Finset (Fin d → ℤ)) (β h : ℝ) :
    Z[Λ, β, -h] = Z[Λ, β, h] := by
  simp only [integral_count]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ congrArg exp ?_
  simp only [isingEnergy_apply, Equiv.neg_apply]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a _ ↦ by simp)
    (sum_congr rfl fun e _ ↦ congrArg (β * ·) ?_)
  induction e using Sym2.ind with
  | _ u v => simp

/-- A magnetization `c` of the volume `Λ ∋ 0` is felt at every site of a large volume whose
translate of `Λ` lies inside it. -/
private lemma mul_card_sub_le_sum_integral_spin {Λ Δ : Finset (Fin d → ℤ)} (hΛ : 0 ∈ Λ) {c : ℝ}
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hc0 : 0 ≤ c)
    (hc : c ≤ ∫ x, (((x ⟨0, hΛ⟩ : ℤˣ) : ℤ) : ℝ) ∂μ[Λ, β, h]) :
    c * (#Δ - ∑ a ∈ Λ, (#{x ∈ Δ | x + a ∉ Δ} : ℝ)) ≤
      ∑ x, ∫ y, (((y x : ℤˣ) : ℤ) : ℝ) ∂μ[Δ, β, h] := by
  set G := {x ∈ Δ | ∀ a ∈ Λ, x + a ∈ Δ} with hG
  have hGsub : G ⊆ Δ := filter_subset _ _
  have hbad : (#Δ : ℝ) - ∑ a ∈ Λ, (#{x ∈ Δ | x + a ∉ Δ} : ℝ) ≤ #G := by
    have : Δ ⊆ G ∪ Λ.biUnion fun a ↦ {x ∈ Δ | x + a ∉ Δ} := fun x hx ↦ by
      by_cases h : ∀ a ∈ Λ, x + a ∈ Δ
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · push Not at h
        obtain ⟨a, ha, hxa⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hx, hxa⟩⟩)
    have h1 := (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    rw [sub_le_iff_le_add]
    exact_mod_cast h1
  have hgood (x : Set.Elem (SetLike.coe Δ : Set (Fin d → ℤ))) (hx : x.val ∈ G) :
      c ≤ ∫ y, (((y x : ℤˣ) : ℤ) : ℝ) ∂μ[Δ, β, h] := by
    set ψ : latticeGraph d ≃g latticeGraph d :=
      ⟨Equiv.addRight x.val, by simp [latticeGraph_adj]⟩ with hψ
    have hsub : Λ.map ψ.toEquiv.toEmbedding ⊆ Δ := fun y hy ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hy
      change a + x.val ∈ Δ
      rw [add_comm]
      exact (mem_filter.1 hx).2 a ha
    have hmono := (latticeGraph d).integral_tilted_isingEnergy_induce_mono hsub (h := fun _ ↦ h)
      (J := fun _ ↦ β) (fun _ ↦ hh) (fun _ _ ↦ hβ)
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) ⟨ψ 0, mem_coe.2 (mem_map_of_mem ψ.toEquiv.toEmbedding hΛ)⟩)
    simp only [Pi.evalMonoidHom_apply] at hmono
    rw [integral_spin_map_iso (latticeGraph d) ψ Λ hΛ β h] at hmono
    refine hc.trans (hmono.trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_)))
    have : ψ 0 = x.val := zero_add _
    simp only [this]
  calc c * (#Δ - ∑ a ∈ Λ, (#{x ∈ Δ | x + a ∉ Δ} : ℝ))
      ≤ c * #G := mul_le_mul_of_nonneg_left hbad hc0
    _ = ∑ x : (SetLike.coe Δ : Set (Fin d → ℤ)), if x.val ∈ G then c else 0 := by
        refine Eq.trans ?_ (sum_coe_sort Δ fun x ↦ if x ∈ G then c else 0).symm
        rw [sum_ite_mem, inter_eq_right.2 hGsub, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun x _ ↦ by
        split_ifs with hx
        exacts [hgood x hx, integral_spin_nonneg Δ hβ hh x]

/-- The pressure along the cubes, with its evenness in the field and the uniqueness criterion. -/
private lemma exists_even_pressure (hβ : 0 ≤ β) :
    ∃ p : ℝ → ℝ, (∀ h, Tendsto (fun n : ℕ ↦ log Z[C[n], β, h] / #(C[n])) atTop (𝓝 (p h))) ∧
      (∀ h, p (-h) = p h) ∧ (DifferentiableAt ℝ p 0 ↔ ∃! ν, IsIsingGibbs d β 0 ν) := by
  obtain ⟨p, hp, hiff, -⟩ := exists_isingPressure_and_differentiableAt_iff (d := d) hβ
  have hp' (h : ℝ) : Tendsto (fun n : ℕ ↦ log Z[C[n], β, h] / #(C[n])) atTop (𝓝 (p h)) := hp h
  refine ⟨p, hp', fun h ↦ tendsto_nhds_unique (hp' (-h)) ((hp' h).congr fun n ↦ ?_), hiff 0⟩
  rw [partition_neg_field]

/-- **A flux below `1` bounds the pressure quadratically** in the field. -/
private lemma pressure_sub_mem_Icc_of_flux_lt_one (hβ : 0 ≤ β) (S : Finset (Fin d → ℤ))
    (ho : 0 ∈ S) (hflux : φ[β] S ho < 1) {p : ℝ → ℝ}
    (hp : ∀ h, Tendsto (fun n : ℕ ↦ log Z[C[n], β, h] / #(C[n])) atTop (𝓝 (p h))) {h : ℝ}
    (hh : 0 ≤ h) : p h - p 0 ∈ Set.Icc 0 (#S / (1 - φ[β] S ho) * h ^ 2) := by
  set K : ℝ := #S / (1 - φ[β] S ho) with hK
  have hK0 : 0 ≤ K := div_nonneg (by positivity) (sub_pos.2 hflux).le
  have hn (n : ℕ) : 0 ≤ log Z[C[n], β, h] - log Z[C[n], β, 0] ∧
      log Z[C[n], β, h] - log Z[C[n], β, 0] ≤ K * h ^ 2 * #(C[n]) := by
    constructor
    · refine le_trans ?_ (mul_sum_integral_spin_le (C[n]) β 0 h)
      rw [sub_zero]
      exact mul_nonneg hh (sum_nonneg fun a _ ↦ integral_spin_nonneg _ hβ le_rfl a)
    · have h1 := mul_sum_integral_spin_le (C[n]) β h 0
      have h2 := sum_le_card_nsmul univ _ (K * h) fun a _ ↦
        ((latticeGraph d).integral_spin_le_div_of_flux_lt_one (o := 0)
          exists_iso_apply_zero hβ hh S ho hflux (C[n]) a).trans_eq
          (show (#S : ℝ) * h / (1 - φ[β] S ho) = K * h by rw [hK, div_mul_eq_mul_div])
      rw [card_univ, show Fintype.card (SetLike.coe (C[n]) : Set (Fin d → ℤ)) = #(C[n]) from
        Fintype.card_coe _, nsmul_eq_mul] at h2
      nlinarith [mul_le_mul_of_nonneg_left h2 hh]
  have hlim := (hp h).sub (hp 0)
  refine ⟨ge_of_tendsto' hlim fun n ↦ ?_, le_of_tendsto' hlim fun n ↦ ?_⟩
  · rw [div_sub_div_same]
    exact div_nonneg (hn n).1 (by positivity)
  · rw [div_sub_div_same]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (hn n).2

/-- **A flux below `1` gives uniqueness** of the Gibbs measure in zero field. -/
theorem existsUnique_isIsingGibbs_of_flux_lt_one (hβ : 0 ≤ β) (S : Finset (Fin d → ℤ))
    (ho : 0 ∈ S) (hflux : φ[β] S ho < 1) : ∃! ν, IsIsingGibbs d β 0 ν := by
  obtain ⟨p, hp, heven, hiff⟩ := exists_even_pressure (d := d) hβ
  refine hiff.1 ?_
  set K : ℝ := #S / (1 - φ[β] S ho) with hK
  have hK0 : 0 ≤ K := div_nonneg (by positivity) (sub_pos.2 hflux).le
  have key (h : ℝ) (hh : 0 ≤ h) : 0 ≤ p h - p 0 ∧ p h - p 0 ≤ K * h ^ 2 :=
    pressure_sub_mem_Icc_of_flux_lt_one hβ S ho hflux hp hh
  have hbound (h : ℝ) : |p h - p 0| ≤ K * h ^ 2 := by
    obtain hh | hh := le_total 0 h
    · exact (abs_of_nonneg (key h hh).1).le.trans (key h hh).2
    · have h1 := key (-h) (neg_nonneg.2 hh)
      rw [heven, neg_sq] at h1
      exact (abs_of_nonneg h1.1).le.trans h1.2
  have hO : (fun h ↦ p h - p 0) =O[𝓝 0] fun h : ℝ ↦ ‖h - 0‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound K <| .of_forall fun h ↦ by
      simpa [abs_of_nonneg (sq_nonneg h)] using hbound h
  have h1 := (hO.hasFDerivAt (𝕜 := ℝ) one_lt_two).differentiableAt
  simpa using h1.add_const (p 0)

/-- Every flux is nondecreasing in the coupling (Griffiths). -/
private lemma flux_mono (S : Finset (Fin d → ℤ)) (ho : 0 ∈ S) {β' : ℝ} (hβ : 0 ≤ β)
    (hle : β ≤ β') : φ[β] S ho ≤ φ[β'] S ho := by
  have hβ' := hβ.trans hle
  refine sum_le_sum fun x _ ↦ ?_
  set H := (latticeGraph d).induce (SetLike.coe S : Set (Fin d → ℤ))
  have hcorr (b b' : ℝ) (hb : 0 ≤ b) (hbb' : b ≤ b') :=
    H.abs_integral_tilted_isingEnergy_le le_rfl (h := 0) (h' := 0) (J := fun _ ↦ b')
      (J' := fun _ ↦ b) (fun _ ↦ abs_zero.le) (fun _ _ ↦ hb.trans hbb')
      (fun _ _ ↦ (abs_of_nonneg hb).le.trans hbb')
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) ⟨0, ho⟩ * Pi.evalMonoidHom (fun _ ↦ ℤˣ) x)
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at hcorr
  exact mul_le_mul (sum_le_sum fun _ _ ↦ hle) ((le_abs_self _).trans (hcorr β β' hβ hle))
    ((abs_nonneg _).trans (hcorr β β hβ le_rfl)) (sum_nonneg fun _ _ ↦ hβ')

/-- If every flux is at least `1` at `β₁`, the pressure at `β > β₁` grows at least like `c h`
in the field `h`, for every `c ≥ 0` with `c² (1 + L) < L` where `L = log (β / β₁)`. -/
private lemma mul_le_pressure_sub_of_one_le_flux {β₁ c : ℝ} (hβ₁ : 0 < β₁) (hlt : β₁ ≤ β)
    (hflux : ∀ (S : Finset (Fin d → ℤ)) (ho : 0 ∈ S), 1 ≤ φ[β₁] S ho) {p : ℝ → ℝ}
    (hp : ∀ h, Tendsto (fun n : ℕ ↦ log Z[C[n], β, h] / #(C[n])) atTop (𝓝 (p h)))
    (hc0 : 0 ≤ c) (hcL : c ^ 2 * (1 + log (β / β₁)) < log (β / β₁)) {h : ℝ} (hh : 0 < h) :
    c * h ≤ p h - p 0 := by
  have hβ := hβ₁.le.trans hlt
  suffices key : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, c * ((1 - ε) * h) ≤ p h - p 0 by
    have hlim : Tendsto (fun ε : ℝ ↦ c * ((1 - ε) * h)) (𝓝[>] 0) (𝓝 (c * ((1 - 0) * h))) :=
      ((((tendsto_const_nhds.sub tendsto_id).mul_const h).const_mul c).mono_left
        nhdsWithin_le_nhds)
    rw [sub_zero, one_mul] at hlim
    exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  intro ε hε
  have hεh : 0 < ε * h := mul_pos hε.1 hh
  have hrest : 0 ≤ (1 - ε) * h := mul_nonneg (sub_nonneg.2 hε.2.le) hh.le
  obtain ⟨Λ, hΛ, hm⟩ := (latticeGraph d).exists_lt_integral_spin_of_one_le_flux (o := 0)
    exists_iso_apply_zero hβ₁ hlt hεh
    (fun b hb S ho ↦ (hflux S ho).trans (flux_mono S ho hβ₁.le hb.1)) hcL
  have hn : ∀ᶠ n : ℕ in atTop, c * ((1 - ε) * h) *
      (1 - ∑ a ∈ Λ, (#{x ∈ C[n] | x + a ∉ C[n]} : ℝ) / #(C[n])) ≤
        log Z[C[n], β, h] / #(C[n]) - log Z[C[n], β, 0] / #(C[n]) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hne : (C[n]).Nonempty :=
      Fintype.piFinset_nonempty.2 fun _ ↦ nonempty_Ico.2 (Int.natCast_pos.2 hn)
    have hC : (0 : ℝ) < #(C[n]) := Nat.cast_pos.2 (card_pos.2 hne)
    have h1 := mul_card_sub_le_sum_integral_spin (Δ := C[n]) hΛ hβ hεh.le hc0 hm.le
    have h2 := mul_sum_integral_spin_le (C[n]) β (ε * h) h
    have h3 := mul_sum_integral_spin_le (C[n]) β 0 (ε * h)
    have h4 := sum_nonneg (s := univ) fun a _ ↦
      integral_spin_nonneg (C[n]) hβ (le_refl (0 : ℝ)) a
    rw [← sum_div, div_sub_div_same, le_div_iff₀ hC, mul_assoc, sub_mul (1 : ℝ) (_ / _), one_mul,
      div_mul_cancel₀ _ hC.ne']
    rw [← one_sub_mul] at h2
    rw [sub_zero] at h3
    nlinarith [mul_le_mul_of_nonneg_left h1 hrest, mul_nonneg hεh.le h4]
  have h0 : Tendsto (fun n : ℕ ↦ c * ((1 - ε) * h) *
      (1 - ∑ a ∈ Λ, (#{x ∈ C[n] | x + a ∉ C[n]} : ℝ) / #(C[n]))) atTop
      (𝓝 (c * ((1 - ε) * h) * (1 - ∑ _a ∈ Λ, (0 : ℝ)))) :=
    (tendsto_const_nhds.sub (tendsto_finsetSum _ fun a _ ↦
      tendsto_card_filter_add_notMem_div a)).const_mul _
  rw [sum_const_zero, sub_zero, mul_one] at h0
  exact le_of_tendsto_of_tendsto h0 ((hp h).sub (hp 0)) hn

/-- **Fluxes at least `1` give non-uniqueness.** If every finite set around the origin has flux at
least `1` at `β₁ > 0`, then the Gibbs measure in zero field is not unique at any `β > β₁`. -/
theorem not_existsUnique_isIsingGibbs_of_one_le_flux {β₁ : ℝ} (hβ₁ : 0 < β₁) (hlt : β₁ < β)
    (hflux : ∀ (S : Finset (Fin d → ℤ)) (ho : 0 ∈ S), 1 ≤ φ[β₁] S ho) :
    ¬∃! ν, IsIsingGibbs d β 0 ν := by
  obtain ⟨p, hp, heven, hiff⟩ := exists_even_pressure (d := d) (hβ₁.trans hlt).le
  have hL : 0 < log (β / β₁) := log_pos ((one_lt_div hβ₁).2 hlt)
  set c := √(log (β / β₁) / (2 * (1 + log (β / β₁)))) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcL : c ^ 2 * (1 + log (β / β₁)) < log (β / β₁) := by
    rw [hc, sq_sqrt (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [← hiff]
  exact Function.Even.not_differentiableAt_zero heven hc0 fun h hh ↦
    mul_le_pressure_sub_of_one_le_flux hβ₁ hlt.le hflux hp hc0.le hcL hh

/-- Below the critical inverse temperature some finite set around the origin has flux below `1`. -/
theorem exists_flux_lt_one_of_lt_criticalBeta (hβ : 0 ≤ β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) :
    ∃ (S : Finset (Fin d → ℤ)) (ho : 0 ∈ S), φ[β] S ho < 1 := by
  obtain rfl | hβ0 := hβ.eq_or_lt
  · exact ⟨{0}, mem_singleton_self _, by simp⟩
  by_contra! hflux
  refine hc.not_ge (isingCriticalBeta_le_iff.2 fun b hb huniq ↦ ENNReal.ofReal_le_ofReal ?_)
  by_contra! hlt
  exact not_existsUnique_isIsingGibbs_of_one_le_flux hβ0 hlt hflux huniq

/-- **The pressure is quadratic in the field below the critical temperature**, uniformly in the
coupling: there is `K` with `p h - p 0 ≤ K h²` for every `0 ≤ β' ≤ β` and `h ≥ 0`. -/
theorem exists_pressure_sub_le_mul_sq_of_lt_criticalBeta (hβ : 0 ≤ β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) :
    ∃ K : ℝ, ∀ β' ∈ Set.Icc 0 β, ∀ p : ℝ → ℝ,
      (∀ h, Tendsto (fun n : ℕ ↦ log Z[C[n], β', h] / #(C[n])) atTop (𝓝 (p h))) →
      ∀ h, 0 ≤ h → p h - p 0 ≤ K * h ^ 2 := by
  obtain ⟨S, ho, hflux⟩ := exists_flux_lt_one_of_lt_criticalBeta hβ hc
  refine ⟨#S / (1 - φ[β] S ho), fun β' hβ' p hp h hh ↦ ?_⟩
  have hmono := flux_mono S ho hβ'.1 hβ'.2
  refine (pressure_sub_mem_Icc_of_flux_lt_one hβ'.1 S ho (hmono.trans_lt hflux) hp hh).2.trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg h))
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 hflux) (by linarith)

/-- **Sharpness of the phase transition** (Aizenman–Barsky–Fernández; the proof of
Duminil-Copin and Tassion): below the critical inverse temperature the pair correlations of every
finite volume decay exponentially in the graph distance. -/
theorem exists_integral_spin_mul_spin_le_pow_of_lt_criticalBeta (hβ : 0 ≤ β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ L : ℕ, 0 < L ∧ ∀ (Λ : Finset (Fin d → ℤ)) (n : ℕ)
      (a z : Set.Elem (SetLike.coe Λ : Set (Fin d → ℤ))),
      ((n * L : ℕ) : ℕ∞) ≤ (latticeGraph d).edist a z →
      ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (SimpleGraph.isingEnergy
          (SimpleGraph.induce (SetLike.coe Λ) (latticeGraph d)) 0 fun _ ↦ β) ≤ q ^ n := by
  obtain ⟨S, ho, hflux⟩ := exists_flux_lt_one_of_lt_criticalBeta hβ hc
  exact (latticeGraph d).exists_integral_spin_mul_spin_le_pow_of_flux_lt_one (o := 0)
    connected_latticeGraph exists_iso_apply_zero hβ S ho hflux

/-- **Finite susceptibility of the Ising model on `ℤ^d` below `β_c`.** -/
theorem exists_sum_integral_spin_mul_spin_le_of_lt_criticalBeta (hβ : 0 ≤ β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) :
    ∃ C : ℝ, ∀ (Λ : Finset (Fin d → ℤ)) (a : (SetLike.coe Λ : Set (Fin d → ℤ))),
      ∑ z, ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (SimpleGraph.isingEnergy
          (SimpleGraph.induce (SetLike.coe Λ) (latticeGraph d)) 0 fun _ ↦ β) ≤ C := by
  obtain ⟨S, ho, hflux⟩ := exists_flux_lt_one_of_lt_criticalBeta hβ hc
  exact ⟨_, (latticeGraph d).sum_integral_spin_mul_spin_le_div_of_flux_lt_one (o := 0)
    exists_iso_apply_zero hβ S ho hflux⟩

/-- **Decay of the two-point function gives uniqueness.** Suppose that in every finite volume with
free boundary the correlation of the origin with `z` is at most `C q ^ |z i|`, for every coordinate
`i`, with `q < 1`. Then the Gibbs measure without field is unique. -/
theorem existsUnique_isIsingGibbs_of_forall_integral_spin_mul_spin_le (hβ : 0 ≤ β) {C q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ (Λ : Finset (Fin d → ℤ)) (ho : 0 ∈ Λ) (z : Set.Elem (SetLike.coe Λ : Set (Fin d → ℤ)))
      (i : Fin d), ∫ s, (((s ⟨0, ho⟩ : ℤˣ) : ℤ) : ℝ) * (((s z : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted
        (SimpleGraph.isingEnergy
          (SimpleGraph.induce (SetLike.coe Λ) (latticeGraph d)) 0 fun _ ↦ β) ≤
      C * q ^ (z.val i).natAbs) :
    ∃! ν, IsIsingGibbs d β 0 ν := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 * d * β * |C| * 3 ^ d * ((n : ℝ) ^ d * q ^ n))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one d
      (by rwa [abs_of_nonneg hq])).const_mul (2 * d * β * |C| * 3 ^ d)
  obtain ⟨n, hn, hn1⟩
      := ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  set S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Icc (-(n : ℤ)) n with hS
  have ho : (0 : Fin d → ℤ) ∈ S := Fintype.mem_piFinset.2 fun _ ↦ by simp
  refine existsUnique_isIsingGibbs_of_flux_lt_one hβ S ho (lt_of_le_of_lt ?_ hn)
  have hterm (x : (SetLike.coe S : Set (Fin d → ℤ))) :
      (∑ _y ∈ SimpleGraph.neighborFinset (latticeGraph d) x \ S, β) *
        ∫ z, (((z ⟨0, ho⟩ : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (SimpleGraph.isingEnergy
            (SimpleGraph.induce (SetLike.coe S) (latticeGraph d)) 0 fun _ ↦ β) ≤
      2 * d * β * (|C| * q ^ n) := by
    by_cases hx : ∃ i, (x.val i).natAbs = n
    · obtain ⟨i, hi⟩ := hx
      have hcorr := (h S ho x i).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hq _))
      rw [hi] at hcorr
      have hcard : #(SimpleGraph.neighborFinset (latticeGraph d) x.val \ S) ≤ 2 * d :=
        (card_le_card sdiff_subset).trans (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, latticeGraph_degree])
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left hcorr (mul_nonneg (by positivity) hβ)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hβ) (by positivity)
      exact_mod_cast hcard
    · have hsub : SimpleGraph.neighborFinset (latticeGraph d) x.val \ S = ∅ := by
        refine sdiff_eq_empty_iff_subset.2 fun y hy ↦ Fintype.mem_piFinset.2 fun i ↦ ?_
        have hxS := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_coe.1 x.property) i)
        have hxi : (x.val i).natAbs ≠ n := fun h ↦ hx ⟨i, h⟩
        have hstep := abs_le.1 <|
          (single_le_sum (f := fun j ↦ |x.val j - y j|) (fun _ _ ↦ abs_nonneg _)
              (mem_univ i)).trans_eq
            (latticeGraph_adj.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hy))
        exact Finset.mem_Icc.2 (by omega)
      rw [hsub, sum_empty, zero_mul]
      positivity
  refine (sum_le_sum fun x _ ↦ hterm x).trans ?_
  have hcardS : (Fintype.card (SetLike.coe S : Set (Fin d → ℤ)) : ℝ) ≤ 3 ^ d * (n : ℝ) ^ d := by
    have h1 : Fintype.card (SetLike.coe S : Set (Fin d → ℤ)) = (2 * n + 1) ^ d := by
      rw [show Fintype.card (SetLike.coe S : Set (Fin d → ℤ)) = #S from Fintype.card_coe S, hS,
        Fintype.card_piFinset_const, Int.card_Icc]
      congr 1
      omega
    rw [h1, ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * n + 1 ≤ 3 * n) d
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcardS (by positivity)).trans_eq ?_
  ring

/-- If every flux is at least `1` at `β₁ > 0`, the zero-field plus state at `β > β₁` has
magnetization at least `√(L / (1 + L))` with `L = log (β / β₁)`. -/
theorem sqrt_div_one_add_le_integral_spin {β₁ : ℝ} (hβ₁ : 0 < β₁) (hlt : β₁ < β)
    (hflux : ∀ (S : Finset (Fin d → ℤ)) (ho : 0 ∈ S), 1 ≤ φ[β₁] S ho)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) :
    √(log (β / β₁) / (1 + log (β / β₁))) ≤ ∫ ω, spin ω.val 0 ∂μ := by
  have hβ := (hβ₁.trans hlt).le
  set L := log (β / β₁) with hL
  have hL0 : 0 < L := log_pos ((one_lt_div hβ₁).2 hlt)
  obtain ⟨p, hp, -⟩ := exists_even_pressure (d := d) hβ
  have hex (h : ℝ) : ∃ ν, IsPlusState d β h ν ∧ (h = 0 → ν = μ) := by
    obtain rfl | hh := eq_or_ne h 0
    · exact ⟨μ, hμ, fun _ ↦ rfl⟩
    obtain ⟨ν, hν, -⟩ := exists_isPlusState (d := d) hβ h
    exact ⟨ν, hν, fun h0 ↦ (hh h0).elim⟩
  choose ν hν hν0 using hex
  have hslope := IsPlusState.hasDerivWithinAt_pressure_Ioi (l := atTop) hβ hν
    ((eventually_gt_atTop 0).mono fun n hn ↦
      Fintype.piFinset_nonempty.2 fun _ ↦ nonempty_Ico.2 (Int.natCast_pos.2 hn))
    tendsto_card_filter_add_notMem_div hp 0
  rw [hν0 0 rfl, hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi] at hslope
  have key (c : ℝ) (hc : c ∈ Set.Ioo 0 √(L / (1 + L))) : c ≤ ∫ ω, spin ω.val 0 ∂μ := by
    have hc2 : c ^ 2 < L / (1 + L) := (lt_sqrt hc.1.le).1 hc.2
    rw [lt_div_iff₀ (by positivity)] at hc2
    refine ge_of_tendsto hslope (mem_of_superset self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
    rw [Set.mem_ofPred_eq, slope_def_field, sub_zero, le_div_iff₀ hh]
    exact mul_le_pressure_sub_of_one_le_flux hβ₁ hlt.le hflux hp hc.1.le hc2 hh
  have h0 : 0 < √(L / (1 + L)) := Real.sqrt_pos.2 (by positivity)
  exact le_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT h0) key)

/-- **The mean-field lower bound on the spontaneous magnetization** (Aizenman–Barsky–Fernández,
Duminil-Copin–Tassion). Above the critical inverse temperature `β_c` of `ℤ^d`, the magnetization
of the zero-field plus state is at least `√(L / (1 + L))` with `L = log (β / β_c)`. -/
theorem IsPlusState.sqrt_le_integral_spin_of_criticalBeta_lt
    (hc : isingCriticalBeta d < ENNReal.ofReal β) {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β 0 μ) :
    √(log (β / (isingCriticalBeta d).toReal) / (1 + log (β / (isingCriticalBeta d).toReal))) ≤
      ∫ ω, spin ω.val 0 ∂μ := by
  set βc := (isingCriticalBeta d).toReal with hβc
  have htop : isingCriticalBeta d ≠ ⊤ := (hc.trans ENNReal.ofReal_lt_top).ne
  have hβc0 : 0 < βc := ENNReal.toReal_pos (isingCriticalBeta_pos d).ne' htop
  have hlt : βc < β := ENNReal.toReal_lt_of_lt_ofReal hc
  have hcont : ContinuousAt (fun b : ℝ ↦ √(log (β / b) / (1 + log (β / b)))) βc := by
    have hlog : ContinuousAt (fun b : ℝ ↦ log (β / b)) βc :=
      (continuousAt_const.div continuousAt_id hβc0.ne').log (div_pos (hβc0.trans hlt) hβc0).ne'
    refine (hlog.div (continuousAt_const.add hlog) ?_).sqrt
    exact (add_pos one_pos (log_pos ((one_lt_div hβc0).2 hlt))).ne'
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi βc))) ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with β₁ hβ₁
  refine sqrt_div_one_add_le_integral_spin (hβc0.trans hβ₁.1) hβ₁.2 (fun S ho ↦ ?_) hμ
  by_contra! hflux
  refine not_existsUnique_isIsingGibbs (β := β₁) ?_
    (existsUnique_isIsingGibbs_of_flux_lt_one (hβc0.trans hβ₁.1).le S ho hflux)
  rw [← ENNReal.ofReal_toReal htop, ← hβc]
  exact (ENNReal.ofReal_lt_ofReal_iff (hβc0.trans hβ₁.1)).2 hβ₁.1

end TauCeti

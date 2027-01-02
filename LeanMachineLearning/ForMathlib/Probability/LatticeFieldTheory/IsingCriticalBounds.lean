/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.BoxIntegral.RiemannSumCube
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LatticeGreenFunction
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalDecay
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpnessLattice
public import Mathlib.Analysis.SpecialFunctions.Artanh
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingFisher
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.Fourier.ZMod
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Explicit bounds for the critical point of the Ising model on `ℤ^d`

For `d ≥ 3` the critical point is at most the lattice integral
`∫_{(0,1]^d} dθ / λ(θ)`, where `λ(θ) = ∑_i (2 - 2 cos (2 π θ_i))`: in dimension three this is half
of Watson's integral, about `0.2527`,
and here at most `0.2528`. In every dimension `d` it is at least
`artanh (1 / (2 d - 1))` (Fisher), which is `log (3 / 2) / 2 ≈ 0.2027` for `d = 3`.

The upper bound is the infrared bound for one site on a large torus: below the critical point the
zero momentum disappears by sharpness, and the other momenta add up to a Riemann sum.

## Main results

* `TauCeti.inv_two_mul_le_isingCriticalBeta`: `1 / (2 d) ≤ β_c(d)`.
* `TauCeti.le_isingCriticalBeta_of_mul_tanh_le_one`: `β ≤ β_c(d)` if `(2 d - 1) tanh β ≤ 1`.
* `TauCeti.artanh_inv_le_isingCriticalBeta`,
  `TauCeti.log_three_halves_div_two_le_isingCriticalBeta`.
* `TauCeti.isingCriticalBeta_le_lintegral`: `β_c(d) ≤ ∫ dθ / λ(θ)` for `d ≥ 3`.
* `TauCeti.isingCriticalBeta_three_le`, `TauCeti.isingCriticalBeta_three_mem_Icc`:
  `log (3 / 2) / 2 ≤ β_c(3) ≤ 0.2528`.
* `TauCeti.one_le_add_sum_inv_eigenvalue`: the infrared bound for one site, on any finite group.

## References

* M. E. Fisher, *Critical temperatures of anisotropic Ising lattices. II. General upper bounds*,
  Phys. Rev. 162 (1967), 480-485.
* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79-95.
* B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*, Comm. Math.
  Phys. 77 (1980), 111-126.
-/

public section

open MeasureTheory Real Finset SimpleGraph Filter
open scoped Topology ENNReal

namespace TauCeti

variable {d : ℕ}

/-- The spin at `x`. -/
local notation "σ[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/-- **The critical point is at least `1 / (2 d)`**: below it the single site has a flux less than
`1`. -/
theorem inv_two_mul_le_isingCriticalBeta (d : ℕ) :
    ENNReal.ofReal (2 * (d : ℝ))⁻¹ ≤ isingCriticalBeta d := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hat : a ≠ ⊤ := ha.ne_top
  set β := a.toReal with hβ
  have haβ : a = ENNReal.ofReal β := (ENNReal.ofReal_toReal hat).symm
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hlt : β < (2 * (d : ℝ))⁻¹ := (ENNReal.ofReal_lt_ofReal_iff'.1 (haβ ▸ ha)).1
  have hflux : 2 * (d : ℝ) * β < 1 := by
    have hd : (0 : ℝ) < 2 * (d : ℝ) := inv_pos.1 (hβ0.trans_lt hlt)
    exact (mul_lt_mul_of_pos_left hlt hd).trans_eq (mul_inv_cancel₀ hd.ne')
  have huniq : ∃! ν, IsIsingGibbs d β 0 ν := by
    refine existsUnique_isIsingGibbs_of_flux_lt_one hβ0 {0} (mem_singleton_self _) ?_
    rw [Fintype.sum_eq_single ⟨0, by simp⟩ fun x hx ↦ absurd (Subtype.ext (by simpa using
      x.property)) hx]
    have hN : (latticeGraph d).neighborFinset (0 : Fin d → ℤ) \ {0} =
        (latticeGraph d).neighborFinset 0 :=
      sdiff_eq_self_of_disjoint (disjoint_singleton_right.2 (by simp))
    have h1 (z : (SetLike.coe ({0} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) → ℤˣ) :
        σ[z, ⟨0, by simp⟩] * σ[z, ⟨0, by simp⟩] = 1 := by
      rcases Int.units_eq_one_or (z ⟨0, by simp⟩) with h | h <;> simp [h]
    simp only [hN, sum_const, card_neighborFinset_eq_degree, latticeGraph_degree, nsmul_eq_mul, h1]
    have := isProbabilityMeasure_tilted (μ := Measure.count)
      (f := ((latticeGraph d).induce (SetLike.coe ({0} : Finset (Fin d → ℤ)))).isingEnergy
        (fun _ ↦ (0 : ℝ)) fun _ ↦ β) .of_finite
    rw [integral_const, probReal_univ, one_smul, mul_one]
    exact_mod_cast hflux
  rw [haβ, isingCriticalBeta_def]
  exact le_iSup_of_le β (le_iSup₂_of_le hβ0 huniq le_rfl)

/-- The sum over the characters of the torus of a function of the eigenvalue of the Laplacian, as a
sum over the grid. -/
private lemma sum_addChar_comp_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) [NeZero m]
    (g : ℝ → ℝ) :
    ∑ χ : AddChar (ι → ZMod m) ℂ, g (∑ i, (2 - 2 * (χ (Pi.single i 1)).re)) =
      ∑ j : ι → Fin m, g (∑ i, (2 - 2 * cos (2 * π * (((j i : ℕ) + 1) / m)))) := by
  classical
  let φ (j : ι → Fin m) : (ι → ZMod m) →+ ZMod m :=
    { toFun := fun x ↦ ∑ i, (((j i : ℕ) + 1 : ℕ) : ZMod m) * x i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, sum_add_distrib] }
  let e (j : ι → Fin m) : AddChar (ι → ZMod m) ℂ := ZMod.stdAddChar.compAddMonoidHom (φ j)
  have he (j : ι → Fin m) (i : ι) :
      e j (Pi.single i 1) = ZMod.stdAddChar (((j i : ℕ) + 1 : ℕ) : ZMod m) := by
    refine congrArg ZMod.stdAddChar ?_
    change ∑ k, (((j k : ℕ) + 1 : ℕ) : ZMod m) * (Pi.single i 1 : ι → ZMod m) k = _
    simp [Pi.single_apply]
  have hinj : Function.Injective e := fun j j' h ↦ funext fun i ↦ Fin.ext <| by
    have h1 := ZMod.injective_stdAddChar ((he j i).symm.trans (h ▸ he j' i))
    rw [Nat.cast_add_one, Nat.cast_add_one, add_left_inj] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (j i).isLt, ZMod.val_natCast_of_lt (j' i).isLt] at h2
  have hbij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2
    ⟨hinj, by rw [AddChar.card_eq, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]⟩
  rw [← (Equiv.ofBijective e hbij).sum_comp]
  refine sum_congr rfl fun j _ ↦ congrArg g (sum_congr rfl fun i _ ↦ ?_)
  have hre : (e j (Pi.single i 1)).re = cos (2 * π * (((j i : ℕ) + 1) / m)) := by
    rw [he, ← Int.cast_natCast, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  rw [Equiv.ofBijective_apply, hre]

/-- **The infrared bound for one site** on a Cayley graph with enough reflections: since the spin
squares to `1`, the zero momentum and the inverse eigenvalues of the others add up to at least `1`.
-/
theorem one_le_add_sum_inv_eigenvalue {G ι : Type*} [AddCommGroup G] [Fintype G]
    [Fintype ι] [DecidableEq (AddChar G ℂ)] (s : ι → G) {β : ℝ} (hβ : 0 < β) {J : Type*}
    (r : J → BondReflection fun k : G × ι ↦ (k.1, k.1 + s k.2))
    (hcut : ∀ k, ∃ j n, (r j).bond k = .inr n)
    (hgen : ∀ χ : AddChar G ℂ, χ ≠ 0 → 0 < ∑ i, (2 - 2 * (χ (s i)).re)) :
    let μ := Measure.count.tilted fun z : G → ℤˣ ↦
      β * ∑ k : G × ι, σ[z, k.1] * σ[z, k.1 + s k.2]
    1 ≤ (1 / Fintype.card G) ^ 2 * ∫ z, (∑ x, σ[z, x]) ^ 2 ∂μ +
      (∑ χ ∈ univ.erase (0 : AddChar G ℂ), (∑ i, (2 - 2 * (χ (s i)).re))⁻¹) /
        (Fintype.card G * β) := by
  intro μ
  classical
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted .of_finite
  have h1 (z : G → ℤˣ) : σ[z, 0] ^ 2 = 1 := by
    rcases Int.units_eq_one_or (z 0) with h | h <;> simp [h]
  have h := integral_sq_sum_spin_le_of_bondReflection s β hβ r hcut hgen {0}
  simp only [sum_singleton, h1, integral_const, probReal_univ, one_smul, card_singleton,
    Nat.cast_one, AddChar.norm_apply, one_pow] at h
  refine h.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [sum_div]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [one_div, ← mul_assoc, mul_inv, div_eq_inv_mul]

/-- A sum of inverses is at most the sum of the truncated inverses, plus the sum of the inverses
  over
the terms below the truncation level. -/
private lemma sum_inv_le_sum_inv_max_add {α : Type*} {s t : Finset α} (hts : t ⊆ s)
    {f : α → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ x ∈ s, x ∉ t → c ≤ f x) :
    ∑ x ∈ s, (f x)⁻¹ ≤ ∑ x ∈ s, (max (f x) c)⁻¹ + ∑ x ∈ t, (f x)⁻¹ := by
  classical
  have h0 (x : α) : 0 ≤ (max (f x) c)⁻¹ := inv_nonneg.2 (le_max_of_le_right hc.le)
  rw [← sum_sdiff hts, ← sum_sdiff (f := fun x ↦ (max (f x) c)⁻¹) hts]
  refine add_le_add (le_add_of_le_of_nonneg (sum_le_sum fun x hx ↦ ?_) (sum_nonneg fun x _ ↦ h0 x))
    le_rfl
  obtain ⟨hxs, hxt⟩ := mem_sdiff.1 hx
  rw [max_eq_left (h x hxs hxt)]

/-- **The infrared bound for one site on a large torus** below the critical point: `β` is at most a
Riemann sum of `1 / max λ (4 δ²)`, up to errors which vanish with `δ` and with the side. -/
private lemma le_sum_add_of_flux_lt_one (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) {K : ℝ}
    (hK : ∫ z, (∑ x, σ[z, x]) ^ 2 ∂Measure.count.tilted
        ((SimpleGraph.addCayley (Set.range fun i ↦
          (Pi.single i 1 : Fin d → ZMod (2 * n)))).isingEnergy 0 fun _ ↦ β) ≤
      (2 * n) ^ d * K) :
    β ≤ β * K / (2 * n) ^ d +
      (∑ j : Fin d → Fin (2 * n),
        (max (∑ i, (2 - 2 * cos (2 * π * (((j i : ℕ) + 1) / (2 * n : ℕ))))) (4 * δ ^ 2))⁻¹) /
          (2 * n) ^ d + d * 3 ^ (d - 1) * δ ^ (d - 2) / 2 ^ (d + 1) := by
  classical
  set lam : AddChar (Fin d → ZMod (2 * n)) ℂ → ℝ :=
    fun χ ↦ ∑ i, (2 - 2 * (χ (Pi.single i 1)).re) with hlam
  obtain ⟨hgen, S, h0, hlow, hinv⟩ := exists_lowMomenta (ι := Fin d) (n := n)
    (by rwa [Fintype.card_fin]) hδ
  rw [Fintype.card_fin] at hinv
  set N : ℝ := (2 * n) ^ d with hN
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hN0 : 0 < N := pow_pos (mul_pos two_pos hn0) d
  have hcard : (Fintype.card (Fin d → ZMod (2 * n)) : ℝ) = N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hN]
    push_cast
    ring
  rw [show SimpleGraph.isingEnergy (SimpleGraph.addCayley (Set.range fun i ↦
      (Pi.single i 1 : Fin d → ZMod (2 * n)))) 0 (fun _ ↦ β) = fun z ↦
      β * ∑ k : (Fin d → ZMod (2 * n)) × Fin d, σ[z, k.1] * σ[z, k.1 + Pi.single k.2 1] from
    funext fun z ↦ isingEnergy_torus hn β z] at hK
  obtain ⟨r, hcut⟩ := exists_bondReflection_torus (ι := Fin d) (n := n)
  have h := one_le_add_sum_inv_eigenvalue
    (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ZMod (2 * n))) hβ r hcut hgen
  rw [hcard] at h
  set g : AddChar (Fin d → ZMod (2 * n)) ℂ → ℝ := fun χ ↦ (max (lam χ) (4 * δ ^ 2))⁻¹ with hg
  have hsplit : ∑ χ ∈ univ.erase 0, (lam χ)⁻¹ ≤ ∑ χ, g χ + ∑ χ ∈ S, (lam χ)⁻¹ :=
    (sum_inv_le_sum_inv_max_add (fun χ hχ ↦ mem_erase.2 ⟨ne_of_mem_of_not_mem hχ h0, mem_univ _⟩)
      (show 0 < 4 * δ ^ 2 by positivity) fun χ hχ ↦ hlow χ (mem_erase.1 hχ).1).trans
    (add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun χ _ _ ↦
      inv_nonneg.2 (le_max_of_le_right (by positivity))) le_rfl)
  have hK' : (1 / N) ^ 2 * ∫ z, (∑ x, σ[z, x]) ^ 2 ∂Measure.count.tilted (fun z : (Fin d → ZMod (2
    * n)) → ℤˣ ↦
      β * ∑ k : (Fin d → ZMod (2 * n)) × Fin d, σ[z, k.1] * σ[z, k.1 + Pi.single k.2 1]) ≤
      K / N :=
    (mul_le_mul_of_nonneg_left hK (sq_nonneg _)).trans_eq (by field_simp)
  have h2 : 1 ≤ K / N + (∑ χ, g χ + d * 3 ^ (d - 1) * δ ^ (d - 2) * n ^ d / 2) / (N * β) :=
    h.trans (add_le_add hK' (div_le_div_of_nonneg_right
      (hsplit.trans (add_le_add le_rfl hinv)) (mul_pos hN0 hβ).le))
  have hgrid := sum_addChar_comp_eigenvalue (ι := Fin d) (2 * n) fun t ↦ (max t (4 * δ ^ 2))⁻¹
  rw [← hgrid, show (∑ χ : AddChar (Fin d → ZMod (2 * n)) ℂ,
      (max (∑ i, (2 - 2 * (χ (Pi.single i 1)).re)) (4 * δ ^ 2))⁻¹) = ∑ χ, g χ from rfl]
  generalize ∑ χ, g χ = Γ at h2 ⊢
  refine (le_mul_of_one_le_right hβ.le h2).trans_eq ?_
  have hnd : (n : ℝ) ^ d ≠ 0 := pow_ne_zero _ hn0.ne'
  rw [hN, mul_pow, pow_succ]
  field_simp
  ring

/-- The bound of `le_sum_add_of_flux_lt_one` in the limit of large tori. -/
private lemma le_integral_add_of_lt_criticalBeta (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) {δ : ℝ} (hδ : 0 < δ) :
    β ≤ (∫ θ in Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1,
        (max (∑ i, (2 - 2 * cos (2 * π * θ i))) (4 * δ ^ 2))⁻¹) +
      d * 3 ^ (d - 1) * δ ^ (d - 2) / 2 ^ (d + 1) := by
  classical
  obtain ⟨S, ho, hflux⟩ := exists_flux_lt_one_of_lt_criticalBeta hβ.le hc
  set U : Finset (Fin d → ℤ) := S ∪ S.biUnion fun x ↦ (latticeGraph d).neighborFinset x with hU
  set B : ℕ := ∑ x ∈ U, ∑ i, (x i).natAbs with hB
  have hbound (x : Fin d → ℤ) (hx : x ∈ U) (i : Fin d) : (x i).natAbs ≤ B :=
    (single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans
      (single_le_sum (f := fun x : Fin d → ℤ ↦ ∑ j, (x j).natAbs) (fun _ _ ↦ Nat.zero_le _) hx)
  set F : (Fin d → ℝ) → ℝ := fun θ ↦
    (max (∑ i, (2 - 2 * cos (2 * π * θ i))) (4 * δ ^ 2))⁻¹ with hF
  have hFc : Continuous F := (by fun_prop : Continuous fun θ : Fin d → ℝ ↦
    max (∑ i, (2 - 2 * cos (2 * π * θ i))) (4 * δ ^ 2)).inv₀ fun θ ↦
    (lt_max_of_lt_right (by positivity)).ne'
  have htwo : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n by lia) tendsto_id
  have hR := (tendsto_sum_fin_div_pow_integral hFc).comp htwo
  rw [Fintype.card_fin] at hR
  have hpow : Tendsto (fun n : ℕ ↦ ((2 * n : ℕ) : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop (by lia)).comp (tendsto_natCast_atTop_atTop.comp htwo)
  set K : ℝ := #S / (1 - ∑ x : (SetLike.coe S : Set (Fin d → ℤ)),
      (∑ _y ∈ (latticeGraph d).neighborFinset x \ S, β) *
        ∫ z, σ[z, ⟨0, ho⟩] * σ[z, x] ∂Measure.count.tilted
          (((latticeGraph d).induce (SetLike.coe S : Set (Fin d → ℤ))).isingEnergy 0
            fun _ ↦ β)) with hKdef
  have hlim := ((tendsto_const_nhds (x := β * K)).div_atTop hpow).add hR
  rw [zero_add] at hlim
  refine ge_of_tendsto (hlim.add_const (d * 3 ^ (d - 1) * δ ^ (d - 2) / 2 ^ (d + 1) : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (B + 2)] with n hn
  have : NeZero n := ⟨by lia⟩
  have htorus := integral_sq_sum_spin_torus_le_of_flux_lt_one (n := n) hβ.le S ho hflux U
    subset_union_left (fun x hx y hy ↦ mem_union_right _
      (mem_biUnion.2 ⟨x, hx, (mem_neighborFinset ..).2 hy⟩)) fun x hx y hy i ↦ by
      have h1 := hbound x hx i
      have h2 := hbound y hy i
      rw [abs_le]
      omega
  have hcard : (Fintype.card (Fin d → ZMod (2 * n)) : ℝ) = (2 * n) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at htorus
  refine (le_sum_add_of_flux_lt_one hd hβ hδ n (by lia) htorus).trans_eq ?_
  simp only [Function.comp_apply, hF]
  push_cast
  rfl

/-- **The infrared upper bound for the critical point** (Fröhlich–Simon–Spencer): for `d ≥ 3`,
`β_c(d) ≤ ∫_{(0,1]^d} dθ / λ(θ)` with `λ(θ) = ∑_i (2 - 2 cos (2 π θ_i))`. -/
theorem isingCriticalBeta_le_lintegral (hd : 3 ≤ d) :
    isingCriticalBeta d ≤ ∫⁻ θ in Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1,
      (ENNReal.ofReal (∑ i, (2 - 2 * cos (2 * π * θ i))))⁻¹ := by
  set L := ∫⁻ θ in Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1,
    (ENNReal.ofReal (∑ i, (2 - 2 * cos (2 * π * θ i))))⁻¹ with hL
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · exact zero_le
  set β := a.toReal with hβdef
  have haβ : a = ENNReal.ofReal β := (ENNReal.ofReal_toReal ha.ne_top).symm
  have hβ : 0 < β := ENNReal.toReal_pos ha0 ha.ne_top
  set C : ℝ := d * 3 ^ (d - 1) / 2 ^ (d + 1) with hC
  have hδ (δ : ℝ) (hδ : 0 < δ) : a ≤ L + ENNReal.ofReal (C * δ ^ (d - 2)) := by
    have h := le_integral_add_of_lt_criticalBeta hd hβ (haβ ▸ ha) hδ
    set F : (Fin d → ℝ) → ℝ := fun θ ↦
      (max (∑ i, (2 - 2 * cos (2 * π * θ i))) (4 * δ ^ 2))⁻¹ with hF
    have hF0 (θ : Fin d → ℝ) : 0 < max (∑ i, (2 - 2 * cos (2 * π * θ i))) (4 * δ ^ 2) :=
      lt_max_of_lt_right (by positivity)
    have hFc : Continuous F := (by fun_prop : Continuous fun θ : Fin d → ℝ ↦
      max (∑ i, (2 - 2 * cos (2 * π * θ i))) (4 * δ ^ 2)).inv₀ fun θ ↦ (hF0 θ).ne'
    have hint : IntegrableOn F (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) :=
      (hFc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self)
    have hle : ENNReal.ofReal (∫ θ in Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1, F θ) ≤ L := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun θ ↦ inv_nonneg.2 (hF0 θ).le)]
      refine lintegral_mono fun θ ↦ ?_
      rw [hF, ENNReal.ofReal_inv_of_pos (hF0 θ)]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    rw [haβ]
    refine (ENNReal.ofReal_le_ofReal (h.trans_eq ?_)).trans
      (ENNReal.ofReal_add_le.trans (add_le_add hle le_rfl))
    rw [hC]
    ring
  have hlim : Tendsto (fun δ : ℝ ↦ L + ENNReal.ofReal (C * δ ^ (d - 2))) (𝓝[>] 0) (𝓝 L) := by
    have h0 : Tendsto (fun δ : ℝ ↦ C * δ ^ (d - 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (by fun_prop : Continuous fun δ : ℝ ↦ C * δ ^ (d - 2)).tendsto 0
      rw [zero_pow (by lia), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := L)).add (ENNReal.tendsto_ofReal h0)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hδ)

/-- A walk in `ℤ^d` changes each coordinate by at most its length. -/
private lemma natAbs_sub_le_length {x y : Fin d → ℤ} (p : (latticeGraph d).Walk x y) (i : Fin d) :
    (y i - x i).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h1 : |u i - v i| ≤ 1 := (latticeGraph_adj.1 h) ▸
      single_le_sum (f := fun j ↦ |u j - v j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    rw [abs_le] at h1
    rw [Walk.length_cons]
    omega

/-- In a subgraph of `ℤ^d` two sites are at least as far apart as any of their coordinates. -/
private lemma natAbs_sub_le_edist_induce (s : Set (Fin d → ℤ)) (x y : s) (i : Fin d) :
    ((y.val i - x.val i).natAbs : ℕ∞) ≤ ((latticeGraph d).induce s).edist x y :=
  le_iInf fun p ↦ by
    have := natAbs_sub_le_length (p.map (SimpleGraph.Embedding.induce s).toHom) i
    rw [Walk.length_map] at this
    exact_mod_cast this

/-- Passing to an induced subgraph does not increase degrees. -/
private lemma degree_induce_le_degree {V : Type*} (G : SimpleGraph V) (s : Set V) (v : s)
    [Fintype ((G.induce s).neighborSet v)] [Fintype (G.neighborSet v)] :
    (G.induce s).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Subtype.val (fun u hu ↦ ?_) Subtype.val_injective.injOn
  simpa using hu

private lemma card_piFinset_Icc_neg (n : ℕ) :
    #(Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n + 1 : ℤ)) (n + 1)) = (2 * n + 3) ^ d := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- The flux of the box of radius `n + 1` decays like `(n + 1)^d ((2 d - 1) tanh β) ^ n`. -/
private lemma exists_flux_box_le (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    ∃ (S : Finset (Fin d → ℤ)) (ho : 0 ∈ S),
      (∑ x : (SetLike.coe S : Set (Fin d → ℤ)),
        (∑ _y ∈ (latticeGraph d).neighborFinset x \ S, β) *
          ∫ z, σ[z, ⟨0, ho⟩] * σ[z, x] ∂Measure.count.tilted
            (((latticeGraph d).induce (SetLike.coe S : Set (Fin d → ℤ))).isingEnergy 0
              fun _ ↦ β)) ≤
        (3 * (n + 1)) ^ d * ((2 * d * β) * (2 * d * tanh β *
          (((2 * d - 1 : ℕ) : ℝ) * tanh β) ^ n)) := by
  classical
  set S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-(n + 1 : ℤ)) (n + 1) with hS
  have hmem (x : Fin d → ℤ) : x ∈ S ↔ ∀ i, (x i).natAbs ≤ n + 1 := by
    rw [hS, Fintype.mem_piFinset]
    exact forall_congr' fun i ↦ by rw [mem_Icc]; omega
  have ho : (0 : Fin d → ℤ) ∈ S := (hmem 0).2 fun _ ↦ by simp
  refine ⟨S, ho, ?_⟩
  set H := (latticeGraph d).induce (SetLike.coe S : Set (Fin d → ℤ)) with hH
  set k : ℕ := 2 * d - 1 with hk
  have hk1 : ((k : ℝ) + 1) = 2 * d := by exact_mod_cast (show k + 1 = 2 * d by omega)
  have ht : 0 ≤ tanh β := Real.tanh_nonneg_iff.2 hβ
  have hdeg (v) : H.degree v ≤ k + 1 :=
    (degree_induce_le_degree _ _ v).trans (by rw [latticeGraph_degree]; omega)
  set B : ℝ := 2 * d * tanh β * ((k : ℝ) * tanh β) ^ n with hB
  have hterm (x : (SetLike.coe S : Set (Fin d → ℤ))) :
      (∑ _y ∈ (latticeGraph d).neighborFinset x \ S, β) *
        ∫ z, σ[z, ⟨0, ho⟩] * σ[z, x] ∂Measure.count.tilted (H.isingEnergy 0 fun _ ↦ β) ≤
        (2 * d * β) * B := by
    rcases ((latticeGraph d).neighborFinset x.val \ S).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · rw [he, sum_empty, zero_mul]
      positivity
    obtain ⟨hadj, hyS⟩ := mem_sdiff.1 hy
    replace hadj := (mem_neighborFinset ..).1 hadj
    obtain ⟨i, hi⟩ : ∃ i, n + 1 < (y i).natAbs := by
      simpa [hmem, not_forall] using hyS
    have hxi : n < (x.val i - (0 : Fin d → ℤ) i).natAbs := by
      have h1 : |x.val i - y i| ≤ 1 := (latticeGraph_adj.1 hadj) ▸
        single_le_sum (f := fun j ↦ |x.val j - y j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
      rw [abs_le] at h1
      simp only [Pi.zero_apply, sub_zero]
      omega
    have hdist : (n : ℕ∞) < H.edist ⟨0, ho⟩ x := (ENat.natCast_lt_natCast.2 hxi).trans_le
      (natAbs_sub_le_edist_induce _ ⟨0, ho⟩ x i)
    have hcorr := H.integral_spin_mul_spin_le_pow_of_degree_le hdeg (J := fun _ ↦ β)
      (fun _ _ ↦ hβ) ht (fun _ _ ↦ le_rfl) hdist
    rw [hk1] at hcorr
    have hcard : (∑ _y ∈ (latticeGraph d).neighborFinset x.val \ S, β) ≤ 2 * d * β := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hβ
      exact_mod_cast (card_le_card sdiff_subset).trans_eq
        ((card_neighborFinset_eq_degree _ _).trans (latticeGraph_degree x.val))
    refine (mul_le_mul_of_nonneg_left hcorr (sum_nonneg fun _ _ ↦ hβ)).trans ?_
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine (sum_le_card_nsmul univ _ _ fun x _ ↦ hterm x).trans ?_
  rw [card_univ, Fintype.card_of_finset' S fun _ ↦ Iff.rfl, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [hS, card_piFinset_Icc_neg]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) d

/-- **Fisher's condition gives uniqueness**: if `(2 d - 1) tanh β < 1` then the zero-field Gibbs
measure is unique. -/
theorem existsUnique_isIsingGibbs_of_mul_tanh_lt_one (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β)
    (h : ((2 * d - 1 : ℕ) : ℝ) * tanh β < 1) : ∃! ν, IsIsingGibbs d β 0 ν := by
  have ht : 0 ≤ tanh β := Real.tanh_nonneg_iff.2 hβ
  set q : ℝ := ((2 * d - 1 : ℕ) : ℝ) * tanh β with hq
  have hq0 : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) ht
  set r : ℝ := max q (1 / 2) with hr
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : |r| < 1 := by
    rw [abs_of_pos hr0]
    exact max_lt h (by norm_num)
  set C : ℝ := 3 ^ d * ((2 * d * β) * (2 * d * tanh β)) / r with hC
  have hlim : Tendsto (fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_const_mul_const_pow_of_abs_lt_one d hr1).comp
      (tendsto_add_atTop_nat 1)).const_mul C
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const one_pos).exists
  obtain ⟨S, ho, hflux⟩ := exists_flux_box_le hd hβ n
  refine existsUnique_isIsingGibbs_of_flux_lt_one hβ S ho (hflux.trans_lt (lt_of_le_of_lt ?_ hn))
  have hpow : q ^ n ≤ r ^ n := pow_le_pow_left₀ hq0 (le_max_left _ _) n
  refine le_trans (b := 3 ^ d * ((2 * d * β) * (2 * d * tanh β)) *
    (((n + 1 : ℕ) : ℝ) ^ d * r ^ n)) ?_ (le_of_eq ?_)
  · rw [mul_pow]
    push_cast
    calc (3 : ℝ) ^ d * (n + 1) ^ d * (2 * d * β * (2 * d * tanh β * q ^ n))
        = 3 ^ d * (2 * d * β * (2 * d * tanh β)) * ((n + 1) ^ d * q ^ n) := by ring
      _ ≤ _ := by gcongr
  · rw [hC, pow_succ]
    field_simp

/-- **Fisher's lower bound for the critical point**: `β ≤ β_c(d)` if `(2 d - 1) tanh β ≤ 1`. -/
theorem le_isingCriticalBeta_of_mul_tanh_le_one {β : ℝ}
    (h : ((2 * d - 1 : ℕ) : ℝ) * tanh β ≤ 1) : ENNReal.ofReal β ≤ isingCriticalBeta d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [isingCriticalBeta_zero]
    exact le_top
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have haβ : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha.ne_top).symm
  have hlt : a.toReal < β := (ENNReal.ofReal_lt_ofReal_iff'.1 (haβ ▸ ha)).1
  have hk : (0 : ℝ) < ((2 * d - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  rw [haβ]
  exact ofReal_le_isingCriticalBeta (existsUnique_isIsingGibbs_of_mul_tanh_lt_one hd
    ENNReal.toReal_nonneg ((mul_lt_mul_of_pos_left (tanh_strictMono hlt) hk).trans_le h))

/-- `artanh (1 / (2 d - 1)) ≤ β_c(d)` for `d ≥ 2`. -/
theorem artanh_inv_le_isingCriticalBeta (hd : 2 ≤ d) :
    ENNReal.ofReal (artanh ((2 * d - 1 : ℕ) : ℝ)⁻¹) ≤ isingCriticalBeta d := by
  have h1 : (1 : ℝ) < ((2 * d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d - 1)
  refine le_isingCriticalBeta_of_mul_tanh_le_one (le_of_eq ?_)
  rw [tanh_artanh ⟨by linarith [inv_pos.2 (one_pos.trans h1)], inv_lt_one_of_one_lt₀ h1⟩,
    mul_inv_cancel₀ (one_pos.trans h1).ne']

/-- **The critical point of the cubic lattice** is at least `log (3 / 2) / 2 = artanh (1 / 5)`,
about `0.2027`. -/
theorem log_three_halves_div_two_le_isingCriticalBeta :
    ENNReal.ofReal (log (3 / 2) / 2) ≤ isingCriticalBeta 3 := by
  have h := artanh_inv_le_isingCriticalBeta (d := 3) (by norm_num)
  rwa [show artanh ((2 * 3 - 1 : ℕ) : ℝ)⁻¹ = log (3 / 2) / 2 by
    rw [artanh_eq_half_log (by constructor <;> norm_num)]
    norm_num
    ring] at h

/-- **The critical point of the cubic lattice** is at most `0.2528`. The value found numerically
is about `0.2217`. -/
theorem isingCriticalBeta_three_le : isingCriticalBeta 3 ≤ ENNReal.ofReal 0.2528 := by
  refine (isingCriticalBeta_le_lintegral le_rfl).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Real.lintegral_inv_eigenvalue_three_le

/-- **Explicit bounds for the critical point of the cubic lattice**. -/
theorem isingCriticalBeta_three_mem_Icc :
    isingCriticalBeta 3 ∈ Set.Icc (ENNReal.ofReal (log (3 / 2) / 2)) (ENNReal.ofReal 0.2528) :=
  ⟨log_three_halves_div_two_le_isingCriticalBeta, isingCriticalBeta_three_le⟩

end TauCeti

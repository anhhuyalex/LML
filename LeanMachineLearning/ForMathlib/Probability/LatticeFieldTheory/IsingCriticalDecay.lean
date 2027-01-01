/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingInfrared
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingTorusComparison
import LeanMachineLearning.ForMathlib.Analysis.LatticeSum
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Decay of the critical Ising two-point function in dimension at least three

The infrared bound on the torus `(ℤ / 2 n ℤ)^d`, summed over the momenta, controls the second moment
of the magnetization of a set of sites uniformly in `n`.

## Main results

* `TauCeti.exists_lowMomenta`: the sum of `1 / λ χ` over the low momenta of the torus is small.
* `TauCeti.integral_sq_sum_spin_criticalBeta_le`: **at `β_c` the free two-point function decays on
  average** in dimension `d ≥ 3`: in every finite volume `Λ ⊇ B`, the second moment of the
  magnetization of `B` is at most `|B| / (4 β_c δ²) + d 3^(d - 1) δ^(d - 2) |B|² / (2^(d + 1) β_c)`.
* `TauCeti.integral_sq_sum_spin_torus_le`: for `d ≥ 3` and every `δ > 0`, the second moment of
  `∑_{a ∈ A} σ a` is at most `(|A| / |G|)²` times that of the total magnetization, plus
  `|A| / (4 β δ²)`, plus `d 3^(d - 1) δ^(d - 2) |A|² / (2^(d + 1) β)`.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79-95.
* M. Aizenman, H. Duminil-Copin, V. Sidoravicius, *Random currents and continuity of Ising model's
  spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719-742.
-/

public section

open MeasureTheory Real Finset SimpleGraph

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] (β : ℝ)

/-- The torus `(ℤ / 2 n ℤ)^ι`. -/
local notation "𝕋" => ι → ZMod (2 * n)

/-- The spin at `x`. -/
local notation "σ[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/-- The Ising measure on the torus. -/
local notation "μ[" β "]" =>
  (Measure.tilted (Measure.count : Measure ((ι → ZMod (2 * n)) → ℤˣ)) fun x ↦
    β * ∑ k : (ι → ZMod (2 * n)) × ι,
      σ[x, Prod.fst k] * σ[x, Prod.fst k + Pi.single (Prod.snd k) 1])

omit [Fintype ι] in
/-- A character of the torus at a unit vector is `exp (i π m / n)` with `|m| ≤ n`. -/
private lemma exists_momentum [Finite ι] (χ : AddChar 𝕋 ℂ) (i : ι) :
    ∃ m : ℤ, |m| ≤ n ∧ χ (Pi.single i 1) = Complex.exp ((π * m / n : ℝ) * Complex.I) := by
  set z := χ (Pi.single i 1) with hz
  cases nonempty_fintype ι
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hzexp : z = Complex.exp (z.arg * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, AddChar.norm_apply] at h
    simpa [← hz] using h.symm
  have hpow : z ^ (2 * n) = 1 := by
    have h0 : (2 * n) • (Pi.single i 1 : 𝕋) = 0 := by
      funext j
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hz, ← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
  rw [hzexp, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at hpow
  obtain ⟨m, hm⟩ := hpow
  have harg : z.arg = π * m / n := by
    have h := congrArg Complex.im hm
    simp at h
    rw [eq_div_iff hn.ne']
    linarith
  refine ⟨m, ?_, harg ▸ hzexp⟩
  have h := Complex.abs_arg_le_pi z
  rw [harg, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hn, div_le_iff₀ hn] at h
  exact_mod_cast le_of_mul_le_mul_left h pi_pos

omit [Fintype ι] in
/-- A character of the torus is determined by its values at the unit vectors. -/
private lemma addChar_ext_single [Finite ι] {χ ψ : AddChar 𝕋 ℂ}
    (h : ∀ i, χ (Pi.single i 1) = ψ (Pi.single i 1)) : χ = ψ := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  cases nonempty_fintype ι
  have hsum (t : Finset ι) (f : ι → 𝕋) (hf : ∀ i ∈ t, χ (f i) = ψ (f i)) :
      χ (∑ i ∈ t, f i) = ψ (∑ i ∈ t, f i) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [sum_cons, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hf a (mem_cons_self ..),
        ih fun i hi ↦ hf i (mem_cons_of_mem hi)]
  have hx : x = ∑ i, (x i).val • (Pi.single i 1 : 𝕋) := by
    conv_lhs => rw [← univ_sum_single x]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx]
  exact hsum _ _ fun i _ ↦ by rw [AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, h]

/-- The momenta of the characters of the torus: injective, in the cube of radius `n`, nonzero for
the nontrivial characters, and controlling the eigenvalue of the Laplacian from below. -/
private lemma exists_momenta :
    ∃ m : AddChar 𝕋 ℂ → ι → ℤ, Function.Injective m ∧
      (∀ χ, χ ≠ 0 → 0 < ∑ i, (m χ i : ℝ) ^ 2) ∧
      (∀ χ i, |m χ i| ≤ n) ∧
      ∀ χ, 4 * (∑ i, (m χ i : ℝ) ^ 2) / n ^ 2 ≤ ∑ i, (2 - 2 * (χ (Pi.single i 1)).re) := by
  choose m hm hχ using exists_momentum (ι := ι) (n := n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hinj : Function.Injective m := fun χ ψ h ↦
    addChar_ext_single fun i ↦ by rw [hχ χ, hχ ψ, h]
  have hcos (χ : AddChar 𝕋 ℂ) (i : ι) : (χ (Pi.single i 1)).re = cos (π * m χ i / n) := by
    rw [hχ, Complex.exp_ofReal_mul_I_re]
  have hbound (χ : AddChar 𝕋 ℂ) (i : ι) : |π * m χ i / n| ≤ π := by
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hn, div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm χ i) pi_pos.le
  have hm0 (i : ι) : m 0 i = 0 := by
    have h1 : cos (π * m 0 i / n) = 1 := by rw [← hcos, AddChar.zero_apply, Complex.one_re]
    have hb := abs_le.1 (hbound 0 i)
    have h2 := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos, hb.1])
      (by linarith [pi_pos, hb.2])).1 h1
    simpa [pi_ne_zero, hn.ne'] using h2
  refine ⟨m, hinj, fun χ hχ0 ↦ ?_, hm, fun χ ↦ ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, m χ i ≠ 0 := by
      by_contra! h
      exact hχ0 (hinj (funext fun i ↦ by rw [h, hm0]))
    have : (m χ i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hi
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ _, by positivity⟩
  · rw [mul_sum, sum_div]
    refine sum_le_sum fun i _ ↦ ?_
    have h := cos_le_one_sub_mul_cos_sq (hbound χ i)
    have h2 : 2 / π ^ 2 * (π * m χ i / n) ^ 2 = 2 * (m χ i : ℝ) ^ 2 / n ^ 2 := by
      field_simp
    rw [hcos]
    rw [h2] at h
    have h3 : 4 * (m χ i : ℝ) ^ 2 / n ^ 2 = 2 * (2 * (m χ i : ℝ) ^ 2 / n ^ 2) := by ring
    linarith

/-- **The low momenta of the torus** in dimension at least three: every nontrivial character has a
positive eigenvalue `λ χ` of the Laplacian, and there is a set of characters outside which
`λ χ ≥ 4 δ²`, and on which the sum of `1 / λ χ` is at most `d 3^(d - 1) δ^(d - 2) n^d / 2`. -/
theorem exists_lowMomenta (hd : 3 ≤ Fintype.card ι) {δ : ℝ} (hδ : 0 < δ) :
    (∀ χ : AddChar 𝕋 ℂ, χ ≠ 0 → 0 < ∑ i, (2 - 2 * (χ (Pi.single i 1)).re)) ∧
    ∃ S : Finset (AddChar 𝕋 ℂ), 0 ∉ S ∧
      (∀ χ : AddChar 𝕋 ℂ, χ ≠ 0 → χ ∉ S → 4 * δ ^ 2 ≤ ∑ i, (2 - 2 * (χ (Pi.single i 1)).re)) ∧
      ∑ χ ∈ S, (∑ i, (2 - 2 * (χ (Pi.single i 1)).re))⁻¹ ≤
        Fintype.card ι * 3 ^ (Fintype.card ι - 1) * δ ^ (Fintype.card ι - 2) *
          (n : ℝ) ^ Fintype.card ι / 2 := by
  classical
  obtain ⟨m, hinj, hsum, hm, hlam⟩ := exists_momenta (ι := ι) (n := n)
  set d := Fintype.card ι with hdd
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set R : ℕ := ⌊δ * n⌋₊ with hR
  set S : Finset (AddChar 𝕋 ℂ) := {χ | χ ≠ 0 ∧ ∀ i, |m χ i| ≤ R} with hS
  refine ⟨fun χ hχ ↦ (div_pos (mul_pos four_pos (hsum χ hχ)) (pow_pos hn 2)).trans_le (hlam χ),
    S, by simp [hS], fun χ hχ hχS ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, (R : ℤ) < |m χ i| := by
      simpa [hS, hχ] using hχS
    have h1 : δ * n < |(m χ i : ℝ)| := by
      refine (Nat.lt_floor_add_one (δ * n)).trans_le ?_
      exact_mod_cast Int.add_one_le_iff.2 hi
    have h2 : (δ * n) ^ 2 ≤ ∑ j, (m χ j : ℝ) ^ 2 := by
      refine le_trans ?_ (single_le_sum (f := fun j ↦ (m χ j : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i))
      rw [← sq_abs (m χ i : ℝ)]
      exact pow_le_pow_left₀ (by positivity) h1.le 2
    refine le_trans ?_ (hlam χ)
    rw [le_div_iff₀ (pow_pos hn 2)]
    nlinarith
  have hinv : ∑ χ ∈ S, (∑ i, (2 - 2 * (χ (Pi.single i 1)).re))⁻¹ ≤
      (4 / (n : ℝ) ^ 2)⁻¹ * (2 * d * 3 ^ (d - 1) * R ^ (d - 2)) :=
    sum_inv_le_of_injOn_momenta hd (by positivity) S m hinj.injOn _
      (fun χ hχS ↦ (mem_filter.1 hχS).2.2) (fun χ hχS ↦ hsum χ (mem_filter.1 hχS).2.1)
      fun χ _ ↦ (div_mul_eq_mul_div ..).trans_le (hlam χ)
  rw [inv_div] at hinv
  have hRle : (R : ℝ) ^ (d - 2) ≤ (δ * n) ^ (d - 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
  refine (hinv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hRle (by positivity)) (by positivity))).trans_eq ?_
  have h2 : (n : ℝ) ^ d = n ^ (d - 2) * n ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2, mul_pow δ]
  ring

/-- **The magnetization of a set of sites on the torus** in dimension at least three: up to the
zero momentum, its second moment is at most `|A| / (4 β δ²)` plus
`d 3^(d - 1) δ^(d - 2) |A|² / (2^(d + 1) β)`, uniformly in the side of the torus. -/
theorem integral_sq_sum_spin_torus_le (hd : 3 ≤ Fintype.card ι) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ)
    (A : Finset 𝕋) :
    ∫ z, (∑ x ∈ A, σ[z, x]) ^ 2 ∂μ[β] ≤
      (#A / Fintype.card 𝕋) ^ 2 * ∫ z, (∑ x, σ[z, x]) ^ 2 ∂μ[β] + #A / (β * (4 * δ ^ 2)) +
        Fintype.card ι * 3 ^ (Fintype.card ι - 1) * δ ^ (Fintype.card ι - 2) * #A ^ 2 /
          (2 ^ (Fintype.card ι + 1) * β) := by
  classical
  obtain ⟨hgen, S, h0, hlow, hinv⟩ := exists_lowMomenta (ι := ι) (n := n) hd hδ
  set d := Fintype.card ι with hdd
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨r, hcut⟩ := exists_bondReflection_torus (ι := ι) (n := n)
  have h := integral_sq_sum_spin_le_split (fun i : ι ↦ (Pi.single i 1 : 𝕋)) β hβ r hcut hgen A S
    h0 (show 0 < 4 * δ ^ 2 by positivity) hlow
  refine h.trans (add_le_add le_rfl ?_)
  have hcard : (Fintype.card 𝕋 : ℝ) = (2 * n) ^ d := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
  rw [hcard, mul_pow 2 (n : ℝ)]
  field_simp
  ring

/-- The second moment of the magnetization of `B` in a finite volume of `ℤ^d`, bounded through a
torus of side `2 n`. -/
private lemma integral_sq_sum_spin_le_of_torus {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) {δ : ℝ}
    (hδ : 0 < δ) {B Λ : Finset (Fin d → ℤ)} (hBΛ : B ⊆ Λ) (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (S : Finset (Fin d → ℤ)) (h0 : 0 ∈ S)
    (hq : ∑ x : (SetLike.coe S : Set (Fin d → ℤ)),
      (∑ _y ∈ (latticeGraph d).neighborFinset x \ S, β) *
        ∫ z, σ[z, ⟨0, h0⟩] * σ[z, x] ∂Measure.count.tilted
          (((latticeGraph d).induce (SetLike.coe S : Set (Fin d → ℤ))).isingEnergy 0 fun _ ↦ β) < 1)
    (U : Finset (Fin d → ℤ)) (hSU : S ⊆ U)
    (hNU : ∀ x ∈ S, ∀ y, (latticeGraph d).Adj x y → y ∈ U)
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, |x i - y i| ≤ 2 * (n : ℤ) - 2)
    (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ i, |x i - y i| ≤ 2 * (n : ℤ) - 2) :
    ∫ z, (∑ a ∈ B.attach, σ[z, ⟨a.val, hBΛ a.property⟩]) ^ 2 ∂Measure.count.tilted
        (((latticeGraph d).induce (SetLike.coe Λ : Set (Fin d → ℤ))).isingEnergy 0 fun _ ↦ β) ≤
      #B ^ 2 * (#S / (1 - ∑ x : (SetLike.coe S : Set (Fin d → ℤ)),
        (∑ _y ∈ (latticeGraph d).neighborFinset x \ S, β) *
          ∫ z, σ[z, ⟨0, h0⟩] * σ[z, x] ∂Measure.count.tilted
            (((latticeGraph d).induce (SetLike.coe S : Set (Fin d → ℤ))).isingEnergy 0
              fun _ ↦ β))) / (2 * n) ^ d +
        (#B / (β * (4 * δ ^ 2)) +
          d * 3 ^ (d - 1) * δ ^ (d - 2) * #B ^ 2 / (2 ^ (d + 1) * β)) := by
  classical
  have hsus := integral_sq_sum_spin_torus_le_of_flux_lt_one (n := n) hβ.le S h0 hq U hSU hNU hU
  set p : (Fin d → ℤ) → (Fin d → ZMod (2 * n)) := fun x i ↦ ((x i : ℤ) : ZMod (2 * n)) with hp
  have hinj : Set.InjOn p B := by
    intro x hx y hy h
    funext i
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h i)
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
      have := hΛ y (hBΛ hy) x (hBΛ hx) i
      push_cast
      omega)
    omega
  have htorus := integral_sq_sum_spin_torus_le (ι := Fin d) (n := n) β
    (by rwa [Fintype.card_fin]) hβ hδ (B.image p)
  rw [card_image_of_injOn hinj, Fintype.card_fin, add_assoc] at htorus
  have hcard : (Fintype.card (Fin d → ZMod (2 * n)) : ℝ) = (2 * n) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have hcomp : ∫ z, (∑ a ∈ B.attach, σ[z, ⟨a.val, hBΛ a.property⟩]) ^ 2 ∂Measure.count.tilted
        (((latticeGraph d).induce (SetLike.coe Λ : Set (Fin d → ℤ))).isingEnergy 0 fun _ ↦ β) ≤
      ∫ z, (∑ x ∈ B.image p, σ[z, x]) ^ 2 ∂Measure.count.tilted
        ((SimpleGraph.addCayley (Set.range fun i ↦
          (Pi.single i 1 : Fin d → ZMod (2 * n)))).isingEnergy 0 fun _ ↦ β) := by
    simp only [sq, sum_mul_sum, sum_image hinj, ← sum_attach B (fun x ↦ ∑ _y ∈ B, _)]
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite, integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine sum_le_sum fun a _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite, integral_finsetSum _ fun _ _ ↦ .of_finite,
      ← sum_attach B]
    exact sum_le_sum fun b _ ↦ integral_spin_mul_spin_box_le_torus (n := n) hβ.le Λ hΛ _ _
  rw [show SimpleGraph.isingEnergy (SimpleGraph.addCayley (Set.range fun i ↦
      (Pi.single i 1 : Fin d → ZMod (2 * n)))) 0 (fun _ ↦ β) = fun z ↦
      β * ∑ k : (Fin d → ZMod (2 * n)) × Fin d, σ[z, k.1] * σ[z, k.1 + Pi.single k.2 1] from
    funext fun z ↦ isingEnergy_torus hn β z] at hcomp hsus
  refine hcomp.trans (htorus.trans (add_le_add ?_ le_rfl))
  rw [hcard] at hsus ⊢
  have hN : (0 : ℝ) < (2 * n) ^ d :=
    pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))) d
  refine (mul_le_mul_of_nonneg_left hsus (sq_nonneg _)).trans_eq ?_
  field_simp

variable {d : ℕ}

/-- The free model on the vertices of `Λ ⊆ ℤ^d` at the coupling `β`. -/
local notation "ν[" Λ ", " β "]" =>
  Measure.count.tilted (SimpleGraph.isingEnergy
    (SimpleGraph.induce (SetLike.coe (Λ : Finset (Fin d → ℤ))) (latticeGraph d)) 0 fun _ ↦ (β : ℝ))

/-- Below `β_c` the bound holds: compare with large tori and let their side grow. -/
private lemma integral_sq_sum_spin_le_of_lt_criticalBeta (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hc : ENNReal.ofReal β < isingCriticalBeta d) {δ : ℝ} (hδ : 0 < δ)
    {B Λ : Finset (Fin d → ℤ)} (hBΛ : B ⊆ Λ) :
    ∫ z, (∑ a ∈ B.attach, σ[z, ⟨a.val, hBΛ a.property⟩]) ^ 2 ∂ν[Λ, β] ≤
      #B / (β * (4 * δ ^ 2)) +
        d * 3 ^ (d - 1) * δ ^ (d - 2) * #B ^ 2 / (2 ^ (d + 1) * β) := by
  classical
  obtain ⟨S, h0, hq⟩ := exists_flux_lt_one_of_lt_criticalBeta hβ.le hc
  set U : Finset (Fin d → ℤ) :=
    S ∪ S.biUnion fun x ↦ (latticeGraph d).neighborFinset x with hU
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ U ∪ Λ, ∀ i, (x i).natAbs ≤ K :=
    ⟨(U ∪ Λ).sup fun x ↦ univ.sup fun i ↦ (x i).natAbs, fun x hx i ↦
      (le_sup (f := fun j ↦ (x j).natAbs) (mem_univ i)).trans
        (le_sup (f := fun y : Fin d → ℤ ↦ univ.sup fun j ↦ (y j).natAbs) hx)⟩
  have hfit (n : ℕ) (hn : K + 1 ≤ n) (x) (hx : x ∈ U ∪ Λ) (y) (hy : y ∈ U ∪ Λ) (i : Fin d) :
      |x i - y i| ≤ 2 * (n : ℤ) - 2 := by
    have h1 := hK x hx i
    have h2 := hK y hy i
    rw [abs_le]
    omega
  set C : ℝ := #S / (1 - ∑ x : (SetLike.coe S : Set (Fin d → ℤ)),
    (∑ _y ∈ (latticeGraph d).neighborFinset x \ S, β) *
      ∫ z, σ[z, ⟨0, h0⟩] * σ[z, x] ∂ν[S, β]) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hq.le)
  set R : ℝ := #B / (β * (4 * δ ^ 2)) +
    d * 3 ^ (d - 1) * δ ^ (d - 2) * #B ^ 2 / (2 ^ (d + 1) * β) with hR
  have hbound (m : ℕ) : ∫ z, (∑ a ∈ B.attach, σ[z, ⟨a.val, hBΛ a.property⟩]) ^ 2 ∂ν[Λ, β] ≤
      #B ^ 2 * C / (2 * (m + K + 2 : ℕ)) ^ d + R :=
    integral_sq_sum_spin_le_of_torus hd hβ hδ hBΛ (m + K + 2) (by omega) S h0 hq U
      subset_union_left (fun x hx y hy ↦ mem_union_right _ (mem_biUnion.2
        ⟨x, hx, (mem_neighborFinset ..).2 hy⟩))
      (fun x hx y hy ↦ hfit _ (by omega) x (mem_union_left _ hx) y (mem_union_left _ hy))
      fun x hx y hy ↦ hfit _ (by omega) x (mem_union_right _ hx) y (mem_union_right _ hy)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ #B ^ 2 * C / (2 * (m + K + 2 : ℕ) : ℝ) ^ d + R)
      Filter.atTop (nhds (0 + R)) := by
    refine (Filter.Tendsto.div_atTop tendsto_const_nhds ?_).add_const R
    refine (Filter.tendsto_pow_atTop (by omega : d ≠ 0)).comp ?_
    refine Filter.Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.comp ?_)
    exact Filter.tendsto_atTop_mono (fun m ↦ show m ≤ m + K + 2 by omega) Filter.tendsto_id
  rw [zero_add] at hlim
  exact ge_of_tendsto' hlim hbound

/-- **The critical two-point function decays on average** in dimension at least three: at `β_c`, in
every finite volume `Λ ⊇ B` with free boundary, the second moment of the magnetization of `B` is at
most `|B| / (4 β_c δ²) + d 3^(d - 1) δ^(d - 2) |B|² / (2^(d + 1) β_c)`, for every `δ > 0`. -/
theorem integral_sq_sum_spin_criticalBeta_le (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {B Λ : Finset (Fin d → ℤ)} (hBΛ : B ⊆ Λ) :
    ∫ z, (∑ a ∈ B.attach, σ[z, ⟨a.val, hBΛ a.property⟩]) ^ 2
        ∂ν[Λ, (isingCriticalBeta d).toReal] ≤
      #B / ((isingCriticalBeta d).toReal * (4 * δ ^ 2)) +
        d * 3 ^ (d - 1) * δ ^ (d - 2) * #B ^ 2 /
          (2 ^ (d + 1) * (isingCriticalBeta d).toReal) := by
  set b := (isingCriticalBeta d).toReal with hb
  have htop : isingCriticalBeta d ≠ ⊤ := (isingCriticalBeta_lt_top (by omega)).ne
  have hb0 : 0 < b := ENNReal.toReal_pos (isingCriticalBeta_pos d).ne' htop
  have hnhds : nhdsWithin b (Set.Iio b) ≤ nhds b := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto
    (((continuous_integral_tilted_isingEnergy _ (h := fun _ ↦ 0) continuous_const
      (J := fun β _ ↦ β) (by fun_prop) _).tendsto b).mono_left hnhds)
    (f := fun β ↦ ∫ z, (∑ a ∈ B.attach, σ[z, ⟨a.val, hBΛ a.property⟩]) ^ 2 ∂ν[Λ, β])
    (g := fun β : ℝ ↦ #B / (β * (4 * δ ^ 2)) +
      d * 3 ^ (d - 1) * δ ^ (d - 2) * #B ^ 2 / (2 ^ (d + 1) * β)) ?_ ?_
  · refine (ContinuousAt.tendsto ?_).mono_left hnhds
    have := hb0.ne'
    fun_prop (disch := positivity)
  · filter_upwards [Ioo_mem_nhdsLT hb0] with β hβ
    exact integral_sq_sum_spin_le_of_lt_criticalBeta hd hβ.1
      ((ENNReal.ofReal_lt_iff_lt_toReal hβ.1.le htop).2 hβ.2) hδ hBΛ

end TauCeti

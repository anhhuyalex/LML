/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Legendre
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.LargeDeviations
import Mathlib.Analysis.Convex.Deriv

/-!
# Legendre duality and the convex envelope for the Curie--Weiss rate function

Combining Equation (1.14) (`SpinGlasses.curieWeiss_freeEntropy_sub_eq_sSup_legendre`) with the
one-dimensional Legendre--Fenchel biconjugate and convex envelope theory
(`convex_envelope_real_spec`, `sSup_sub_legendre_eq_self`), this file formalizes the rest of
Section 1.2.2 (*Legendre transforms*) of Krzakala--Zdeborová:

* `SpinGlasses.curieWeiss_legendre_biconjugate_field_eq`: for `β ≠ 0`, rewriting the biconjugate
  over the rescaled field `h' = β h` in terms of the original field `h`.
* `SpinGlasses.curieWeiss_convexEnvelope_spec`: `I₀(m) = sup_{h'} (h' m - Φ(β, h')) + Φ(β, 0)` is
  the convex envelope of the zero-field rate function `I₀*(m)` on `[-1, 1]`.
* `SpinGlasses.curieWeiss_convexEnvelope_eq_of_isMaxOn`: `I₀(m) = I₀*(m)` at every maximizer
  (exposed point) `m ∈ [-1, 1]` of `β t² / 2 + h' t + binEntropy ((1 + t) / 2)`.
* `SpinGlasses.concaveOn_sq_add_binEntropy_of_le_one`: for `β ≤ 1`, `φ_{β, h}` is concave on
  `[-1, 1]`, so `I₀*` is convex on `[-1, 1]`.
* `SpinGlasses.curieWeiss_convexEnvelope_eq_rate_of_le_one`: when `β ≤ 1`, `I₀(m) = I₀*(m)` for
  every `m ∈ [-1, 1]` by Fenchel--Moreau duality.
* `SpinGlasses.curieWeiss_convexEnvelope_zero_lt_rate_of_one_lt`: when `β > 1`, `I₀(0) < I₀*(0)`,
  so the Legendre transform strictly fails to recover the non-convex middle of `I₀*`.
-/

@[expose] public section

open Set

namespace SpinGlasses

/-- For `β ≠ 0`, reparameterizing by `h' = β h` turns the biconjugate
`sup_{h'} (h' m - Φ(β, h')) + Φ(β, 0)` into Krzakala--Zdeborová's formula
`sup_{h} (β h m - Φ(β, β h)) + Φ(β, 0)`. -/
theorem curieWeiss_legendre_biconjugate_field_eq {β : ℝ} (hβ : β ≠ 0) (m : ℝ) :
    sSup (Set.range fun h : ℝ => β * h * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + (β * h) * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) +
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) =
    sSup (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) +
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) := by
  congr 2
  ext r
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨β * h, by ring_nf⟩
  · rintro ⟨h', rfl⟩
    refine ⟨h' / β, ?_⟩
    simp only [mul_div_cancel₀ _ hβ]

private theorem curieWeiss_zero_field_rate_bddAbove (β h' : ℝ) :
    BddAbove ((fun m : ℝ => h' * m - (sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) -
      (β * m ^ 2 / 2 + 0 * m + Real.binEntropy ((1 + m) / 2)))) '' Icc (-1 : ℝ) 1) := by
  have hcont : Continuous fun m : ℝ => h' * m - (sSup ((fun t : ℝ =>
      β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) -
      (β * m ^ 2 / 2 + 0 * m + Real.binEntropy ((1 + m) / 2))) :=
    (continuous_const.mul continuous_id).sub
      (continuous_const.sub (Real.continuous_sq_add_binEntropy β 0))
  exact (isCompact_Icc.image hcont).bddAbove

private theorem curieWeiss_zero_field_rate_nonneg (β : ℝ) :
    ∃ c₀ : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1,
      c₀ ≤ sSup ((fun t : ℝ =>
          β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) -
        (β * y ^ 2 / 2 + 0 * y + Real.binEntropy ((1 + y) / 2)) := by
  refine ⟨0, fun y hy => ?_⟩
  obtain ⟨t₀, ht₀, hmax⟩ := Real.exists_isMaxOn_sq_add_binEntropy β 0
  have hΦ : sSup ((fun t : ℝ =>
      β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) =
      β * t₀ ^ 2 / 2 + 0 * t₀ + Real.binEntropy ((1 + t₀) / 2) :=
    IsGreatest.csSup_eq ⟨⟨t₀, ht₀, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  rw [hΦ]
  exact sub_nonneg.2 (hmax hy)

private theorem curieWeiss_biconjugate_eq_envelope_on_Icc (β : ℝ) {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) :
    sSup (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) +
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) =
    sSup (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ => h' * t -
        (sSup ((fun u : ℝ => β * u ^ 2 / 2 + 0 * u + Real.binEntropy ((1 + u) / 2)) ''
          Icc (-1 : ℝ) 1) -
        (β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)))) '' Icc (-1 : ℝ) 1)) := by
  set Φ₀ : ℝ := sSup ((fun t : ℝ =>
    β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)
  set I₀s : ℝ → ℝ := fun t => Φ₀ - (β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
  have hvar : ∀ h' : ℝ,
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) ''
          Icc (-1 : ℝ) 1) - Φ₀ =
        sSup ((fun t : ℝ => h' * t - I₀s t) '' Icc (-1 : ℝ) 1) :=
    fun h' => curieWeiss_freeEntropy_sub_eq_sSup_legendre β h'
  have hbdd' : BddAbove (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
      β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) := by
    refine ⟨I₀s m - Φ₀, ?_⟩
    rintro _ ⟨h', rfl⟩
    have h1 : h' * m - I₀s m ≤ sSup ((fun t : ℝ => h' * t - I₀s t) '' Icc (-1 : ℝ) 1) :=
      le_csSup (curieWeiss_zero_field_rate_bddAbove β h') ⟨m, hm, rfl⟩
    have h2 := hvar h'
    dsimp only at h1 ⊢
    linarith
  have hshift :
      sSup (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
          β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) + Φ₀ =
        sSup (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
          β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) + Φ₀) := by
    have hne : (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)).Nonempty :=
      ⟨_, 0, rfl⟩
    have hbdd_sum : BddAbove (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1) + Φ₀) := by
      obtain ⟨M, hM⟩ := hbdd'
      refine ⟨M + Φ₀, ?_⟩
      rintro _ ⟨h', rfl⟩
      linarith [hM ⟨h', rfl⟩]
    refine le_antisymm ?_ ?_
    · rw [← le_sub_iff_add_le]
      refine csSup_le hne ?_
      rintro _ ⟨h', rfl⟩
      rw [le_sub_iff_add_le]
      exact le_csSup hbdd_sum ⟨h', rfl⟩
    · refine csSup_le ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨h', rfl⟩
      linarith [le_csSup hbdd' ⟨h', rfl⟩]
  rw [hshift]
  congr 1
  ext r
  constructor
  · rintro ⟨h', rfl⟩
    exact ⟨h', by dsimp only; linarith [hvar h']⟩
  · rintro ⟨h', rfl⟩
    exact ⟨h', by dsimp only; linarith [hvar h']⟩

/-- **Convex envelope theorem for Curie--Weiss (Section 1.2.2):** the Legendre transform
`I₀(m) = sup_{h'} (h' m - Φ(β, h')) + Φ(β, 0)` of the free entropy is the convex envelope of the
zero-field rate function `I₀*(m)` on `[-1, 1]` (convex, lower semicontinuous, below `I₀*`, and the
greatest such minorant). -/
theorem curieWeiss_convexEnvelope_spec (β : ℝ) :
    let Φ₀ : ℝ := sSup ((fun t : ℝ =>
      β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)
    let I₀s : ℝ → ℝ := fun t => Φ₀ - (β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
    let I₀ : ℝ → ℝ := fun m => sSup (Set.range fun h' : ℝ =>
      h' * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) + Φ₀
    ConvexOn ℝ (Icc (-1 : ℝ) 1) I₀ ∧
      LowerSemicontinuousOn I₀ (Icc (-1 : ℝ) 1) ∧
      (∀ m ∈ Icc (-1 : ℝ) 1, I₀ m ≤ I₀s m) ∧
      (∀ g : ℝ → ℝ, ConvexOn ℝ (Icc (-1 : ℝ) 1) g → LowerSemicontinuousOn g (Icc (-1 : ℝ) 1) →
        (∀ y ∈ Icc (-1 : ℝ) 1, g y ≤ I₀s y) → ∀ m ∈ Icc (-1 : ℝ) 1, g m ≤ I₀ m) := by
  intro Φ₀ I₀s I₀
  let env : ℝ → ℝ := fun m => sSup (Set.range fun h' : ℝ =>
    h' * m - sSup ((fun t : ℝ => h' * t - I₀s t) '' Icc (-1 : ℝ) 1))
  obtain ⟨hconv, hlsc, hle, hmax⟩ :=
    convex_envelope_real_spec isClosed_Icc (convex_Icc (-1 : ℝ) 1)
      (curieWeiss_zero_field_rate_nonneg β) (curieWeiss_zero_field_rate_bddAbove β)
  have heqOn : Set.EqOn env I₀ (Icc (-1 : ℝ) 1) :=
    fun m hm => (curieWeiss_biconjugate_eq_envelope_on_Icc β hm).symm
  refine ⟨hconv.congr heqOn, ?_, fun m hm => ?_, fun g hg_conv hg_lsc hgle m hm => ?_⟩
  · intro m hm
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hlsc m hm) hm
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => heqOn hy)
  · rw [← heqOn hm]
    exact hle m hm
  · rw [← heqOn hm]
    exact hmax g hg_conv hg_lsc hgle m hm

/-- At every maximizer (exposed point) `m ∈ [-1, 1]` of `t ↦ β t² / 2 + h' t + binEntropy ((1+t)/2)`
for some field `h'`, the Legendre biconjugate `I₀(m)` coincides with the true rate `I₀*(m)`. -/
theorem curieWeiss_convexEnvelope_eq_of_isMaxOn {β h' m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) m) :
    sSup (Set.range fun u : ℝ => u * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + u * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) +
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) =
    sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) -
      (β * m ^ 2 / 2 + 0 * m + Real.binEntropy ((1 + m) / 2)) := by
  rw [curieWeiss_biconjugate_eq_envelope_on_Icc β hm]
  set Φ₀ : ℝ := sSup ((fun t : ℝ =>
    β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)
  set I₀s : ℝ → ℝ := fun t => Φ₀ - (β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
  have hsup_eq : sSup ((fun t : ℝ => h' * t - I₀s t) '' Icc (-1 : ℝ) 1) = h' * m - I₀s m := by
    refine IsGreatest.csSup_eq ⟨⟨m, hm, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [I₀s]
    have hle : β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2) ≤
        β * m ^ 2 / 2 + h' * m + Real.binEntropy ((1 + m) / 2) := hmax ht
    linarith
  have hle_env : h' * m - sSup ((fun t : ℝ => h' * t - I₀s t) '' Icc (-1 : ℝ) 1) ≤
      sSup (Set.range fun u : ℝ => u * m - sSup ((fun t : ℝ => u * t - I₀s t) ''
        Icc (-1 : ℝ) 1)) := by
    have hbdd : BddAbove (Set.range fun u : ℝ =>
        u * m - sSup ((fun t : ℝ => u * t - I₀s t) '' Icc (-1 : ℝ) 1)) := by
      refine ⟨I₀s m, ?_⟩
      rintro _ ⟨u, rfl⟩
      have h1 : u * m - I₀s m ≤ sSup ((fun t : ℝ => u * t - I₀s t) '' Icc (-1 : ℝ) 1) :=
        le_csSup (curieWeiss_zero_field_rate_bddAbove β u) ⟨m, hm, rfl⟩
      linarith
    exact le_csSup hbdd ⟨h', rfl⟩
  refine le_antisymm ?_ ?_
  · have hle := (curieWeiss_convexEnvelope_spec β).2.2.1 m hm
    dsimp only at hle
    rwa [curieWeiss_biconjugate_eq_envelope_on_Icc β hm] at hle
  · dsimp only [I₀s] at hsup_eq hle_env
    linarith [hsup_eq, hle_env]

/-- For `β ≤ 1`, `t ↦ β t² / 2 + h t + binEntropy ((1 + t) / 2)` has second derivative
`β - (1 - t²)⁻¹ ≤ 0` on `(-1, 1)`, hence is concave on `[-1, 1]`. -/
theorem concaveOn_sq_add_binEntropy_of_le_one {β h : ℝ} (hβ : β ≤ 1) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1)
      (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) := by
  let φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)
  let φ' : ℝ → ℝ := fun t => β * t + h + (Real.log (1 - t) - Real.log (1 + t)) / 2
  let φ'' : ℝ → ℝ := fun t => β - (1 - t ^ 2)⁻¹
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (-1 : ℝ) 1)
    (Real.continuous_sq_add_binEntropy β h).continuousOn (f' := φ') (f'' := φ'') ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have h1m : 0 < 1 - t := sub_pos.2 ht.2
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have hp0 : (1 + t) / 2 ≠ 0 := by linarith
    have hp1 : (1 + t) / 2 ≠ 1 := by linarith
    have hquad : HasDerivAt (fun x : ℝ => β * x ^ 2 / 2 + h * x) (β * t + h) t := by
      convert (((hasDerivAt_pow 2 t).const_mul β).div_const 2).add
        ((hasDerivAt_id' t).const_mul h) using 1
      ring
    have hent : HasDerivAt (fun x : ℝ => Real.binEntropy ((1 + x) / 2))
        ((Real.log (1 - t) - Real.log (1 + t)) / 2) t := by
      have hc := (Real.hasDerivAt_binEntropy hp0 hp1).comp t
        (((hasDerivAt_id' t).const_add 1).div_const 2)
      refine hc.congr_deriv ?_
      have hsub_eq : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
      rw [hsub_eq, Real.log_div h1m.ne' two_ne_zero, Real.log_div h1p.ne' two_ne_zero]
      ring
    exact (hquad.add hent).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h1m : 0 < 1 - t := sub_pos.2 ht.2
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hlin : HasDerivAt (fun x : ℝ => β * x + h) β t := by
      convert ((hasDerivAt_id' t).const_mul β).add_const h using 1
      ring
    have hm : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      convert ((hasDerivAt_id' t).const_sub 1).log h1m.ne' using 1
      ring
    have hp : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + t)⁻¹ t := by
      convert ((hasDerivAt_id' t).const_add 1).log h1p.ne' using 1
      ring
    have hdiff : HasDerivAt (fun x : ℝ => (Real.log (1 - x) - Real.log (1 + x)) / 2)
        (-(1 - t ^ 2)⁻¹) t := by
      refine ((hm.sub hp).div_const 2).congr_deriv ?_
      field_simp [h1m.ne', h1p.ne', h1t2.ne']
      ring
    exact (hlin.add hdiff).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hinv : 1 ≤ (1 - t ^ 2)⁻¹ := (one_le_inv₀ h1t2).2 (by linarith [sq_nonneg t])
    dsimp only [φ'']
    linarith

/-- For `β ≤ 1`, the zero-field Curie--Weiss rate function `I₀*` is convex on `[-1, 1]`, so by
Fenchel--Moreau duality the Legendre biconjugate `I₀(m)` recovers `I₀*(m)` everywhere on
`[-1, 1]`. -/
theorem curieWeiss_convexEnvelope_eq_rate_of_le_one {β : ℝ} (hβ : β ≤ 1)
    {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    sSup (Set.range fun h' : ℝ => h' * m - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) +
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) =
    sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) -
      (β * m ^ 2 / 2 + 0 * m + Real.binEntropy ((1 + m) / 2)) := by
  set Φ₀ : ℝ := sSup ((fun t : ℝ =>
    β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)
  set I₀s : ℝ → ℝ := fun t => Φ₀ - (β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
  have hconv : ConvexOn ℝ (Icc (-1 : ℝ) 1) I₀s := by
    have hconc := concaveOn_sq_add_binEntropy_of_le_one hβ (h := 0)
    refine ⟨hconc.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hc := hconc.2 hx hy ha hb hab
    have hΦab : a * Φ₀ + b * Φ₀ = Φ₀ := by rw [← add_mul, hab, one_mul]
    dsimp only [I₀s] at *
    simp only [smul_eq_mul] at hc ⊢
    linarith [hc, hΦab]
  have hlsc : LowerSemicontinuousOn I₀s (Icc (-1 : ℝ) 1) :=
    (continuous_const.sub
      (Real.continuous_sq_add_binEntropy β 0)).continuousOn.lowerSemicontinuousOn
  have hfm := (convex_envelope_real_spec isClosed_Icc (convex_Icc (-1 : ℝ) 1)
    (curieWeiss_zero_field_rate_nonneg β) (curieWeiss_zero_field_rate_bddAbove β)).2.2
  have hge := hfm.2 I₀s hconv hlsc (fun _ _ => le_rfl) m hm
  have hle := hfm.1 m hm
  rw [curieWeiss_biconjugate_eq_envelope_on_Icc β hm]
  exact le_antisymm hle hge

/-- For `β > 1` (low temperature / non-convex phase), the Legendre biconjugate satisfies
`I₀(0) < I₀*(0)`, showing strictly that the non-convex central dip of `I₀*` cannot be
recovered by Legendre-transforming `Φ(β, h)`. -/
theorem curieWeiss_convexEnvelope_zero_lt_rate_of_one_lt {β : ℝ} (hβ : 1 < β) :
    sSup (Set.range fun h' : ℝ => h' * 0 - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) +
      sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) <
    sSup ((fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) -
      (β * (0 : ℝ) ^ 2 / 2 + 0 * 0 + Real.binEntropy ((1 + 0) / 2)) := by
  obtain ⟨m, hm_pos, hm_lt1, hroot⟩ := Real.exists_pos_tanh_mul_add_eq_self (Or.inr ⟨rfl, hβ⟩)
  rw [add_zero] at hroot
  have hm_mem : m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hm_lt1.le⟩
  have hneg_mem : -m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hzero_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmax_m := (Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ hm_pos hroot hm_mem).2
    (Or.inl rfl)
  set φ₀ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2)
  set Φ₀ : ℝ := sSup (φ₀ '' Icc (-1 : ℝ) 1)
  have hΦ : Φ₀ = φ₀ m := IsGreatest.csSup_eq ⟨⟨m, hm_mem, rfl⟩, by
    rintro _ ⟨t, ht, rfl⟩; exact hmax_m ht⟩
  have hnot_max : ¬ IsMaxOn φ₀ (Icc (-1 : ℝ) 1) 0 := by
    rw [Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ hm_pos hroot hzero_mem]
    rintro (h0 | h0) <;> linarith
  have h0_lt : φ₀ 0 < Φ₀ := by
    rw [hΦ]
    refine lt_of_le_of_ne (hmax_m hzero_mem) fun heq => hnot_max fun t ht => ?_
    exact (hmax_m ht).trans_eq heq.symm
  have hle_m := (curieWeiss_convexEnvelope_spec β).2.2.1 m hm_mem
  have hle_neg := (curieWeiss_convexEnvelope_spec β).2.2.1 (-m) hneg_mem
  have hconv := (curieWeiss_convexEnvelope_spec β).1
  dsimp only at hle_m hle_neg hconv
  have hmid : (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • (-m) = 0 := by simp [smul_eq_mul]
  have hI₀_0_le := hconv.2 hm_mem hneg_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hI₀_0_le
  have hIm_eq : Φ₀ - φ₀ m = 0 := by rw [hΦ, sub_self]
  have hIneg_eq : Φ₀ - φ₀ (-m) = 0 := by
    have hmax_neg := (Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ hm_pos hroot hneg_mem).2
      (Or.inr rfl)
    have hΦ' : Φ₀ = φ₀ (-m) := IsGreatest.csSup_eq ⟨⟨-m, hneg_mem, rfl⟩, by
      rintro _ ⟨t, ht, rfl⟩; exact hmax_neg ht⟩
    rw [hΦ', sub_self]
  rw [hIm_eq] at hle_m
  rw [hIneg_eq] at hle_neg
  have hbound : sSup (Set.range fun h' : ℝ => h' * 0 - sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) + Φ₀ ≤ 0 := by
    linarith [hI₀_0_le, hle_m, hle_neg]
  exact hbound.trans_lt (sub_pos.2 h0_lt)

end SpinGlasses

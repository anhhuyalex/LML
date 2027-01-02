/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.VanishingSecondMoment
public import LeanMachineLearning.ForMathlib.Numerics.Interval.GaussianCdf
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.SecondOrderTangentBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.CellMoments
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Computable enclosures of Gaussian integrals

Let `g` be twice differentiable on an interval with dyadic endpoints. This file encloses the
integral of `g` over the interval for the standard Gaussian law. The interval is cut into cells of
length `2⁻ᵉ`. On a cell `(u, v]` with centre `c` the integral is
`g c * m₀ + g' c * m₁ + κ * m₂ / 2`, where `m₀, m₁, m₂` are the moments of the Gaussian law on the
cell about `c` and `κ` lies between the smallest and the largest value of `g''` on the cell. The
moments are known from the density and the distribution function at the endpoints, and the values
of `g`, `g'`, `g''` enter through enclosures supplied by the user. The error is of order `4⁻ᵉ`
times the variation of `g''` over a cell, that is, of order `8⁻ᵉ` in total.

The single-cell statement holds for every measure with a finite second moment on the cell.

## Main results

* `setIntegral_mem_cellIntegral`: one cell, any measure.
* `gaussianQuadrature`, `setIntegral_mem_gaussianQuadrature`: the sum over the cells.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- The enclosure of the integral of a function over a cell from enclosures `G` of the value, the
first derivative at the centre and the second derivative on the cell, and enclosures `M` of the
mass, the first moment and half the second moment about the centre. -/
def cellIntegral (G M : Interval Dyadic × Interval Dyadic × Interval Dyadic) (prec : ℕ) :
    Interval Dyadic :=
  roundOut ((G.1.mul M.1).add ((G.2.1.mul M.2.1).add (G.2.2.mul M.2.2))) prec

theorem cellIntegral_def (G M : Interval Dyadic × Interval Dyadic × Interval Dyadic) (prec : ℕ) :
    cellIntegral G M prec =
      roundOut ((G.1.mul M.1).add ((G.2.1.mul M.2.1).add (G.2.2.mul M.2.2))) prec := rfl

/-- **Quadrature on one cell**, for any measure: the integral of `g` over an interval `s` lies in
the enclosure computed from the value and the derivative of `g` at `c ∈ s`, the second derivative
on `s`, and the moments of the measure on `s` about `c`. -/
theorem setIntegral_mem_cellIntegral {μ : Measure ℝ} {g g' g'' : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    {G M : Interval Dyadic × Interval Dyadic × Interval Dyadic}
    (hs : s.OrdConnected) (hc : c ∈ s) (hμ : μ s ≠ ⊤)
    (h2 : IntegrableOn (fun z => (z - c) ^ 2) s μ) (hi : IntegrableOn g s μ)
    (hg : ∀ z ∈ s, HasDerivAt g (g' z) z) (hg' : ∀ z ∈ s, HasDerivAt g' (g'' z) z)
    (hG0 : g c ∈ G.1) (hG1 : g' c ∈ G.2.1) (hG2 : ∀ z ∈ s, g'' z ∈ G.2.2)
    (hM0 : μ.real s ∈ M.1) (hM1 : ∫ z in s, (z - c) ∂μ ∈ M.2.1)
    (hM2 : (∫ z in s, (z - c) ^ 2 ∂μ) / 2 ∈ M.2.2) (prec : ℕ) :
    ∫ z in s, g z ∂μ ∈ cellIntegral G M prec := by
  set m := (∫ z in s, (z - c) ^ 2 ∂μ) / 2
  have hm : 0 ≤ m := div_nonneg (integral_nonneg fun z => sq_nonneg _) zero_le_two
  set w := ∫ z in s, g z ∂μ - (g c * μ.real s + g' c * ∫ z in s, (z - c) ∂μ) with hw
  have hup {k : ℝ} (hk : ∀ z ∈ s, g'' z ≤ k) : w ≤ k * m := by
    have h : _ ≤ _ + k * m := setIntegral_le_of_deriv2_le hs hc hμ h2 hi hg hg' hk
    linarith
  have hlo {k : ℝ} (hk : ∀ z ∈ s, k ≤ g'' z) : k * m ≤ w := by
    have h : _ + k * m ≤ _ := le_setIntegral_of_le_deriv2 hs hc hμ h2 hi hg hg' hk
    linarith
  obtain ⟨κ, hκ, hκm⟩ : ∃ κ ∈ G.2.2, w = κ * m := by
    have hG2' := fun z hz => (Interval.mem_map_iff _).1 (mem_iff_mem_map.1 (hG2 z hz))
    rcases hm.eq_or_lt with h0 | h0
    · refine ⟨g'' c, hG2 c hc, ?_⟩
      -- a cell without second moment is concentrated at its centre
      have hz : ∀ᵐ z ∂μ.restrict s, z = c := by
        have h : ∫ z in s, (z - c) ^ 2 ∂μ = 0 := by
          have h' : 0 = (∫ z in s, (z - c) ^ 2 ∂μ) / 2 := h0
          linarith
        exact (integral_sub_sq_nonpos_iff h2).1 h.le
      have e0 : ∫ z in s, g z ∂μ = ∫ _z in s, g c ∂μ :=
        integral_congr_ae (hz.mono fun z h => by simp only [h])
      have e1 : ∫ z in s, (z - c) ∂μ = 0 := integral_eq_zero_of_ae (hz.mono fun z h => by simp [h])
      rw [← h0, hw, e0, e1]
      simp only [setIntegral_const, smul_eq_mul]
      ring
    · refine ⟨w / m,
        mem_iff_mem_map.2 ((Interval.mem_map_iff _).2 ⟨fun l hl => ?_, fun u hu => ?_⟩),
        (div_mul_cancel₀ _ h0.ne').symm⟩
      · exact (le_div_iff₀ h0).2 (hlo fun z hz => (hG2' z hz).1 l hl)
      · exact (div_le_iff₀ h0).2 (hup fun z hz => (hG2' z hz).2 u hu)
  have e : ∫ z in s, g z ∂μ = g c * μ.real s + (g' c * ∫ z in s, (z - c) ∂μ + κ * m) := by
    rw [← hκm, hw]
    ring
  rw [e, cellIntegral_def]
  exact roundOut_mem (add_mem (mul_mem hG0 hM0) (add_mem (mul_mem hG1 hM1) (mul_mem hκ hM2))) prec

/-- Enclosures of the standard Gaussian density and distribution function at `a / b`. The number
of terms of the series is chosen so that the error is of order `2 ^ (-prec)` for moderate
`a / b`. -/
def gaussianNode (C : Interval Dyadic) (a : ℤ) (b prec : ℕ) : Interval Dyadic × Interval Dyadic :=
  let P := gaussianPDF C a b prec
  (P, gaussianCDF P a b (a.natAbs ^ 2 / b ^ 2 + prec / 3) prec)

theorem gaussianNode_def (C : Interval Dyadic) (a : ℤ) (b prec : ℕ) :
    gaussianNode C a b prec = (gaussianPDF C a b prec,
      gaussianCDF (gaussianPDF C a b prec) a b (a.natAbs ^ 2 / b ^ 2 + prec / 3) prec) := rfl

theorem gaussianPDFReal_mem_gaussianNode {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (a : ℤ)
    (b prec : ℕ) : gaussianPDFReal 0 1 (a / b) ∈ (gaussianNode C a b prec).1 :=
  gaussianPDF_mem hC a b prec

theorem cdf_mem_gaussianNode {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (a : ℤ)
    (b prec : ℕ) : cdf (gaussianReal 0 1) (a / b) ∈ (gaussianNode C a b prec).2 :=
  gaussianCDF_mem (gaussianPDF_mem hC a b prec) _ prec

/-- Enclosures of the mass, the first moment and half the second moment about `c` of the standard
Gaussian law on `(u, v]`, from enclosures `N`, `N'` of the density and of the distribution function
at `u` and at `v`. -/
def gaussianCellMoments (N N' : Interval Dyadic × Interval Dyadic) (u c v : Dyadic) :
    Interval Dyadic × Interval Dyadic × Interval Dyadic :=
  let C := Interval.singleton c
  let m := N'.2.sub N.2
  let d := N.1.sub N'.1
  (m, d.sub (C.mul m), (Interval.singleton (Dyadic.ofIntWithPrec 1 1)).mul
    (((((Interval.singleton (Dyadic.ofIntWithPrec 1 0)).add (C.mul C)).mul m).add
      (((Interval.singleton u).mul N.1).sub ((Interval.singleton v).mul N'.1))).sub
        ((C.add C).mul d)))

theorem gaussianCellMoments_def (N N' : Interval Dyadic × Interval Dyadic) (u c v : Dyadic) :
    gaussianCellMoments N N' u c v =
      (N'.2.sub N.2, (N.1.sub N'.1).sub ((Interval.singleton c).mul (N'.2.sub N.2)),
        (Interval.singleton (Dyadic.ofIntWithPrec 1 1)).mul
          (((((Interval.singleton (Dyadic.ofIntWithPrec 1 0)).add
            ((Interval.singleton c).mul (Interval.singleton c))).mul (N'.2.sub N.2)).add
            (((Interval.singleton u).mul N.1).sub ((Interval.singleton v).mul N'.1))).sub
              (((Interval.singleton c).add (Interval.singleton c)).mul (N.1.sub N'.1)))) := rfl

theorem gaussianCellMoments_mem {N N' : Interval Dyadic × Interval Dyadic} {u c v : Dyadic}
    (huv : u.toReal ≤ v.toReal) (hu : gaussianPDFReal 0 1 u.toReal ∈ N.1)
    (hu' : cdf (gaussianReal 0 1) u.toReal ∈ N.2) (hv : gaussianPDFReal 0 1 v.toReal ∈ N'.1)
    (hv' : cdf (gaussianReal 0 1) v.toReal ∈ N'.2) :
    (gaussianReal 0 1).real (Ioc u.toReal v.toReal) ∈ (gaussianCellMoments N N' u c v).1 ∧
    ∫ z in Ioc u.toReal v.toReal, (z - c.toReal) ∂gaussianReal 0 1 ∈
      (gaussianCellMoments N N' u c v).2.1 ∧
    (∫ z in Ioc u.toReal v.toReal, (z - c.toReal) ^ 2 ∂gaussianReal 0 1) / 2 ∈
      (gaussianCellMoments N N' u c v).2.2 := by
  have hs (x : Dyadic) : x.toReal ∈ Interval.singleton x := Interval.mem_map_singleton x _
  have hm := sub_mem hv' hu'
  have hd := sub_mem hu hv
  rw [gaussianCellMoments_def, Measure.measureReal_Ioc_eq_cdf_sub _ huv,
    setIntegral_Ioc_sub_gaussianReal huv, setIntegral_Ioc_sub_sq_gaussianReal huv]
  refine ⟨hm, sub_mem hd (mul_mem (hs c) hm), ?_⟩
  convert mul_mem (ofIntWithPrec_mem 1 1) (sub_mem (add_mem (mul_mem (add_mem
    (ofIntWithPrec_mem 1 0) (mul_mem (hs c) (hs c))) hm) (sub_mem (mul_mem (hs u) hu)
      (mul_mem (hs v) hv))) (mul_mem (add_mem (hs c) (hs c)) hd)) using 1
  push_cast
  ring

/-- **Quadrature on one dyadic cell for the standard Gaussian law.** The integral of `g` over
`(j / 2ᵉ, (j + 1) / 2ᵉ]` lies in the enclosure computed from the enclosures `G` of `g`, `g'` and
`g''` and from the enclosures of the density and the distribution function at the endpoints. -/
theorem setIntegral_mem_gaussianCell {g g' g'' : ℝ → ℝ}
    {G : Interval Dyadic × Interval Dyadic × Interval Dyadic} {C : Interval Dyadic}
    (hC : (√(2 * π))⁻¹ ∈ C) (e prec : ℕ) (j : ℤ)
    (hi : IntegrableOn g (Ioc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e)) (gaussianReal 0 1))
    (hg : ∀ z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e), HasDerivAt g (g' z) z)
    (hg' : ∀ z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e), HasDerivAt g' (g'' z) z)
    (hG0 : g ((2 * j + 1) / 2 ^ (e + 1)) ∈ G.1) (hG1 : g' ((2 * j + 1) / 2 ^ (e + 1)) ∈ G.2.1)
    (hG2 : ∀ z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e), g'' z ∈ G.2.2) :
    ∫ z in Ioc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e), g z ∂gaussianReal 0 1 ∈
      cellIntegral G (gaussianCellMoments (gaussianNode C j (2 ^ e) prec)
        (gaussianNode C (j + 1) (2 ^ e) prec) (.ofIntWithPrec j e)
        (.ofIntWithPrec (2 * j + 1) (e + 1)) (.ofIntWithPrec (j + 1) e)) prec := by
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hu := toReal_ofIntWithPrec j e
  have hv := toReal_ofIntWithPrec (j + 1) e
  have hc : (Dyadic.ofIntWithPrec (2 * j + 1) (e + 1)).toReal = (2 * j + 1) / 2 ^ (e + 1) := by
    exact_mod_cast toReal_ofIntWithPrec (2 * j + 1) (e + 1)
  have hPu := gaussianPDFReal_mem_gaussianNode hC j (2 ^ e) prec
  have hPv := gaussianPDFReal_mem_gaussianNode hC (j + 1) (2 ^ e) prec
  have hFu := cdf_mem_gaussianNode hC j (2 ^ e) prec
  have hFv := cdf_mem_gaussianNode hC (j + 1) (2 ^ e) prec
  push_cast at hv hPu hPv hFu hFv
  obtain ⟨h0, h1, h2⟩ := gaussianCellMoments_mem (c := .ofIntWithPrec (2 * j + 1) (e + 1))
    (u := .ofIntWithPrec j e) (v := .ofIntWithPrec (j + 1) e)
    (by rw [hu, hv]; exact div_le_div_of_nonneg_right (by linarith) h2e.le)
    (by rwa [hu]) (by rwa [hu]) (by rwa [hv]) (by rwa [hv])
  rw [hu, hv, hc] at h1 h2
  rw [hu, hv] at h0
  have hc0 : ((2 * j + 1) / 2 ^ (e + 1) : ℝ) ∈ Ioc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e) := by
    rw [pow_succ]
    constructor
    · rw [div_lt_div_iff₀ h2e (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) h2e]; nlinarith
  have hint : Integrable (fun z : ℝ => (z - (2 * j + 1) / 2 ^ (e + 1)) ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const _)).integrable_sq
  exact setIntegral_mem_cellIntegral ordConnected_Ioc hc0 (measure_ne_top _ _) hint.integrableOn
    hi (fun z hz => hg z (Ioc_subset_Icc_self hz)) (fun z hz => hg' z (Ioc_subset_Icc_self hz))
    hG0 hG1 (fun z hz => hG2 z (Ioc_subset_Icc_self hz)) h0 h1 h2 prec

/-- The enclosure of the integral of a function over `(m / 2ᵉ, (m + n) / 2ᵉ]` for the standard
Gaussian law, by `n` cells of length `2⁻ᵉ`. Here `G j` encloses the value and the first derivative
of the function at the centre of the cell `(j / 2ᵉ, (j + 1) / 2ᵉ]`, and its second derivative on
the cell. The first component of the result is the pair `gaussianNode` at the right endpoint, which
is used again for the next cell. -/
def gaussianQuadrature (G : ℤ → Interval Dyadic × Interval Dyadic × Interval Dyadic)
    (C : Interval Dyadic) (e prec : ℕ) (m : ℤ) :
    ℕ → (Interval Dyadic × Interval Dyadic) × Interval Dyadic
  | 0 => (gaussianNode C m (2 ^ e) prec, .singleton 0)
  | n + 1 =>
    let S := gaussianQuadrature G C e prec m n
    let N := gaussianNode C (m + n + 1) (2 ^ e) prec
    (N, S.2.add (cellIntegral (G (m + n)) (gaussianCellMoments S.1 N (.ofIntWithPrec (m + n) e)
      (.ofIntWithPrec (2 * (m + n) + 1) (e + 1)) (.ofIntWithPrec (m + n + 1) e)) prec))

theorem gaussianQuadrature_zero (G : ℤ → Interval Dyadic × Interval Dyadic × Interval Dyadic)
    (C : Interval Dyadic) (e prec : ℕ) (m : ℤ) :
    gaussianQuadrature G C e prec m 0 = (gaussianNode C m (2 ^ e) prec, .singleton 0) := rfl

theorem gaussianQuadrature_succ (G : ℤ → Interval Dyadic × Interval Dyadic × Interval Dyadic)
    (C : Interval Dyadic) (e prec : ℕ) (m : ℤ) (n : ℕ) :
    gaussianQuadrature G C e prec m (n + 1) =
      (gaussianNode C (m + n + 1) (2 ^ e) prec, (gaussianQuadrature G C e prec m n).2.add
        (cellIntegral (G (m + n)) (gaussianCellMoments (gaussianQuadrature G C e prec m n).1
          (gaussianNode C (m + n + 1) (2 ^ e) prec) (.ofIntWithPrec (m + n) e)
          (.ofIntWithPrec (2 * (m + n) + 1) (e + 1)) (.ofIntWithPrec (m + n + 1) e)) prec)) := rfl

theorem gaussianQuadrature_fst (G : ℤ → Interval Dyadic × Interval Dyadic × Interval Dyadic)
    (C : Interval Dyadic) (e prec : ℕ) (m : ℤ) (n : ℕ) :
    (gaussianQuadrature G C e prec m n).1 = gaussianNode C (m + n) (2 ^ e) prec := by
  cases n with
  | zero => simp [gaussianQuadrature_zero]
  | succ n => rw [gaussianQuadrature_succ, Nat.cast_succ, add_assoc]

/-- The distance of a point of a cell to the centre, after multiplication by `p / q`. -/
theorem abs_mul_sub_cell_centre_le (p : ℤ) (q e : ℕ) (j : ℤ) {z : ℝ}
    (hz : z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e)) :
    |p / q * z - p / q * ((2 * j + 1) / 2 ^ (e + 1))| ≤ (|p| : ℤ) / (q * 2 ^ (e + 1) : ℕ) := by
  have e2 : ((|p| : ℤ) : ℝ) / (q * 2 ^ (e + 1) : ℕ) = |(p / q : ℝ)| * (1 / 2 ^ (e + 1)) := by
    rw [abs_div, Nat.abs_cast]
    push_cast
    rw [div_mul_div_comm, mul_one]
  rw [e2, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (abs_nonneg _)
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have e3 : ((2 * j + 1) / 2 ^ (e + 1) : ℝ) = j / 2 ^ e + 1 / 2 ^ (e + 1) := by
    rw [pow_succ]; field_simp
  have e4 : ((j + 1) / 2 ^ e : ℝ) = j / 2 ^ e + 2 * (1 / 2 ^ (e + 1)) := by
    rw [pow_succ]; field_simp
  rw [e3]
  have := hz.1
  have := hz.2
  constructor <;> linarith

/-- **Certified quadrature for the standard Gaussian law.** The integral of `g` over
`(m / 2ᵉ, (m + n) / 2ᵉ]` lies in the interval computed by `gaussianQuadrature`, if on each cell the
enclosures of `g`, `g'` and `g''` are correct. -/
theorem setIntegral_mem_gaussianQuadrature {g g' g'' : ℝ → ℝ}
    {G : ℤ → Interval Dyadic × Interval Dyadic × Interval Dyadic} {C : Interval Dyadic}
    (hC : (√(2 * π))⁻¹ ∈ C) (e prec : ℕ) (m : ℤ) (n : ℕ) (hi : Integrable g (gaussianReal 0 1))
    (hg : ∀ z ∈ Icc (m / 2 ^ e : ℝ) ((m + n) / 2 ^ e), HasDerivAt g (g' z) z)
    (hg' : ∀ z ∈ Icc (m / 2 ^ e : ℝ) ((m + n) / 2 ^ e), HasDerivAt g' (g'' z) z)
    (hG0 : ∀ j : ℤ, m ≤ j → j < m + n → g ((2 * j + 1) / 2 ^ (e + 1)) ∈ (G j).1)
    (hG1 : ∀ j : ℤ, m ≤ j → j < m + n → g' ((2 * j + 1) / 2 ^ (e + 1)) ∈ (G j).2.1)
    (hG2 : ∀ j : ℤ, m ≤ j → j < m + n → ∀ z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e),
      g'' z ∈ (G j).2.2) :
    ∫ z in Ioc (m / 2 ^ e : ℝ) ((m + n) / 2 ^ e), g z ∂gaussianReal 0 1 ∈
      (gaussianQuadrature G C e prec m n).2 := by
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Ioc_self, setIntegral_empty, gaussianQuadrature_zero]
    simpa using ofIntWithPrec_mem 0 0
  | succ n ih =>
    have hmn : (m / 2 ^ e : ℝ) ≤ (m + n) / 2 ^ e := by gcongr; simp
    have hn1 : ((m + n) / 2 ^ e : ℝ) ≤ (m + n + 1) / 2 ^ e :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h2e.le
    push_cast at hg hg' hG0 hG1 hG2 ⊢
    simp only [← add_assoc] at hg hg' hG0 hG1 hG2 ⊢
    have ih' := ih (fun z hz => hg z ⟨hz.1, hz.2.trans hn1⟩)
      (fun z hz => hg' z ⟨hz.1, hz.2.trans hn1⟩) (fun j h h' => hG0 j h (by lia))
      (fun j h h' => hG1 j h (by lia)) fun j h h' => hG2 j h (by lia)
    rw [← Ioc_union_Ioc_eq_Ioc hmn hn1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn, gaussianQuadrature_succ]
    refine add_mem ih' ?_
    rw [gaussianQuadrature_fst]
    have hsub : Icc ((m + n) / 2 ^ e : ℝ) ((m + n + 1) / 2 ^ e) ⊆
        Icc (m / 2 ^ e : ℝ) ((m + n + 1) / 2 ^ e) := Icc_subset_Icc_left hmn
    have key := setIntegral_mem_gaussianCell (g := g) (g' := g') (g'' := g'') (G := G (m + n)) hC e
      prec (m + n)
    push_cast at key
    have hj := hG0 (m + n) (by lia) (by lia)
    have hj1 := hG1 (m + n) (by lia) (by lia)
    have hj2 := hG2 (m + n) (by lia) (by lia)
    push_cast at hj hj1 hj2
    exact key hi.integrableOn (fun z hz => hg z (hsub hz)) (fun z hz => hg' z (hsub hz)) hj hj1 hj2

end Inclusion.IntervalDyadicReal

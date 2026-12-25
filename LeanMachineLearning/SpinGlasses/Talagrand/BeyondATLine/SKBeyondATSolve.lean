/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATRows

/-!
# Solving the covariance system beyond the Almeida--Thouless line

The solution `sk_at_exact_errors` of the system divides by `D₁ = 1 - β² (1 - 2q + q̂)` and
`D₂ = 1 - β² (1 - 4q + 3q̂)`.  Beyond the AT line `D₁ < 0`, and `D₂ > 0` only by
Lemma 1.9.3, so here the denominators are only assumed to satisfy `δ ≤ |D_i|` and the constants
depend on `δ` and `β` (Talagrand, proof of Lemma 1.9.4: "we are permitted to divide by
`1 - β²(1 - 2q + q̂)` and `1 - β²(1 - 4q + 3q̂)`").

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.9.
-/

@[expose] public section

open scoped BigOperators
open Matrix (atRowZero atRowOne atRowTwo)

namespace SpinGlasses

/-- The error bookkeeping of the covariance system with denominators bounded below in absolute
value by `δ`: with `a = ρ₁/D₁`, `b' = (ρ₁/D₁ - ρ₂/D₂)/2`, `w = (b₀ a + g b' + R₂)/D₂`,
`δ ≤ |D_i|`, `|R_i| ≤ E`, `|b₀| ≤ B`, `|g| ≤ G`, one has `|a| ≤ 4E/δ`, `|b'| ≤ 6E/δ` and
`|w| ≤ (4 B/δ + 6 G/δ + 1) E/δ`. -/
theorem at_error_bound_of_abs {a b' w D₁ D₂ b₀ g R₀ R₁ R₂ E δ B G : ℝ} (hδ : 0 < δ)
    (hD₁ : δ ≤ |D₁|) (hD₂ : δ ≤ |D₂|)
    (hR₀ : |R₀| ≤ E) (hR₁ : |R₁| ≤ E) (hR₂ : |R₂| ≤ E) (hb₀ : |b₀| ≤ B) (hg : |g| ≤ G)
    (ha : a = (R₀ - 2 * R₁ + R₂) / D₁)
    (hb : b' = ((R₀ - 2 * R₁ + R₂) / D₁ - (R₀ - 4 * R₁ + 3 * R₂) / D₂) / 2)
    (hw : w = (b₀ * a + g * b' + R₂) / D₂) :
    |a| ≤ 4 * E / δ ∧ |b'| ≤ 6 * E / δ ∧ |w| ≤ (4 * B / δ + 6 * G / δ + 1) * E / δ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb₀
  have hG : 0 ≤ G := (abs_nonneg _).trans hg
  have hρ1 := Matrix.abs_atEigenvectorOne_dot_le hR₀ hR₁ hR₂
  have hρ2 := Matrix.abs_atEigenvectorTwo_dot_le hR₀ hR₁ hR₂
  have q1 := abs_div_le_div_of_le_abs hδ hD₁ hρ1
  have q2 := abs_div_le_div_of_le_abs hδ hD₂ hρ2
  have hα' : |a| ≤ 4 * E / δ := by rw [ha]; exact q1
  have hB' : |b'| ≤ 6 * E / δ := by
    rw [hb]
    have a1 := abs_le.1 q1
    have a2 := abs_le.1 q2
    have e6 : 6 * E / δ = (4 * E / δ + 8 * E / δ) / 2 := by ring
    rw [e6, abs_le]; constructor <;> linarith
  have hnumW : |b₀ * a + g * b' + R₂| ≤ B * (4 * E / δ) + G * (6 * E / δ) + E := by
    have t1 : |b₀ * a| ≤ B * (4 * E / δ) :=
      abs_mul_le_mul_of_abs_le hb₀ hα'
    have t2 : |g * b'| ≤ G * (6 * E / δ) :=
      abs_mul_le_mul_of_abs_le hg hB'
    have a1 := abs_le.1 t1; have a2 := abs_le.1 t2; have c3 := abs_le.1 hR₂
    rw [abs_le]; constructor <;> linarith
  refine ⟨hα', hB', ?_⟩
  rw [hw]
  refine (abs_div_le_div_of_le_abs hδ hD₂ hnumW).trans (le_of_eq ?_)
  ring

/-- The three errors of `at_error_bound_of_abs` combined with the weights `1, 2, 1` that give back
the first unknown `U = (U - 2V + W) + 2(V - W) + W`. -/
theorem at_error_bound_add_of_abs {a b' w D₁ D₂ b₀ g R₀ R₁ R₂ E δ B G : ℝ} (hδ : 0 < δ)
    (hD₁ : δ ≤ |D₁|) (hD₂ : δ ≤ |D₂|)
    (hR₀ : |R₀| ≤ E) (hR₁ : |R₁| ≤ E) (hR₂ : |R₂| ≤ E) (hb₀ : |b₀| ≤ B) (hg : |g| ≤ G)
    (ha : a = (R₀ - 2 * R₁ + R₂) / D₁)
    (hb : b' = ((R₀ - 2 * R₁ + R₂) / D₁ - (R₀ - 4 * R₁ + 3 * R₂) / D₂) / 2)
    (hw : w = (b₀ * a + g * b' + R₂) / D₂) :
    |a + 2 * b' + w| ≤ (16 / δ + (4 * B / δ + 6 * G / δ + 1) / δ) * E := by
  obtain ⟨h₁, h₂, h₃⟩ := at_error_bound_of_abs hδ hD₁ hD₂ hR₀ hR₁ hR₂ hb₀ hg ha hb hw
  calc |a + 2 * b' + w| ≤ |a| + 2 * |b'| + |w| := by
        refine (abs_add_three _ _ _).trans_eq ?_
        rw [abs_mul, abs_two]
    _ ≤ 4 * E / δ + 2 * (6 * E / δ) + (4 * B / δ + 6 * G / δ + 1) * E / δ := by gcongr
    _ = _ := by ring

/-- The two coefficients of the last equation of the covariance system are at most `β²` and
`6 β²`. -/
theorem abs_at_coefficients_le (β : ℝ) {q qhat : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqh0 : 0 ≤ qhat)
    (hqhq : qhat ≤ q) : |β ^ 2 * (qhat - q ^ 2)| ≤ β ^ 2 ∧
      |2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat)| ≤ 6 * β ^ 2 := by
  have h₁ : |qhat - q ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [hq0, hq1, hqh0, hqhq]
  have h₂ : |2 * q + q ^ 2 - 3 * qhat| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith only [hq0, hq1, hqh0, hqhq]
  have hβ : 0 ≤ 2 * β ^ 2 := by positivity
  rw [abs_mul (β ^ 2), abs_mul (2 * β ^ 2), abs_of_nonneg (sq_nonneg β), abs_of_nonneg hβ]
  exact ⟨mul_le_of_le_one_right (sq_nonneg β) h₁,
    (mul_le_mul_of_nonneg_left h₂ hβ).trans_eq (by ring)⟩

/-- **The error of a linear system with the de Almeida–Thouless matrix.** Suppose that `(U, V, W)`
solves `v = A v` up to an error `E` in each row, where `A = atMatrix b₂ b₁ b₀`, and that `1` is at
distance at least `δ` from the eigenvalues `b₂ - 2 b₁ + b₀` and `b₂ - 4 b₁ + 3 b₀` of `A`. Then
`|U|` is at most a constant times `E`. -/
theorem abs_le_of_atMatrix_rows {b₂ b₁ b₀ U V W E δ B G : ℝ} (hδ : 0 < δ)
    (hD₁ : δ ≤ |1 - (b₂ - 2 * b₁ + b₀)|) (hD₂ : δ ≤ |1 - (b₂ - 4 * b₁ + 3 * b₀)|)
    (hB : |b₀| ≤ B) (hG : |4 * b₁ - 6 * b₀| ≤ G)
    (h₀ : |U - atRowZero b₂ b₁ b₀ U V W| ≤ E) (h₁ : |V - atRowOne b₂ b₁ b₀ U V W| ≤ E)
    (h₂ : |W - atRowTwo b₂ b₁ b₀ U V W| ≤ E) :
    |U| ≤ (16 / δ + (4 * B / δ + 6 * G / δ + 1) / δ) * E := by
  have hD₁0 : 1 - (b₂ - 2 * b₁ + b₀) ≠ 0 := abs_pos.1 (hδ.trans_le hD₁)
  have hD₂0 : 1 - (b₂ - 4 * b₁ + 3 * b₀) ≠ 0 := abs_pos.1 (hδ.trans_le hD₂)
  have e1 : U - 2 * V + W = (U - atRowZero b₂ b₁ b₀ U V W - 2 * (V - atRowOne b₂ b₁ b₀ U V W) +
      (W - atRowTwo b₂ b₁ b₀ U V W)) / (1 - (b₂ - 2 * b₁ + b₀)) := by
    rw [eq_div_iff hD₁0]
    simp only [atRowZero, atRowOne, atRowTwo]
    ring
  have e2 : U - 4 * V + 3 * W = (U - atRowZero b₂ b₁ b₀ U V W -
      4 * (V - atRowOne b₂ b₁ b₀ U V W) + 3 * (W - atRowTwo b₂ b₁ b₀ U V W)) /
        (1 - (b₂ - 4 * b₁ + 3 * b₀)) := by
    rw [eq_div_iff hD₂0]
    simp only [atRowZero, atRowOne, atRowTwo]
    ring
  have h := at_error_bound_add_of_abs (a := U - 2 * V + W) (b' := V - W) (w := W) hδ hD₁
    hD₂ h₀ h₁ h₂ hB hG e1 (by rw [← e1, ← e2]; ring) (by
      rw [eq_div_iff hD₂0]
      simp only [atRowTwo]
      ring)
  rwa [show U - 2 * V + W + 2 * (V - W) + W = U by ring] at h

/-- **Solving the covariance system beyond the AT line (the algebra of Lemma 1.9.4).**  If
`U, V, W` solve the three covariance equations up to errors of size `E`, and `δ ≤ |D₁|`,
`δ ≤ |D₂|`, then
`|(U - 2V + W) - A²| ≤ 4E/δ` and `|U - (A² + 2B² + C²)| ≤ K(β, δ) E`, where
`A² = (1 - 2q + q̂) / (M D₁)` and `A² + 2B² + C² = V₀ / M`. -/
theorem sk_at_scalar_solution_of_abs {β q qhat M U V W R₀ R₁ R₂ E δ V₀ : ℝ} (hM : 0 < M)
    (hδ : 0 < δ) (hD₁ : δ ≤ |1 - β ^ 2 * (1 - 2 * q + qhat)|)
    (hD₂ : δ ≤ |1 - β ^ 2 * (1 - 4 * q + 3 * qhat)|)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqh0 : 0 ≤ qhat) (hqhq : qhat ≤ q)
    (hR₀ : |R₀| ≤ E) (hR₁ : |R₁| ≤ E) (hR₂ : |R₂| ≤ E)
    (h₀ : U = (1 - q ^ 2) / M + (β ^ 2 * (1 - q ^ 2) * U - 4 * (β ^ 2 * (q - q ^ 2)) * V +
      3 * (β ^ 2 * (qhat - q ^ 2)) * W) + R₀)
    (h₁ : V = (q - q ^ 2) / M + (β ^ 2 * (q - q ^ 2) * U +
      (β ^ 2 * (1 - q ^ 2) - 2 * (β ^ 2 * (q - q ^ 2)) - 3 * (β ^ 2 * (qhat - q ^ 2))) * V +
      (6 * (β ^ 2 * (qhat - q ^ 2)) - 3 * (β ^ 2 * (q - q ^ 2))) * W) + R₁)
    (h₂ : W = (qhat - q ^ 2) / M + (β ^ 2 * (qhat - q ^ 2) * U +
      (4 * (β ^ 2 * (q - q ^ 2)) - 8 * (β ^ 2 * (qhat - q ^ 2))) * V +
      (β ^ 2 * (1 - q ^ 2) - 8 * (β ^ 2 * (q - q ^ 2)) + 10 * (β ^ 2 * (qhat - q ^ 2))) * W) +
      R₂)
    (hV₀ : V₀ = (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) +
      2 * ((q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) * (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)))) +
      (qhat - q ^ 2 + β ^ 2 * (qhat - q ^ 2) *
          ((1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat))) +
        2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) *
          ((q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) *
            (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))))) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))) :
    |(U - 2 * V + W) - (1 - 2 * q + qhat) / (M * (1 - β ^ 2 * (1 - 2 * q + qhat)))| ≤
        4 * E / δ ∧
      |U - V₀ / M| ≤ (16 / δ + (4 * β ^ 2 / δ + 36 * β ^ 2 / δ + 1) / δ) * E := by
  obtain ⟨hA, hB, hC⟩ := sk_at_exact_errors (β := β) (q := q) (qhat := qhat) (M := M)
    hM.ne' rfl rfl rfl rfl (abs_pos.1 (hδ.trans_le hD₁)) (abs_pos.1 (hδ.trans_le hD₂)) rfl rfl rfl
    h₀ h₁ h₂
  obtain ⟨hb₀, hg⟩ := abs_at_coefficients_le β hq0 hq1 hqh0 hqhq
  refine ⟨(at_error_bound_of_abs hδ hD₁ hD₂ hR₀ hR₁ hR₂ hb₀ hg hA hB hC).1, ?_⟩
  have h := at_error_bound_add_of_abs hδ hD₁ hD₂ hR₀ hR₁ hR₂ hb₀ hg hA hB hC
  refine (congrArg abs ?_).trans_le (h.trans_eq ?_)
  · rw [hV₀]
    generalize 1 - β ^ 2 * (1 - 2 * q + qhat) = D₁
    generalize 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) = D₂
    ring
  · ring

/-- **The leading term is `O(1/M)`.** The numbers `A² M`, `B² M` and `C² M` solve the covariance
system whose errors are the constant terms `1 - q²`, `q - q²` and `q̂ - q²`, all at most `1`. So
with `δ ≤ |D₁|`, `δ ≤ |D₂|` the bound for `V₀ = (A² + 2B² + C²) M` is the one of
`sk_at_scalar_solution_of_abs` for `E = 1`. -/
theorem abs_at_leading_le {β q qhat δ V₀ : ℝ} (hδ : 0 < δ)
    (hD₁ : δ ≤ |1 - β ^ 2 * (1 - 2 * q + qhat)|)
    (hD₂ : δ ≤ |1 - β ^ 2 * (1 - 4 * q + 3 * qhat)|)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqh0 : 0 ≤ qhat) (hqhq : qhat ≤ q)
    (hV₀ : V₀ = (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) +
      2 * ((q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) * (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)))) +
      (qhat - q ^ 2 + β ^ 2 * (qhat - q ^ 2) *
          ((1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat))) +
        2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) *
          ((q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) *
            (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))))) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))) :
    |V₀| ≤ 16 / δ + (4 * β ^ 2 / δ + 36 * β ^ 2 / δ + 1) / δ := by
  have hD₁0 := abs_pos.1 (hδ.trans_le hD₁)
  have hD₂0 := abs_pos.1 (hδ.trans_le hD₂)
  obtain ⟨hb₀, hg⟩ := abs_at_coefficients_le β hq0 hq1 hqh0 hqhq
  have h := at_error_bound_add_of_abs (R₀ := 1 - q ^ 2) (R₁ := q - q ^ 2) (R₂ := qhat - q ^ 2)
    (E := 1) hδ hD₁ hD₂ (by rw [abs_le]; constructor <;> nlinarith only [hq0, hq1])
    (by rw [abs_le]; constructor <;> nlinarith only [hq0, hq1])
    (by rw [abs_le]; constructor <;> nlinarith only [hq0, hq1, hqh0, hqhq]) hb₀ hg rfl rfl rfl
  have h₃ : (q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) * (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))) =
      ((1 - q ^ 2 - 2 * (q - q ^ 2) + (qhat - q ^ 2)) / (1 - β ^ 2 * (1 - 2 * q + qhat)) -
        (1 - q ^ 2 - 4 * (q - q ^ 2) + 3 * (qhat - q ^ 2)) /
          (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))) / 2 := by
    rw [div_sub_div _ _ hD₁0 hD₂0, div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  refine (congrArg abs ?_).trans_le (h.trans_eq (by ring))
  rw [hV₀, h₃]
  generalize 1 - β ^ 2 * (1 - 2 * q + qhat) = D₁
  generalize 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) = D₂
  ring

end SpinGlasses

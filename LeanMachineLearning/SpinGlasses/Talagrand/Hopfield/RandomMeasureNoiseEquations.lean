/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.Covariance
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternNoiseEquations
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternEntryIntegrationByParts
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SiteSymmetry

/-!
# The equations for the noise overlaps of a random measure on spin configurations

Let `a` be a random matrix of signs with the `N` rows `i` (the sites) and the `M` columns `k` (the
patterns), and let `G a` be a random probability measure on the configurations `σ` of the sites. Let
`m_k = N⁻¹ ∑ i, a (i, k) σ_i`, and let `q`, `ρ` and `r` be the means of the overlap `R_{1,2}`, of
`∑_{k ≠ k₀} m_k²` and of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)`. Assume the following.

* The law of `a` is invariant under permutations of the sites and under resampling an entry `(i, k)`
  with `k ≠ k₀` as a uniform sign.
* A permutation of the sites of `a` permutes the coordinates of `σ` under `G a`, and the energy of
  `G a` is affine in the entry `(i, k)`, `k ≠ k₀`, with the slope `β σ_i n_k`, where `n_k` is `m_k`
  without the site `i`.

Then `ρ = M / N + β (ρ - q r)` and `r = (M / N) q + β (r + q ρ - 2 q r)`, up to `K / N`. The
conditions on the fluctuations are `𝔼 ⟨(R_{1,2} - q)²⟩ ≤ D / N`, and `β² V ≤ D / N` for the
variances `V` of the two noise overlaps, and `β² 𝔼 ⟨m_k⁴⟩ ≤ D / N²`. The two bounds for the
variances are used in the form `|β| √(D / N) √V ≤ D / N`. So the result is uniform in `β → 0`,
although the noise overlaps then do not concentrate at this rate by themselves. The Hopfield
Hamiltonian does not occur in this file.

## Main results

* `SpinGlasses.abs_mul_integral_spin_mul_spin_mul_sub_le`: the spins at one site are replaced by the
  overlap.
* `SpinGlasses.abs_randomMeasure_noise_overlap_sub_le`: the two equations.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Equations (10.5) and (10.98). The
  book adds one pattern to the system.
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] {Q : Measure (ι × κ → ℤˣ)} [IsProbabilityMeasure Q]
  {G : (ι × κ → ℤˣ) → Measure (ι → ℤˣ)} [∀ a, IsProbabilityMeasure (G a)]

/-- The magnetization of `σ` along the pattern `k` of the array `a`. -/
local notation "mag[" a "; " σ ", " k "]" => hopfieldMagnetization (fun i j => a (i, j)) σ k

/-- The overlap of the two replicas `s.1` and `s.2`. -/
local notation "spinOverlap[" ι "; " s "]" =>
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((Prod.fst s i : ℤ) : ℝ) * ((Prod.snd s i : ℤ) : ℝ)

/-- Algebra for the equation of `ρ`: the sum over the patterns and its replacement. -/
private theorem abs_noise_sq_sub_le_of_sum {ρ r q T M x β c d : ℝ} (hx : 0 ≤ x)
    (H : |ρ - (M - 1) * x - β * (ρ - T)| ≤ c * x) (ht : |β * (T - q * r)| ≤ d * x) :
    |ρ - (M * x + β * (ρ - q * r))| ≤ (c + 1 + d) * x := by
  rw [abs_le] at H ht ⊢
  constructor <;> linarith only [H.1, H.2, ht.1, ht.2, hx]

/-- Algebra for the equation of `r`: the sum over the patterns and its replacements. -/
private theorem abs_noise_overlap_sub_le_of_sum {ρ r q T T' M x β c d : ℝ} (hx : 0 ≤ x)
    (hq : |q| ≤ 1) (H : |r - x * ((M - 1) * q) - β * (r + T - 2 * T')| ≤ c * x)
    (ht : |β * (T - q * ρ)| ≤ d * x) (ht' : |β * (T' - q * r)| ≤ d * x) :
    |r - (M * x * q + β * (r + q * ρ - 2 * (q * r)))| ≤ (c + 1 + 3 * d) * x := by
  have h3 : |q * x| ≤ x := by
    rw [abs_mul, abs_of_nonneg hx]; exact mul_le_of_le_one_left hx hq
  rw [abs_le] at H ht ht' h3 ⊢
  constructor <;> linarith only [H.1, H.2, ht.1, ht.2, ht'.1, ht'.2, h3.1, h3.2]

/-- The overlap of two configurations is at most one in absolute value. -/
theorem abs_inv_card_mul_sum_mul_le_one (σ τ : ι → ℤˣ) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)| ≤ Fintype.card ι :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, abs_unit_intCast])
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans inv_mul_le_one

/-- The mean overlap of two replicas of a random probability measure is at most one in absolute
value. -/
theorem abs_integral_integral_overlap_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : Ω → Measure (ι → ℤˣ)) [∀ ω, IsProbabilityMeasure (G ω)] :
    |∫ ω, ∫ s, spinOverlap[ι; s] ∂(G ω).prod (G ω) ∂P| ≤ 1 :=
  abs_integral_le_of_forall_abs_le _ fun _ =>
    abs_integral_le_of_forall_abs_le _ fun s => abs_inv_card_mul_sum_mul_le_one s.1 s.2

section Moments

variable [Finite κ]

/-- **Second and fourth moments without one site.** If `β² 𝔼 ⟨m_k⁴⟩ ≤ D / N²`, then the
magnetization `n_k` without the site `i₀` satisfies `β² 𝔼 ⟨n_k⁴⟩ ≤ 8 (D + β²) / N²` and
`β² 𝔼 ⟨n_k²⟩ ≤ (8 D + 9 β²) / N`. -/
private theorem sq_mul_integral_magnetization_sub_entry_pow_le (i₀ : ι) (k : κ) {β D : ℝ}
    (h4 : β ^ 2 * ∫ a, ∫ σ, mag[a; σ, k] ^ 4 ∂G a ∂Q ≤ D / Fintype.card ι ^ 2) :
    β ^ 2 * ∫ a, ∫ σ, cavityMag[ι; a, i₀, k; σ] ^ 4 ∂G a ∂Q ≤
        8 * (D + β ^ 2) / Fintype.card ι ^ 2 ∧
      β ^ 2 * ∫ a, ∫ σ, cavityMag[ι; a, i₀, k; σ] ^ 2 ∂G a ∂Q ≤
        (8 * D + 9 * β ^ 2) / Fintype.card ι := by
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hN0 : 0 < n := one_pos.trans_le hN1
  have hpt4 (a : ι × κ → ℤˣ) (σ : ι → ℤˣ) : cavityMag[ι; a, i₀, k; σ] ^ 4 ≤
      8 * mag[a; σ, k] ^ 4 + 8 / n ^ 2 := by
    set m := mag[a; σ, k]
    set e := ((a (i₀, k) : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / n with he
    have h2 : e ^ 2 = 1 / n ^ 2 := by
      simp only [he, div_pow, mul_pow, Int.cast_units_sq, one_mul]
    have h3 : 1 / n ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hN1
    have h1 : e ^ 4 ≤ 1 / n ^ 2 := by
      calc e ^ 4 = 1 / n ^ 2 * (1 / n ^ 2) := by rw [← h2]; ring
        _ ≤ 1 / n ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    calc (m - e) ^ 4 ≤ 2 ^ 3 * (m ^ 4 + (-e) ^ 4) := by
          simpa only [sub_eq_add_neg] using Even.add_pow_le (by decide : Even 4)
      _ ≤ _ := by linarith only [h1, (by ring : 8 / n ^ 2 = 8 * (1 / n ^ 2))]
  have hpt2 (a : ι × κ → ℤˣ) (σ : ι → ℤˣ) : cavityMag[ι; a, i₀, k; σ] ^ 2 ≤
      n * cavityMag[ι; a, i₀, k; σ] ^ 4 + 1 / n := by
    set e := cavityMag[ι; a, i₀, k; σ]
    have h1 : n * e ^ 4 + 1 / n - e ^ 2 = ((n * e ^ 2 - 1) ^ 2 + n * e ^ 2) / n := by
      field_simp; ring
    have h2 : 0 ≤ ((n * e ^ 2 - 1) ^ 2 + n * e ^ 2) / n := by positivity
    linarith only [h1, h2]
  have I (f g : (ι × κ → ℤˣ) → (ι → ℤˣ) → ℝ) (c d : ℝ) (h : ∀ a σ, f a σ ≤ c * g a σ + d) :
      β ^ 2 * ∫ a, ∫ σ, f a σ ∂G a ∂Q ≤ c * (β ^ 2 * ∫ a, ∫ σ, g a σ ∂G a ∂Q) + β ^ 2 * d := by
    have h1 := integral_mono (μ := Q) .of_finite .of_finite fun a =>
      integral_mono (μ := G a) .of_finite .of_finite (h a)
    simp only [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul] at h1
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg β)]
  have H4 := I _ _ _ _ hpt4
  have H2 := I _ _ _ _ hpt2
  have H4' : β ^ 2 * ∫ a, ∫ σ, cavityMag[ι; a, i₀, k; σ] ^ 4 ∂G a ∂Q ≤
      8 * (D + β ^ 2) / n ^ 2 :=
    H4.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h4 (by norm_num)) _).trans_eq (by ring))
  refine ⟨H4', H2.trans ?_⟩
  calc _ ≤ n * (8 * (D + β ^ 2) / n ^ 2) + β ^ 2 * (1 / n) := by gcongr
    _ = _ := by field_simp; ring

end Moments

section Site

variable [Finite κ]
  (hQ : ∀ π : Equiv.Perm ι, MeasurePreserving (fun (a : ι × κ → ℤˣ) p => a (π p.1, p.2)) Q Q)
  (hG : ∀ (π : Equiv.Perm ι) a, G (fun p => a (π p.1, p.2)) = (G a).map fun σ i => σ (π i))

include hQ hG

/-- **Replacing the spins at one site by the overlap.** Let `Y` be a function of the pattern matrix
and of two replicas which is invariant under permutations of the sites, with mean `y`, and let `q`
be the mean overlap. If `𝔼 ⟨(R_{1,2} - q)²⟩ ≤ S` and `β² 𝔼 ⟨(Y - y)²⟩ ≤ S`, then
`|β (𝔼 ⟨σ¹_{i₀} σ²_{i₀} Y⟩ - q y)| ≤ S`. -/
theorem abs_mul_integral_spin_mul_spin_mul_sub_le (i₀ : ι)
    (Y : (ι × κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ)
    (hY : ∀ (π : Equiv.Perm ι) a s,
      Y (fun p => a (π p.1, p.2)) (fun i => s.1 (π i), fun i => s.2 (π i)) = Y a s)
    {β q y S : ℝ} (hq : ∫ a, ∫ s, spinOverlap[ι; s] ∂(G a).prod (G a) ∂Q = q)
    (hy : ∫ a, ∫ s, Y a s ∂(G a).prod (G a) ∂Q = y)
    (hR : ∫ a, ∫ s, (spinOverlap[ι; s] - q) ^ 2 ∂(G a).prod (G a) ∂Q ≤ S)
    (hS : β ^ 2 * ∫ a, ∫ s, (Y a s - y) ^ 2 ∂(G a).prod (G a) ∂Q ≤ S) :
    |β * (∫ a, ∫ s, ((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ) * Y a s ∂(G a).prod (G a) ∂Q -
      q * y)| ≤ S := by
  have hsite := integral_integral_prod_sum_site_eq hQ hG
    (fun i a s => ((s.1 i : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ) * Y a s) (fun π i a s => by rw [hY]) i₀
  have key := abs_integral_integral_mul_sub_mul_le_of_finite (ν := fun a => (G a).prod (G a))
    (fun _ s => spinOverlap[ι; s]) Y hq hy
  simp only [← Finset.sum_mul, ← mul_assoc] at hsite
  rw [hsite] at key
  have hS0 : 0 ≤ S := (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _).trans hR
  rw [abs_mul]
  calc _ ≤ |β| * (√S * √(∫ a, ∫ s, (Y a s - y) ^ 2 ∂(G a).prod (G a) ∂Q)) := by
        gcongr
        exact key.trans (by gcongr)
    _ = √S * √(β ^ 2 * ∫ a, ∫ s, (Y a s - y) ^ 2 ∂(G a).prod (G a) ∂Q) := by
        rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
        ring
    _ ≤ √S * √S := by gcongr
    _ = S := Real.mul_self_sqrt hS0

/-- **Site symmetry for one pattern.** The mean square of `m_k` and the mean of `⟨m_k⟩²` are
computed at one site `i₀`. -/
private theorem integral_sq_magnetization_eq_site (i₀ : ι) (k : κ) :
    ∫ a, ∫ σ, mag[a; σ, k] ^ 2 ∂G a ∂Q =
      ∫ a, ((a (i₀, k) : ℤ) : ℝ) * ∫ σ, ((σ i₀ : ℤ) : ℝ) * mag[a; σ, k] ∂G a ∂Q ∧
    ∫ a, (∫ σ, mag[a; σ, k] ∂G a) ^ 2 ∂Q =
      ∫ a, ((a (i₀, k) : ℤ) : ℝ) *
        ((∫ σ, ((σ i₀ : ℤ) : ℝ) ∂G a) * ∫ σ, mag[a; σ, k] ∂G a) ∂Q := by
  have hinv (π : Equiv.Perm ι) (a : ι × κ → ℤˣ) (σ : ι → ℤˣ) :
      hopfieldMagnetization (fun i j => a (π i, j)) (fun i => σ (π i)) k = mag[a; σ, k] :=
    hopfieldMagnetization_rowPerm (fun i j => a (i, j)) π σ k
  constructor
  · have h := integral_integral_sum_site_eq hQ hG
      (fun i a σ => ((σ i : ℤ) : ℝ) * (((a (i, k) : ℤ) : ℝ) * mag[a; σ, k]))
      (fun π i a σ => by rw [hinv]) i₀
    have e (a : ι × κ → ℤˣ) (σ : ι → ℤˣ) :=
      (sq _).trans (hopfieldMagnetization_mul_eq_sum_site (fun i j => a (i, j)) σ σ k)
    simp only [← e] at h
    refine h.trans (integral_congr_ae (.of_forall fun a => ?_))
    beta_reduce
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  · have h := integral_integral_prod_sum_site_eq hQ hG
      (fun i a s => ((s.1 i : ℤ) : ℝ) * (((a (i, k) : ℤ) : ℝ) * mag[a; s.2, k]))
      (fun π i a s => by rw [hinv]) i₀
    have e (a : ι × κ → ℤˣ) (s : (ι → ℤˣ) × (ι → ℤˣ)) :=
      hopfieldMagnetization_mul_eq_sum_site (fun i j => a (i, j)) s.1 s.2 k
    simp only [← e] at h
    refine .trans (integral_congr_ae (.of_forall fun a => ?_))
      (h.trans (integral_congr_ae (.of_forall fun a => ?_)))
    · exact (sq _).trans (integral_prod_mul (fun σ => mag[a; σ, k]) fun σ => mag[a; σ, k]).symm
    · refine (integral_prod_mul (fun σ : ι → ℤˣ => ((σ i₀ : ℤ) : ℝ)) fun σ =>
        ((a (i₀, k) : ℤ) : ℝ) * mag[a; σ, k]).trans ?_
      rw [integral_const_mul]
      ring

/-- The mean overlap is the mean of `⟨σ_{i₀}⟩²`. -/
private theorem integral_overlap_eq_integral_sq (i₀ : ι) :
    ∫ a, ∫ s, spinOverlap[ι; s] ∂(G a).prod (G a) ∂Q =
      ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂G a) ^ 2 ∂Q := by
  have h := integral_integral_prod_sum_site_eq hQ hG
    (fun i _ s => ((s.1 i : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ)) (fun _ _ _ _ => rfl) i₀
  rw [h]
  refine integral_congr_ae (.of_forall fun a => ?_)
  exact (integral_prod_mul (fun σ : ι → ℤˣ => ((σ i₀ : ℤ) : ℝ))
    fun σ : ι → ℤˣ => ((σ i₀ : ℤ) : ℝ)).trans (sq _).symm

/-- **The relations for one pattern.** If `β² 𝔼 ⟨m_k⁴⟩ ≤ D / N²`, the two relations of
`PatternNoiseEquations.lean`, with the left sides computed by site symmetry, hold with an error of
order `1 / N²`. -/
private theorem abs_one_pattern_sub_le [DecidableEq ι] [DecidableEq κ] (i₀ : ι) (k : κ)
    (hQk : ∀ F : (ι × κ → ℤˣ) → ℝ,
      ∫ a, ∫ u, F (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂Q = ∫ a, F a ∂Q)
    {β : ℝ} (hGk : ∀ a, ∃ V : (ι → ℤˣ) → ℝ, ∀ u : ℤˣ, G (update a (i₀, k) u) =
      Measure.count.tilted fun σ => V σ + ((u : ℤ) : ℝ) *
        (β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ])) {D : ℝ}
    (h4 : β ^ 2 * ∫ a, ∫ σ, mag[a; σ, k] ^ 4 ∂G a ∂Q ≤ D / Fintype.card ι ^ 2) :
    |∫ a, ∫ σ, mag[a; σ, k] ^ 2 ∂G a ∂Q - (Fintype.card ι : ℝ)⁻¹ -
        β * (∫ a, ∫ σ, mag[a; σ, k] ^ 2 ∂G a ∂Q -
          ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) * mag[a; σ, k] ∂G a) ^ 2 ∂Q)| ≤
      7 * 2 ^ 7 * |β| * Real.exp (4 * |β|) * (8 * (D + β ^ 2)) / Fintype.card ι ^ 2 ∧
    |∫ a, (∫ σ, mag[a; σ, k] ∂G a) ^ 2 ∂Q - (Fintype.card ι : ℝ)⁻¹ *
          ∫ a, ∫ s, spinOverlap[ι; s] ∂(G a).prod (G a) ∂Q -
        β * (∫ a, (∫ σ, mag[a; σ, k] ∂G a) ^ 2 ∂Q +
          ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂G a) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * mag[a; σ, k] ^ 2 ∂G a ∂Q -
          2 * ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂G a) * (∫ σ, mag[a; σ, k] ∂G a) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * mag[a; σ, k] ∂G a ∂Q)| ≤
      (7 * 3 ^ 7 * |β| * Real.exp (4 * |β|) * (8 * (D + β ^ 2)) +
        2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 * Real.exp (4 * |β|) + 26) * (8 * D + 9 * β ^ 2)) /
          Fintype.card ι ^ 2 := by
  obtain ⟨n4, n2⟩ := sq_mul_integral_magnetization_sub_entry_pow_le i₀ k h4
  have H1 := abs_integral_entry_mul_spin_mul_magnetization_sub_le i₀ k hQk hGk
  have H2 := abs_integral_entry_mul_spin_mul_integral_magnetization_sub_le i₀ k hQk hGk
  obtain ⟨s1, s2⟩ := integral_sq_magnetization_eq_site hQ hG i₀ k
  rw [integral_sub .of_finite .of_finite, ← s1] at H1
  have hI (f g s b e : (ι × κ → ℤˣ) → ℝ) : ∫ a, (f a + g a - 2 * s a * b a * e a) ∂Q =
      ∫ a, f a ∂Q + ∫ a, g a ∂Q - 2 * ∫ a, s a * b a * e a ∂Q := by
    rw [← integral_const_mul, ← integral_add .of_finite .of_finite,
      ← integral_sub .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun a => by ring)
  rw [hI, ← s2, ← integral_overlap_eq_integral_sq hQ hG i₀] at H2
  have h3 : |β| ^ 3 = |β| * β ^ 2 := by rw [← sq_abs β]; ring
  constructor
  · refine H1.trans (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left n4 (by positivity :
      0 ≤ 7 * 2 ^ 7 * |β| * Real.exp (4 * |β|))).trans_eq (by ring)))
    rw [h3]
    ring
  · refine H2.trans (le_trans (le_of_eq ?_) ((add_le_add
      (mul_le_mul_of_nonneg_left n4 (by positivity : 0 ≤ 7 * 3 ^ 7 * |β| * Real.exp (4 * |β|)))
      (mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ 2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 *
        Real.exp (4 * |β|) + 26) * (Fintype.card ι : ℝ)⁻¹))).trans_eq (by ring)))
    rw [h3]
    linear_combination (2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 * Real.exp (4 * |β|) + 26) *
      (Fintype.card ι : ℝ)⁻¹ * ∫ a, ∫ σ, cavityMag[ι; a, i₀, k; σ] ^ 2 ∂G a ∂Q) * sq_abs β

/-- **Sums over the patterns of products of averages at one site.** Let
`Y(s) = ∑_{k ≠ k₀} f_k(s¹) g_k(s²)` be invariant under permutations of the sites, with mean `y`.
Under the conditions of `abs_mul_integral_spin_mul_spin_mul_sub_le`, the sum over `k ≠ k₀` of
`𝔼 ⟨σ_{i₀} f_k⟩ ⟨σ_{i₀} g_k⟩` is `q y`, up to `S` after multiplication by `β`. -/
private theorem abs_mul_sum_integral_mul_sub_le [Fintype κ] [DecidableEq κ] (k₀ : κ) (i₀ : ι)
    (f g : (ι × κ → ℤˣ) → κ → (ι → ℤˣ) → ℝ)
    (hf : ∀ (π : Equiv.Perm ι) a k σ, f (fun p => a (π p.1, p.2)) k (fun i => σ (π i)) = f a k σ)
    (hg : ∀ (π : Equiv.Perm ι) a k σ, g (fun p => a (π p.1, p.2)) k (fun i => σ (π i)) = g a k σ)
    {β q y S : ℝ} (hq : ∫ a, ∫ s, spinOverlap[ι; s] ∂(G a).prod (G a) ∂Q = q)
    (hy : ∫ a, ∫ s, ∑ k ∈ Finset.univ.filter (· ≠ k₀), f a k s.1 * g a k s.2
      ∂(G a).prod (G a) ∂Q = y)
    (hR : ∫ a, ∫ s, (spinOverlap[ι; s] - q) ^ 2 ∂(G a).prod (G a) ∂Q ≤ S)
    (hS : β ^ 2 * ∫ a, ∫ s, (∑ k ∈ Finset.univ.filter (· ≠ k₀), f a k s.1 * g a k s.2 - y) ^ 2
      ∂(G a).prod (G a) ∂Q ≤ S) :
    |β * (∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) * f a k σ ∂G a) *
      ∫ σ, ((σ i₀ : ℤ) : ℝ) * g a k σ ∂G a ∂Q - q * y)| ≤ S := by
  have h := abs_mul_integral_spin_mul_spin_mul_sub_le hQ hG i₀
    (fun a s => ∑ k ∈ Finset.univ.filter (· ≠ k₀), f a k s.1 * g a k s.2)
    (fun π a s => by simp only [hf, hg]) hq hy hR hS
  refine le_trans (le_of_eq ?_) h
  rw [← integral_finsetSum _ fun _ _ => .of_finite]
  congr 3
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [← integral_prod_mul, ← integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun s => ?_)
  beta_reduce
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end Site

omit [Fintype ι] [IsProbabilityMeasure Q] in
/-- The mean over the first replica of an overlap `∑ k, f_k(s¹) f_k(s²)` fluctuates less than the
overlap itself. -/
private theorem integral_sq_sum_mean_mul_sub_le [Finite ι] [Finite κ] [IsFiniteMeasure Q]
    (K : Finset κ) (f : (ι × κ → ℤˣ) → κ → (ι → ℤˣ) → ℝ) (r : ℝ) :
    ∫ a, ∫ s, (∑ k ∈ K, (∫ σ, f a k σ ∂G a) * f a k s.2 - r) ^ 2 ∂(G a).prod (G a) ∂Q ≤
      ∫ a, ∫ s, (∑ k ∈ K, f a k s.1 * f a k s.2 - r) ^ 2 ∂(G a).prod (G a) ∂Q := by
  refine integral_mono .of_finite .of_finite fun a => ?_
  beta_reduce
  refine (integral_prod_fun_snd_of_isProbabilityMeasure _ _ fun τ =>
    (∑ k ∈ K, (∫ σ, f a k σ ∂G a) * f a k τ - r) ^ 2).trans_le ?_
  rw [integral_prod_symm _ .of_finite]
  refine integral_mono .of_finite .of_finite fun τ => ?_
  beta_reduce
  refine le_trans (le_of_eq ?_) (pow_integral_le_integral_pow_of_even even_two (P := G a)
    (f := fun σ => ∑ k ∈ K, f a k σ * f a k τ - r) .of_finite)
  rw [integral_sub_const_of_isProbabilityMeasure _ _ _ .of_finite,
    integral_finsetSum _ fun _ _ => .of_finite]
  simp only [integral_mul_const]

section Equations

variable [Fintype κ] [DecidableEq κ]

/-- **The three sums of products of averages at one site.** The sums over `k ≠ k₀` of
`𝔼 ⟨σ_{i₀} m_k⟩²`, of `𝔼 ⟨σ_{i₀}⟩ ⟨σ_{i₀} m_k²⟩` and of `𝔼 ⟨σ_{i₀}⟩ ⟨m_k⟩ ⟨σ_{i₀} m_k⟩` are `q r`,
`q ρ` and `q r`, up to `S` after multiplication by `β`. -/
private theorem abs_mul_sum_site_products_sub_le
    (hQ : ∀ π : Equiv.Perm ι, MeasurePreserving (fun (a : ι × κ → ℤˣ) p => a (π p.1, p.2)) Q Q)
    (hG : ∀ (π : Equiv.Perm ι) a, G (fun p => a (π p.1, p.2)) = (G a).map fun σ i => σ (π i))
    (k₀ : κ) (i₀ : ι) {β q ρ r S : ℝ}
    (hq : ∫ a, ∫ s, spinOverlap[ι; s] ∂(G a).prod (G a) ∂Q = q)
    (hρ : ∫ a, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; σ, k] ^ 2 ∂G a ∂Q = ρ)
    (hr : ∫ a, ∫ s, ∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; s.1, k] * mag[a; s.2, k]
      ∂(G a).prod (G a) ∂Q = r)
    (hR : ∫ a, ∫ s, (spinOverlap[ι; s] - q) ^ 2 ∂(G a).prod (G a) ∂Q ≤ S)
    (hF : β ^ 2 * ∫ a, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; σ, k] ^ 2 - ρ) ^ 2
      ∂G a ∂Q ≤ S)
    (hT : β ^ 2 * ∫ a, ∫ s, (∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; s.1, k] * mag[a; s.2, k] -
      r) ^ 2 ∂(G a).prod (G a) ∂Q ≤ S) :
    |β * (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) * mag[a; σ, k] ∂G a) ^ 2 ∂Q - q * r)| ≤ S ∧
    |β * (∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂G a) *
        ∫ σ, ((σ i₀ : ℤ) : ℝ) * mag[a; σ, k] ^ 2 ∂G a ∂Q - q * ρ)| ≤ S ∧
    |β * (∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂G a) *
        (∫ σ, mag[a; σ, k] ∂G a) * ∫ σ, ((σ i₀ : ℤ) : ℝ) * mag[a; σ, k] ∂G a ∂Q -
          q * r)| ≤ S := by
  have hinv (π : Equiv.Perm ι) (a : ι × κ → ℤˣ) (k : κ) (σ : ι → ℤˣ) :
      hopfieldMagnetization (fun i j => a (π i, j)) (fun i => σ (π i)) k = mag[a; σ, k] :=
    hopfieldMagnetization_rowPerm (fun i j => a (i, j)) π σ k
  have hmean (π : Equiv.Perm ι) (a : ι × κ → ℤˣ) (k : κ) :
      ∫ σ, hopfieldMagnetization (fun i j => a (π i, j)) σ k ∂G (fun p => a (π p.1, p.2)) =
        ∫ σ, mag[a; σ, k] ∂G a := by
    rw [hG, integral_map Measurable.of_discrete.aemeasurable .of_discrete]
    simp only [hinv]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← sq] using abs_mul_sum_integral_mul_sub_le hQ hG k₀ i₀ (fun a k σ => mag[a; σ, k])
      (fun a k σ => mag[a; σ, k]) (fun π a k σ => hinv π a k σ) (fun π a k σ => hinv π a k σ)
      hq hr hR hT
  · have hsnd (φ : (ι × κ → ℤˣ) → (ι → ℤˣ) → ℝ) :
        ∫ a, ∫ s, φ a s.2 ∂(G a).prod (G a) ∂Q = ∫ a, ∫ σ, φ a σ ∂G a ∂Q :=
      integral_congr_ae (.of_forall fun a => integral_prod_fun_snd_of_isProbabilityMeasure _ _ _)
    have h1 := hsnd fun a σ => ∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; σ, k] ^ 2
    have h2 := hsnd fun a σ => (∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; σ, k] ^ 2 - ρ) ^ 2
    have h := abs_mul_sum_integral_mul_sub_le hQ hG k₀ i₀ (fun _ _ _ => 1)
      (fun a k σ => mag[a; σ, k] ^ 2) (fun _ _ _ _ => rfl) (fun π a k σ => by rw [hinv]) (β := β)
      (y := ρ) hq (by simp only [one_mul]; exact h1.trans hρ) hR
      (by simp only [one_mul]; rwa [h2])
    simpa only [mul_one] using h
  · have h := abs_mul_sum_integral_mul_sub_le hQ hG k₀ i₀ (fun a k _ => ∫ σ, mag[a; σ, k] ∂G a)
      (fun a k σ => mag[a; σ, k]) (fun π a k _ => hmean π a k) (fun π a k σ => hinv π a k σ)
      (β := β) (y := r) hq ?_ hR ((mul_le_mul_of_nonneg_left (integral_sq_sum_mean_mul_sub_le _
        (fun a k σ => mag[a; σ, k]) r) (sq_nonneg β)).trans hT)
    · simpa only [integral_mul_const] using h
    · refine .trans (integral_congr_ae (.of_forall fun a => ?_)) hr
      beta_reduce
      simp only [integral_finsetSum _ fun _ _ => Integrable.of_finite]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_prod_mul (fun σ => mag[a; σ, k]) fun σ => mag[a; σ, k], integral_const_mul]
      exact congrArg _ (integral_prod_fun_snd_of_isProbabilityMeasure _ _ fun σ => mag[a; σ, k])

omit [IsProbabilityMeasure Q] in
/-- The means of the two noise overlaps are sums over the patterns. -/
private theorem noise_means_eq_sum [IsFiniteMeasure Q] (k₀ : κ) :
    ∫ a, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; σ, k] ^ 2 ∂G a ∂Q =
        ∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ a, ∫ σ, mag[a; σ, k] ^ 2 ∂G a ∂Q ∧
      ∫ a, ∫ s, ∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; s.1, k] * mag[a; s.2, k]
          ∂(G a).prod (G a) ∂Q =
        ∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ a, (∫ σ, mag[a; σ, k] ∂G a) ^ 2 ∂Q := by
  simp only [integral_finsetSum _ fun _ _ => Integrable.of_finite, true_and]
  exact Finset.sum_congr rfl fun k _ => integral_congr_ae (.of_forall fun a =>
    (integral_prod_mul (fun σ => mag[a; σ, k]) fun σ => mag[a; σ, k]).trans (sq _).symm)

/-- **The equations for the noise overlaps of a random measure.** Let the law `Q` of the pattern
matrix `a` be invariant under permutations of the sites and under resampling an entry `(i, k)`,
`k ≠ k₀`, as a uniform sign. Let `G a` be a random probability measure on the configurations which
is equivariant under permutations of the sites, and whose energy is affine in the entry `(i, k)`,
`k ≠ k₀`, with the slope `β σ_i n_k`. Let `D / N` be a bound for the variance of `R_{1,2}` and for
`β²` times the variances of the two noise overlaps, let `β² 𝔼 ⟨m_k⁴⟩ ≤ D / N²` for `k ≠ k₀`, and let
`M ≤ N`. Then the means `q` of `R_{1,2}`, `ρ` of `∑_{k ≠ k₀} m_k²` and `r` of
`∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` satisfy `ρ = M / N + β (ρ - q r)` and
`r = (M / N) q + β (r + q ρ - 2 q r)`, up to `K / N`. The number `K` depends only on `D` and on
`|β|`, and it is bounded for bounded `D` and `|β|`. -/
theorem abs_randomMeasure_noise_overlap_sub_le [DecidableEq ι] (k₀ : κ)
    (hQ : ∀ π : Equiv.Perm ι, MeasurePreserving (fun (a : ι × κ → ℤˣ) p => a (π p.1, p.2)) Q Q)
    (hQk : ∀ (i₀ : ι), ∀ k ≠ k₀, ∀ F : (ι × κ → ℤˣ) → ℝ,
      ∫ a, ∫ u, F (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂Q = ∫ a, F a ∂Q)
    (hG : ∀ (π : Equiv.Perm ι) a, G (fun p => a (π p.1, p.2)) = (G a).map fun σ i => σ (π i))
    {β : ℝ} (hGk : ∀ (i₀ : ι), ∀ k ≠ k₀, ∀ a, ∃ V : (ι → ℤˣ) → ℝ, ∀ u : ℤˣ,
      G (update a (i₀, k) u) = Measure.count.tilted fun σ => V σ + ((u : ℤ) : ℝ) *
        (β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ]))
    (hN : 0 < Fintype.card ι) (hMN : Fintype.card κ ≤ Fintype.card ι) {D q ρ r : ℝ}
    (hq : ∫ a, ∫ s, spinOverlap[ι; s] ∂(G a).prod (G a) ∂Q = q)
    (hρ : ∫ a, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; σ, k] ^ 2 ∂G a ∂Q = ρ)
    (hr : ∫ a, ∫ s, ∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; s.1, k] * mag[a; s.2, k]
      ∂(G a).prod (G a) ∂Q = r)
    (hR : ∫ a, ∫ s, (spinOverlap[ι; s] - q) ^ 2 ∂(G a).prod (G a) ∂Q ≤ D / Fintype.card ι)
    (hF : β ^ 2 * ∫ a, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; σ, k] ^ 2 - ρ) ^ 2
      ∂G a ∂Q ≤ D / Fintype.card ι)
    (hT : β ^ 2 * ∫ a, ∫ s, (∑ k ∈ Finset.univ.filter (· ≠ k₀), mag[a; s.1, k] * mag[a; s.2, k] -
      r) ^ 2 ∂(G a).prod (G a) ∂Q ≤ D / Fintype.card ι)
    (h4 : ∀ k ≠ k₀, β ^ 2 * ∫ a, ∫ σ, mag[a; σ, k] ^ 4 ∂G a ∂Q ≤ D / Fintype.card ι ^ 2) :
    |ρ - (Fintype.card κ / Fintype.card ι + β * (ρ - q * r))| ≤
      (7 * 2 ^ 7 * |β| * Real.exp (4 * |β|) * (8 * (D + β ^ 2)) + 1 + D) / Fintype.card ι ∧
    |r - (Fintype.card κ / Fintype.card ι * q + β * (r + q * ρ - 2 * (q * r)))| ≤
      (7 * 3 ^ 7 * |β| * Real.exp (4 * |β|) * (8 * (D + β ^ 2)) +
        2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 * Real.exp (4 * |β|) + 26) * (8 * D + 9 * β ^ 2) +
          1 + 3 * D) / Fintype.card ι := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hN
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hD : 0 ≤ D := by
    have h1 := (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _).trans hR
    simpa only [zero_mul] using (le_div_iff₀ hNr).1 h1
  obtain ⟨t1, t2, t3⟩ := abs_mul_sum_site_products_sub_le hQ hG k₀ i₀ hq hρ hr hR hF hT
  have hpat (k) (hk : k ≠ k₀) :=
    abs_one_pattern_sub_le hQ hG i₀ k (hQk i₀ k hk) (hGk i₀ k hk) (h4 k hk)
  obtain ⟨eρ, er⟩ := noise_means_eq_sum (Q := Q) (G := G) k₀
  have hcard := card_filter_ne_eq k₀
  have hsum (E : κ → ℝ) (C : ℝ) (hC : 0 ≤ C)
      (hE : ∀ k ≠ k₀, |E k| ≤ C / (Fintype.card ι : ℝ) ^ 2) :
      |∑ k ∈ Finset.univ.filter (· ≠ k₀), E k| ≤ C / Fintype.card ι := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk =>
      hE k (Finset.mem_filter.1 hk).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have h1 : (Fintype.card κ : ℝ) - 1 ≤ Fintype.card ι := by
      linarith only [(Nat.cast_le (α := ℝ)).2 hMN]
    calc _ ≤ (Fintype.card ι : ℝ) * (C / (Fintype.card ι : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  have H1 := hsum _ _ (by positivity) fun k hk => (hpat k hk).1
  have H2 := hsum _ _ (by positivity) fun k hk => (hpat k hk).2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, hcard, ← eρ, ← er, hρ, hr, hq] at H1 H2
  simp only [div_eq_mul_inv] at H1 H2 t1 t2 t3 ⊢
  have hx : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  have hq1 : |q| ≤ 1 := hq ▸ abs_integral_integral_overlap_le_one Q G
  exact ⟨abs_noise_sq_sub_le_of_sum hx H1 t1, abs_noise_overlap_sub_le_of_sum hx hq1 H2 t2 t3⟩

end Equations

end SpinGlasses

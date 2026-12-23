/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapFourthMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapSecondMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternNoiseEquations
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricAlgebra

/-!
# The equations for the noise overlaps of the Hopfield model, with error `K / N`

Let `q`, `ρ` and `r` be the means of `R_{1,2}`, of `∑_{k ≠ k₀} m_k²` and of
`∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)`, let `N` be the number of sites and `M` the number of patterns.
Integration by parts in the entries of the patterns (`PatternNoiseEquations.lean`), the symmetry
between the sites and the second moments of the overlaps give
`ρ = M / N + β (ρ - q r)` and `r = (M / N) q + β (r + q ρ - 2 q r)` up to `K / N`. This linear
system for `ρ` and `r` is equivalent to the replica-symmetric equations for these two numbers.

## Main results

* `SpinGlasses.abs_integral_spin_mul_spin_mul_sub_mul_le`: the spins at one site are replaced by
  the overlap.
* `SpinGlasses.abs_noise_overlap_sub_le`: the equations for every `β`, if bounds for the second and
  fourth moments are given.
* `SpinGlasses.exists_const_abs_noise_equations_le`: the equations for `β > 1` and
  `M ≤ m⁴ N / (L β)`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Equations (10.5) and (10.98). The
  book adds one pattern to the system.
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace SpinGlasses

universe u v w

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
  [Fintype κ]

/-- The Gibbs average of a magnetization is invariant under a permutation of the sites. -/
theorem integral_hopfieldMagnetization_rowPerm (β h : ℝ) (η : ι → κ → ℤˣ) (π : Equiv.Perm ι)
    (k : κ) :
    ∫ σ, hopfieldMagnetization (fun i j => η (π i) j) σ k
        ∂hopfieldGibbs[β, fun _ => h, fun i j => η (π i) j] =
      ∫ σ, hopfieldMagnetization η σ k ∂hopfieldGibbs[β, fun _ => h, η] := by
  rw [hopfieldGibbs_rowPerm β (fun _ => h) η π,
    integral_map (measurable_of_finite _).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [hopfieldMagnetization_rowPerm]

/-- **Averages over a random probability measure, finite case.** If `|f - p|²` and `|g - r|²` have
means at most `S`, where `p` and `r` are the means of `f` and `g`, then the mean of `f g` differs
from `p r` by at most `S`. -/
private theorem abs_integral_integral_mul_sub_mul_le {A X : Type*} [MeasurableSpace A] [Finite A]
    [MeasurableSingletonClass A] [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    (Q : Measure A) [IsProbabilityMeasure Q] (ν : A → Measure X) [∀ a, IsProbabilityMeasure (ν a)]
    (f g : A → X → ℝ) {p r S : ℝ} (hp : ∫ a, ∫ x, f a x ∂ν a ∂Q = p)
    (hr : ∫ a, ∫ x, g a x ∂ν a ∂Q = r) (hf : ∫ a, ∫ x, (f a x - p) ^ 2 ∂ν a ∂Q ≤ S)
    (hg : ∫ a, ∫ x, (g a x - r) ^ 2 ∂ν a ∂Q ≤ S) :
    |∫ a, ∫ x, f a x * g a x ∂ν a ∂Q - p * r| ≤ S := by
  have h1 : ∫ a, ∫ x, f a x * g a x ∂ν a ∂Q - p * r =
      ∫ a, ∫ x, (f a x - p) * (g a x - r) ∂ν a ∂Q := by
    have e : ∀ a, ∫ x, (f a x - p) * (g a x - r) ∂ν a = ∫ x, f a x * g a x ∂ν a -
        r * ∫ x, f a x ∂ν a - p * ∫ x, g a x ∂ν a + p * r := fun a => by
      calc _ = ∫ x, (f a x * g a x - r * f a x - p * g a x + p * r) ∂ν a :=
            integral_congr_ae (.of_forall fun x => by ring)
        _ = _ := by
            rw [integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
              integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul,
              integral_const, probReal_univ, one_smul]
    simp only [e]
    rw [integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
      integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hp, hr]
    ring
  have h2 : ∀ a, |∫ x, (f a x - p) * (g a x - r) ∂ν a| ≤
      1 / 2 * ∫ x, (f a x - p) ^ 2 ∂ν a + 1 / 2 * ∫ x, (g a x - r) ^ 2 ∂ν a := fun a => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add .of_finite .of_finite]
    refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun x => ?_)
    simp only [abs_mul, ← sq_abs (f a x - p), ← sq_abs (g a x - r)]
    linarith only [two_mul_le_add_sq |f a x - p| |g a x - r|]
  rw [h1]
  refine abs_integral_le_integral_abs.trans ((integral_mono .of_finite .of_finite h2).trans ?_)
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul]
  linarith only [hf, hg]

/-- Algebra for the equation of `ρ`: the sum over the patterns and its replacement. -/
private theorem abs_noise_sq_sub_le_of_sum {ρ r q T M x β c d : ℝ} (hx : 0 ≤ x)
    (H : |ρ - (M - 1) * x - β * (ρ - T)| ≤ c * x) (ht : |T - q * r| ≤ d * x) :
    |ρ - (M * x + β * (ρ - q * r))| ≤ (c + 1 + |β| * d) * x := by
  have h1 : |β * (T - q * r)| ≤ |β| * (d * x) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  rw [abs_le] at H h1 ⊢
  constructor <;> linarith only [H.1, H.2, h1.1, h1.2, hx]

/-- Algebra for the equation of `r`: the sum over the patterns and its replacements. -/
private theorem abs_noise_overlap_sub_le_of_sum {ρ r q T T' M x β c d : ℝ} (hx : 0 ≤ x)
    (hq : |q| ≤ 1) (H : |r - x * ((M - 1) * q) - β * (r + T - 2 * T')| ≤ c * x)
    (ht : |T - q * ρ| ≤ d * x) (ht' : |T' - q * r| ≤ d * x) :
    |r - (M * x * q + β * (r + q * ρ - 2 * (q * r)))| ≤ (c + 1 + 3 * |β| * d) * x := by
  have h1 : |β * (T - q * ρ)| ≤ |β| * (d * x) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have h2 : |β * (T' - q * r)| ≤ |β| * (d * x) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
  have h3 : |q * x| ≤ x := by
    rw [abs_mul, abs_of_nonneg hx]; exact mul_le_of_le_one_left hx hq
  rw [abs_le] at H h1 h2 h3 ⊢
  constructor <;> linarith only [H.1, H.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The two equations in the form of the replica-symmetric equations. -/
private theorem abs_replicaSymmetric_sub_le_of_noise {ρ r q α β ε : ℝ} (hβ : 0 ≤ β) (hq : |q| ≤ 1)
    (h₁ : |ρ - (α + β * (ρ - q * r))| ≤ ε)
    (h₂ : |r - (α * q + β * (r + q * ρ - 2 * (q * r)))| ≤ ε) :
    |(ρ - r) * (1 - β * (1 - q)) - α * (1 - q)| ≤ 2 * ε ∧
      |r * (1 - β * (1 - q)) ^ 2 - α * q| ≤ (1 + 4 * β) * ε :=
  abs_replicaSymmetric_sub_le hβ hq (by convert h₁ using 2; ring) (by convert h₂ using 2; ring)

/-- The mean overlap of two replicas is at most one in absolute value. -/
theorem abs_hopfieldMeanOverlap_le_one (β : ℝ) (h : ι → ℝ) (ζ : ι × κ → Ω → ℤˣ) :
    |hopfieldMeanOverlap[P, β, h, ζ; (Fintype.card ι : ℝ)]| ≤ 1 := by
  have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, h, fun i j => ζ (i, j) ω] :=
    fun ω => isProbabilityMeasure_tilted .of_finite
  refine abs_integral_le_of_forall_abs_le _ fun ω => abs_integral_le_of_forall_abs_le _ fun x => ?_
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)| ≤ Fintype.card ι :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, abs_unit_intCast])
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans inv_mul_le_one

section Pivot

variable (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}

/-- **Replacing the spins at one site by the overlap.** Let `Y` be a function of the pattern matrix
and of two replicas which is invariant under permutations of the sites, with mean `y`, and let `q`
be the mean overlap. Then `𝔼 ⟨σ¹_{i₀} σ²_{i₀} Y⟩ - q y` is at most
`(𝔼 ⟨(R_{1,2} - q)²⟩ + 𝔼 ⟨(Y - y)²⟩) / 2` in absolute value. -/
theorem abs_integral_spin_mul_spin_mul_sub_mul_le (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) (Y : (ι → κ → ℤˣ) → (ι → ℤˣ) × (ι → ℤˣ) → ℝ)
    (hY : ∀ (π : Equiv.Perm ι) η s,
      Y (fun i j => η (π i) j) (fun i => s.1 (π i), fun i => s.2 (π i)) = Y η s) {y S : ℝ}
    (hy : ∫ ω, ∫ s, Y (fun i j => ζ (i, j) ω) s
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P = y)
    (hR : ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S)
    (hS : ∫ ω, ∫ s, (Y (fun i j => ζ (i, j) ω) s - y) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S) :
    |∫ ω, ∫ s, ((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ) * Y (fun i j => ζ (i, j) ω) s
        ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
          hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P -
      hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] * y| ≤ S := by
  have hprob : ∀ a : ι × κ → ℤˣ, IsProbabilityMeasure
      hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)] := fun a =>
    isProbabilityMeasure_tilted .of_finite
  have hA := aemeasurable_pivot_array k₀ hpiv fun p => (hlaw p).aemeasurable
  have : IsProbabilityMeasure (P.map fun ω p => ζ p ω) :=
    (Measure.isProbabilityMeasure_map_iff hA).2 inferInstance
  have hT : ∀ Φ : (ι × κ → ℤˣ) → ℝ, ∫ ω, Φ (fun p => ζ p ω) ∂P =
      ∫ a, Φ a ∂P.map (fun ω p => ζ p ω) := fun Φ => (integral_map hA .of_discrete).symm
  have hsite := integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hpiv hind hlaw β h
    (fun i η s => ((s.1 i : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ) * Y η s)
    (fun π i η s => by rw [hY]) i₀
  rw [← hsite]
  simp only [← Finset.sum_mul, ← mul_assoc]
  have key := abs_integral_integral_mul_sub_mul_le (P.map fun ω p => ζ p ω)
    (fun a => hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)].prod
      hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)])
    (fun _ s => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((s.1 i : ℤ) : ℝ) * ((s.2 i : ℤ) : ℝ))
    (fun a => Y fun i j => a (i, j)) (hT _).symm ((hT _).symm.trans hy)
    ((hT _).symm.trans_le hR) ((hT _).symm.trans_le hS)
  rw [← hT] at key
  exact key

end Pivot

section OnePattern

variable [DecidableEq ι] [DecidableEq κ] {Q : Measure (ι × κ → ℤˣ)} [IsProbabilityMeasure Q]

/-- The magnetization `n_k(σ)` along the pattern `k` without the site `i₀`. -/
local notation "cavityMag[" a ", " i₀ ", " k "; " σ "]" =>
  hopfieldMagnetization (fun i j => a (i, j)) σ k -
    ((a (i₀, k) : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / Fintype.card ι

omit [DecidableEq ι] [DecidableEq κ] in
/-- Second and fourth moments of the magnetization without one site. -/
private theorem integral_magnetization_sub_entry_pow_le (i₀ : ι) (k : κ) (β : ℝ) (h : ι → ℝ)
    {D : ℝ} (h4 : ∫ a, ∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 4
      ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q ≤ D / Fintype.card ι ^ 2) :
    ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 4 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q ≤
        8 * (D + 1) / Fintype.card ι ^ 2 ∧
      ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 2 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q ≤
        (8 * D + 9) / Fintype.card ι := by
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hN0 : 0 < n := one_pos.trans_le hN1
  have hprob : ∀ a : ι × κ → ℤˣ, IsProbabilityMeasure
      hopfieldGibbs[β, h, fun i j => a (i, j)] := fun a => isProbabilityMeasure_tilted .of_finite
  have hpt4 : ∀ (a : ι × κ → ℤˣ) (σ : ι → ℤˣ), cavityMag[a, i₀, k; σ] ^ 4 ≤
      8 * hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 4 + 8 / n ^ 2 := fun a σ => by
    set m := hopfieldMagnetization (fun i j => a (i, j)) σ k
    set e := ((a (i₀, k) : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / n with he
    have h1 : e ^ 4 ≤ 1 / n ^ 2 := by
      have h2 : e ^ 2 = 1 / n ^ 2 := by
        rw [he, div_pow, mul_pow, Int.units_cast_sq, Int.units_cast_sq, one_mul]
      have h3 : 1 / n ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ hN1
      calc e ^ 4 = 1 / n ^ 2 * (1 / n ^ 2) := by rw [← h2]; ring
        _ ≤ 1 / n ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    have h2 : (m - e) ^ 2 ≤ 2 * (m ^ 2 + e ^ 2) := by linarith only [sq_nonneg (m + e)]
    calc (m - e) ^ 4 = ((m - e) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (m ^ 2 + e ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ ≤ 8 * m ^ 4 + 8 * e ^ 4 := by linarith only [sq_nonneg (m ^ 2 - e ^ 2)]
      _ ≤ _ := by linarith only [h1, (by ring : 8 / n ^ 2 = 8 * (1 / n ^ 2))]
  have H4 : ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 4 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q ≤
      8 * (D + 1) / n ^ 2 := by
    refine (integral_mono .of_finite .of_finite fun a =>
      integral_mono .of_finite .of_finite (hpt4 a)).trans ?_
    simp only [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left h4 (by norm_num)) _).trans_eq (by ring)
  refine ⟨H4, ?_⟩
  have hpt2 : ∀ (a : ι × κ → ℤˣ) (σ : ι → ℤˣ), cavityMag[a, i₀, k; σ] ^ 2 ≤
      n * cavityMag[a, i₀, k; σ] ^ 4 + 1 / n := fun a σ => by
    set e := cavityMag[a, i₀, k; σ]
    have h1 : n * e ^ 4 + 1 / n - e ^ 2 = ((n * e ^ 2 - 1) ^ 2 + n * e ^ 2) / n := by
      field_simp; ring
    have h2 : 0 ≤ ((n * e ^ 2 - 1) ^ 2 + n * e ^ 2) / n := by positivity
    linarith only [h1, h2]
  refine (integral_mono .of_finite .of_finite fun a =>
    integral_mono .of_finite .of_finite (hpt2 a)).trans ?_
  simp only [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  calc _ ≤ n * (8 * (D + 1) / n ^ 2) + 1 / n := by gcongr
    _ = _ := by field_simp; ring

end OnePattern

section Site

variable (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}

/-- **Site symmetry for one pattern.** The mean square of `m_k` and the mean of `⟨m_k⟩²` are
computed at one site `i₀`. -/
private theorem integral_sq_magnetization_eq_site (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) (k : κ) :
    ∫ ω, ∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P =
      ∫ ω, ((ζ (i₀, k) ω : ℤ) : ℝ) * ∫ σ, ((σ i₀ : ℤ) : ℝ) *
        hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
          ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P ∧
    ∫ ω, (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
        ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P =
      ∫ ω, ((ζ (i₀, k) ω : ℤ) : ℝ) *
        ((∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
          ∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
            ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P := by
  constructor
  · have H := integral_integral_hopfieldGibbs_sum_site_eq k₀ hpiv hind hlaw β h
      (fun i η σ => ((σ i : ℤ) : ℝ) * (((η i k : ℤˣ) : ℤ) * hopfieldMagnetization η σ k))
      (fun π i η σ => by rw [hopfieldMagnetization_rowPerm]) i₀
    refine (integral_congr_ae (.of_forall fun ω => integral_congr_ae (.of_forall fun σ =>
      (sq _).trans (hopfieldMagnetization_mul_eq_sum_site (fun i j => ζ (i, j) ω) σ σ k)))).trans
      (H.trans (integral_congr_ae (.of_forall fun ω => ?_)))
    beta_reduce
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  · have H := integral_integral_hopfieldGibbs_prod_sum_site_eq k₀ hpiv hind hlaw β h
      (fun i η s => ((s.1 i : ℤ) : ℝ) * (((η i k : ℤˣ) : ℤ) * hopfieldMagnetization η s.2 k))
      (fun π i η s => by rw [hopfieldMagnetization_rowPerm]) i₀
    have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
      fun ω => isProbabilityMeasure_tilted .of_finite
    calc _ = _ := integral_congr_ae (.of_forall fun ω => by
          beta_reduce
          rw [sq]
          exact (integral_prod_mul (μ := hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω])
            (ν := hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω])
            (fun σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k)
            fun σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k).symm.trans
            (integral_congr_ae (.of_forall fun s =>
              hopfieldMagnetization_mul_eq_sum_site (fun i j => ζ (i, j) ω) s.1 s.2 k)))
      _ = _ := H
      _ = _ := integral_congr_ae (.of_forall fun ω => by
          beta_reduce
          refine (integral_prod_mul (μ := hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω])
            (ν := hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω])
            (fun σ => ((σ i₀ : ℤ) : ℝ)) fun σ => ((ζ (i₀, k) ω : ℤ) : ℝ) *
              hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k).trans ?_
          rw [integral_const_mul]
          ring)

/-- The mean overlap is the mean of `⟨σ_{i₀}⟩²`. -/
private theorem hopfieldMeanOverlap_eq_integral_sq (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) :
    hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] =
      ∫ ω, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P := by
  have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
    fun ω => isProbabilityMeasure_tilted .of_finite
  refine (integral_integral_hopfieldGibbs_overlap_eq k₀ hpiv hind hlaw β h i₀).trans
    (integral_congr_ae (.of_forall fun ω => ?_))
  beta_reduce
  rw [sq]
  exact integral_prod_mul (fun σ : ι → ℤˣ => ((σ i₀ : ℤ) : ℝ))
    fun σ : ι → ℤˣ => ((σ i₀ : ℤ) : ℝ)

/-- **The relations for one pattern.** Under a bound `D / N²` for the fourth moment of `m_k`, the
two relations of `PatternNoiseEquations.lean`, with the left sides computed by site symmetry, hold
with an error of order `1 / N²`. -/
private theorem abs_one_pattern_sub_le (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) {k : κ} (hk : k ≠ k₀) {D : ℝ}
    (h4 : ∫ ω, ∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 4
      ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P ≤ D / Fintype.card ι ^ 2) :
    |∫ ω, ∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P - (Fintype.card ι : ℝ)⁻¹ -
        β * (∫ ω, ∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
            ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P -
          ∫ ω, (∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
            ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P)| ≤
      7 * 2 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1) / Fintype.card ι ^ 2) ∧
    |∫ ω, (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
          ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P - (Fintype.card ι : ℝ)⁻¹ *
          hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] -
        β * (∫ ω, (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
            ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P +
          ∫ ω, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P -
          2 * ∫ ω, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P)| ≤
      7 * 3 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1) / Fintype.card ι ^ 2) +
        2 * |β| * (7 * (3 ^ 7 + 4 ^ 7) * |β| ^ 3 * Real.exp (4 * |β|) + 26 * |β|) *
          (Fintype.card ι : ℝ)⁻¹ * ((8 * D + 9) / Fintype.card ι) := by
  classical
  have hA := aemeasurable_pivot_array k₀ hpiv fun p => (hlaw p).aemeasurable
  have : IsProbabilityMeasure (P.map fun ω p => ζ p ω) :=
    (Measure.isProbabilityMeasure_map_iff hA).2 inferInstance
  have hT : ∀ Φ : (ι × κ → ℤˣ) → ℝ, ∫ ω, Φ (fun p => ζ p ω) ∂P =
      ∫ a, Φ a ∂P.map (fun ω p => ζ p ω) := fun Φ => (integral_map hA .of_discrete).symm
  have hQ : ∀ G : (ι × κ → ℤˣ) → ℝ, ∫ a, ∫ u, G (update a (i₀, k) u)
      ∂uniformOn (Set.univ : Set ℤˣ) ∂P.map (fun ω p => ζ p ω) =
      ∫ a, G a ∂P.map (fun ω p => ζ p ω) := fun G => by
    rw [← hT fun a => ∫ u, G (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ), ← hT G]
    exact integral_integral_update_comp_pivot_array hpiv hind hlaw G i₀ hk
  obtain ⟨n4, n2⟩ := integral_magnetization_sub_entry_pow_le i₀ k β (fun _ => h)
    ((hT _).symm.trans_le h4)
  have H1 := abs_integral_entry_mul_spin_mul_magnetization_sub_le i₀ k hQ β fun _ => h
  have H2 := abs_integral_entry_mul_spin_mul_integral_magnetization_sub_le i₀ k hQ β fun _ => h
  obtain ⟨s1, s2⟩ := integral_sq_magnetization_eq_site k₀ hpiv hind hlaw β h i₀ k
  rw [integral_sub .of_finite .of_finite] at H1
  have hI : ∀ f g s b e : (ι × κ → ℤˣ) → ℝ,
      ∫ a, (f a + g a - 2 * s a * b a * e a) ∂P.map (fun ω p => ζ p ω) =
        ∫ a, f a ∂P.map (fun ω p => ζ p ω) + ∫ a, g a ∂P.map (fun ω p => ζ p ω) -
          2 * ∫ a, s a * b a * e a ∂P.map (fun ω p => ζ p ω) := fun f g s b e => by
    rw [← integral_const_mul, ← integral_add .of_finite .of_finite,
      ← integral_sub .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun a => by ring)
  rw [hI] at H2
  constructor
  · refine le_trans (le_of_eq ?_) (H1.trans (mul_le_mul_of_nonneg_left n4 (by positivity)))
    simp only [← hT]
    rw [← s1]
  · refine le_trans (le_of_eq ?_) (H2.trans (add_le_add
      (mul_le_mul_of_nonneg_left n4 (by positivity))
      (mul_le_mul_of_nonneg_left n2 (by positivity))))
    rw [hopfieldMeanOverlap_eq_integral_sq k₀ hpiv hind hlaw β h i₀]
    simp only [← hT]
    rw [← s2]

omit [MeasurableSpace Ω] in
/-- Two replicas integrate a sum over the patterns of products of functions of one replica. -/
private theorem integral_spin_mul_spin_mul_sum_eq [DecidableEq κ] (β h : ℝ) (i₀ : ι) (ω : Ω)
    (f g : κ → (ι → ℤˣ) → ℝ) :
    ∫ s, ((s.1 i₀ : ℤ) : ℝ) * ((s.2 i₀ : ℤ) : ℝ) *
        ∑ k ∈ Finset.univ.filter (· ≠ k₀), f k s.1 * g k s.2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) =
      ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        (∫ σ, ((σ i₀ : ℤ) : ℝ) * f k σ ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
          ∫ σ, ((σ i₀ : ℤ) : ℝ) * g k σ ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] := by
  have : IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
    isProbabilityMeasure_tilted .of_finite
  simp only [← integral_prod_mul, ← integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun s => ?_)
  beta_reduce
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The sum over the patterns of `𝔼 ⟨σ_{i₀} m_k⟩²` is `q r` up to `S`. -/
private theorem abs_sum_sq_spin_magnetization_sub_le [DecidableEq κ] (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) {S : ℝ}
    (hR : ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S)
    (hT : ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) x.1 k *
            hopfieldMagnetization (fun i j => ζ (i, j) ω) x.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S) :
    |∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ ω, (∫ σ, ((σ i₀ : ℤ) : ℝ) *
          hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
            ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
          hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]| ≤ S := by
  have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
    fun ω => isProbabilityMeasure_tilted .of_finite
  have hint : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P := fun Φ =>
    integrable_comp_pivot_array k₀ hpiv (fun p => (hlaw p).aemeasurable) Φ
  refine le_trans (le_of_eq ?_) (abs_integral_spin_mul_spin_mul_sub_mul_le k₀ hpiv hind hlaw β h
    i₀ (fun η s => ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization η s.1 k * hopfieldMagnetization η s.2 k)
    (fun π η s => by simp only [hopfieldMagnetization_rowPerm]) rfl hR hT)
  rw [← integral_finsetSum _ fun k _ => hint fun a => (∫ σ, ((σ i₀ : ℤ) : ℝ) *
    hopfieldMagnetization (fun i j => a (i, j)) σ k
      ∂hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]) ^ 2]
  congr 2
  refine integral_congr_ae (.of_forall fun ω => ?_)
  refine .trans ?_ (integral_spin_mul_spin_mul_sum_eq k₀ (ζ := ζ) β h i₀ ω (fun k σ =>
      hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k)
    fun k σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k).symm
  exact Finset.sum_congr rfl fun k _ => sq _

/-- The sum over the patterns of `𝔼 ⟨σ_{i₀}⟩ ⟨σ_{i₀} m_k²⟩` is `q ρ` up to `S`. -/
private theorem abs_sum_spin_mul_spin_sq_magnetization_sub_le [DecidableEq κ] (hpiv : ∀ i ω,
    ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) {S : ℝ}
    (hR : ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S)
    (hF : ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2 -
        hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P ≤ S) :
    |∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ ω,
          (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
          hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]| ≤ S := by
  have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
    fun ω => isProbabilityMeasure_tilted .of_finite
  have hint : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P := fun Φ =>
    integrable_comp_pivot_array k₀ hpiv (fun p => (hlaw p).aemeasurable) Φ
  have hsnd : ∀ ω (g : (ι → ℤˣ) → ℝ), ∫ s, g s.2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) =
      ∫ σ, g σ ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] := fun ω g =>
    integral_prod_fun_snd_of_isProbabilityMeasure _ _ g
  refine le_trans (le_of_eq ?_) (abs_integral_spin_mul_spin_mul_sub_mul_le k₀ hpiv hind hlaw β h
    i₀ (fun η s => ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization η s.2 k ^ 2)
    (y := hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀])
    (fun π η s => by simp only [hopfieldMagnetization_rowPerm])
    (integral_congr_ae (.of_forall fun ω => hsnd ω
      (fun σ => ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization (fun i j => ζ (i, j) ω) σ
          k ^ 2)))
    hR (le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω =>
      hsnd ω
        (fun σ => (∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization (fun i j => ζ (i, j)
            ω) σ k ^ 2 -
          hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]) ^ 2)))) hF))
  rw [← integral_finsetSum _ fun k _ => hint fun a =>
    (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]) *
      ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]]
  congr 2
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e := integral_spin_mul_spin_mul_sum_eq k₀ (ζ := ζ) β h i₀ ω (fun _ _ => 1) fun k σ =>
      hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
  simp only [one_mul, mul_one] at e
  exact e.symm

/-- The mean over the first replica of the overlap of the other magnetizations fluctuates less than
the overlap itself. -/
private theorem integral_sq_sum_mean_mul_magnetization_sub_le [DecidableEq κ]
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) {S : ℝ}
    (hT : ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) x.1 k *
            hopfieldMagnetization (fun i j => ζ (i, j) ω) x.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S) :
    ∫ ω, ∫ s, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
          ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            hopfieldMagnetization (fun i j => ζ (i, j) ω) s.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S := by
  have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
    fun ω => isProbabilityMeasure_tilted .of_finite
  have hint : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P := fun Φ =>
    integrable_comp_pivot_array k₀ hpiv (fun p => (hlaw p).aemeasurable) Φ
  have hsnd : ∀ ω (g : (ι → ℤˣ) → ℝ), ∫ s, g s.2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) =
      ∫ σ, g σ ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] := fun ω g =>
    integral_prod_fun_snd_of_isProbabilityMeasure _ _ g
  refine le_trans (integral_mono (hint fun a => ∫ s, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
      (∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ∂hopfieldGibbs[β, fun _ => h,
          fun i j => a (i, j)]) * hopfieldMagnetization (fun i j => a (i, j)) s.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2 ∂(hopfieldGibbs[β, fun _ => h,
            fun i j => a (i, j)].prod hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]))
    (hint fun a => ∫ s, (∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization (fun i j => a
        (i, j)) s.1 k * hopfieldMagnetization (fun i j => a (i, j)) s.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2 ∂(hopfieldGibbs[β, fun _ => h,
            fun i j => a (i, j)].prod hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]))
    fun ω => ?_) hT
  beta_reduce
  refine (hsnd ω fun τ =>
    (∑ k ∈ Finset.univ.filter (· ≠ k₀), (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
        ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) * hopfieldMagnetization
        (fun i j => ζ (i, j) ω) τ k -
      hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2).trans_le ?_
  rw [integral_prod_symm _ .of_finite]
  refine integral_mono .of_finite .of_finite fun τ => ?_
  beta_reduce
  refine le_trans (le_of_eq ?_) (pow_integral_le_integral_pow_of_even even_two
    (P := hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω])
    (f := fun σ => ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization (fun i j => ζ (i, j)
        ω) σ k * hopfieldMagnetization (fun i j => ζ (i, j) ω) τ k -
      hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) .of_finite)
  rw [integral_sub .of_finite .of_finite, integral_finsetSum _ fun _ _ => .of_finite,
    integral_const, probReal_univ, one_smul]
  simp only [integral_mul_const]

/-- The sum over the patterns of `𝔼 ⟨σ_{i₀}⟩ ⟨m_k⟩ ⟨σ_{i₀} m_k⟩` is `q r` up to `S`. -/
private theorem abs_sum_spin_mul_magnetization_mul_sub_le [DecidableEq κ] (hpiv : ∀ i ω, ζ (i, k₀) ω
    = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) {S : ℝ}
    (hR : ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S)
    (hT : ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) x.1 k *
            hopfieldMagnetization (fun i j => ζ (i, j) ω) x.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S) :
    |∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ ω,
          (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
          hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]| ≤ S := by
  have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
    fun ω => isProbabilityMeasure_tilted .of_finite
  have hint : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P := fun Φ =>
    integrable_comp_pivot_array k₀ hpiv (fun p => (hlaw p).aemeasurable) Φ
  have hprod : ∀ ω (f g : (ι → ℤˣ) → ℝ), ∫ s, f s.1 * g s.2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) =
      (∫ σ, f σ ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
        ∫ σ, g σ ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] := fun ω f g =>
    integral_prod_mul f g
  have hsnd : ∀ ω (g : (ι → ℤˣ) → ℝ), ∫ s, g s.2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) =
      ∫ σ, g σ ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] := fun ω g =>
    integral_prod_fun_snd_of_isProbabilityMeasure _ _ g
  refine le_trans (le_of_eq ?_) (abs_integral_spin_mul_spin_mul_sub_mul_le k₀ hpiv hind hlaw β h
    i₀ (fun η s => ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      (∫ σ, hopfieldMagnetization η σ k ∂hopfieldGibbs[β, fun _ => h, η]) *
        hopfieldMagnetization η s.2 k)
    (y := hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀])
    (fun π η s => by
      simp only [hopfieldMagnetization_rowPerm, integral_hopfieldMagnetization_rowPerm]) ?_ hR ?_)
  · rw [← integral_finsetSum _ fun k _ => hint fun a =>
      (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]) *
        (∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ∂hopfieldGibbs[β, fun _ => h,
            fun i j => a (i, j)]) *
        ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k ∂hopfieldGibbs[β,
            fun _ => h, fun i j => a (i, j)]]
    congr 2
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have e := integral_spin_mul_spin_mul_sum_eq k₀ (ζ := ζ) β h i₀ ω (fun k _ => ∫ σ,
        hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
        ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω])
      fun k σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
    simp only [integral_mul_const] at e
    exact e.symm
  · refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [integral_finsetSum _ fun _ _ => .of_finite, integral_finsetSum _ fun _ _ => .of_finite]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hprod ω (fun σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k)
      fun σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k, integral_const_mul]
    exact congrArg _ (hsnd ω
      fun σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k)
  · exact integral_sq_sum_mean_mul_magnetization_sub_le k₀ hpiv hlaw β h hT

/-- **Sums over the patterns of products of averages at one site.** With the second moments of the
overlaps bounded by `S`, the three sums that occur in the relations for one pattern are `q r`,
`q ρ` and `q r` up to `S`. -/
private theorem abs_sum_site_products_sub_le [DecidableEq κ] (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (i₀ : ι) {S : ℝ}
    (hR : ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S)
    (hF : ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2 -
        hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P ≤ S)
    (hT : ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) x.1 k *
            hopfieldMagnetization (fun i j => ζ (i, j) ω) x.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ S) :
    |∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ ω, (∫ σ, ((σ i₀ : ℤ) : ℝ) *
          hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
            ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
          hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]| ≤ S ∧
    |∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ ω,
          (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
          hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]| ≤ S ∧
    |∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ ω,
          (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            (∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
              ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
          hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]| ≤ S :=
  ⟨abs_sum_sq_spin_magnetization_sub_le k₀ hpiv hind hlaw β h i₀ hR hT,
    abs_sum_spin_mul_spin_sq_magnetization_sub_le k₀ hpiv hind hlaw β h i₀ hR hF,
    abs_sum_spin_mul_magnetization_mul_sub_le k₀ hpiv hind hlaw β h i₀ hR hT⟩

omit [Fintype ι] in
private theorem card_filter_ne_eq [DecidableEq κ] :
    ((Finset.univ.filter (· ≠ k₀)).card : ℝ) = Fintype.card κ - 1 := by
  rw [Finset.filter_ne' Finset.univ k₀, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨k₀⟩), Nat.cast_one]

/-- **The equations for the noise overlaps, general form.** Let the second moments of the overlaps
around their means be at most `D / N`, let the fourth moments of the magnetizations `m_k`,
`k ≠ k₀`, be at most `D / N²`, and let `M ≤ N`. Then, with a constant that depends only on `β` and
`D`, the means `ρ` of `∑_{k ≠ k₀} m_k²`, `r` of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` and `q` of `R_{1,2}`
satisfy `ρ = M / N + β (ρ - q r)` and `r = (M / N) q + β (r + q ρ - 2 q r)` up to `K / N`. -/
theorem abs_noise_overlap_sub_le [DecidableEq κ] (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β h : ℝ) (hN : 0 < Fintype.card ι) (hMN : Fintype.card κ ≤ Fintype.card ι) {D : ℝ}
    (hD : 0 ≤ D)
    (hR : ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ D / Fintype.card ι)
    (hF : ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2 -
        hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P ≤ D / Fintype.card ι)
    (hT : ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i j => ζ (i, j) ω) x.1 k *
            hopfieldMagnetization (fun i j => ζ (i, j) ω) x.2 k -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
      ∂(hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω].prod
        hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ∂P ≤ D / Fintype.card ι)
    (h4 : ∀ k ≠ k₀, ∫ ω, ∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 4
      ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P ≤ D / Fintype.card ι ^ 2) :
    |hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] - (Fintype.card κ / Fintype.card ι +
        β * (hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
          hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
            hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]))| ≤
      (7 * 2 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1)) + 1 + |β| * D) /
        Fintype.card ι ∧
    |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] - (Fintype.card κ / Fintype.card ι *
          hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] +
        β * (hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] +
          hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
            hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
          2 * (hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] *
            hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀])))| ≤
      (7 * 3 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1)) +
        2 * |β| * (7 * (3 ^ 7 + 4 ^ 7) * |β| ^ 3 * Real.exp (4 * |β|) + 26 * |β|) * (8 * D + 9) +
          1 + 3 * |β| * D) / Fintype.card ι := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hN
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hprob : ∀ ω, IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] :=
    fun ω => isProbabilityMeasure_tilted .of_finite
  have hint : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P := fun Φ =>
    integrable_comp_pivot_array k₀ hpiv (fun p => (hlaw p).aemeasurable) Φ
  obtain ⟨t1, t2, t3⟩ := abs_sum_site_products_sub_le k₀ hpiv hind hlaw β h i₀ hR hF hT
  have hpat := fun k (hk : k ≠ k₀) => abs_one_pattern_sub_le k₀ hpiv hind hlaw β h i₀ hk (h4 k hk)
  have hρ : hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] = ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      ∫ ω, ∫ σ, hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω] ∂P := by
    simp only [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    exact integral_finsetSum _ fun k _ => hint fun a =>
      ∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]
  have hr : hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] =
      ∑ k ∈ Finset.univ.filter (· ≠ k₀), ∫ ω, (∫ σ,
        hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k
          ∂hopfieldGibbs[β, fun _ => h, fun i j => ζ (i, j) ω]) ^ 2 ∂P := by
    rw [← integral_finsetSum _ fun k _ => hint fun a =>
      (∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k
        ∂hopfieldGibbs[β, fun _ => h, fun i j => a (i, j)]) ^ 2]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [integral_finsetSum _ fun _ _ => .of_finite]
    exact Finset.sum_congr rfl fun k _ => (integral_prod_mul
      (fun σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k)
      fun σ => hopfieldMagnetization (fun i j => ζ (i, j) ω) σ k).trans (sq _).symm
  have hcard := card_filter_ne_eq k₀
  have hsum : ∀ (E : κ → ℝ) (C : ℝ), 0 ≤ C →
      (∀ k ≠ k₀, |E k| ≤ C / (Fintype.card ι : ℝ) ^ 2) →
      |∑ k ∈ Finset.univ.filter (· ≠ k₀), E k| ≤ C / Fintype.card ι := fun E C hC hE => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk =>
      hE k (Finset.mem_filter.1 hk).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have h1 : (Fintype.card κ : ℝ) - 1 ≤ Fintype.card ι := by
      linarith only [(Nat.cast_le (α := ℝ)).2 hMN]
    calc _ ≤ (Fintype.card ι : ℝ) * (C / (Fintype.card ι : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  have H1 := hsum _ (7 * 2 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1))) (by positivity)
    fun k hk => (hpat k hk).1.trans_eq (by ring)
  have H2 := hsum _ (7 * 3 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1)) +
        2 * |β| * (7 * (3 ^ 7 + 4 ^ 7) * |β| ^ 3 * Real.exp (4 * |β|) + 26 * |β|) * (8 * D + 9))
    (by positivity) fun k hk => (hpat k hk).2.trans_eq (by field_simp)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, hcard, ← hρ, ← hr] at H1 H2
  simp only [div_eq_mul_inv] at H1 H2 t1 t2 t3 ⊢
  have hx : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  exact ⟨abs_noise_sq_sub_le_of_sum hx H1 t1, abs_noise_overlap_sub_le_of_sum hx
      (abs_hopfieldMeanOverlap_le_one _ _ _) H2 t2 t3⟩

end Site

/-- **The equations for the noise overlaps, with error `K / N`.** There is `L ≥ 1` such that for
`β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following
property. Let the pattern `k₀` be identically one and the other entries of the `M` patterns
independent uniform signs, let `N ≥ 1` be the number of sites and `M ≤ m⁴ N / (L β)`. With the means
`q` of the overlap `R_{1,2}`, `ρ` of `∑_{k ≠ k₀} m_k²` and `r` of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)`,
`(ρ - r) (1 - β (1 - q)) = (M / N) (1 - q)` and `r (1 - β (1 - q))² = (M / N) q` hold up to `K / N`.
-/
theorem exists_const_abs_noise_equations_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      |(hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
            hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) *
          (1 - β * (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)])) -
          Fintype.card κ / Fintype.card ι *
            (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)])| ≤
        K / Fintype.card ι ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] *
          (1 - β * (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)])) ^ 2 -
          Fintype.card κ / Fintype.card ι *
            hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]| ≤
        K / Fintype.card ι := by
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_hopfieldGibbs_overlap_fluctuation_le.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_hopfieldGibbs_magnetization_pow_four_le.{u, v, w}
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ hβ hh hm hroot
  set D := max K₁ K₂
  have hD : 0 < D := hK₁.trans_le (le_max_left _ _)
  have hβ0 : 0 < β := one_pos.trans hβ
  set E₁ := 7 * 2 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1)) + 1 + |β| * D with hE₁
  set E₂ := 7 * 3 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) * (8 * (D + 1)) +
    2 * |β| * (7 * (3 ^ 7 + 4 ^ 7) * |β| ^ 3 * Real.exp (4 * |β|) + 26 * |β|) * (8 * D + 9) +
      1 + 3 * |β| * D with hE₂
  have hE₁0 : 0 < E₁ := by positivity
  have hE₂0 : 0 < E₂ := by positivity
  set E := E₁ + E₂
  refine ⟨2 * ((1 + 4 * β) * E), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hM
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hL : ∀ L : ℝ, 1 ≤ L → L ≤ max L₁ L₂ →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι := fun L hL hle =>
    hM.trans (by gcongr)
  have hMN : Fintype.card κ ≤ Fintype.card ι := by
    have h1 : m ^ 4 / (L₁ * β) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (pow_le_one₀ hm.le hm1.le).trans (one_le_mul_of_one_le_of_one_le hL₁ hβ.le)
    exact_mod_cast (hL L₁ hL₁ (le_max_left _ _)).trans (mul_le_of_le_one_left hNr.le h1)
  obtain ⟨-, hF, hT, hR⟩ := H₁ k₀ hpiv hind hlaw hN (hL L₁ hL₁ (le_max_left _ _))
  obtain ⟨-, h4⟩ := H₂ k₀ hpiv hind hlaw hN (hL L₂ hL₂ (le_max_right _ _))
  have hle1 : K₁ / (Fintype.card ι : ℝ) ≤ D / Fintype.card ι := by gcongr; exact le_max_left _ _
  have hle2 : K₂ / (Fintype.card ι : ℝ) ^ 2 ≤ D / Fintype.card ι ^ 2 := by
    gcongr; exact le_max_right _ _
  obtain ⟨e1, e2⟩ := abs_noise_overlap_sub_le k₀ hpiv hind hlaw β h hN hMN hD.le (hR.trans hle1)
    (hF.trans hle1) (hT.trans hle1) fun k hk => (h4 k hk).trans hle2
  obtain ⟨f1, f2⟩ := abs_replicaSymmetric_sub_le_of_noise (ε := E / Fintype.card ι) hβ0.le
    (abs_hopfieldMeanOverlap_le_one _ _ _)
    (e1.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hE₂0.le) hNr.le))
    (e2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hE₁0.le) hNr.le))
  have hE0 : 0 < E / (Fintype.card ι : ℝ) := by positivity
  have he : 2 * ((1 + 4 * β) * E) / (Fintype.card ι : ℝ) =
    2 * ((1 + 4 * β) * (E / Fintype.card ι)) := by ring
  rw [he]
  constructor
  · refine f1.trans ?_
    nlinarith only [mul_pos hβ0 hE0]
  · refine f2.trans ?_
    nlinarith only [mul_pos hβ0 hE0, hE0]

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SpinOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MaxMagnetization
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Perturbation
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment

/-!
# Cavity overlaps under the Gibbs measure (Talagrand, Section 4.6)

Talagrand, *Spin Glasses*, Section 4.6, the estimates after Corollary 4.6.6 that turn the error
terms of the cavity method into `K N^{-1/4}`. The sites are `Option ι` with the cavity site `none`
and `N = card ι + 1`. The cavity overlaps (4.172) are `n_k(σ) = N⁻¹ ∑_{i ∈ ι} η_{i,k} σ_i`, the
magnetization of the old sites only, and differ from the magnetization `m_k(σ)` by `1/N`.

* `abs_cavity_sub_hopfieldMagnetization_apply`: `|n_k − m_k| = 1/N`.
* `exists_const_integral_cavityOverlap_sub_le`: with `ν = E ⟨·⟩` and `μ, ρ, r` the means of
  Proposition 4.6.1, `ν|∑_{k ≠ k₀} n_k² − ρ|`, `ν|∑_{k ≠ k₀} n_k(σ¹) n_k(σ²) − r|`,
  `ν|n_{k₀} − μ|` and `ν(∑_{k ≠ k₀} n_k⁴)` are at most `K N^{-1/4}`, and `0 ≤ r ≤ ρ ≤ K`,
  `|μ| ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

variable {ι κ : Type*} [Fintype ι]

/-- **The cavity overlap differs from the magnetization by `1/N`** (Talagrand, (4.172)). For sites
`Option ι` and `N = card ι + 1`, `n_k(σ) = N⁻¹ ∑_{i ∈ ι} η_{some i, k} σ_{some i}` satisfies
`|n_k(σ) − m_k(σ)| = 1/N`: the two differ by the contribution `N⁻¹ η_{none, k} σ_none` of the
cavity site. -/
theorem abs_cavity_sub_hopfieldMagnetization_apply (η : Option ι → κ → ℤˣ) (σ : Option ι → ℤˣ)
    (k : κ) :
    |(Fintype.card ι + 1 : ℝ)⁻¹ * ∑ i, ((η (some i) k : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ) -
      hopfieldMagnetization η σ k| = (Fintype.card ι + 1 : ℝ)⁻¹ := by
  rw [hopfieldMagnetization_apply, Fintype.card_option, Fintype.sum_option]
  push_cast
  rw [show ∀ a b c : ℝ, a * b - a * (c + b) = -(a * c) from fun a b c => by ring, abs_neg,
    abs_mul, abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one, mul_one,
    abs_of_pos (by positivity)]

/-- If two vectors change by at most `e⁴ = 1 / N` in each of at most `N` coordinates, then their
inner product changes by at most `(T + 2) e²`, where `T` bounds the squared lengths. -/
private theorem abs_sum_mul_sub_sum_mul_le {s : Finset κ} {x x' y y' : κ → ℝ} {e N T : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hN : N * e ^ 4 = 1) (hs : (s.card : ℝ) ≤ N)
    (hx : ∀ k, |x k - y k| ≤ e ^ 4)
    (hx' : ∀ k, |x' k - y' k| ≤ e ^ 4) (hy : ∑ k ∈ s, y k ^ 2 ≤ T) (hy' : ∑ k ∈ s, y' k ^ 2 ≤ T) :
    |∑ k ∈ s, x k * x' k - ∑ k ∈ s, y k * y' k| ≤ (T + 2) * e ^ 2 := by
  have h := norm_sum_mul_sub_sum_mul_le_sum_sq s (ε := e ^ 2) (by positivity)
    (fun k => (Real.norm_eq_abs _).trans_le (hx k)) (fun k => (Real.norm_eq_abs _).trans_le (hx' k))
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib] at h
  have h1 : (e ^ 4) ^ 2 / e ^ 2 + (e ^ 4) ^ 2 = e ^ 6 + e ^ 8 := by field_simp
  have h2 : N * (e ^ 6 + e ^ 8) = e ^ 2 + e ^ 4 := by linear_combination (e ^ 2 + e ^ 4) * hN
  have h3 : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ _ := h
    _ ≤ e ^ 2 / 2 * (T + T) + N * ((e ^ 4) ^ 2 / e ^ 2 + (e ^ 4) ^ 2) := by gcongr
    _ ≤ (T + 2) * e ^ 2 := by rw [h1, h2]; linarith

/-- If a vector changes by at most `e⁴ = 1 / N` in each of at most `N` coordinates, then the sum of
the fourth powers is bounded by the squared length and the sum of the sixth powers. -/
private theorem sum_pow_four_le_mul_add_mul_sum {s : Finset κ} {x y : κ → ℝ} {e N T : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hN : N * e ^ 4 = 1) (hs : (s.card : ℝ) ≤ N)
    (hx : ∀ k, |x k - y k| ≤ e ^ 4) (hy : ∑ k ∈ s, y k ^ 2 ≤ T) :
    ∑ k ∈ s, x k ^ 4 ≤ e * (T + 17) + 16 / e * ∑ k ∈ s, y k ^ 6 := by
  have h5 : e ^ 5 ≤ e := pow_le_of_le_one he.le he1 (by norm_num)
  have h19 : e ^ 19 ≤ e := pow_le_of_le_one he.le he1 (by norm_num)
  have h1 : e * (e ^ 4) ^ 2 + 16 / e * (e ^ 4) ^ 6 = e ^ 9 + 16 * e ^ 23 := by field_simp
  have h2 : N * (e ^ 9 + 16 * e ^ 23) = e ^ 5 + 16 * e ^ 19 := by
    linear_combination (e ^ 5 + 16 * e ^ 19) * hN
  calc _ ≤ _ := sum_pow_four_le_of_abs_sub_le s he hx
    _ ≤ e * T + 16 / e * ∑ k ∈ s, y k ^ 6 + N * (e * (e ^ 4) ^ 2 + 16 / e * (e ^ 4) ^ 6) := by
        gcongr
    _ ≤ e * (T + 17) + 16 / e * ∑ k ∈ s, y k ^ 6 := by
        rw [h1, h2]
        linarith

/-- A pointwise bound `f ≤ a (T + b) + c ∑ k, g k` is integrated over a finite space and over the
disorder, where `T` depends on the disorder only. -/
private theorem integral_integral_le_mul_add_mul_sum {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → Measure S} [∀ ω, IsProbabilityMeasure (G ω)] {s : Finset κ}
    {f : Ω → S → ℝ} {g : Ω → S → κ → ℝ} {T : Ω → ℝ} {a b c : ℝ} (hT : Integrable T P)
    (hg : ∀ k, Integrable (fun ω => ∫ σ, g ω σ k ∂G ω) P) (hf : ∀ ω σ, 0 ≤ f ω σ)
    (h : ∀ ω σ, f ω σ ≤ a * (T ω + b) + c * ∑ k ∈ s, g ω σ k) :
    ∫ ω, ∫ σ, f ω σ ∂G ω ∂P ≤ a * (∫ ω, T ω ∂P + b) + c * ∑ k ∈ s, ∫ ω, ∫ σ, g ω σ k ∂G ω ∂P := by
  have hin (ω : Ω) : ∫ σ, f ω σ ∂G ω ≤ a * (T ω + b) + c * ∑ k ∈ s, ∫ σ, g ω σ k ∂G ω := by
    refine (integral_mono .of_finite .of_finite (h ω)).trans_eq ?_
    rw [integral_add (integrable_const _) .of_finite, integral_const, integral_const_mul,
      integral_finsetSum _ fun _ _ => .of_finite]
    simp
  have hA : Integrable (fun ω => a * (T ω + b)) P := (hT.add (integrable_const _)).const_mul _
  have hS : Integrable (fun ω => c * ∑ k ∈ s, ∫ σ, g ω σ k ∂G ω) P :=
    (integrable_finsetSum s fun k _ => hg k).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg (hf ω)) (hA.add hS)
    (ae_of_all _ hin)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hA hS, integral_const_mul, integral_const_mul,
    integral_add hT (integrable_const _), integral_const, integral_finsetSum _ fun k _ => hg k]
  simp

/-- **The cavity overlaps concentrate at rate `N^{-1/4}`** (Talagrand, Section 4.6, after
Corollary 4.6.6). With `L` from Proposition 4.6.1, for `β > 1`, `h > 0` and the positive root
`m = tanh (β m + h)` there is `K` such that the following holds. For sites `Option ι`,
`N = card ι + 1`, the pivot pattern array on `Option ι × κ` and `M ≤ m⁴ N / (L β)`, write
`ν(f) = E ⟨f⟩` for the Gibbs measure on `Option ι`, `m_j(σ)` for the magnetization,
`n_k(σ) = N⁻¹ ∑_{i ∈ ι} η_{some i, k} σ_{some i}` for the cavity overlaps (4.172),
`s = {k ≠ k₀}`, and `μ = ν(m_{k₀})`, `ρ = ν(∑_{j ∈ s} m_j²)`, `r = ν(∑_{j ∈ s} m_j(σ¹) m_j(σ²))`
for the means of Proposition 4.6.1. Then `ν|∑_{k ∈ s} n_k² − ρ|`,
`ν|∑_{k ∈ s} n_k(σ¹) n_k(σ²) − r|`, `ν|n_{k₀} − μ|` and `ν(∑_{k ∈ s} n_k⁴)` are at most
`K N^{-1/4}`, and `0 ≤ r ≤ ρ ≤ K`, `|μ| ≤ 1`. -/
theorem exists_const_integral_cavityOverlap_sub_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : Option ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : Option ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * (Fintype.card ι + 1) →
      ∫ ω, ∫ σ, |∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldCavityOverlap[ι; ζ, ω; σ, k] ^ 2 -
            hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]|
          ∂hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      ∫ ω, ∫ x, |∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldCavityOverlap[ι; ζ, ω; x.1, k] * hopfieldCavityOverlap[ι; ζ, ω; x.2, k] -
            hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]|
          ∂(hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω]).prod
            hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      ∫ ω, ∫ σ, |hopfieldCavityOverlap[ι; ζ, ω; σ, k₀] -
            hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀]|
          ∂hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldCavityOverlap[ι; ζ, ω; σ, k] ^ 4
          ∂hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      0 ≤ hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] ∧
      hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] ≤
        hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] ∧
      hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] ≤ K ∧
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀]| ≤ 1 := by
  obtain ⟨L, hL, hprop⟩ := exists_const_integral_spinGibbs_overlap_sub_pow_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₀, hK₀, hK⟩ := hprop hβ hh hm hroot
  set c : ℝ := √√K₀ with hc
  set B : ℝ := √(3 * K₀) ^ 3 + 4 with hB
  have hc0 : 0 < c := Real.sqrt_pos.2 (Real.sqrt_pos.2 hK₀)
  have hB0 : 0 ≤ B := by positivity
  refine ⟨50 + c + 16 * B, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hload
  let N : ℝ := Fintype.card ι + 1
  let G : Ω → Measure (Option ι → ℤˣ) := fun ω => Measure.count.tilted fun σ =>
    -hopfieldHamiltonian β (fun _ => h) (fun i l => ζ (i, l) ω) σ
  let mag : Ω → (Option ι → ℤˣ) → EuclideanSpace ℝ κ := fun ω =>
    hopfieldMagnetization fun i l => ζ (i, l) ω
  let n : Ω → (Option ι → ℤˣ) → κ → ℝ := fun ω σ k =>
    N⁻¹ * ∑ i : ι, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
  let s : Finset κ := Finset.univ.filter (· ≠ k₀)
  let μ := ∫ ω, ∫ σ, mag ω σ k₀ ∂G ω ∂P
  let ρ := ∫ ω, ∫ σ, ∑ j ∈ s, mag ω σ j ^ 2 ∂G ω ∂P
  let r := ∫ ω, ∫ x, ∑ j ∈ s, mag ω x.1 j * mag ω x.2 j ∂(G ω).prod (G ω) ∂P
  -- the size `N` and `e = N^{-1/4}`
  have hN' : ((Fintype.card (Option ι) : ℕ) : ℝ) = N := by
    simp only [N, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  have hN1 : 1 ≤ N := by simp only [N]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  have hpos : 0 < Fintype.card (Option ι) := Fintype.card_pos
  set e : ℝ := N ^ (-(1 / 4 : ℝ)) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hN0 _
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have he4 : e ^ 4 = N⁻¹ := by
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
    exact Real.rpow_neg_one N
  have hNe : N * e ^ 4 = 1 := by rw [he4, mul_inv_cancel₀ hN0.ne']
  have he42 : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one he0.le he1 (by norm_num)
  have he21 : e ^ 2 ≤ e := by nlinarith
  -- the moment bounds of Proposition 4.6.1 are `√(K₀ k / N)^k = (√(k K₀) e²)^k`
  have hsqrt : ∀ k : ℕ, √(K₀ * (k : ℝ) / (Fintype.card (Option ι) : ℝ)) =
      √(k * K₀) * e ^ 2 := fun k => by
    rw [hN', div_eq_mul_inv, ← he4, mul_comm K₀, show e ^ 4 = (e ^ 2) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsq1 : √(K₀ * ((1 : ℕ) : ℝ) / (Fintype.card (Option ι) : ℝ)) ^ 1 = (c * e) ^ 2 := by
    rw [hsqrt, pow_one, mul_pow, hc, Real.sq_sqrt (Real.sqrt_nonneg _), Nat.cast_one, one_mul]
  -- the load gives `M ≤ N`
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hload' : (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card (Option ι) := by
    rw [hN']; exact hload
  have hMN : (Fintype.card κ : ℝ) ≤ N :=
    le_of_hopfield_load hL hβ.le hm.le hm1.le hN0.le hload
  have hM : Fintype.card κ ≤ Fintype.card (Option ι) := by exact_mod_cast hN' ▸ hMN
  have hcs : (s.card : ℝ) ≤ N :=
    (Nat.cast_le.2 (Finset.card_le_univ s)).trans hMN
  have hmeas : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P :=
    fun q => (hlaw q).aemeasurable
  have hI : ∀ Φ : (Option ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    fun Φ => integrable_comp_pivot_array k₀ hpiv hmeas Φ
  have hIG : ∀ F : (Option ι × κ → ℤˣ) → (Option ι → ℤˣ) → ℝ,
      Integrable (fun ω => ∫ σ, F (fun p => ζ p ω) σ ∂G ω) P := fun F =>
    hI fun a => ∫ σ, F a σ ∂(Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun i l => a (i, l)) σ)
  -- the largest squared magnetization `T` and (4.149)
  let T : Ω → ℝ := fun ω => ⨆ σ, ‖mag ω σ‖ ^ 2
  have hT : ∀ ω σ, ∑ j ∈ s, mag ω σ j ^ 2 ≤ T ω := fun ω σ => by
    calc ∑ j ∈ s, mag ω σ j ^ 2 ≤ ∑ j, mag ω σ j ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ‖mag ω σ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ ≤ T ω := le_ciSup (f := fun σ => ‖mag ω σ‖ ^ 2) (Finite.bddAbove_range _) σ
  have hTi : Integrable T P :=
    hI fun a => ⨆ σ, ‖hopfieldMagnetization (fun i l => a (i, l)) σ‖ ^ 2
  have hET : ∫ ω, T ω ∂P ≤ 32 := by
    have h := (integral_iSup_norm_sq_hopfieldMagnetization_pow_le_of_card_le k₀ hpos hpiv hind
      hlaw hM 1).2 (Nat.one_le_iff_ne_zero.2 hpos.ne')
    simp only [pow_one] at h
    exact h
  -- Proposition 4.6.1 at `k = 1`
  have hP1 := hK k₀ hpiv hind hlaw hpos hload' 1 le_rfl (Nat.one_le_iff_ne_zero.2 hpos.ne')
  obtain ⟨hρ1, hμ1, hr1, -⟩ := hP1
  rw [hsq1] at hρ1 hr1
  have hμ1' := hμ1 k₀
  rw [hsq1] at hμ1'
  -- cavity overlaps against magnetization
  have hd : ∀ ω σ k, |n ω σ k - mag ω σ k| ≤ e ^ 4 := fun ω σ k => by
    rw [he4]
    exact (abs_cavity_sub_hopfieldMagnetization_apply (fun i l => ζ (i, l) ω) σ k).le
  have happrox : ∀ ω x y, |∑ k ∈ s, n ω x k * n ω y k - ∑ k ∈ s, mag ω x k * mag ω y k| ≤
      (T ω + 2) * e ^ 2 := fun ω x y =>
    abs_sum_mul_sub_sum_mul_le he0 he1 hNe hcs (hd ω x) (hd ω y) (hT ω x) (hT ω y)
  have hEb : ∫ ω, (T ω + 2) * e ^ 2 ∂P ≤ 34 * e ^ 2 := by
    rw [integral_mul_const, integral_add hTi (integrable_const _), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have := mul_le_mul_of_nonneg_right (add_le_add_right hET 2) (sq_nonneg e)
    linarith
  have hbi : Integrable (fun ω => (T ω + 2) * e ^ 2) P :=
    (hTi.add (integrable_const _)).mul_const _
  have hce : 34 * e ^ 2 + c * e ≤ (50 + c + 16 * B) * e := by
    have := mul_nonneg hB0 he0.le
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i)
    have key := integral_integral_norm_le_of_norm_sub_le_of_sq_le (P := P) (μ := G)
      (f := fun ω σ => ∑ k ∈ s, n ω σ k ^ 2 - ρ) (g := fun ω σ => ∑ j ∈ s, mag ω σ j ^ 2 - ρ)
      (b := fun ω => (T ω + 2) * e ^ 2) (ε := c * e) (mul_pos hc0 he0)
      (fun ω σ => by
        rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]
        simpa only [← sq] using happrox ω σ σ)
      (fun ω => Integrable.of_finite)
      (hIG fun a σ => ‖∑ j ∈ s, hopfieldMagnetization (fun i l => a (i, l)) σ j ^ 2 - ρ‖ ^ 2)
      hbi (by simpa only [Real.norm_eq_abs, sq_abs, mul_one] using hρ1)
    simp only [Real.norm_eq_abs] at key
    exact key.trans (by linarith)
  · -- (ii)
    have key := integral_integral_norm_le_of_norm_sub_le_of_sq_le (P := P)
      (μ := fun ω => (G ω).prod (G ω))
      (f := fun ω x => ∑ k ∈ s, n ω x.1 k * n ω x.2 k - r)
      (g := fun ω x => ∑ j ∈ s, mag ω x.1 j * mag ω x.2 j - r)
      (b := fun ω => (T ω + 2) * e ^ 2) (ε := c * e) (mul_pos hc0 he0)
      (fun ω x => by
        rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]
        exact happrox ω x.1 x.2)
      (fun ω => Integrable.of_finite)
      (hI fun a => ∫ x, ‖∑ j ∈ s, hopfieldMagnetization (fun i l => a (i, l)) x.1 j *
          hopfieldMagnetization (fun i l => a (i, l)) x.2 j - r‖ ^ 2
        ∂((Measure.count.tilted fun σ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i l => a (i, l)) σ).prod
          (Measure.count.tilted fun σ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i l => a (i, l)) σ)))
      hbi (by simpa only [Real.norm_eq_abs, sq_abs, mul_one] using hr1)
    simp only [Real.norm_eq_abs] at key
    exact key.trans (by linarith)
  · -- (iii)
    have key := integral_integral_norm_le_of_norm_sub_le_of_sq_le (P := P) (μ := G)
      (f := fun ω σ => n ω σ k₀ - μ) (g := fun ω σ => mag ω σ k₀ - μ)
      (b := fun _ => e ^ 4) (ε := c * e) (mul_pos hc0 he0)
      (fun ω σ => by
        rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]
        exact hd ω σ k₀)
      (fun ω => Integrable.of_finite)
      (hIG fun a σ => ‖hopfieldMagnetization (fun i l => a (i, l)) σ k₀ - μ‖ ^ 2)
      (integrable_const _) (by simpa only [Real.norm_eq_abs, sq_abs, mul_one] using hμ1')
    simp only [Real.norm_eq_abs] at key
    refine key.trans ?_
    rw [integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have := mul_nonneg hB0 he0.le
    linarith
  · -- (iv): `∑ n_k⁴ ≤ e (T + 17) + 16 / e ∑ m_k⁶` and (4.171) at `k = 3`
    have hpt4 : ∀ ω σ, ∑ k ∈ s, n ω σ k ^ 4 ≤
        e * (T ω + 17) + 16 / e * ∑ k ∈ s, mag ω σ k ^ 6 := fun ω σ =>
      sum_pow_four_le_mul_add_mul_sum he0 he1 hNe hcs (hd ω σ) (hT ω σ)
    have h6le : ∀ ω σ k, mag ω σ k ^ 6 ≤ 1 := fun ω σ k => by
      rw [← Even.pow_abs ⟨3, rfl⟩]
      exact pow_le_one₀ (abs_nonneg _) (abs_hopfieldMagnetization_apply_le_one _ σ k)
    have hm6 : ∀ k ∈ s, ∫ ω, ∫ σ, mag ω σ k ^ 6 ∂G ω ∂P ≤ B * e ^ 6 := fun k hk => by
      by_cases h3 : 3 ≤ Fintype.card (Option ι)
      · have hP3 := hK k₀ hpiv hind hlaw hpos hload' 3 (by norm_num) h3
        have h := hP3.2.2.2 k (Finset.mem_filter.1 hk).2
        rw [hsqrt, show 2 * 3 = 6 from rfl, Nat.cast_ofNat] at h
        calc _ ≤ (√(3 * K₀) * e ^ 2) ^ 3 := h
          _ = √(3 * K₀) ^ 3 * e ^ 6 := by ring
          _ ≤ B * e ^ 6 := by gcongr; linarith
      · have hN2 : N ≤ 2 := by
          rw [← hN']
          exact_mod_cast (by omega : Fintype.card (Option ι) ≤ 2)
        have h4 : 1 / 2 ≤ e ^ 4 := by
          have := mul_le_mul_of_nonneg_right hN2 (pow_nonneg he0.le 4)
          linarith
        have he6 : 1 / 4 ≤ e ^ 6 :=
          calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
            _ ≤ e ^ 4 * e ^ 2 := mul_le_mul h4 (h4.trans he42) (by norm_num) (by positivity)
            _ = e ^ 6 := by ring
        have hin : ∀ ω, ∫ σ, mag ω σ k ^ 6 ∂G ω ≤ 1 := fun ω =>
          (integral_mono_of_nonneg (ae_of_all _ fun σ => by positivity) (integrable_const 1)
            (ae_of_all _ fun σ => h6le ω σ k)).trans (by simp)
        calc _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono_of_nonneg
              (ae_of_all _ fun ω => integral_nonneg fun σ => by positivity) (integrable_const 1)
              (ae_of_all _ hin)
          _ = 1 := by simp
          _ ≤ B * e ^ 6 := by
              have := mul_nonneg (pow_nonneg (Real.sqrt_nonneg (3 * K₀)) 3) (pow_nonneg he0.le 6)
              rw [hB]
              linarith
    have hS6 : ∑ k ∈ s, ∫ ω, ∫ σ, mag ω σ k ^ 6 ∂G ω ∂P ≤ B * e ^ 2 :=
      calc _ ≤ ∑ k ∈ s, B * e ^ 6 := Finset.sum_le_sum hm6
        _ = s.card * (B * e ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N * (B * e ^ 6) := by gcongr
        _ = B * e ^ 2 := by linear_combination (B * e ^ 2) * hNe
    calc _ ≤ e * (∫ ω, T ω ∂P + 17) + 16 / e * ∑ k ∈ s, ∫ ω, ∫ σ, mag ω σ k ^ 6 ∂G ω ∂P :=
          integral_integral_le_mul_add_mul_sum hTi
            (fun k => hIG fun a σ => hopfieldMagnetization (fun i l => a (i, l)) σ k ^ 6)
            (fun ω σ => Finset.sum_nonneg fun k _ => by positivity) hpt4
      _ ≤ e * (32 + 17) + 16 / e * (B * e ^ 2) := by gcongr
      _ = (49 + 16 * B) * e := by field_simp; ring
      _ ≤ _ := by
          have := hc0.le
          gcongr
          linarith
  · -- (v)
    have hpar := hopfieldGibbs_overlap_parameters_le k₀ hpiv hmeas β h s
    obtain ⟨hr0, hrρ, -⟩ := hpar
    exact ⟨hr0, hrρ, ((hopfieldMeanNoiseSq_le_integral_iSup ζ β _ k₀ hTi).trans hET).trans
      (by linarith), abs_hopfieldMeanMagnetization_le_one ζ β _ k₀⟩

end SpinGlasses

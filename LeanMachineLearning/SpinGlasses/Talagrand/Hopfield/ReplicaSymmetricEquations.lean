/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityGibbsRelations
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityOverlapBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SiteSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricAlgebra

/-!
# The replica-symmetric equations hold with error `K N^{-1/4}` (Talagrand, Section 4.6)

Talagrand, *Spin Glasses*, Section 4.6, the claim stated before Proposition 4.6.1 and proved at
the end of the section: under the hypotheses of Section 4.5 (`β > 1`, `h > 0`, the positive root
`m = th(βm + h)` and load `M ≤ m⁴ N / (L β)`), the quantities `μ, ρ, r, q` of (4.163)–(4.166)
satisfy (4.167)–(4.168) with error `K N^{-1/4}`:
`μ ≃ E th Y`, `q ≃ E th² Y` with `Y = β z √r + β μ + h`, `(ρ - r)(1 - β(1 - q)) ≃ α (1 - q)` and
`r (1 - β(1 - q))² ≃ α q`, where `α = M / N`.

The sites are `Option ι`, the last site `none` is the cavity, and `N = card ι + 1`. The proof
combines
* the four cavity relations under the disorder average with (4.204)
  (`abs_integral_integral_pi_hopfieldGibbs_option_sub_le_of_card_le`),
* the bounds on the deviations of the cavity overlaps (`exists_const_integral_cavityOverlap_sub_le`,
  from Proposition 4.6.1),
* Lemma 4.6.2 (`SiteSymmetry.lean`) at the site `none`, and
* the replica-symmetric algebra (`abs_replicaSymmetric_sub_le_of_cavity`).

* `exists_const_replicaSymmetric_equations`: the main result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

/-- `1/x ≤ x^{-1/4}` for `x ≥ 1`. -/
private theorem one_div_le_rpow_neg_quarter {x : ℝ} (hx : 1 ≤ x) : 1 / x ≤ x ^ (-(1 / 4 : ℝ)) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

/-- The error of the four cavity relations after (4.204), with the deviations bounded by
`K₅ N^{-1/4}` and `N = I + 1`: the tail `e^{-I}` times a bound linear in `M ≤ N` is absorbed using
`e^{-N} N ≤ 2 N^{-1/4}`. -/
private theorem cavity_relation_error_le {c₁ K₁ K₅ A₁ A₂ A₃ A₄ M I ρ a μ C₀ C₀' C₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁) (hI : 0 ≤ I)
    (hA₁ : A₁ ≤ K₅ * (I + 1) ^ (-(1 / 4 : ℝ))) (hA₂ : A₂ ≤ K₅ * (I + 1) ^ (-(1 / 4 : ℝ)))
    (hA₃ : A₃ ≤ K₅ * (I + 1) ^ (-(1 / 4 : ℝ))) (hA₄ : A₄ ≤ K₅ * (I + 1) ^ (-(1 / 4 : ℝ)))
    (hM : M ≤ I + 1) (ha : 0 ≤ a ^ 2) (haρ : a ^ 2 ≤ ρ) (hρK : ρ ≤ K₅) (hμ : |μ| ≤ 1)
    (hC₀ : C₀' ≤ C₀) :
    Real.exp (C₀' + 28 * C₁) * (c₁ * (16 * (A₁ + A₂) + 4 * A₃) + K₁ / 6 * (4 * A₄)) +
      Real.exp (C₀' + 4 * C₁ * (3 + 4 * C₁) - I) *
        (c₁ * (16 * (M + |ρ| + a ^ 2) + 4 * (1 + |μ|)) + K₁ / 6 * (4 * M)) ≤
      (Real.exp (C₀ + 28 * C₁) * (c₁ * (16 * (2 * K₅) + 4 * K₅) + K₁ / 6 * (4 * K₅)) +
        Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) *
          (2 * (c₁ * (16 * (1 + 2 * K₅) + 8) + K₁ / 6 * 4))) * (I + 1) ^ (-(1 / 4 : ℝ)) := by
  set N := I + 1 with hNdef
  set Nq := N ^ (-(1 / 4 : ℝ))
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hρ0 : 0 ≤ ρ := ha.trans haρ
  have hK₅ : 0 ≤ K₅ := hρ0.trans hρK
  have hK₁6 : 0 ≤ K₁ / 6 := by positivity
  -- the main part
  have hA : c₁ * (16 * (A₁ + A₂) + 4 * A₃) + K₁ / 6 * (4 * A₄) ≤
      (c₁ * (16 * (2 * K₅) + 4 * K₅) + K₁ / 6 * (4 * K₅)) * Nq := by
    have h1 : 16 * (A₁ + A₂) + 4 * A₃ ≤ (16 * (2 * K₅) + 4 * K₅) * Nq := by linarith
    have h2 : 4 * A₄ ≤ 4 * K₅ * Nq := by linarith
    calc _ ≤ c₁ * ((16 * (2 * K₅) + 4 * K₅) * Nq) + K₁ / 6 * (4 * K₅ * Nq) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hc₁) (mul_le_mul_of_nonneg_left h2 hK₁6)
      _ = _ := by ring
  -- the tail
  have hB : c₁ * (16 * (M + |ρ| + a ^ 2) + 4 * (1 + |μ|)) + K₁ / 6 * (4 * M) ≤
      (c₁ * (16 * (1 + 2 * K₅) + 8) + K₁ / 6 * 4) * N := by
    rw [abs_of_nonneg hρ0]
    have h1 : 16 * (M + ρ + a ^ 2) + 4 * (1 + |μ|) ≤ (16 * (1 + 2 * K₅) + 8) * N := by
      have : 16 * (2 * K₅) + 8 ≤ (16 * (2 * K₅) + 8) * N :=
        le_mul_of_one_le_right (by positivity) hN1
      linarith
    have h2 : 4 * M ≤ 4 * N := by linarith
    calc _ ≤ c₁ * ((16 * (1 + 2 * K₅) + 8) * N) + K₁ / 6 * (4 * N) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hc₁) (mul_le_mul_of_nonneg_left h2 hK₁6)
      _ = _ := by ring
  have hexpN : Real.exp (-N) * N ≤ 2 * Nq := by
    have hq : N ^ 2 / 2 ≤ Real.exp N := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp N hN0.le 2
    have h2 : Real.exp (-N) * N ≤ 2 * (1 / N) := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos N)]
      calc N = 2 * (1 / N) * (N ^ 2 / 2) := by field_simp
        _ ≤ 2 * (1 / N) * Real.exp N := mul_le_mul_of_nonneg_left hq (by positivity)
    have := one_div_le_rpow_neg_quarter hN1
    linarith
  have htail : Real.exp (C₀' + 4 * C₁ * (3 + 4 * C₁) - I) =
      Real.exp (C₀' + 4 * C₁ * (3 + 4 * C₁) + 1) * Real.exp (-N) := by
    rw [← Real.exp_add]; congr 1; rw [hNdef]; ring
  set c₃ := c₁ * (16 * (2 * K₅) + 4 * K₅) + K₁ / 6 * (4 * K₅)
  set c₄ := c₁ * (16 * (1 + 2 * K₅) + 8) + K₁ / 6 * 4
  have hc₄ : 0 ≤ c₄ := by positivity
  rw [htail, mul_assoc (Real.exp _) (Real.exp (-N))]
  have e1 : Real.exp (C₀' + 28 * C₁) ≤ Real.exp (C₀ + 28 * C₁) :=
    Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (C₀' + 4 * C₁ * (3 + 4 * C₁) + 1) ≤
      Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) := Real.exp_le_exp.2 (by linarith)
  have t1 : Real.exp (C₀' + 28 * C₁) * (c₁ * (16 * (A₁ + A₂) + 4 * A₃) + K₁ / 6 * (4 * A₄)) ≤
      Real.exp (C₀ + 28 * C₁) * (c₃ * Nq) :=
    (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right e1 (by positivity))
  have t2 : Real.exp (-N) * (c₁ * (16 * (M + |ρ| + a ^ 2) + 4 * (1 + |μ|)) + K₁ / 6 * (4 * M)) ≤
      2 * c₄ * Nq :=
    calc _ ≤ Real.exp (-N) * (c₄ * N) := mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
      _ = c₄ * (Real.exp (-N) * N) := by ring
      _ ≤ c₄ * (2 * Nq) := mul_le_mul_of_nonneg_left hexpN hc₄
      _ = 2 * c₄ * Nq := by ring
  have t3 : Real.exp (C₀' + 4 * C₁ * (3 + 4 * C₁) + 1) * (Real.exp (-N) *
      (c₁ * (16 * (M + |ρ| + a ^ 2) + 4 * (1 + |μ|)) + K₁ / 6 * (4 * M))) ≤
      Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) * (2 * c₄ * Nq) :=
    (mul_le_mul_of_nonneg_left t2 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right e2 (by positivity))
  calc _ ≤ Real.exp (C₀ + 28 * C₁) * (c₃ * Nq) +
        Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) * (2 * c₄ * Nq) := add_le_add t1 t3
    _ = _ := by ring

/-- Collecting the errors of the replica-symmetric equations: from `ε ≤ Kε Nq` and `d ≤ Nq`,
the three error forms are at most `K Nq` with `K = (1 + 4β)(1 + (1 + 3βK₅)Kε)`. -/
private theorem replicaSymmetric_errors_le {β K₅ Kε ε d Nq : ℝ} (hβ : 1 ≤ β) (hK₅ : 0 ≤ K₅)
    (hKε : 0 ≤ Kε) (hNq : 0 ≤ Nq) (hd : d ≤ Nq) (hε : ε ≤ Kε * Nq) :
    ε ≤ (1 + 4 * β) * (1 + (1 + 3 * β * K₅) * Kε) * Nq ∧
      2 * (d + (1 + 3 * β * K₅) * ε) ≤ (1 + 4 * β) * (1 + (1 + 3 * β * K₅) * Kε) * Nq ∧
      (1 + 4 * β) * (d + (1 + 3 * β * K₅) * ε) ≤
        (1 + 4 * β) * (1 + (1 + 3 * β * K₅) * Kε) * Nq := by
  have h3 : 0 ≤ 3 * β * K₅ := by positivity
  have hE : d + (1 + 3 * β * K₅) * ε ≤ (1 + (1 + 3 * β * K₅) * Kε) * Nq := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ 1 + 3 * β * K₅)
    calc _ ≤ Nq + (1 + 3 * β * K₅) * (Kε * Nq) := add_le_add hd this
      _ = _ := by ring
  have h14 : (1 : ℝ) ≤ 1 + 4 * β := by linarith
  have hKE : Kε ≤ 1 + (1 + 3 * β * K₅) * Kε := by
    have : 0 ≤ 3 * β * K₅ * Kε := mul_nonneg h3 hKε
    linarith
  have hK1 : 0 ≤ (1 + (1 + 3 * β * K₅) * Kε) * Nq := by positivity
  refine ⟨hε.trans ?_, ?_, ?_⟩
  · rw [mul_assoc (1 + 4 * β)]
    exact (mul_le_mul_of_nonneg_right hKE hNq).trans (le_mul_of_one_le_left hK1 h14)
  · rw [mul_assoc (1 + 4 * β)]
    exact (mul_le_mul_of_nonneg_left hE zero_le_two).trans
      (mul_le_mul_of_nonneg_right (by linarith) hK1)
  · rw [mul_assoc (1 + 4 * β)]
    exact mul_le_mul_of_nonneg_left hE (by positivity)

/-- **Talagrand, Section 4.6: the replica-symmetric equations with error `K N^{-1/4}`.** There is
a universal `L ≥ 1` such that for `β > 1`, `h > 0` and the positive root `m = th(βm + h)` there is
`K > 0` with the following property. For the pivot pattern array on `Option ι × κ` (pattern `k₀`
all ones, the other entries independent uniform signs) with `M ≤ m⁴ N / (L β)`, where
`N = card ι + 1` and `M = card κ`, the quantities `μ = ν(m_{k₀})`, `ρ = ν(∑_{k ≠ k₀} m_k²)`,
`r = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` and `q = ν(R_{1,2})` of (4.163)–(4.166) satisfy
(4.167)–(4.168) up to `K N^{-1/4}`, with `α = M / N` and `Y = β z √r + β μ + h`.

This is the proof of Section 4.6 of the book. The theorems
`exists_const_abs_mean_sub_integral_tanh_le` and `exists_const_abs_noise_equations_le` are stronger:
they give the same four equations with the error `K / N`, for every finite nonempty type of sites.
-/
theorem exists_const_replicaSymmetric_equations :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : Option ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : Option ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * (Fintype.card ι + 1) →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] -
          ∫ z, Real.tanh (β * √hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] * z +
          (β * hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] + h)) ∂gaussianReal 0 1| ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι + 1 : ℝ)] -
          ∫ z, Real.tanh (β * √hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] * z +
          (β * hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] + h)) ^ 2 ∂gaussianReal 0 1| ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      |(hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] - hopfieldMeanNoiseOverlap[P, β, fun _ => h,
          ζ; k₀]) *
          (1 - β * (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι + 1 : ℝ)])) -
          (Fintype.card κ / (Fintype.card ι + 1 : ℝ)) *
            (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι + 1 : ℝ)])| ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] *
          (1 - β * (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι + 1 : ℝ)])) ^ 2 -
          (Fintype.card κ / (Fintype.card ι + 1 : ℝ)) *
            hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι + 1 : ℝ)]| ≤
        K * (Fintype.card ι + 1 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨L, hL, h5⟩ := exists_const_integral_cavityOverlap_sub_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₅, hK₅, h5'⟩ := h5 hβ hh hm hroot
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ.le
  have hload1 : m ^ 4 / (L * β) < 1 := by
    have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
    have hLβ : 1 ≤ L * β := one_le_mul_of_one_le_of_one_le hL hβ.le
    rw [div_lt_one (zero_lt_one.trans_le hLβ)]
    exact (pow_lt_one₀ hm.le hm1 (by norm_num)).trans_le hLβ
  -- the constants of the four cavity relations, with `|μ| ≤ 1` and `r ≤ K₅`
  set n₁ : ℝ := (Fintype.card (Option (Fin 2)) : ℝ) with hn₁
  set n₂ : ℝ := (Fintype.card (Option (Option (Fin 2))) : ℝ) with hn₂
  set C₀ : ℝ := 2 * n₂ + 1 / 2 + 2 * n₂ * (β * (1 + 1) + h) + (3 * β ^ 2 * n₂ ^ 2 + 1) * K₅ / 2
    with hC₀
  set C₁ : ℝ := (3 * β ^ 2 * n₂ ^ 2 + 1) / 2 with hC₁
  set K₁ : ℝ := (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
      (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
    (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|)) with hK₁
  set c₁ : ℝ := 4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 with hc₁
  set c₃ : ℝ := c₁ * (16 * (2 * K₅) + 4 * K₅) + K₁ / 6 * (4 * K₅) with hc₃
  set c₄ : ℝ := c₁ * (16 * (1 + 2 * K₅) + 8) + K₁ / 6 * 4 with hc₄
  set Kε : ℝ := Real.exp (C₀ + 28 * C₁) * c₃ +
    Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) * (2 * c₄) with hKε
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hKε0 : 0 ≤ Kε := by positivity
  refine ⟨(1 + 4 * β) * (1 + (1 + 3 * β * K₅) * Kε), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hload
  let N : ℝ := Fintype.card ι + 1
  let G : Ω → Measure (Option ι → ℤˣ) := fun ω => Measure.count.tilted fun σ =>
    -hopfieldHamiltonian β (fun _ => h) (fun i l => ζ (i, l) ω) σ
  let mag : Ω → (Option ι → ℤˣ) → EuclideanSpace ℝ κ := fun ω =>
    hopfieldMagnetization fun i l => ζ (i, l) ω
  let s : Finset κ := Finset.univ.filter (· ≠ k₀)
  let μ := ∫ ω, ∫ σ, mag ω σ k₀ ∂G ω ∂P
  let ρ := ∫ ω, ∫ σ, ∑ j ∈ s, mag ω σ j ^ 2 ∂G ω ∂P
  let r := ∫ ω, ∫ x, ∑ j ∈ s, mag ω x.1 j * mag ω x.2 j ∂(G ω).prod (G ω) ∂P
  let q := ∫ ω, ∫ x, N⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) ∂(G ω).prod (G ω) ∂P
  let α : ℝ := Fintype.card κ / N
  let Y : ℝ → ℝ := fun z => β * √r * z + (β * μ + h)
  obtain ⟨hi, hii, hiii, hiv, hr0, hrρ, hρK, hμ1⟩ := h5' k₀ hpiv hind hlaw hload
  have hN1 : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  -- the load condition gives `M ≤ card ι`
  have hM : Fintype.card κ ≤ Fintype.card ι := by
    have : (Fintype.card κ : ℝ) < Fintype.card ι + 1 :=
      hload.trans_lt (mul_lt_of_lt_one_left (by positivity) hload1)
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr0
  have hC₀le : 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h|) +
      (3 * β ^ 2 * n₂ ^ 2 + 1) * √r ^ 2 / 2 ≤ C₀ := by
    rw [abs_of_nonneg hβ0, abs_of_pos hh, hsq, hC₀]
    gcongr
    exact hrρ.trans hρK
  let n : Ω → (Option ι → ℤˣ) → κ → ℝ := fun ω σ k =>
    N⁻¹ * ∑ i : ι, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
  let xx : Ω → (Option ι → ℤˣ) → ℝ := fun ω σ => ∑ k ∈ s, ((ζ (none, k) ω : ℤ) : ℝ) * n ω σ k
  let I₂ : ℝ := ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)
  -- the four relations; their error is at most `Kε N^{-1/4}`
  obtain ⟨ε', ⟨ha, hb, hc, hd⟩, hε⟩ : ∃ ε' : ℝ,
      (|(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ ε' ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * ((σ 1 none : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) - I₂| ≤ ε' ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * xx ω (σ 0) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * √r ^ 2 * (1 - I₂) - β * (ρ - √r ^ 2)| ≤ ε' ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * xx ω (σ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * √r ^ 2 * (1 - I₂) - β * (ρ - √r ^ 2) * I₂| ≤ (1 + |β * (ρ - √r ^ 2)|) * ε') ∧
      ε' ≤ Kε * N ^ (-(1 / 4 : ℝ)) :=
    ⟨_, abs_integral_integral_pi_hopfieldGibbs_option_sub_le_of_card_le k₀ hpiv hind hlaw hM β
      (fun _ => h) μ (√r) ρ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      cavity_relation_error_le (I := Fintype.card ι) (M := Fintype.card κ) hc₁0 hK₁0
      (Nat.cast_nonneg _) hi (by simp only [hsq]; exact hii) hiii hiv
      (by exact_mod_cast hM.trans (Nat.le_succ _)) (sq_nonneg _) (by rw [hsq]; exact hrρ) hρK hμ1
      hC₀le⟩
  -- one and two replicas of the four relations
  have hev : ∀ (f : Ω → (Option ι → ℤˣ) → ℝ), (∫ ω, ∫ σ, f ω (σ 0)
      ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) = ∫ ω, ∫ σ, f ω σ ∂G ω ∂P := fun f =>
    integral_congr_ae (ae_of_all _ fun ω =>
      integral_pi_eval (G ω) 0 (f ω) Measurable.of_discrete.aestronglyMeasurable)
  have hpr : ∀ (f : Ω → (Option ι → ℤˣ) → (Option ι → ℤˣ) → ℝ), (∫ ω, ∫ σ, f ω (σ 0) (σ 1)
      ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) = ∫ ω, ∫ y, f ω y.1 y.2 ∂(G ω).prod (G ω) ∂P :=
    fun f => integral_congr_ae (ae_of_all _ fun ω =>
      integral_pi_pair_eq_prod (G ω) (by decide) (f ω) Measurable.of_discrete)
  -- Lemma 4.6.2 at the site `none` (it needs `DecidableEq (Option ι)`)
  classical
  have hcN : ((Fintype.card (Option ι) : ℕ) : ℝ) = N := by
    simp only [N, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  have hsum : ∀ f : Option ι → ℝ, ∑ i ∈ Finset.univ.filter (· ≠ none), f i = ∑ i : ι, f (some i) :=
    fun f => by rw [Finset.sum_filter, Fintype.sum_option]; simp
  have hμ : μ = ∫ ω, ∫ σ, ((σ none : ℤ) : ℝ) ∂G ω ∂P :=
    integral_integral_hopfieldGibbs_pivot_eq k₀ hpiv hind hlaw β h none
  have hq : q = ∫ ω, ∫ y, ((y.1 none : ℤ) : ℝ) * ((y.2 none : ℤ) : ℝ) ∂(G ω).prod (G ω) ∂P := by
    have e := integral_integral_hopfieldGibbs_overlap_eq k₀ hpiv hind hlaw β h none
    rw [hcN] at e
    exact e
  have hρ : ρ = ((Fintype.card κ : ℝ) - 1) / N +
      ∫ ω, ∫ σ, ((σ none : ℤ) : ℝ) * xx ω σ ∂G ω ∂P := by
    have e := integral_integral_hopfieldGibbs_offPivotSq_eq k₀ hpiv hind hlaw β h none
    simp only [hcN, hsum] at e
    exact e
  have hr : r = ((Fintype.card κ : ℝ) - 1) / N * q +
      ∫ ω, ∫ y, ((y.1 none : ℤ) : ℝ) * xx ω y.2 ∂(G ω).prod (G ω) ∂P := by
    have e := integral_integral_hopfieldGibbs_offPivotOverlap_eq k₀ hpiv hind hlaw β h none
    simp only [hcN, hsum] at e
    rw [hq]
    exact e
  have hq1 : |q| ≤ 1 := by
    have e := (hopfieldGibbs_overlap_parameters_le k₀ hpiv (fun q => (hlaw q).aemeasurable) β h
      s).2.2
    rw [hcN] at e
    exact e
  -- the relations in Gibbs form
  have ha' : |μ - ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ ε' := by
    rw [hμ, ← hev fun _ σ => ((σ none : ℤ) : ℝ)]
    exact ha
  have hb' : |q - I₂| ≤ ε' := by
    rw [hq, ← hpr fun _ σ τ => ((σ none : ℤ) : ℝ) * ((τ none : ℤ) : ℝ)]
    exact hb
  have hc' := hc
  have hd' := hd
  rw [hsq, hev fun ω σ => ((σ none : ℤ) : ℝ) * xx ω σ] at hc'
  rw [hsq, hpr fun ω σ τ => ((σ none : ℤ) : ℝ) * xx ω τ] at hd'
  -- the replica-symmetric algebra
  have hNinv : |1 / N| ≤ 1 / N := (abs_of_pos (by positivity)).le
  obtain ⟨h191, h192⟩ := abs_replicaSymmetric_sub_le_of_cavity (α := α) (δ := 1 / N)
    (X₁ := ∫ ω, ∫ σ, ((σ none : ℤ) : ℝ) * xx ω σ ∂G ω ∂P)
    (X₂ := ∫ ω, ∫ y, ((y.1 none : ℤ) : ℝ) * xx ω y.2 ∂(G ω).prod (G ω) ∂P) hβ0 hq1 hr0 hrρ hρK
    hNinv (hρ.trans (by simp only [α]; ring)) (hr.trans (by simp only [α]; ring)) hc' hd' hb'
  -- collecting the errors
  obtain ⟨e1, e2, e3⟩ := replicaSymmetric_errors_le (d := 1 / N) hβ.le hK₅.le hKε0
    (by positivity) (one_div_le_rpow_neg_quarter hN1) hε
  exact ⟨ha'.trans e1, hb'.trans e1, h191.trans e2, h192.trans e3⟩

end SpinGlasses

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

/-- **Talagrand, Section 4.6: the replica-symmetric equations with error `K N^{-1/4}`.** There is
a universal `L ≥ 1` such that for `β > 1`, `h > 0` and the positive root `m = th(βm + h)` there is
`K > 0` with the following property. For the pivot pattern array on `Option ι × κ` (pattern `k₀`
all ones, the other entries independent uniform signs) with `M ≤ m⁴ N / (L β)`, where
`N = card ι + 1` and `M = card κ`, the quantities `μ = ν(m_{k₀})`, `ρ = ν(∑_{k ≠ k₀} m_k²)`,
`r = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` and `q = ν(R_{1,2})` of (4.163)–(4.166) satisfy
(4.167)–(4.168) up to `K N^{-1/4}`, with `α = M / N` and `Y = β z √r + β μ + h`. -/
theorem exists_const_replicaSymmetric_equations :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : Option ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : Option ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * (Fintype.card ι + 1) →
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
      |μ - ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ K * N ^ (-(1 / 4 : ℝ)) ∧
      |q - ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)| ≤ K * N ^ (-(1 / 4 : ℝ)) ∧
      |(ρ - r) * (1 - β * (1 - q)) - α * (1 - q)| ≤ K * N ^ (-(1 / 4 : ℝ)) ∧
      |r * (1 - β * (1 - q)) ^ 2 - α * q| ≤ K * N ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨L, hL, h5⟩ := exists_const_integral_cavityOverlap_sub_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₅, hK₅, h5'⟩ := h5 hβ hh hm hroot
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ.le
  -- scalar facts, proved before the context grows
  have hNq : ∀ x : ℝ, 1 ≤ x → 1 / x ≤ x ^ (-(1 / 4 : ℝ)) := fun x hx => by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hexpN : ∀ x : ℝ, 1 ≤ x → Real.exp (-x) * x ≤ 2 * x ^ (-(1 / 4 : ℝ)) := fun x hx => by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hq := Real.quadratic_le_exp_of_nonneg hx0.le
    have h2 : Real.exp (-x) * x ≤ 2 * (1 / x) := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos x)]
      have : 2 * (1 / x) * (x ^ 2 / 2) = x := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * (1 / x))]
    exact h2.trans (by linarith [hNq x hx])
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
  have hn₁0 : 0 ≤ n₁ := by positivity
  have hn₂0 : 0 ≤ n₂ := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₃0 : 0 ≤ c₃ := by positivity
  have hc₄0 : 0 ≤ c₄ := by positivity
  have hKε0 : 0 ≤ Kε := by positivity
  refine ⟨(1 + 4 * β) * (1 + (1 + 3 * β * K₅) * Kε), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hload N G mag s μ ρ r q α Y
  obtain ⟨hi, hii, hiii, hiv, hr0, hrρ, hρK, hμ1⟩ := h5' k₀ hpiv hind hlaw hload
  have hN1 : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  -- the load condition gives `M ≤ card ι`
  have hM : Fintype.card κ ≤ Fintype.card ι := by
    have : (Fintype.card κ : ℝ) < Fintype.card ι + 1 :=
      hload.trans_lt (mul_lt_of_lt_one_left (by positivity) hload1)
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have h4 := abs_integral_integral_pi_hopfieldGibbs_option_sub_le_of_card_le k₀ hpiv hind hlaw hM
    β (fun _ => h) μ (√r) ρ
  extract_lets N' G' n' s' x' Y' I₂ A₁ A₂ A₃ A₄ n₁' n₂' C₀' C₁' K₁' c₁' ε' at h4
  obtain ⟨ha, hb, hc, hd⟩ := h4
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr0
  set Nq : ℝ := N ^ (-(1 / 4 : ℝ)) with hNqdef
  have hNq0 : 0 ≤ Nq := by positivity
  -- the error of the four relations is at most `Kε N^{-1/4}`
  have hε : ε' ≤ Kε * Nq := by
    have hA : c₁' * (16 * (A₁ + A₂) + 4 * A₃) + K₁' / 6 * (4 * A₄) ≤ c₃ * Nq := by
      have hA₂ : A₂ ≤ K₅ * Nq := by simp only [A₂, hsq]; exact hii
      show c₁ * (16 * (A₁ + A₂) + 4 * A₃) + K₁ / 6 * (4 * A₄) ≤ c₃ * Nq
      calc _ ≤ c₁ * (16 * (K₅ * Nq + K₅ * Nq) + 4 * (K₅ * Nq)) + K₁ / 6 * (4 * (K₅ * Nq)) := by
            gcongr
            exacts [hi, hiii, hiv]
        _ = c₃ * Nq := by simp only [hc₃]; ring
    have hC₀ : C₀' ≤ C₀ := by
      show 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h|) + (3 * β ^ 2 * n₂ ^ 2 + 1) * √r ^ 2 / 2
        ≤ C₀
      rw [abs_of_nonneg hβ0, abs_of_pos hh, hsq, hC₀]
      gcongr
      exact hrρ.trans hρK
    have hB : c₁' * (16 * (Fintype.card κ + |ρ| + √r ^ 2) + 4 * (1 + |μ|)) +
        K₁' / 6 * (4 * Fintype.card κ) ≤ c₄ * N := by
      have hκN : (Fintype.card κ : ℝ) ≤ N := by
        simp only [N]; exact_mod_cast hM.trans (Nat.le_succ _)
      have hρ0 : 0 ≤ ρ := hr0.trans hrρ
      show c₁ * (16 * (Fintype.card κ + |ρ| + √r ^ 2) + 4 * (1 + |μ|)) +
        K₁ / 6 * (4 * Fintype.card κ) ≤ c₄ * N
      rw [abs_of_nonneg hρ0, hsq, hc₄]
      have h1 : 16 * (Fintype.card κ + ρ + r) + 4 * (1 + |μ|) ≤ (16 * (1 + 2 * K₅) + 8) * N := by
        nlinarith [hrρ.trans hρK]
      have h2 : 4 * (Fintype.card κ : ℝ) ≤ 4 * N := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hc₁0, mul_le_mul_of_nonneg_left h2
        (by positivity : (0 : ℝ) ≤ K₁ / 6)]
    have hcard : -(Fintype.card ι : ℝ) = 1 - N := by simp only [N]; ring
    show Real.exp (C₀' + 28 * C₁) * (c₁' * (16 * (A₁ + A₂) + 4 * A₃) + K₁' / 6 * (4 * A₄)) +
      Real.exp (C₀' + 4 * C₁ * (3 + 4 * C₁) - Fintype.card ι) *
        (c₁' * (16 * (Fintype.card κ + |ρ| + √r ^ 2) + 4 * (1 + |μ|)) +
          K₁' / 6 * (4 * Fintype.card κ)) ≤ Kε * Nq
    rw [sub_eq_add_neg, hcard, show C₀' + 4 * C₁ * (3 + 4 * C₁) + (1 - N) =
      (C₀' + 4 * C₁ * (3 + 4 * C₁) + 1) + -N by ring, Real.exp_add]
    have e1 : Real.exp (C₀' + 28 * C₁) ≤ Real.exp (C₀ + 28 * C₁) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (C₀' + 4 * C₁ * (3 + 4 * C₁) + 1) ≤
        Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) := Real.exp_le_exp.2 (by linarith)
    have hAn : 0 ≤ c₁' * (16 * (A₁ + A₂) + 4 * A₃) + K₁' / 6 * (4 * A₄) := by
      have h1 : 0 ≤ A₁ := integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
      have h2 : 0 ≤ A₂ := integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
      have h3 : 0 ≤ A₃ := integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
      have h4 : 0 ≤ A₄ := integral_nonneg fun _ => integral_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => by positivity
      exact add_nonneg (mul_nonneg hc₁0 (by linarith)) (mul_nonneg (by positivity) (by linarith))
    have hBn : 0 ≤ c₁' * (16 * (Fintype.card κ + |ρ| + √r ^ 2) + 4 * (1 + |μ|)) +
        K₁' / 6 * (4 * Fintype.card κ) := by positivity
    have t2 : Real.exp (-N) * (c₄ * N) ≤ 2 * c₄ * Nq := by
      have := mul_le_mul_of_nonneg_left (hexpN N hN1) hc₄0
      nlinarith
    calc _ ≤ Real.exp (C₀ + 28 * C₁) * (c₃ * Nq) +
          Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) * (Real.exp (-N) * (c₄ * N)) := by
          rw [mul_assoc (Real.exp _) (Real.exp (-N))]
          gcongr
      _ ≤ Real.exp (C₀ + 28 * C₁) * (c₃ * Nq) +
          Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) + 1) * (2 * c₄ * Nq) := by gcongr
      _ = Kε * Nq := by simp only [hKε]; ring
  -- one and two replicas of the four relations
  let n : Ω → (Option ι → ℤˣ) → κ → ℝ := fun ω σ k =>
    N⁻¹ * ∑ i : ι, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
  let xx : Ω → (Option ι → ℤˣ) → ℝ := fun ω σ => ∑ k ∈ s, ((ζ (none, k) ω : ℤ) : ℝ) * n ω σ k
  have hev : ∀ (f : Ω → (Option ι → ℤˣ) → ℝ), (∫ ω, ∫ σ, f ω (σ 0)
      ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) = ∫ ω, ∫ σ, f ω σ ∂G ω ∂P := fun f =>
    integral_congr_ae (ae_of_all _ fun ω =>
      integral_pi_eval (G ω) 0 (f ω) Measurable.of_discrete.aestronglyMeasurable)
  have hpr : ∀ (f : Ω → (Option ι → ℤˣ) → (Option ι → ℤˣ) → ℝ), (∫ ω, ∫ σ, f ω (σ 0) (σ 1)
      ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) = ∫ ω, ∫ y, f ω y.1 y.2 ∂(G ω).prod (G ω) ∂P :=
    fun f => integral_congr_ae (ae_of_all _ fun ω =>
      integral_pi_pair_eq_prod (G ω) (by decide) (f ω) Measurable.of_discrete)
  -- Lemma 4.6.2 at the site `none`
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
  rw [hsq, ← hev fun ω σ => ((σ none : ℤ) : ℝ) * xx ω σ] at hc'
  rw [hsq, ← hpr fun ω σ τ => ((σ none : ℤ) : ℝ) * xx ω τ] at hd'
  -- the replica-symmetric algebra
  have hNinv : |1 / N| ≤ 1 / N := (abs_of_pos (by positivity)).le
  obtain ⟨h191, h192⟩ := abs_replicaSymmetric_sub_le_of_cavity (α := α) (δ := 1 / N)
    (X₁ := ∫ ω, ∫ σ, ((σ none : ℤ) : ℝ) * xx ω σ ∂G ω ∂P)
    (X₂ := ∫ ω, ∫ y, ((y.1 none : ℤ) : ℝ) * xx ω y.2 ∂(G ω).prod (G ω) ∂P) hβ0 hq1 hr0 hrρ hρK
    hNinv (by rw [hρ]; simp only [α]; ring) (by rw [hr]; simp only [α]; ring) hc' hd' hb'
  -- collecting the errors
  have hE : 1 / N + (1 + 3 * β * K₅) * ε' ≤ (1 + (1 + 3 * β * K₅) * Kε) * Nq := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ 1 + 3 * β * K₅)
    nlinarith [hNq N hN1]
  have hKε' : Kε * Nq ≤ (1 + 4 * β) * (1 + (1 + 3 * β * K₅) * Kε) * Nq := by
    gcongr
    nlinarith [mul_nonneg (mul_nonneg hβ0 hK₅.le) hKε0]
  have h14 : (2 : ℝ) ≤ 1 + 4 * β := by linarith
  refine ⟨ha'.trans (hε.trans hKε'), hb'.trans (hε.trans hKε'), ?_, ?_⟩
  · refine h191.trans ?_
    rw [mul_assoc]
    exact mul_le_mul h14 hE (by positivity) (by positivity)
  · refine h192.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hE (by positivity)

end SpinGlasses

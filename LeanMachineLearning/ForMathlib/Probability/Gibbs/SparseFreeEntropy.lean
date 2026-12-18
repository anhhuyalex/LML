/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhAddition
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingPairCorrelation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SparseFerromagnet

/-!
# The free entropy of a sparse ferromagnet

The mean free energy `n⁻¹ 𝔼 log Z_n` of the Ising model on `G(n, p n)` with `n p n → c`,
i.i.d. fields `f ≥ h_min > 0` and the coupling `J > 0` (Krzakala–Zdeborová, Section 4.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter unitInterval Finset Function Real
open scoped Topology ENNReal NNReal

namespace SimpleGraph

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
  {J : ℝ}

set_option quotPrecheck false in
/-- The cavity recursion on a Poisson(`c`) number of messages. -/
local notation "𝒯[" c ", " ρ ", " f ", " J "]" =>
  fun ν : Measure ℝ => (((poissonMeasure c).prod ρ).prod
    (Measure.infinitePi fun _ : ℕ => ν)).map
      fun q => artanh (tanh J * tanh (f q.1.2 + ∑ i ∈ range q.1.1, q.2 i))

set_option quotPrecheck false in
/-- The Gibbs average of `g` in the Ising model on `G` with the fields `f (ω ·)`. -/
local notation "⟪" g "⟫[" G ", " f ", " J ", " ω "]" =>
  ∫ x, g x ∂Measure.count.tilted (SimpleGraph.isingEnergy G (fun w => f (ω w)) fun _ => J)

omit [MeasurableSpace Ω] [IsProbabilityMeasure ρ] in
/-- A Gibbs average of a spin lies in `[-1, 1]`. -/
private theorem abs_gibbs_spin_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (J : ℝ)
    (ω : Fin n → Ω) (v : Fin n) : |⟪fun x => ((x v : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 :=
  abs_integral_count_tilted_le_of_forall _ _ fun _ => (abs_unit_intCast _).le

omit [MeasurableSpace Ω] [IsProbabilityMeasure ρ] in
/-- A Gibbs average of a product of two spins lies in `[-1, 1]`. -/
private theorem abs_gibbs_spin_mul_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (J : ℝ) (ω : Fin n → Ω) (a b : Fin n) :
    |⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 :=
  abs_integral_count_tilted_le_of_forall _ _ fun x => by
    rw [abs_mul, abs_unit_intCast, abs_unit_intCast, one_mul]

open Classical in
/-- Adding the edge `ab` changes the mean correlation of `a` and `b` only on the graphs which
already have it, a set of probability `p`. -/
private theorem abs_integral_sup_edge_sub_le {n : ℕ} {a b : Fin n} (hab : a ≠ b) (p : I) (J : ℝ) :
    |(∫ G : SimpleGraph (Fin n), ∫ ω : Fin n → Ω,
        ⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G ⊔ fromEdgeSet {s(a, b)}, f, J, ω]
          ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p)) -
      ∫ G : SimpleGraph (Fin n), ∫ ω : Fin n → Ω,
        (⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] + tanh J) /
          (1 + ⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] * tanh J)
          ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p)| ≤ 2 * p := by
  have he : ¬s(a, b).IsDiag := by simpa using hab
  refine abs_integral_sub_integral_le_of_forall_notMem (p := p) he (C := 2) ?_ ?_
  · intro G hG
    refine integral_congr_ae (.of_forall fun ω => ?_)
    exact G.integral_tilted_isingEnergy_sup_edge hab (fun hadj => hG ((mem_edgeSet G).2 hadj))
        (fun w => f (ω w)) J
  · intro G
    have h1 : ∀ {u : (Fin n → Ω) → ℝ}, (∀ ω, |u ω| ≤ 1) →
        |∫ ω, u ω ∂(Measure.pi fun _ : Fin n => ρ)| ≤ 1 := fun hu => by
      simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => ρ)
        (C := 1) (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hu ω))
    have h2 := h1 (u := fun ω => ⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[
      G ⊔ fromEdgeSet {s(a, b)}, f, J, ω]) fun ω => abs_gibbs_spin_mul_le_one _ J ω a b
    have h3 := h1 (u := fun ω => (⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] +
        tanh J) / (1 + ⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] * tanh J))
      fun ω => abs_add_div_one_add_mul_le_one (abs_gibbs_spin_mul_le_one (f := f) G J ω a b)
        (abs_tanh_lt_one J)
    exact (abs_sub _ _).trans (by linarith)

open Classical in
/-- The mean correlation of two spins after adding the edge between them is at most
`(1 + tanh J) / (1 - tanh J)` times the mean covariance away from the same function of the
magnetizations. -/
private theorem abs_integral_pair_sub_le (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hJ : 0 < J)
    {n : ℕ} (a b : Fin n) (p : I) {Φ : (Fin 2 → ℝ) → ℝ} (hΦm : Measurable Φ)
    (hΦb : ∀ y, |Φ y| ≤ 1) (hΦ : ∀ y : Fin 2 → ℝ, |y 0| ≤ 1 → |y 1| ≤ 1 →
      Φ y = (y 0 * y 1 + tanh J) / (1 + y 0 * y 1 * tanh J)) :
    |(∫ G : SimpleGraph (Fin n), ∫ ω : Fin n → Ω,
        (⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] + tanh J) /
          (1 + ⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] * tanh J)
          ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p)) -
      ∫ G : SimpleGraph (Fin n), ∫ ω : Fin n → Ω,
        Φ (fun j => ⟪fun x => ((x (![a, b] j) : ℤˣ) : ℝ)⟫[G, f, J, ω])
          ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p)| ≤
      (1 + tanh J) / (1 - tanh J) * ∫ G : SimpleGraph (Fin n), ∫ ω : Fin n → Ω,
        (⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] -
          ⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω])
          ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p) := by
  have htJ : 0 < tanh J := by simpa using Real.strictMono_tanh hJ
  have htJ1 : tanh J < 1 := tanh_lt_one J
  have hL0 : 0 ≤ (1 + tanh J) / (1 - tanh J) := div_nonneg (by linarith) (by linarith)
  have hmeas : ∀ (G : SimpleGraph (Fin n)) (g : (Fin n → ℤˣ) → ℝ),
      Measurable fun ω : Fin n → Ω => ⟪g⟫[G, f, J, ω] := fun G g =>
    G.measurable_integral_tilted_isingEnergy (h := fun (ω : Fin n → Ω) w => f (ω w))
      (fun w => hf.comp (measurable_pi_apply w)) (fun _ => J) g
  have hgm : Measurable fun c : ℝ => (c + tanh J) / (1 + c * tanh J) :=
    (measurable_id.add_const _).div (measurable_const.add (measurable_id.mul_const _))
  have hgks : ∀ (G : SimpleGraph (Fin n)) (ω : Fin n → Ω),
      ⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] ≤
        ⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] := fun G ω =>
    G.integral_tilted_isingEnergy_mul_integral_le (h := fun w => f (ω w)) (fun w => hf0 _)
      (fun _ _ => hJ.le) (Pi.evalMonoidHom (fun _ => ℤˣ) a) (Pi.evalMonoidHom (fun _ => ℤˣ) b)
  have hcov : ∀ (G : SimpleGraph (Fin n)) (ω : Fin n → Ω),
      |⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] -
          ⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤
        2 := fun G ω => by
    have h1 := abs_gibbs_spin_mul_le_one (f := f) G J ω a b
    have h2 : |⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω]|
        ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_gibbs_spin_le_one (f := f) G J ω a)).trans
        (abs_gibbs_spin_le_one (f := f) G J ω b)
    exact (abs_sub _ _).trans (by linarith)
  have hmp : ∀ (G : SimpleGraph (Fin n)) (ω : Fin n → Ω),
      Φ (fun j => ⟪fun x => ((x (![a, b] j) : ℤˣ) : ℝ)⟫[G, f, J, ω]) =
        (⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] +
          tanh J) / (1 + ⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] *
            ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] * tanh J) := fun G ω =>
    hΦ _ (abs_gibbs_spin_le_one (f := f) G J ω a) (abs_gibbs_spin_le_one (f := f) G J ω b)
  refine le_of_le_of_eq (abs_integral_integral_sub_le (ρ := ρ) p (C := 1 + 2 * ((1 + tanh J) /
    (1 - tanh J)))
    (F := fun G ω => (⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] + tanh J) /
      (1 + ⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] * tanh J))
    (F' := fun G ω => Φ (fun j => ⟪fun x => ((x (![a, b] j) : ℤˣ) : ℝ)⟫[G, f, J, ω]))
    (H := fun G ω => (1 + tanh J) / (1 - tanh J) *
      (⟪fun x => ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω] -
        ⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω]))
    (fun G => hgm.comp (hmeas G _)) (fun G => hΦm.comp (.of_eval fun j => hmeas G _))
    (fun G => (((hmeas G _).sub ((hmeas G _).mul (hmeas G _))).const_mul _))
    (fun G ω => (abs_add_div_one_add_mul_le_one (abs_gibbs_spin_mul_le_one (f := f) G J ω a b)
      (abs_tanh_lt_one J)).trans (by nlinarith))
    (fun G ω => (hΦb _).trans (by nlinarith))
    (fun G ω => by
      rw [abs_mul, abs_of_nonneg hL0]
      nlinarith [hcov G ω])
    (fun G ω => ?_)) ?_
  · rw [hmp G ω]
    have h1 := (abs_le.1 (abs_gibbs_spin_mul_le_one (f := f) G J ω a b)).1
    have h2 : |⟪fun x => ((x a : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x b : ℤˣ) : ℝ)⟫[G, f, J, ω]|
        ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_gibbs_spin_le_one (f := f) G J ω a)).trans
        (abs_gibbs_spin_le_one (f := f) G J ω b)
    refine (abs_add_div_one_add_mul_sub_le h1 (abs_le.1 h2).1 htJ.le htJ1).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 (hgks G ω))]
  · simp only [integral_const_mul]

open Classical in
/-- **The correlation of the ends of a new edge in a sparse ferromagnet**: if the cavity recursion
converges to `ν` from both boundaries, the mean correlation of two distinct vertices `i n`, `k n`
after adding the edge between them tends to `𝔼 (m m' + tanh J) / (1 + m m' tanh J)`, with `m, m'`
i.i.d. of law `tanh z / tanh J`, `z ∼ ν`. -/
theorem tendsto_integral_pair_binomialRandom (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I} (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hνI : ν (Set.Icc 0 J) = 1)
    (h : ∀ b ∈ ({0, J} : Set ℝ), ∀ φ : ℝ → ℝ, (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) →
      (∃ L, LipschitzWith L φ) → Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, J]^[l]
        (Measure.dirac b))) atTop (𝓝 (∫ z, φ z ∂ν)))
    (i k : ∀ n, Fin (n + 1)) (hik : ∀ᶠ n in atTop, i n ≠ k n) :
    Tendsto (fun n => ∫ G : SimpleGraph (Fin (n + 1)), ∫ ω : Fin (n + 1) → Ω,
        ⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[
          G ⊔ fromEdgeSet {s(i n, k n)}, f, J, ω]
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (∫ z : Fin 2 → ℝ, (tanh (z 0) / tanh J * (tanh (z 1) / tanh J) + tanh J) /
        (1 + tanh (z 0) / tanh J * (tanh (z 1) / tanh J) * tanh J) ∂Measure.pi fun _ => ν)) := by
  have htJ : 0 < tanh J := by simpa using Real.strictMono_tanh hJ
  have htJ1 : tanh J < 1 := tanh_lt_one J
  have hgb : ∀ c : ℝ, |c| ≤ 1 → |(c + tanh J) / (1 + c * tanh J)| ≤ 1 := fun c hc =>
    abs_add_div_one_add_mul_le_one hc (by rwa [abs_of_pos htJ])
  have hgL : ∀ c c' : ℝ, -1 ≤ c → -1 ≤ c' → |(c + tanh J) / (1 + c * tanh J) -
      (c' + tanh J) / (1 + c' * tanh J)| ≤ (1 + tanh J) / (1 - tanh J) * |c - c'| :=
    fun c c' hc hc' => abs_add_div_one_add_mul_sub_le hc hc' htJ.le htJ1
  have hL0 : 0 ≤ (1 + tanh J) / (1 - tanh J) := div_nonneg (by linarith) (by linarith)
  obtain ⟨cl, hcl⟩ : ∃ cl : ℝ → ℝ, cl = fun a => max (-1) (min a 1) := ⟨_, rfl⟩
  have hcl1 : ∀ a, |cl a| ≤ 1 := fun a => by
    rw [hcl, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcl_id : ∀ a, |a| ≤ 1 → cl a = a := fun a ha => by
    rw [hcl]
    obtain ⟨h1, h2⟩ := abs_le.1 ha
    simp only [min_eq_left h2, max_eq_right h1]
  have hcl_lip : LipschitzWith 1 cl := by
    rw [hcl]
    exact (LipschitzWith.id.min_const 1).const_max (-1)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin 2 → ℝ) → ℝ, Φ = fun y => (cl (y 0) * cl (y 1) + tanh J) /
      (1 + cl (y 0) * cl (y 1) * tanh J) := ⟨_, rfl⟩
  have hprod : ∀ a b : ℝ, |cl a * cl b| ≤ 1 := fun a b => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hcl1 a)).trans (hcl1 b)
  have hΦb : ∀ y, |Φ y| ≤ 1 := fun y => by
    rw [hΦ]
    exact hgb _ (hprod _ _)
  have hΦlip : LipschitzWith (Real.toNNReal (2 * ((1 + tanh J) / (1 - tanh J)))) Φ := by
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, hΦ]
    have hy := dist_le_pi_dist y y' 0
    have hy' := dist_le_pi_dist y y' 1
    rw [Real.dist_eq] at hy hy'
    have h1 := hgL (cl (y 0) * cl (y 1)) (cl (y' 0) * cl (y' 1)) (abs_le.1 (hprod _ _)).1
      (abs_le.1 (hprod _ _)).1
    refine h1.trans ?_
    rw [mul_assoc, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    have h2 : cl (y 0) * cl (y 1) - cl (y' 0) * cl (y' 1) =
        (cl (y 0) - cl (y' 0)) * cl (y 1) + cl (y' 0) * (cl (y 1) - cl (y' 1)) := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hl : ∀ a b, |cl a - cl b| ≤ |a - b| := fun a b => by
      simpa [Real.dist_eq] using hcl_lip.dist_le_mul a b
    have h3 := mul_le_mul (hl (y 0) (y' 0)) (hcl1 (y 1)) (abs_nonneg _) (abs_nonneg _)
    have h4 := mul_le_mul (hcl1 (y' 0)) (hl (y 1) (y' 1)) (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg (y 0 - y' 0), abs_nonneg (y 1 - y' 1)]
  have hmag := tendsto_integral_magnetization_binomialRandom hf hf0 hJ hp h
    (e := fun n => ![i n, k n]) (m := 2) (by
      filter_upwards [hik] with n hn
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all) hΦlip hΦb
  have hcov := tendsto_integral_covariance_binomialRandom hf hf0 hJ hp h i k hik
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    have := hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    field_simp
  -- the limit is the integral of `Φ`
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) J :=
    (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hνI))
  have hlim : ∫ z : Fin 2 → ℝ, (tanh (z 0) / tanh J * (tanh (z 1) / tanh J) + tanh J) /
        (1 + tanh (z 0) / tanh J * (tanh (z 1) / tanh J) * tanh J) ∂Measure.pi (fun _ => ν) =
      ∫ z : Fin 2 → ℝ, Φ (fun j => tanh (z j) / tanh J) ∂Measure.pi fun _ => ν := by
    refine integral_congr_ae ?_
    have hz : ∀ᵐ z ∂(Measure.pi fun _ : Fin 2 => ν), ∀ j, z j ∈ Set.Icc (0 : ℝ) J := by
      rw [ae_all_iff]
      intro j
      exact (measurePreserving_eval (fun _ : Fin 2 => ν) j).quasiMeasurePreserving.ae hae
    filter_upwards [hz] with z hz
    have hm : ∀ j, |tanh (z j) / tanh J| ≤ 1 := fun j => by
      have h0 := Real.strictMono_tanh.monotone (hz j).1
      have h1 := Real.strictMono_tanh.monotone (hz j).2
      rw [Real.tanh_zero] at h0
      rw [abs_of_nonneg (div_nonneg h0 htJ.le), div_le_one htJ]
      exact h1
    rw [hΦ]
    simp only [hcl_id _ (hm 0), hcl_id _ (hm 1)]
  rw [hlim]
  have hΦ' : ∀ y : Fin 2 → ℝ, |y 0| ≤ 1 → |y 1| ≤ 1 →
      Φ y = (y 0 * y 1 + tanh J) / (1 + y 0 * y 1 * tanh J) := fun y h0 h1 => by
    rw [hΦ]
    simp only [hcl_id _ h0, hcl_id _ h1]
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℕ → ℝ, Cn = fun n =>
      ∫ G : SimpleGraph (Fin (n + 1)), ∫ ω : Fin (n + 1) → Ω,
      (⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] -
        ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] *
          ⟪fun x => ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω]) ∂(Measure.pi fun _ => ρ)
        ∂G(Fin (n + 1), p (n + 1)) := ⟨_, rfl⟩
  have hcov' : Tendsto Cn atTop (𝓝 0) := by rw [hCn]; exact hcov
  have hg0 := (((hp0.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
    (hcov'.const_mul ((1 + tanh J) / (1 - tanh J)))).add
    (tendsto_iff_dist_tendsto_zero.1 hmag)
  rw [mul_zero, mul_zero, add_zero, add_zero] at hg0
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun n => dist_nonneg) ?_ hg0)
  filter_upwards [hik] with n hn
  have h1 := abs_integral_sup_edge_sub_le (ρ := ρ) (f := f) hn (p (n + 1)) J
  have h2 := abs_integral_pair_sub_le (ρ := ρ) hf hf0 hJ (i n) (k n) (p (n + 1))
    (Φ := Φ) hΦlip.continuous.measurable hΦb hΦ'
  rw [hCn] at *
  exact (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((Real.dist_eq _ _).le.trans h1)
    ((Real.dist_eq _ _).le.trans h2)) le_rfl)

open Classical in
/-- **The free entropy of the sparse ferromagnet** (thermodynamic integration): if, for every
coupling `x > 0`, the cavity recursion converges to `ν x` from both boundaries, the mean free
energy per vertex converges to
`𝔼 log (2 cosh (f ω)) + ∫ x ∈ [0, J], (c / 2) 𝔼 (m m' + tanh x) / (1 + m m' tanh x)`,
where `m, m'` are i.i.d. of law `tanh z / tanh x`, `z ∼ ν x`. -/
theorem tendsto_integral_integral_log_sum_exp_binomialRandom (hf : Measurable f)
    (hfi : Integrable f ρ) (hf0 : ∀ ω, 0 ≤ f ω) (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {ν : ℝ → Measure ℝ}
    (hν : ∀ x, 0 < x → IsProbabilityMeasure (ν x)) (hνI : ∀ x, 0 < x → ν x (Set.Icc 0 x) = 1)
    (h : ∀ x, 0 < x → ∀ b ∈ ({0, x} : Set ℝ), ∀ φ : ℝ → ℝ,
      (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) → (∃ L, LipschitzWith L φ) →
      Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, x]^[l] (Measure.dirac b))) atTop
        (𝓝 (∫ z, φ z ∂ν x))) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * ∫ G : SimpleGraph (Fin (n + 1)),
        ∫ ω : Fin (n + 1) → Ω, Real.log (∑ x, Real.exp
          (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ)
          ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ + ∫ x in (0 : ℝ)..J, (c / 2 : ℝ) *
        ∫ z : Fin 2 → ℝ, (tanh (z 0) / tanh x * (tanh (z 1) / tanh x) + tanh x) /
          (1 + tanh (z 0) / tanh x * (tanh (z 1) / tanh x) * tanh x)
          ∂Measure.pi fun _ => ν x)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, κ = fun n =>
      ((n + 1 : ℕ) : ℝ)⁻¹ * ((p (n + 1) : ℝ) * ((n + 1).choose 2 : ℝ)) := ⟨_, rfl⟩
  have hκ0 : ∀ n, 0 ≤ κ n := fun n => by
    rw [hκ]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (mul_nonneg (p _).2.1 (Nat.cast_nonneg _))
  have hp1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * p (n + 1)) atTop (𝓝 c) :=
    hp.comp (tendsto_add_atTop_nat 1)
  have hp0 : Tendsto (fun n : ℕ => (p (n + 1) : ℝ)) atTop (𝓝 0) := by
    have := hp1.mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    field_simp
  have hκ_lim : Tendsto κ atTop (𝓝 ((c : ℝ) / 2)) := by
    have := (hp1.sub hp0).div_const 2
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hκ]
    simp only [Nat.cast_choose_two]
    push_cast
    field_simp
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ → ℝ, T = fun n x => ∫ G : SimpleGraph (Fin (n + 1)),
      ∫ ω : Fin (n + 1) → Ω, ⟪fun y => ((y 0 : ℤˣ) : ℝ) * ((y (Fin.last n) : ℤˣ) : ℝ)⟫[
        G ⊔ fromEdgeSet {s(0, Fin.last n)}, f, x, ω] ∂(Measure.pi fun _ => ρ)
        ∂G(Fin (n + 1), p (n + 1)) := ⟨_, rfl⟩
  have hab : ∀ n, 0 < n → (0 : Fin (n + 1)) ≠ Fin.last n := fun n hn => by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  have hFTC : ∀ n, 0 < n → ((n + 1 : ℕ) : ℝ)⁻¹ * ∫ G : SimpleGraph (Fin (n + 1)),
      ∫ ω : Fin (n + 1) → Ω, Real.log (∑ x, Real.exp
        (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ)
        ∂G(Fin (n + 1), p (n + 1)) =
      ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ + ∫ x in (0 : ℝ)..J, κ n * T n x := fun n hn => by
    rw [integral_integral_log_sum_exp_isingEnergy_eq (V := Fin (n + 1)) hf hfi (p (n + 1)) J
      (hab n hn), Fintype.card_fin, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hκ, hT]
    ring
  have hlim : Tendsto (fun n => ∫ x in (0 : ℝ)..J, κ n * T n x) atTop (𝓝 (∫ x in (0 : ℝ)..J,
      (c / 2 : ℝ) * ∫ z : Fin 2 → ℝ, (tanh (z 0) / tanh x * (tanh (z 1) / tanh x) + tanh x) /
        (1 + tanh (z 0) / tanh x * (tanh (z 1) / tanh x) * tanh x) ∂Measure.pi fun _ => ν x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (c : ℝ) / 2 + 1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have := measurable_mul_integral_integral_integral_pair (ρ := ρ) hf hfi (p (n + 1))
        (hab n hn)
      refine (this.const_mul (((n + 1 : ℕ) : ℝ)⁻¹)).aestronglyMeasurable.congr (.of_forall ?_)
      intro x
      simp only [hκ, hT, Fintype.card_fin, mul_assoc]
    · filter_upwards [hκ_lim.eventually (Iio_mem_nhds (by linarith : (c : ℝ) / 2 < c / 2 + 1))]
        with n hn
      refine .of_forall fun x _ => ?_
      have hT1 : |T n x| ≤ 1 := by
        rw [hT]
        exact abs_integral_integral_integral_pair_le_one (ρ := ρ) (f := f) (p (n + 1)) x 0
          (Fin.last n)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ0 n)]
      exact (mul_le_of_le_one_right (hκ0 n) hT1).trans hn.le
    · refine .of_forall fun x hx => ?_
      rw [Set.uIoc_of_le hJ.le] at hx
      have := hν x hx.1
      rw [hT]
      exact hκ_lim.mul (tendsto_integral_pair_binomialRandom hf hf0 hx.1 hp (hνI x hx.1)
        (h x hx.1) (fun n => 0) (fun n => Fin.last n)
        (by filter_upwards [eventually_gt_atTop 0] with n hn using hab n hn))
  refine (hlim.const_add _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hFTC n hn).symm

end SimpleGraph

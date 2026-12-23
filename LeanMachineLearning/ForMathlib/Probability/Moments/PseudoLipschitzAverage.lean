/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import Mathlib

/-!
# Averages of functions of quadratic growth

Empirical averages of bounded Lipschitz functions do not see a few very large entries, so they do
not determine the averages of functions of quadratic growth. They do once the empirical second
moments converge too. This is convergence in the Wasserstein distance of order `2`, stated here for
random empirical measures and convergence in probability.

A function `ψ (t, v)` is called pseudo-Lipschitz of order `2` in `t`, uniformly in `v`, when
`|ψ (t, v) - ψ (t', v)| ≤ L (1 + ‖t‖ + ‖t'‖) ‖t - t'‖`.

## Main results

* `MeasureTheory.tendsto_measureReal_average_of_pseudoLipschitz`: bounded Lipschitz averages and
  second moments converge, hence pseudo-Lipschitz averages converge.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped NNReal

namespace MeasureTheory

section Clamp

variable {A : Type*} [Fintype A] (T : ℝ)

/-- The coordinates of `t` cut off at the level `T`. -/
local notation "cl[" t "]" => (fun a => max (-T) (min (t a) T))

private theorem lipschitzWith_cl : LipschitzWith 1 fun t : A → ℝ => cl[t] := by
  refine LipschitzWith.of_dist_le_mul fun t t' => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun a => ?_
  refine le_trans ?_ (dist_le_pi_dist t t' a)
  simpa only [max_comm (-T), Real.dist_eq] using abs_max_min_sub_max_min_le T (-T) (t a) (t' a)

/-- The sum of the squares cut off at `T² / 2`. -/
local notation "W[" t "]" => (∑ a, min (t a ^ 2) (T ^ 2 / 2))

/-- Cutting off the arguments of a function of quadratic growth costs at most a multiple of the
part of the second moment beyond the level. -/
private theorem abs_sub_comp_cl_le {ψ : (A → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hψ : ∀ t, |ψ t| ≤ C * (1 + ∑ a, t a ^ 2)) (t : A → ℝ) :
    |ψ t - ψ cl[t]| ≤ 4 * C * (1 + Fintype.card A) * (∑ a, t a ^ 2 - W[t]) := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hterm (a : A) : 0 ≤ t a ^ 2 - min (t a ^ 2) (T ^ 2 / 2) :=
    sub_nonneg.2 (min_le_left _ _)
  have hgap : 0 ≤ ∑ a, t a ^ 2 - W[t] := by
    rw [← sum_sub_distrib]
    exact sum_nonneg fun a _ => hterm a
  by_cases h : ∀ a, |t a| ≤ T
  · have : cl[t] = t := funext fun a => by
      rw [min_eq_left (abs_le.1 (h a)).2, max_eq_right (abs_le.1 (h a)).1]
    rw [this, sub_self, abs_zero]
    exact mul_nonneg (by positivity) hgap
  obtain ⟨a₀, ha₀⟩ := not_forall.1 h
  have : Nonempty A := ⟨a₀⟩
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun a => t a ^ 2) univ_nonempty
  have hmT : T ^ 2 ≤ t m ^ 2 :=
    le_trans (sq_le_sq.2 (by rw [abs_of_nonneg hT0]; exact (not_le.1 ha₀).le))
      (hm a₀ (mem_univ _))
  have hV : ∑ a, t a ^ 2 ≤ Fintype.card A * t m ^ 2 := by
    simpa using sum_le_card_nsmul univ (fun a => t a ^ 2) (t m ^ 2) hm
  have hlow : t m ^ 2 / 2 ≤ ∑ a, t a ^ 2 - W[t] := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (single_le_sum (fun a _ => hterm a) (mem_univ m))
    have := min_le_right (t m ^ 2) (T ^ 2 / 2)
    linarith
  have hcl : ∑ a, cl[t] a ^ 2 ≤ ∑ a, t a ^ 2 := sum_le_sum fun a _ =>
    sq_le_sq.2 (by simpa only [min_comm T] using abs_max_neg_min_left_le_abs hT0 (t a))
  have h1 : |ψ t - ψ cl[t]| ≤ 2 * C * (1 + ∑ a, t a ^ 2) :=
    (abs_sub _ _).trans ((add_le_add (hψ _) ((hψ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcl) hC))).trans_eq (by ring))
  have h2 : 1 + ∑ a, t a ^ 2 ≤ 2 * (1 + Fintype.card A) * (∑ a, t a ^ 2 - W[t]) := by
    have h3 : (1 : ℝ) ≤ t m ^ 2 := le_trans (one_le_pow₀ hT) hmT
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    have : 2 * (1 + (Fintype.card A : ℝ)) * (t m ^ 2 / 2) =
        t m ^ 2 + Fintype.card A * t m ^ 2 := by ring
    linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))


/-- The truncated sum of squares is Lipschitz. -/
private theorem lipschitzWith_sum_min_sq (hT0 : 0 ≤ T) :
    LipschitzWith (∑ _a : A, 2 * T.toNNReal) fun t : A → ℝ => W[t] := by
  have h1 (a : A) : LipschitzWith (2 * T.toNNReal)
      fun x : A → ℝ => min (x a ^ 2) (T ^ 2 / 2) := by
    have h2 : (fun x : A → ℝ => min (x a ^ 2) (T ^ 2 / 2)) =
        fun x => min (cl[x] a ^ 2) (T ^ 2 / 2) := by
      funext x
      rcases le_total (|x a|) T with h | h
      · simp only [min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
      have h3 : cl[x] a ^ 2 = T ^ 2 := by
        rcases le_abs.1 h with h | h
        · simp only [min_eq_right h, max_eq_right (neg_le_self hT0)]
        · have h' : x a ≤ -T := le_neg_of_le_neg h
          simp only [max_eq_left ((min_le_left _ _).trans h'), neg_sq]
      have h4 : T ^ 2 ≤ x a ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hT0])
      rw [h3, min_eq_right (by linarith [sq_nonneg T]), min_eq_right (by linarith [sq_nonneg T])]
    rw [h2]
    refine LipschitzWith.min_const (LipschitzWith.of_dist_le_mul fun x x' => ?_) _
    have h5 : dist (cl[x] a) (cl[x'] a) ≤ dist x x' := (dist_le_pi_dist _ _ a).trans
      (by simpa using (lipschitzWith_cl (A := A) T).dist_le_mul x x')
    have h6 : |cl[x] a + cl[x'] a| ≤ 2 * T := (abs_add_le _ _).trans
      ((add_le_add (abs_max_neg_min_right_le hT0 _)
        (abs_max_neg_min_right_le hT0 _)).trans_eq (by ring))
    rw [Real.dist_eq, sq_sub_sq, abs_mul, NNReal.coe_mul, NNReal.coe_two,
      Real.coe_toNNReal _ hT0]
    exact mul_le_mul h6 (by rwa [← Real.dist_eq]) (abs_nonneg _) (by positivity)
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [NNReal.coe_sum, sum_mul]
  exact (dist_sum_sum_le _ _ _).trans (sum_le_sum fun a _ => (h1 a).dist_le_mul x x')

/-- A pseudo-Lipschitz function of the truncated arguments is Lipschitz. -/
private theorem lipschitzWith_comp_cl (hT0 : 0 ≤ T) {f : (A → ℝ) → ℝ} {L : ℝ≥0}
    (hf : ∀ x x', |f x - f x'| ≤ L * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) :
    LipschitzWith (L * (1 + 2 * T).toNNReal) fun t : A → ℝ => f cl[t] := by
  have hn (x : A → ℝ) : ‖cl[x]‖ ≤ T :=
    (pi_norm_le_iff_of_nonneg hT0).2 fun a => abs_max_neg_min_right_le hT0 _
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  have h12 : (0 : ℝ) ≤ 1 + 2 * T := by positivity
  rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ h12, dist_eq_norm]
  refine (hf _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg) ?_
    (norm_nonneg _) (by positivity))
  · linarith [hn x, hn x']
  · simpa [dist_eq_norm] using (lipschitzWith_cl (A := A) T).dist_le_mul x x'

end Clamp

/-- Averages of two families whose difference is controlled termwise. -/
private theorem abs_mean_sub_mean_le {ι : Type*} [Fintype ι] {f g u v : ι → ℝ} {K c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, |f i - g i| ≤ K * (u i - v i)) :
    |c * ∑ i, f i - c * ∑ i, g i| ≤ K * (c * ∑ i, u i - c * ∑ i, v i) := by
  rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib, abs_mul, abs_of_nonneg hc,
    mul_left_comm K, mul_sum univ _ K]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => h i)) hc

/-- Integrals of two functions whose difference is controlled pointwise. -/
private theorem abs_integral_sub_integral_le {Q : Type*} [MeasurableSpace Q] {ρ : Measure Q}
    {f g u v : Q → ℝ} {K : ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ) (hu : Integrable u ρ)
    (hv : Integrable v ρ) (h : ∀ q, |f q - g q| ≤ K * (u q - v q)) :
    |∫ q, f q ∂ρ - ∫ q, g q ∂ρ| ≤ K * (∫ q, u q ∂ρ - ∫ q, v q ∂ρ) := by
  rw [← integral_sub hf hg, ← integral_sub hu hv, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((hu.sub hv).const_mul K) (ae_of_all _ h)

/-- The bookkeeping of the truncation argument: `a, b, c, d` are empirical quantities and
`a', b', c', d'` their limits. -/
private theorem abs_sub_lt_of_truncation {a a' b b' c c' d d' K ε : ℝ} (hK : 0 < K)
    (ha : |a - b| ≤ K * (c - d)) (ha' : |a' - b'| ≤ K * (c' - d'))
    (hb : |b - b'| < ε / 6) (hc : |c - c'| < ε / (6 * K)) (hd : |d - d'| < ε / (6 * K))
    (htail : 2 * K * (c' - d') < ε / 2) : |a - a'| < ε := by
  have h6 : K * (ε / (6 * K)) = ε / 6 := by field_simp
  have h1 := mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hc) hK
  have h2 := mul_lt_mul_of_pos_left ((neg_le_abs _).trans_lt hd) hK
  rw [h6] at h1 h2
  have h3 := abs_le.1 ha
  have h4 := abs_le.1 ha'
  have h5 := abs_lt.1 hb
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith

/-- The second moment beyond the level tends to zero. -/
private theorem tendsto_integral_sum_sq_sub_min {A Q : Type*} [Fintype A] [MeasurableSpace Q]
    {ρ : Measure Q} {X : Q → A → ℝ} (hX : ∀ a, MemLp (fun q => X q a) 2 ρ) :
    Tendsto (fun k : ℕ => ∫ q, (∑ a, X q a ^ 2 - ∑ a, min (X q a ^ 2) ((k : ℝ) ^ 2 / 2)) ∂ρ)
      atTop (𝓝 0) := by
  have hXm (a : A) : AEMeasurable (fun q => X q a) ρ := (hX a).aestronglyMeasurable.aemeasurable
  have h := tendsto_integral_of_dominated_convergence (μ := ρ) (f := fun _ => (0 : ℝ))
    (F := fun (k : ℕ) q => ∑ a, X q a ^ 2 - ∑ a, min (X q a ^ 2) ((k : ℝ) ^ 2 / 2))
    (fun q => ∑ a, X q a ^ 2) (fun k => by fun_prop)
    (integrable_finsetSum _ fun a _ => (hX a).integrable_sq) (fun k => ae_of_all _ fun q => ?_)
    (ae_of_all _ fun q => ?_)
  · simpa using h
  · have h0 : 0 ≤ ∑ a, min (X q a ^ 2) ((k : ℝ) ^ 2 / 2) :=
      sum_nonneg fun a _ => le_min (sq_nonneg _) (by positivity)
    have h1 : ∑ a, min (X q a ^ 2) ((k : ℝ) ^ 2 / 2) ≤ ∑ a, X q a ^ 2 :=
      sum_le_sum fun a _ => min_le_left _ _
    rw [Real.norm_of_nonneg (sub_nonneg.2 h1)]
    linarith
  · have hk : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ k : ℕ in atTop, ∀ a, X q a ^ 2 ≤ (k : ℝ) ^ 2 / 2 :=
      eventually_all.2 fun a => hk.eventually_ge_atTop _
    filter_upwards [hev] with k hk
    rw [sum_congr rfl fun a _ => min_eq_left (hk a), sub_self]

/-- Three deviations in probability that control a fourth one. -/
private theorem tendsto_measureReal_of_subset_union₃ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {s t u v : ∀ n, Set (Ω n)}
    (h : ∀ n, s n ⊆ t n ∪ u n ∪ v n) (ht : Tendsto (fun n => (P n).real (t n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => (P n).real (u n)) atTop (𝓝 0))
    (hv : Tendsto (fun n => (P n).real (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).real (s n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (by simpa using (ht.add hu).add hv)
  exact (measureReal_mono (h n)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

/-- **Convergence of averages of pseudo-Lipschitz functions**: let the entries `t i : A → ℝ` carry
labels `s i`. If the averages of every bounded function of `(t i, s i)` which is Lipschitz in
`t i` converge in probability to its expectation under `(X, Y)`, and the average of `∑ a, t i a ^ 2`
converges in probability to the second moment of `X`, then so do the averages of every function of
quadratic growth which is pseudo-Lipschitz in `t i`. -/
theorem tendsto_measureReal_average_of_pseudoLipschitz {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {A S Q : Type*} [Fintype A] [MeasurableSpace S]
    [MeasurableSpace Q] {ρ : Measure Q} [IsFiniteMeasure ρ] {t : ∀ n, Ω n → ι n → A → ℝ}
    {s : ∀ n, Ω n → ι n → S} {X : Q → A → ℝ} {Y : Q → S}
    (hX : ∀ a, MemLp (fun q => X q a) 2 ρ) (hY : Measurable Y)
    (hbdd : ∀ φ : (A → ℝ) × S → ℝ, Measurable φ → (∃ C : ℝ, ∀ p, |φ p| ≤ C) →
      (∃ L : ℝ≥0, ∀ v, LipschitzWith L fun x => φ (x, v)) → ∀ ε > 0,
      Tendsto (fun n => (P n).real {ω | ε ≤
        |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, φ (t n ω i, s n ω i) - ∫ q, φ (X q, Y q) ∂ρ|})
        atTop (𝓝 0))
    (hsq : ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε ≤
      |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ∑ a, t n ω i a ^ 2 - ∫ q, ∑ a, X q a ^ 2 ∂ρ|})
      atTop (𝓝 0))
    {ψ : (A → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ} (hC : 0 ≤ C)
    (hψC : ∀ x v, |ψ (x, v)| ≤ C * (1 + ∑ a, x a ^ 2)) {L : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ L * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => (P n).real {ω | ε ≤
      |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (t n ω i, s n ω i) - ∫ q, ψ (X q, Y q) ∂ρ|})
      atTop (𝓝 0) := by
  set K : ℝ := 4 * C * (1 + Fintype.card A) + 1 with hK
  have hK0 : 0 < K := by positivity
  have htail := (tendsto_integral_sum_sq_sub_min (ρ := ρ) hX).const_mul (2 * K)
  obtain ⟨k, hk, hk1⟩ := ((htail.eventually_lt_const (u := ε / 2) (by simpa using half_pos hε)).and
    (eventually_ge_atTop 1)).exists
  have hT : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set T : ℝ := (k : ℝ)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  set W := fun x : A → ℝ => ∑ a, min (x a ^ 2) (T ^ 2 / 2) with hW
  set φ := fun p : (A → ℝ) × S => ψ (fun a => max (-T) (min (p.1 a) T), p.2) with hφ
  have hWm : Measurable W := by fun_prop
  have hrem (x : A → ℝ) (v : S) : |ψ (x, v) - φ (x, v)| ≤ K * (∑ a, x a ^ 2 - W x) :=
    (abs_sub_comp_cl_le T (ψ := fun x => ψ (x, v)) hC hT (fun x => hψC x v) x).trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (sub_nonneg.2 (sum_le_sum fun a _ => min_le_left _ _)))
  have hφm : Measurable φ := hψm.comp
    (((lipschitzWith_cl (A := A) T).continuous.measurable.comp measurable_fst).prodMk
      measurable_snd)
  have hφC (p) : |φ p| ≤ C * (1 + ∑ _a : A, T ^ 2) :=
    (hψC _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum fun a _ =>
      sq_le_sq.2 ((abs_max_neg_min_right_le hT0 _).trans (le_abs_self T)))) hC)
  have hWC (x : A → ℝ) : |W x| ≤ ∑ _a : A, T ^ 2 / 2 :=
    (abs_of_nonneg (sum_nonneg fun a _ => le_min (sq_nonneg _) (by positivity))).trans_le
      (sum_le_sum fun a _ => min_le_right _ _)
  have h1 := hbdd φ hφm ⟨_, hφC⟩ ⟨_, fun v =>
    lipschitzWith_comp_cl T hT0 (f := fun x => ψ (x, v)) fun x x' => hψL x x' v⟩ (ε / 6)
    (by positivity)
  have h2 := hbdd (fun p => W p.1) (hWm.comp measurable_fst) ⟨_, fun p => hWC p.1⟩
    ⟨_, fun _ => lipschitzWith_sum_min_sq T hT0⟩ (ε / (6 * K)) (by positivity)
  have h3 := hsq (ε / (6 * K)) (by positivity)
  refine tendsto_measureReal_of_subset_union₃ (fun n ω hω => ?_) h1 h2 h3
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
  obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
  have hVi : Integrable (fun q => ∑ a, X q a ^ 2) ρ :=
    integrable_finsetSum _ fun a _ => (hX a).integrable_sq
  have hXm : AEMeasurable X ρ :=
    AEMeasurable.of_eval fun a => (hX a).aestronglyMeasurable.aemeasurable
  have hWi : Integrable (fun q => W (X q)) ρ :=
    .of_bound (hWm.comp_aemeasurable hXm).aestronglyMeasurable _ (ae_of_all _ fun q => hWC _)
  have hφi : Integrable (fun q => φ (X q, Y q)) ρ :=
    .of_bound (hφm.comp_aemeasurable (hXm.prodMk hY.aemeasurable)).aestronglyMeasurable _
      (ae_of_all _ fun q => hφC _)
  have hψi : Integrable (fun q => ψ (X q, Y q)) ρ :=
    .mono' (((integrable_const 1).add hVi).const_mul C) (hψm.comp_aemeasurable
      (hXm.prodMk hY.aemeasurable)).aestronglyMeasurable (ae_of_all _ fun q => hψC _ _)
  exact hω.not_gt (abs_sub_lt_of_truncation hK0
    (abs_mean_sub_mean_le (inv_nonneg.2 (Nat.cast_nonneg _)) fun i => hrem _ _)
    (abs_integral_sub_integral_le hψi hφi hVi hWi fun q => hrem _ _) c1 c3 c2
    (integral_sub hVi hWi ▸ hk))

end MeasureTheory

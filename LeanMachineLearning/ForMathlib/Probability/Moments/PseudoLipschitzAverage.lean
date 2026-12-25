/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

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
* `MeasureTheory.abs_average_sub_le_of_pseudoLipschitz`: pseudo-Lipschitz averages of families
  which are close in mean square are close.
* `MeasureTheory.abs_average_sub_le_of_norm_sub_le`: the same for coordinates of close vectors.
* `MeasureTheory.abs_sum_sq_add_sub_le`: the sum of squares plus a pseudo-Lipschitz function.
* `MeasureTheory.pseudoLipschitz_sum_sq`: a sum of squares of Lipschitz functions of linear growth
  is pseudo-Lipschitz of quadratic growth.

## References

The class of pseudo-Lipschitz functions is the one used for state evolution:

* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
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
    sq_le_sq.2 (by simpa only [min_comm T] using TauCeti.abs_max_min_le_abs hT0 (t a))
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
  rw [← integral_sub hu hv, ← integral_const_mul]
  exact norm_integral_sub_integral_le_of_norm_sub_le hf hg ((hu.sub hv).const_mul K)
    (ae_of_all _ h)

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

/-- **Pseudo-Lipschitz averages of families close in mean square are close.** -/
theorem abs_average_sub_le_of_pseudoLipschitz {ι E S : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] {ψ : E × S → ℝ} {L : ℝ≥0}
    (hψ : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ L * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    {x y : ι → E} (s : ι → S) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hy : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2 ≤ B)
    (hxy : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i - y i‖ ^ 2 ≤ δ ^ 2) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (x i, s i) - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (y i, s i)| ≤
      L * √(3 * (2 + 4 * B)) * δ := by
  set c := (Fintype.card ι : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c * ∑ _i : ι, (1 : ℝ) ≤ 1 := by
    rw [sum_const, card_univ, nsmul_one]
    exact inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)
  set w := fun i => 1 + ‖x i‖ + ‖y i‖ with hw
  set d := fun i => ‖x i - y i‖ with hd
  have hw2 : c * ∑ i, w i ^ 2 ≤ 3 * (2 + 4 * B) := by
    have h1 (i : ι) : w i ^ 2 ≤ 3 * (1 + 4 * ‖y i‖ ^ 2 + d i ^ 2) := by
      have h2 : ‖x i‖ ≤ ‖y i‖ + d i := by
        simpa only [add_comm] using norm_le_norm_sub_add (x i) (y i)
      have h3 : w i ≤ 1 + 2 * ‖y i‖ + d i := by
        simp only [hw]
        linarith
      refine (pow_le_pow_left₀ (by positivity) h3 2).trans ?_
      nlinarith [sq_nonneg (1 - 2 * ‖y i‖), sq_nonneg (1 - d i), sq_nonneg (2 * ‖y i‖ - d i)]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h1 i) hc0).trans ?_
    have h4 : c * ∑ i, 3 * (1 + 4 * ‖y i‖ ^ 2 + d i ^ 2) = 3 * (c * ∑ _i : ι, (1 : ℝ) +
        4 * (c * ∑ i, ‖y i‖ ^ 2) + c * ∑ i, d i ^ 2) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum univ _ (4 : ℝ)]
      ring
    have h5 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ hδ1
    rw [h4]
    linarith
  have h1 : |c * ∑ i, ψ (x i, s i) - c * ∑ i, ψ (y i, s i)| ≤ L * (c * ∑ i, w i * d i) := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg hc0, mul_left_comm (L : ℝ),
      mul_sum univ _ (L : ℝ)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => ?_)) hc0
    exact (hψ _ _ _).trans_eq (mul_assoc _ _ _)
  have h2 : c * ∑ i, w i * d i ≤ √(3 * (2 + 4 * B)) * δ := by
    have h3 : (c * ∑ i, w i * d i) ^ 2 ≤ (3 * (2 + 4 * B)) * δ ^ 2 := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ w d)
        (sq_nonneg _)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul hw2 hxy (mul_nonneg hc0
        (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
      ring
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow (√(3 * (2 + 4 * B))) δ, Real.sq_sqrt (by positivity)]
    exact h3
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 L.coe_nonneg).trans_eq ?_)
  ring

/-- The square of the supremum norm of a finite family of reals is at most the sum of the
squares. -/
theorem sq_norm_pi_le_sum_sq {A : Type*} [Fintype A] (x : A → ℝ) : ‖x‖ ^ 2 ≤ ∑ a, x a ^ 2 := by
  have h : ‖x‖ ≤ √(∑ a, x a ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a =>
    Real.le_sqrt_of_sq_le (by
      rw [Real.norm_eq_abs, sq_abs]
      exact single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))

/-- **Sums of squares** of functions which are Lipschitz and of linear growth in `x` have
quadratic growth and are pseudo-Lipschitz, with constants depending only on those bounds. -/
theorem pseudoLipschitz_sum_sq {κ A S : Type*} [Fintype κ] [Fintype A]
    {u : κ → (A → ℝ) × S → ℝ} {α β : κ → ℝ≥0}
    (hg : ∀ j x v, |u j (x, v)| ≤ α j + β j * ‖x‖)
    (hl : ∀ j x x' v, |u j (x, v) - u j (x', v)| ≤ β j * ‖x - x'‖) :
    (∀ x v, |∑ j, u j (x, v) ^ 2| ≤
        (∑ j, (2 * (α j : ℝ) ^ 2 + 2 * (β j : ℝ) ^ 2)) * (1 + ∑ a, x a ^ 2)) ∧
      ∀ x x' v, |∑ j, u j (x, v) ^ 2 - ∑ j, u j (x', v) ^ 2| ≤
        ((∑ j, β j * (2 * α j + β j) : ℝ≥0) : ℝ) * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖ := by
  refine ⟨fun x v => ?_, fun x x' v => ?_⟩
  · rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), sum_mul]
    refine sum_le_sum fun j _ => ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hg j x v) 2
    rw [sq_abs] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (sq_norm_pi_le_sum_sq x) (sq_nonneg (β j : ℝ))
    have h3 : 0 ≤ (α j : ℝ) ^ 2 * ∑ a, x a ^ 2 :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg ((α j : ℝ) - β j * ‖x‖), sq_nonneg (β j : ℝ)]
  · rw [← sum_sub_distrib, NNReal.coe_sum, sum_mul, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [sq_sub_sq, abs_mul, mul_comm]
    have h1 : |u j (x, v) + u j (x', v)| ≤ (2 * α j + β j) * (1 + ‖x‖ + ‖x'‖) := by
      refine (abs_add_le _ _).trans ((add_le_add (hg j x v) (hg j x' v)).trans ?_)
      have h2 : 0 ≤ (α j : ℝ) * (‖x‖ + ‖x'‖) := by positivity
      have h3 : (0 : ℝ) ≤ β j := (β j).coe_nonneg
      nlinarith
    refine (mul_le_mul (hl j x x' v) h1 (abs_nonneg _) (by positivity)).trans_eq ?_
    push_cast
    ring

/-- **The square of a difference of Lipschitz functions of two coordinates** has quadratic growth
and is pseudo-Lipschitz. -/
theorem exists_pseudoLipschitz_sq_sub_apply {A S : Type*} [Fintype A] {f g : ℝ → ℝ} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (a b : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℝ≥0,
      (∀ (x : A → ℝ) (_ : S), |(f (x a) - g (x b)) ^ 2| ≤ C * (1 + ∑ i, x i ^ 2)) ∧
        ∀ (x x' : A → ℝ) (_ : S), |(f (x a) - g (x b)) ^ 2 - (f (x' a) - g (x' b)) ^ 2| ≤
          L * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖ := by
  have hgrowth {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (x : A → ℝ) (i : A) :
      |h (x i)| ≤ |h 0| + L * ‖x‖ := by
    have h1 := hh.dist_le_mul (x i) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (h (x i)) (h 0)
    have h3 := mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) L.coe_nonneg
    rw [Real.norm_eq_abs] at h3
    linarith
  have hlip {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (x x' : A → ℝ) (i : A) :
      |h (x i) - h (x' i)| ≤ L * ‖x - x'‖ :=
    (hh.dist_le_mul (x i) (x' i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - x') i) L.coe_nonneg)
  have h := pseudoLipschitz_sum_sq (κ := Unit) (S := S) (u := fun _ q => f (q.1 a) - g (q.1 b))
    (α := fun _ => ‖f 0‖₊ + ‖g 0‖₊) (β := fun _ => Lf + Lg) (fun _ x _ => by
      push_cast [Real.norm_eq_abs]
      linarith [abs_sub (f (x a)) (g (x b)), hgrowth hf x a, hgrowth hg x b]) fun _ x x' _ => by
      rw [sub_sub_sub_comm]
      push_cast
      linarith [abs_sub (f (x a) - f (x' a)) (g (x b) - g (x' b)), hlip hf x x' a, hlip hg x x' b]
  simp only [univ_unique, sum_singleton] at h
  exact ⟨_, by positivity, _, h.1, h.2⟩

/-- **Pseudo-Lipschitz averages over vectors which are close**: if the vectors `x a` and `y a` are
within `d √N` of each other and the `y a` have bounded mean square, then the averages over the
`N` coordinates of a pseudo-Lipschitz function of `(x a i)_a` and `(y a i)_a` are close. -/
theorem abs_average_sub_le_of_norm_sub_le {ι A S : Type*} [Fintype ι] [Fintype A]
    {ψ : (A → ℝ) × S → ℝ} {L : ℝ≥0}
    (hψ : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ L * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    (x y : A → EuclideanSpace ℝ ι) (s : ι → S) {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hsmall : √(Fintype.card A) * d ≤ 1)
    (hy : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ a, y a i ^ 2 ≤ B)
    (hxy : ∀ a, ‖x a - y a‖ ≤ d * √(Fintype.card ι)) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (fun a => x a i, s i) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (fun a => y a i, s i)| ≤
      L * √(3 * (2 + 4 * B)) * (√(Fintype.card A) * d) := by
  have hmono {u w : ι → ℝ} (huw : ∀ i, u i ≤ w i) {a : ℝ}
      (hw : (Fintype.card ι : ℝ)⁻¹ * ∑ i, w i ≤ a) : (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i ≤ a :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => huw i) (by positivity)).trans hw
  refine abs_average_sub_le_of_pseudoLipschitz hψ s hB (by positivity) hsmall
    (hmono (fun i => sq_norm_pi_le_sum_sq _) hy)
    (hmono (fun i => sq_norm_pi_le_sum_sq _) ?_)
  have h1 (a : A) := pow_le_pow_left₀ (norm_nonneg _) (hxy a) 2
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _)] at h1
  simp only [Pi.sub_apply]
  rw [sum_comm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp only [univ_eq_empty, sum_empty, sum_const_zero, mul_zero]
    positivity
  rw [inv_mul_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  refine (sum_le_sum fun a _ => h1 a).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **A pseudo-Lipschitz function of order two is continuous**, between any two seminormed
groups. -/
theorem continuous_of_pseudoLipschitz {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {ψ : E → F} {L : ℝ≥0}
    (hψ : ∀ x y, ‖ψ x - ψ y‖ ≤ L * (1 + ‖x‖ + ‖y‖) * ‖x - y‖) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun q => hψ q p) ?_)
  have h : Continuous fun q : E => (L : ℝ) * (1 + ‖q‖ + ‖p‖) * ‖q - p‖ := by fun_prop
  simpa using h.tendsto p

/-- **A pseudo-Lipschitz function of order two has quadratic growth.** -/
theorem norm_le_of_pseudoLipschitz {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {ψ : E → F} {L : ℝ≥0}
    (hψ : ∀ x y, ‖ψ x - ψ y‖ ≤ L * (1 + ‖x‖ + ‖y‖) * ‖x - y‖) (x : E) :
    ‖ψ x‖ ≤ ‖ψ 0‖ + 2 * L * (1 + ‖x‖ ^ 2) := by
  have h := hψ x 0
  rw [norm_zero, add_zero, sub_zero] at h
  have h1 : (1 + ‖x‖) * ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have h2 := mul_le_mul_of_nonneg_left h1 L.coe_nonneg
  have h3 := norm_sub_norm_le (ψ x) (ψ 0)
  linear_combination h + h2 + h3

/-- A pseudo-Lipschitz function is continuous in its first argument. -/
theorem tendsto_apply_of_pseudoLipschitz {E S : Type*} [SeminormedAddCommGroup E] {ψ : E × S → ℝ}
    {L : ℝ≥0}
    (hψ : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ L * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) (s : S)
    {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun t => ψ (x t, s)) atTop (𝓝 (ψ (x₀, s))) :=
  ((continuous_of_pseudoLipschitz (ψ := fun x => ψ (x, s)) (L := L)
    fun x x' => hψ x x' s).tendsto x₀).comp hx

/-- The sum of the squares of the coordinates is pseudo-Lipschitz. -/
theorem abs_sum_sq_sub_sum_sq_le {A : Type*} [Fintype A] (x x' : A → ℝ) :
    |∑ a, x a ^ 2 - ∑ a, x' a ^ 2| ≤
      Fintype.card A * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul ((abs_add_le _ _).trans ?_) (norm_le_pi_norm (x - x') a) (abs_nonneg _)
    (by positivity)
  have h1 := norm_le_pi_norm x a
  have h2 := norm_le_pi_norm x' a
  rw [Real.norm_eq_abs] at h1 h2
  linarith

/-- Growth of the sum of the squares plus a function of quadratic growth. -/
theorem abs_sum_sq_add_le {A : Type*} [Fintype A] {x : A → ℝ} {u C : ℝ}
    (hu : |u| ≤ C * (1 + ∑ a, x a ^ 2)) :
    |∑ a, x a ^ 2 + u| ≤ (1 + C) * (1 + ∑ a, x a ^ 2) := by
  have h : 0 ≤ ∑ a, x a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h]
  linarith

/-- The sum of the squares plus a pseudo-Lipschitz function is pseudo-Lipschitz. -/
theorem abs_sum_sq_add_sub_le {A : Type*} [Fintype A] {x x' : A → ℝ} {u u' : ℝ} {L : ℝ≥0}
    (hu : |u - u'| ≤ L * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) :
    |(∑ a, x a ^ 2 + u) - (∑ a, x' a ^ 2 + u')| ≤
      ((Fintype.card A + L : ℝ≥0) : ℝ) * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖ := by
  rw [add_sub_add_comm, NNReal.coe_add, NNReal.coe_natCast, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_sq_sub_sum_sq_le x x') hu)

end MeasureTheory

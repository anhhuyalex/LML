/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingLipschitz
public import LeanMachineLearning.ForMathlib.Probability.SlutskyTightness
public import Mathlib.Tactic.LinearCombination

/-!
# State evolution under truncation of the signal and noise

The state evolution of approximate message passing in compressed sensing depends continuously on
the signal law and the noise variance, along maps of the signal which are dominated by the
identity. This covers truncation, which reduces signals with a finite second moment to bounded
ones.

## Main results

* `ProbabilityTheory.tendsto_csStateEvolution_map`: convergence of the state evolution variances.
* `ProbabilityTheory.tendsto_measureReal_csAmp_of_memLp`: state evolution for signals and noise
  with a finite second moment.

## References

This is the dominated convergence step of the reduction to bounded signals; M. Bayati and
A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans. Inform. Theory 57
(2011), work directly with finite moments, and this statement is in none of the source texts of
this library.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- The bound which dominates the integrand of state evolution. -/
private theorem abs_comp_add_mul_sub_le {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {a x s S : ℝ} (ha : |a| ≤ |x|) (hs : |s| ≤ S) (z : ℝ) :
    |f (a + s * z) - a| ≤ |f 0| + (L + 1) * |x| + L * S * |z| := by
  have h1 := hf.dist_le_mul (a + s * z) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
  have h2 : |a + s * z| ≤ |x| + S * |z| := by
    refine (abs_add_le _ _).trans (add_le_add ha ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  have h4 := abs_sub_abs_le_abs_sub (f (a + s * z)) (f 0)
  refine (abs_sub _ _).trans ?_
  linarith

/-- **State evolution is continuous in the laws.** Let `μ` have a finite second moment, let maps
`X i`, dominated by the identity, converge pointwise to it, and let the noise variances `v i`
converge to `v₀`. Then the state evolution of the signal laws `μ.map (X i)` converges to that of
`μ`, at each time, for Lipschitz denoisers. -/
theorem tendsto_csStateEvolution_map {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {X : ι → ℝ → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i x, |X i x| ≤ |x|)
    (hXt : ∀ x, Tendsto (fun i => X i x) l (𝓝 x)) {v : ι → ℝ} {v₀ α : ℝ}
    (hv : Tendsto v l (𝓝 v₀)) {η : ℕ → ℝ → ℝ} {L : ℕ → ℝ≥0} (hη : ∀ t, LipschitzWith (L t) (η t))
    (t : ℕ) :
    Tendsto (fun i => csStateEvolution (μ.map (X i)) (v i) α η t) l
      (𝓝 (csStateEvolution μ v₀ α η t)) := by
  induction t with
  | zero =>
    simp only [csStateEvolution_zero]
    refine hv.add (Tendsto.const_mul α ?_)
    simp only [fun i => integral_map (μ := μ) (hXm i).aemeasurable
      (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ 2)
      (.of_forall fun i => ((hXm i).pow_const 2).aestronglyMeasurable)
      (.of_forall fun i => .of_forall fun x => ?_) hμ.integrable_sq
      (.of_forall fun x => (hXt x).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hX i x) 2).trans_eq (sq_abs x)
  | succ t ih =>
    set σ := √(csStateEvolution μ v₀ α η t) with hσ
    set σ' := fun i => √(csStateEvolution (μ.map (X i)) (v i) α η t) with hσ'
    have hσt : Tendsto σ' l (𝓝 σ) := ih.sqrt
    have hηc := (hη t).continuous
    have hmap (i : ι) : (μ.map (X i)).prod (gaussianReal 0 1) =
        (μ.prod (gaussianReal 0 1)).map (Prod.map (X i) id) := by
      rw [← Measure.map_prod_map μ (gaussianReal 0 1) (hXm i) measurable_id, Measure.map_id]
    have he (i : ι) : ∫ q, (η t (q.1 + σ' i * q.2) - q.1) ^ 2
          ∂(μ.map (X i)).prod (gaussianReal 0 1) =
        ∫ q, (η t (X i q.1 + σ' i * q.2) - X i q.1) ^ 2 ∂μ.prod (gaussianReal 0 1) := by
      rw [hmap, integral_map ((hXm i).prodMap measurable_id).aemeasurable (by fun_prop)]
      rfl
    simp only [csStateEvolution_succ]
    refine hv.add (Tendsto.const_mul α ?_)
    refine Tendsto.congr (fun i => (he i).symm) ?_
    set S := |σ| + 1 with hS
    have hb : MemLp (fun q : ℝ × ℝ => |η t 0| + (L t + 1) * |q.1| + L t * S * |q.2|) 2
        (μ.prod (gaussianReal 0 1)) := by
      have h1 : MemLp (fun q : ℝ × ℝ => |q.1|) 2 (μ.prod (gaussianReal 0 1)) :=
        (hμ.comp_fst (gaussianReal 0 1)).abs
      have h2 : MemLp (fun q : ℝ × ℝ => |q.2|) 2 (μ.prod (gaussianReal 0 1)) :=
        ((memLp_id_gaussianReal 2).comp_snd μ).abs
      exact ((memLp_const _).add (h1.const_mul _)).add (h2.const_mul _)
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun i => by
        have := hXm i
        exact (by fun_prop : Measurable _).aestronglyMeasurable) ?_ hb.integrable_sq
      (.of_forall fun q => ((hηc.tendsto _).comp
        ((hXt q.1).add (hσt.mul_const q.2)) |>.sub (hXt q.1)).pow 2)
    filter_upwards [hσt.abs.eventually_le_const (lt_add_one |σ|)] with i hi
    refine .of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact abs_comp_add_mul_sub_le (hη t) (hX i _) hi q.2

/-- The truncation of a real number at level `n` is dominated by the number. -/
private theorem abs_clamp_le (n : ℕ) (x : ℝ) : |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ |x| := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]
  refine ⟨le_max_of_le_right (le_min ?_ (neg_abs_le x)),
    max_le ?_ ((min_le_right _ _).trans (le_abs_self x))⟩
  · linarith [abs_nonneg x]
  · linarith [abs_nonneg x]

private theorem abs_clamp_le_level (n : ℕ) (x : ℝ) : |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ n :=
  abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

private theorem clamp_clamp (n : ℕ) (x : ℝ) :
    max (-(n : ℝ)) (min (n : ℝ) (max (-(n : ℝ)) (min (n : ℝ) x))) =
      max (-(n : ℝ)) (min (n : ℝ) x) := by
  have h := abs_le.1 (abs_clamp_le_level n x)
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem tendsto_clamp (x : ℝ) :
    Tendsto (fun n : ℕ => max (-(n : ℝ)) (min (n : ℝ) x)) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |x|] with n hn
  have h := abs_le.1 hn
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The mean square of the part removed by truncation vanishes. -/
private theorem tendsto_integral_sq_sub_clamp {μ : Measure ℝ} (hμ : MemLp id 2 μ) :
    Tendsto (fun n : ℕ => ∫ x, (x - max (-(n : ℝ)) (min (n : ℝ) x)) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ∫ x, (x - max (-(n : ℝ)) (min (n : ℝ) x)) ^ 2 ∂μ) atTop
      (𝓝 (∫ _, 0 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * x ^ 2)
      (fun n => (by fun_prop : Measurable _).aestronglyMeasurable)
      (hμ.integrable_sq.const_mul 4) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => by simpa using ((tendsto_clamp x).const_sub x).pow 2)
    rw [Real.norm_eq_abs, abs_pow, show (4 : ℝ) * x ^ 2 = (2 * |x|) ^ 2 by
      rw [mul_pow, sq_abs]; ring]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith [abs_clamp_le n x]
  simpa using h

/-- A jointly pseudo-Lipschitz function of two variables has quadratic growth. -/
private theorem abs_le_of_pseudoLipschitz_prod {ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hψ : ∀ p q, |ψ p - ψ q| ≤ L * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) (p : ℝ × ℝ) :
    |ψ p| ≤ (|ψ 0| + 2 * L) * (1 + p.1 ^ 2 + p.2 ^ 2) := by
  have h := hψ p 0
  rw [norm_zero, add_zero, sub_zero] at h
  have h1 : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [Prod.norm_def, e, Real.norm_eq_abs, sq_abs] <;>
      linarith [sq_nonneg p.1, sq_nonneg p.2]
  have h2 : (L : ℝ) * (1 + ‖p‖) * ‖p‖ ≤ 2 * L * (1 + p.1 ^ 2 + p.2 ^ 2) := by
    have h3 : (1 + ‖p‖) * ‖p‖ ≤ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by
      nlinarith [sq_nonneg (‖p‖ - 1), norm_nonneg p]
    nlinarith [mul_le_mul_of_nonneg_left h3 L.coe_nonneg]
  have h4 := abs_sub_abs_le_abs_sub (ψ p) (ψ 0)
  have h5 : |ψ 0| ≤ |ψ 0| * (1 + p.1 ^ 2 + p.2 ^ 2) :=
    le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  linarith

/-- A vector whose entries have mean square at most `M` has norm at most `√M √card`. -/
private theorem norm_toLp_le_of_average_sq_le {α : Type*} [Fintype α] {v : α → ℝ} {M : ℝ}
    (h : (Fintype.card α : ℝ)⁻¹ * ∑ i, v i ^ 2 ≤ M) :
    ‖WithLp.toLp 2 v‖ ≤ √M * √(Fintype.card α) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [EuclideanSpace.norm_eq]
  have hk : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul' _ hk.le]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs]
  rwa [inv_mul_le_iff₀ hk, mul_comm] at h

/-- Truncating the entries does not increase the norm. -/
private theorem norm_toLp_le_of_abs_le {α : Type*} [Fintype α] {u v : α → ℝ}
    (h : ∀ i, |u i| ≤ |v i|) : ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 v‖ :=
  PiLp.norm_le_norm_of_forall_norm_le (y := WithLp.toLp 2 v) fun i => by simpa using h i

/-- Averages of a jointly pseudo-Lipschitz function over two pairs of vectors which are close in
mean square are close. -/
private theorem abs_average_prod_sub_le {κ : Type*} [Fintype κ] {ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hψ : ∀ p q, |ψ p - ψ q| ≤ L * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) {r r' x x' : κ → ℝ} {B M d : ℝ}
    (hd : 0 ≤ d) (hd1 : √2 * d ≤ 1)
    (hr : ‖WithLp.toLp 2 r'‖ ≤ B * √(Fintype.card κ))
    (hx : ‖WithLp.toLp 2 x'‖ ≤ √M * √(Fintype.card κ)) (hM : 0 ≤ M)
    (hrr : ‖WithLp.toLp 2 (r - r')‖ ≤ d * √(Fintype.card κ))
    (hxx : ‖WithLp.toLp 2 (x - x')‖ ≤ d * √(Fintype.card κ)) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (r j, x j) -
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (r' j, x' j)| ≤
      L * √(3 * (2 + 4 * (B ^ 2 + M))) * (√2 * d) := by
  set X : Fin 2 → EuclideanSpace ℝ κ := ![WithLp.toLp 2 r, WithLp.toLp 2 x] with hX
  set X' : Fin 2 → EuclideanSpace ℝ κ := ![WithLp.toLp 2 r', WithLp.toLp 2 x'] with hX'
  have hsq (v : κ → ℝ) {b : ℝ} (hv : ‖WithLp.toLp 2 v‖ ≤ b * √(Fintype.card κ)) :
      (Fintype.card κ : ℝ)⁻¹ * ∑ j, v j ^ 2 ≤ b ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
    rcases eq_or_ne (Fintype.card κ : ℝ) 0 with hk | hk
    · rw [hk, _root_.inv_zero, zero_mul]
      exact sq_nonneg b
    · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hk.symm), mul_comm]
      exact h
  have key := abs_average_sub_le_of_norm_sub_le (ι := κ) (A := Fin 2) (S := Unit)
    (ψ := fun q => ψ (q.1 0, q.1 1)) (L := L) (fun u v _ => ?_) X X' (fun _ => ())
    (B := B ^ 2 + M) (d := d) (add_nonneg (sq_nonneg _) hM) hd (by simpa using hd1) ?_ ?_
  · simpa [hX, hX'] using key
  · have hle (w : Fin 2 → ℝ) : ‖(w 0, w 1)‖ ≤ ‖w‖ :=
      max_le (norm_le_pi_norm w 0) (norm_le_pi_norm w 1)
    refine (hψ _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hle u)) (hle v))
      L.coe_nonneg) (hle (u - v)) (norm_nonneg _) (by positivity)
  · simp only [Fin.sum_univ_two, Finset.sum_add_distrib, mul_add]
    refine add_le_add (hsq r' hr) ((hsq x' hx).trans_eq (Real.sq_sqrt hM))
  · intro a
    fin_cases a
    · simpa [hX, hX', ← WithLp.toLp_sub] using hrr
    · simpa [hX, hX', ← WithLp.toLp_sub] using hxx

/-- The root mean square size of the data `A u + v`. -/
private theorem norm_data_div_le {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {u : κ → ℝ} {v : ι → ℝ} {a c bu bv : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hn : 0 < Fintype.card ι)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι)
    (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) (hbu : 0 ≤ bu)
    (hu : ‖WithLp.toLp 2 u‖ ≤ bu * √(Fintype.card κ))
    (hv : ‖WithLp.toLp 2 v‖ ≤ bv * √(Fintype.card ι)) :
    ‖WithLp.toLp 2 (A *ᵥ u + v)‖ / √(Fintype.card ι) ≤ a * (bu * √c) + bv := by
  have hsn : (0 : ℝ) < √(Fintype.card ι) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hmn : √(Fintype.card κ) ≤ √c * √(Fintype.card ι) := by
    rw [← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt hdn
  rw [div_le_iff₀ hsn, WithLp.toLp_add]
  refine (norm_add_le _ _).trans ?_
  have h1 := (hA u).trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hmn hbu)) ha)
  linear_combination h1 + hv

/-- The norm of an effective observation `Aᵀ v + u`, at the scale of the unknowns. -/
private theorem norm_observation_le {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {u : κ → ℝ} {v : ι → ℝ} {a b q : ℝ} (ha : 0 ≤ a) (hn : 0 < Fintype.card ι)
    (hnq : √(Fintype.card ι) ≤ q * √(Fintype.card κ))
    (hAt : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) (hb : 0 ≤ b)
    (hu : ‖WithLp.toLp 2 u‖ / √(Fintype.card ι) ≤ b)
    (hv : ‖WithLp.toLp 2 v‖ / √(Fintype.card ι) ≤ b) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ v + u)‖ ≤ q * ((a + 1) * b) * √(Fintype.card κ) := by
  have hsn : (0 : ℝ) < √(Fintype.card ι) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [div_le_iff₀ hsn] at hu hv
  rw [WithLp.toLp_add]
  refine (norm_add_le _ _).trans ?_
  have h1 := (hAt v).trans (mul_le_mul_of_nonneg_left hv ha)
  have h2 := mul_le_mul_of_nonneg_left hnq (show 0 ≤ (a + 1) * b by positivity)
  linear_combination h1 + hu + h2

/-- Truncation errors of mean square at most `r²` in the signal and the noise change the data by
at most `(a √c + 1) r` in root mean square. -/
private theorem norm_data_sub_div_le {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {x x' : κ → ℝ} {w w' : ι → ℝ} {a c r δ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hn : 0 < Fintype.card ι) (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι)
    (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) (hr : 0 ≤ r)
    (hex : (Fintype.card κ : ℝ)⁻¹ * ∑ j, (x j - x' j) ^ 2 ≤ r ^ 2)
    (hew : (Fintype.card ι : ℝ)⁻¹ * ∑ i, (w i - w' i) ^ 2 ≤ r ^ 2)
    (hδ : r * (a * √c + 1) ≤ δ) :
    ‖WithLp.toLp 2 (x - x')‖ ≤ r * √(Fintype.card κ) ∧
      ‖WithLp.toLp 2 ((A *ᵥ x + w) - (A *ᵥ x' + w'))‖ / √(Fintype.card ι) ≤ δ := by
  have hex' : ‖WithLp.toLp 2 (x - x')‖ ≤ r * √(Fintype.card κ) :=
    (norm_toLp_le_of_average_sq_le (v := x - x') (M := r ^ 2) hex).trans_eq
      (by rw [Real.sqrt_sq hr])
  have hew' : ‖WithLp.toLp 2 (w - w')‖ ≤ r * √(Fintype.card ι) :=
    (norm_toLp_le_of_average_sq_le (v := w - w') (M := r ^ 2) hew).trans_eq
      (by rw [Real.sqrt_sq hr])
  refine ⟨hex', ?_⟩
  rw [show (A *ᵥ x + w) - (A *ᵥ x' + w') = A *ᵥ (x - x') + (w - w') by
    rw [mulVec_sub]; abel]
  refine (norm_data_div_le ha hc hn hdn hA hr hex' hew').trans ?_
  linear_combination hδ

/-- **Averages over the effective observation depend continuously on the signal and the noise**,
uniformly in the dimensions. -/
private theorem exists_abs_average_csAmp_sub_le {η η' : ℕ → ℝ → ℝ} {L : ℝ≥0} {M : ℕ → ℝ≥0}
    (hη : IsAmpDenoiser η η' (fun _ => L) M) {ψ : ℝ × ℝ → ℝ} {Lψ : ℝ≥0}
    (hψ : ∀ p q, |ψ p - ψ q| ≤ Lψ * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) {a c q Mx Mw : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hMx : 0 ≤ Mx) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
      (x x' : κ → ℝ) (w w' : ι → ℝ), 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ c * Fintype.card ι →
      √(Fintype.card ι) ≤ q * √(Fintype.card κ) →
      (∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) →
      (∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) →
      (Fintype.card κ : ℝ)⁻¹ * ∑ j, x j ^ 2 ≤ Mx →
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, w i ^ 2 ≤ Mw →
      (∀ j, |x' j| ≤ |x j|) → (∀ i, |w' i| ≤ |w i|) →
      (Fintype.card κ : ℝ)⁻¹ * ∑ j, (x j - x' j) ^ 2 ≤ τ →
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (w i - w' i) ^ 2 ≤ τ →
      |(Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (csAmpObservation A (A *ᵥ x + w) η η' t j, x j) -
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (csAmpObservation A (A *ᵥ x' + w') η η' t j, x' j)| ≤
          ε := by
  set Y := a * (√Mx * √c) + √Mw
  have hY0 : 0 ≤ Y := by positivity
  obtain ⟨W, hW0, hW⟩ := exists_forall_norm_csAmp_le_of_norm_le hη.lipschitzWith
    hη.abs_deriv_le ha hc hY0 t
  set K := Lψ * √(3 * (2 + 4 * ((q * ((a + 1) * W)) ^ 2 + Mx))) * √2 with hK
  have hK0 : 0 ≤ K := by positivity
  set d := min (1 / 2) (ε / (K + 1)) with hd
  have hd0 : 0 < d := lt_min one_half_pos (by positivity)
  set ρ := d / (q * (a + 1) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨δ, hδ, hstab⟩ := exists_forall_norm_csAmp_sub_le hη.lipschitzWith hη.abs_deriv_le
    hη.lipschitzWith_deriv ha hc hY0 t hρ0
  set r := min d (δ / (a * √c + 1)) with hr
  have hr0 : 0 < r := lt_min hd0 (by positivity)
  refine ⟨r ^ 2, by positivity, fun ι κ _ _ A x x' w w' hn hdn hnq hA hAt hx hw hxx' hww'
    hex hew => ?_⟩
  have hdata := fun (u : κ → ℝ) (v : ι → ℝ) (bu bv : ℝ) =>
    norm_data_div_le (A := A) (u := u) (v := v) (bu := bu) (bv := bv) ha hc hn hdn hA
  have hobs := fun (u : κ → ℝ) (v : ι → ℝ) (b : ℝ) =>
    norm_observation_le (A := A) (u := u) (v := v) (b := b) ha hn hnq hAt
  have hxn := norm_toLp_le_of_average_sq_le hx
  have hwn := norm_toLp_le_of_average_sq_le hw
  have hyY := hdata x w _ _ (Real.sqrt_nonneg _) hxn hwn
  have hyY' := hdata x' w' _ _ (Real.sqrt_nonneg _) ((norm_toLp_le_of_abs_le hxx').trans hxn)
    ((norm_toLp_le_of_abs_le hww').trans hwn)
  obtain ⟨hex', hyy⟩ := norm_data_sub_div_le (A := A) (x := x) (x' := x') (w := w) (w' := w')
    ha hc hn hdn hA hr0.le hex hew ((le_div_iff₀ (show 0 < a * √c + 1 by positivity)).1
      (min_le_right d (δ / (a * √c + 1))))
  obtain ⟨hxs, hzs⟩ := hstab ι κ A _ _ hn hdn hA hAt hyY hyy
  obtain ⟨hx1, hz1⟩ := hW ι κ A _ hn hdn hA hAt hyY'
  have hρd : q * ((a + 1) * ρ) ≤ d := by
    have h1 : ρ * (q * (a + 1) + 1) = d := div_mul_cancel₀ _ (by positivity)
    linear_combination h1 + hρ0.le
  have hrd : r ≤ d := min_le_left _ _
  have hsd : √2 * d ≤ 1 := by
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    linear_combination mul_le_mul h2 (min_le_left (1 / 2) (ε / (K + 1))) hd0.le zero_le_two
  refine (abs_average_prod_sub_le hψ (B := q * ((a + 1) * W)) (M := Mx) hd0.le hsd ?_
    ((norm_toLp_le_of_abs_le hxx').trans hxn) hMx ?_
    (hex'.trans (mul_le_mul_of_nonneg_right hrd (Real.sqrt_nonneg _)))).trans ?_
  · rw [csAmpObservation_def]
    exact hobs _ _ _ hW0 hx1 hz1
  · rw [csAmpObservation_def, csAmpObservation_def, show ∀ (u u' : ι → ℝ) (v v' : κ → ℝ),
      Aᵀ *ᵥ u + v - (Aᵀ *ᵥ u' + v') = Aᵀ *ᵥ (u - u') + (v - v') from
        fun _ _ _ _ => by rw [mulVec_sub]; abel]
    exact (hobs _ _ _ hρ0.le hxs hzs).trans (mul_le_mul_of_nonneg_right hρd (Real.sqrt_nonneg _))
  · have h1 : d * (K + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linear_combination h1 + hd0.le

/-- A jointly pseudo-Lipschitz function of two variables is continuous. -/
private theorem continuous_of_pseudoLipschitz_prod {ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hψ : ∀ p q, |ψ p - ψ q| ≤ L * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun q => hψ q p) ?_)
  have h : Continuous fun q : ℝ × ℝ => (L : ℝ) * (1 + ‖q‖ + ‖p‖) * ‖q - p‖ := by fun_prop
  simpa using h.tendsto p

/-- Quadratic growth in the first variable when the second one is bounded. -/
private theorem abs_prod_clamp_le {ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hψ : ∀ p q, |ψ p - ψ q| ≤ L * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) {y m : ℝ} (hy : |y| ≤ m)
    (x : ℝ) : |ψ (x, y)| ≤ (|ψ 0| + 2 * L) * (1 + m ^ 2) * (1 + x ^ 2) := by
  have h2 : y ^ 2 ≤ m ^ 2 := sq_le_sq.2 (hy.trans (le_abs_self _))
  refine (abs_le_of_pseudoLipschitz_prod hψ (x, y)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : 0 ≤ m ^ 2 * x ^ 2 := by positivity
  linear_combination h2 + h3

/-- Pseudo-Lipschitz continuity in the first variable when the second one is bounded. -/
private theorem abs_prod_clamp_sub_le {ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hψ : ∀ p q, |ψ p - ψ q| ≤ L * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) {y m : ℝ} (hm : 0 ≤ m)
    (hy : |y| ≤ m) (x x' : ℝ) :
    |ψ (x, y) - ψ (x', y)| ≤ L * (1 + 2 * m) * (1 + |x| + |x'|) * |x - x'| := by
  have hn (z : ℝ) : ‖(z, y)‖ ≤ |z| + m :=
    max_le (le_add_of_nonneg_right hm) (hy.trans (le_add_of_nonneg_left (abs_nonneg _)))
  have h2 : ‖(x, y) - (x', y)‖ = |x - x'| := by simp [Prod.norm_def]
  refine (hψ _ _).trans ?_
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  have h3 := mul_nonneg hm (abs_nonneg x)
  have h4 := mul_nonneg hm (abs_nonneg x')
  linear_combination hn x + hn x' + 2 * h3 + 2 * h4

/-- The limiting average for the truncated signal and noise converges to the limiting average. -/
private theorem tendsto_integral_clamp {μx μw : Measure ℝ} [IsProbabilityMeasure μx]
    (hμx : MemLp id 2 μx) (hμw : MemLp id 2 μw) {α : ℝ}
    {η : ℕ → ℝ → ℝ} {L : ℕ → ℝ≥0} (hη : ∀ t, LipschitzWith (L t) (η t)) {ψ : ℝ × ℝ → ℝ}
    {Lψ : ℝ≥0} (hψ : ∀ p q, |ψ p - ψ q| ≤ Lψ * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) (t : ℕ) :
    letI T := fun (n : ℕ) (x : ℝ) => max (-(n : ℝ)) (min (n : ℝ) x)
    Tendsto (fun n => ∫ q, ψ (T n q.1 + √(csStateEvolution (μx.map (T n))
          (∫ x, x ^ 2 ∂μw.map (T n)) α η t) * q.2, T n q.1) ∂μx.prod (gaussianReal 0 1)) atTop
      (𝓝 (∫ q, ψ (q.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) * q.2, q.1)
        ∂μx.prod (gaussianReal 0 1))) := by
  set T := fun (n : ℕ) (x : ℝ) => max (-(n : ℝ)) (min (n : ℝ) x) with hT
  have hTm (n : ℕ) : Measurable (T n) := by fun_prop
  have hv : Tendsto (fun n => ∫ x, x ^ 2 ∂μw.map (T n)) atTop (𝓝 (∫ x, x ^ 2 ∂μw)) := by
    simp only [fun n => integral_map (μ := μw) (hTm n).aemeasurable
      (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun x => x ^ 2)
      (fun n => ((hTm n).pow_const 2).aestronglyMeasurable) hμw.integrable_sq
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => (tendsto_clamp x).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le n x) 2).trans_eq (sq_abs x)
  have hτ := (tendsto_csStateEvolution_map hμx hTm abs_clamp_le tendsto_clamp hv (α := α) hη
    t).sqrt
  set σ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) with hσ
  set σ' := fun n => √(csStateEvolution (μx.map (T n)) (∫ x, x ^ 2 ∂μw.map (T n)) α η t)
    with hσ'
  set S := |σ| + 1 with hS
  have hψc := continuous_of_pseudoLipschitz_prod hψ
  set C := |ψ 0| + 2 * Lψ with hC
  have hC0 : 0 ≤ C := by positivity
  have hbi : Integrable (fun q : ℝ × ℝ => C * (1 + (|q.1| + S * |q.2|) ^ 2 + q.1 ^ 2))
      (μx.prod (gaussianReal 0 1)) := by
    have h1 : MemLp (fun q : ℝ × ℝ => |q.1| + S * |q.2|) 2 (μx.prod (gaussianReal 0 1)) :=
      (hμx.comp_fst (gaussianReal 0 1)).abs.add
        (((memLp_id_gaussianReal 2).comp_snd μx).abs.const_mul S)
    exact (((integrable_const 1).add h1.integrable_sq).add
      (hμx.comp_fst (gaussianReal 0 1)).integrable_sq).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (hψc.measurable.comp (by
      have := hTm n
      fun_prop)).aestronglyMeasurable) ?_ hbi
    (.of_forall fun q => (hψc.tendsto _).comp
      (((tendsto_clamp q.1).add (hτ.mul_const q.2)).prodMk_nhds (tendsto_clamp q.1)))
  filter_upwards [hτ.abs.eventually_le_const (lt_add_one |σ|)] with n hn
  refine .of_forall fun q => (abs_le_of_pseudoLipschitz_prod hψ _).trans ?_
  have h1 : (T n q.1 + σ' n * q.2) ^ 2 ≤ (|q.1| + S * |q.2|) ^ 2 := by
    refine sq_le_sq.2 ((abs_add_le _ _).trans (le_trans (add_le_add (abs_clamp_le n _) ?_)
      (le_abs_self _)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  have h2 : T n q.1 ^ 2 ≤ q.1 ^ 2 := sq_le_sq.2 (abs_clamp_le n _)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h1) h2) hC0

/-- Applying a map to every entry of the noise and the signal pushes their laws forward. -/
private theorem map_prod_pi_pi {ι κ Z : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Z]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : Measure Z}
    [SFinite ρ] {T : ℝ → ℝ} (hT : Measurable T) :
    (((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => ν)).prod ρ).map
        (Prod.map (Prod.map (fun w i => T (w i)) fun x j => T (x j)) id) =
      ((Measure.pi fun _ : ι => μ.map T).prod (Measure.pi fun _ : κ => ν.map T)).prod ρ := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hT.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hT.aemeasurable).2 inferInstance
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.pi_map_pi fun _ => hT.aemeasurable, Measure.pi_map_pi fun _ => hT.aemeasurable]

/-- State evolution for the truncated signal and noise, read on the probability space of the
original ones. -/
private theorem tendsto_measureReal_csAmp_clamp {α : ℝ} (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw]
    {η η' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0} (hη : IsAmpDenoiser η η' L M) (t : ℕ) {ψ : ℝ × ℝ → ℝ}
    {Lψ : ℝ≥0} (hψ : ∀ p q, |ψ p - ψ q| ≤ Lψ * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    letI T := fun x : ℝ => max (-(m : ℝ)) (min (m : ℝ) x)
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (csAmpObservation (W N p.2)
              (W N p.2 *ᵥ (fun j => T (p.1.2 j)) + fun i => T (p.1.1 i)) η η' t j,
            T (p.1.2 j)) -
        ∫ q, ψ (T q.1 + √(csStateEvolution (μx.map T) (∫ x, x ^ 2 ∂μw.map T) α η t) * q.2,
          T q.1) ∂μx.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  set T := fun x : ℝ => max (-(m : ℝ)) (min (m : ℝ) x) with hT
  have hTm : Measurable T := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := μx) hTm.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μw) hTm.aemeasurable).2 inferInstance
  have hbd (μ : Measure ℝ) : ∀ᵐ x ∂μ.map T, |x| ≤ (m : ℝ) :=
    (ae_map_iff hTm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2
      (.of_forall fun x => abs_clamp_le_level m x)
  have hψc := continuous_of_pseudoLipschitz_prod hψ
  have hψm : Measurable fun p : ℝ × ℝ => ψ (p.1, T p.2) := hψc.measurable.comp (by fun_prop)
  have h := tendsto_measureReal_csAmp (μx := μx.map T) (μw := μw.map T) (R := m) hα hn hmn
    (hbd μx) (hbd μw) hη t (ψ := fun p => ψ (p.1, T p.2)) hψm (Cψ := (|ψ 0| + 2 * Lψ) * (1 + (m :
      ℝ) ^ 2))
    (by positivity) (fun x v => ?_) (Lψ := Lψ * (1 + 2 * m)) (fun x x' v => ?_) hε
  · refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) h
    set Φ := Prod.map (Prod.map (fun (w : ι N → ℝ) i => T (w i))
      (fun (x : κ N → ℝ) j => T (x j))) (id : EuclideanSpace ℝ (ι N × κ N) → _) with hΦ
    have hΦm : Measurable Φ := by fun_prop
    have hmap := map_prod_pi_pi (ι := ι N) (κ := κ N) (μ := μw) (ν := μx)
      (ρ := stdGaussian (EuclideanSpace ℝ (ι N × κ N))) hTm
    have hint : ∫ q, ψ (q.1 + √(csStateEvolution (μx.map T) (∫ x, x ^ 2 ∂μw.map T) α η t) * q.2,
          T q.1) ∂(μx.map T).prod (gaussianReal 0 1) =
        ∫ q, ψ (T q.1 + √(csStateEvolution (μx.map T) (∫ x, x ^ 2 ∂μw.map T) α η t) * q.2,
          T q.1) ∂μx.prod (gaussianReal 0 1) := by
      have e : (μx.map T).prod (gaussianReal 0 1) =
          (μx.prod (gaussianReal 0 1)).map (Prod.map T id) := by
        rw [← Measure.map_prod_map μx (gaussianReal 0 1) hTm measurable_id, Measure.map_id]
      have hm (σ : ℝ) : Measurable fun q : ℝ × ℝ => ψ (q.1 + σ * q.2, T q.1) :=
        hψc.measurable.comp ((by fun_prop : Measurable fun q : ℝ × ℝ => q.1 + σ * q.2).prodMk
          (hTm.comp measurable_fst))
      rw [e, integral_map (hTm.prodMap measurable_id).aemeasurable (hm _).aestronglyMeasurable]
      simp only [Prod.map_fst, Prod.map_snd, id_eq, hT, clamp_clamp]
    rw [← hmap, ← hint]
    have key {X Y : Type _} [MeasurableSpace X] [MeasurableSpace Y] (Q : Measure X)
        [IsFiniteMeasure Q] {f : X → Y} (hf : Measurable f) (B : Set Y) :
        Q.real (f ⁻¹' B) ≤ (Q.map f).real B :=
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hf.aemeasurable B)
    refine le_trans (le_of_eq ?_) (key _ hΦm _)
    congr 1
    ext p
    simp only [hΦ, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq, hT,
      clamp_clamp]
  · exact abs_prod_clamp_le hψ (abs_clamp_le_level m v) x
  · exact abs_prod_clamp_sub_le hψ (Nat.cast_nonneg m) (abs_clamp_le_level m v) x x'

/-- An average over coordinates with a common law exceeds `τ` with probability at most `γ` when
the mean is at most `γ τ`. -/
private theorem measureReal_le_average_comp_le_of_integral_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {μ : Measure ℝ} {f : ι → Ω → ℝ}
    (hf : ∀ i, MeasurePreserving (f i) P μ) {g : ℝ → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    {τ γ : ℝ} (hτ : 0 < τ) (h : ∫ x, g x ∂μ ≤ γ * τ) :
    P.real {ω | τ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, g (f i ω)} ≤ γ :=
  (measureReal_le_average_comp_le hf hg hg0 hτ).trans ((div_le_iff₀ hτ).2 h)

private theorem integral_sq_div_add_one_pos (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < (∫ x, x ^ 2 ∂μ) / γ + 1 :=
  add_pos_of_nonneg_of_pos (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hγ.le) one_pos

private theorem le_mul_div_add_one {γ : ℝ} (hγ : 0 < γ) (I : ℝ) :
    I ≤ γ * (I / γ + 1) := by
  rw [mul_add, mul_one, mul_div_cancel₀ _ hγ.ne']
  linarith

/-- When `α n / 2 ≤ d`, `√n ≤ √(2 / α) √d`. -/
private theorem sqrt_le_sqrt_two_div_mul {α n d : ℝ} (hα : 0 < α)
    (h : α / 2 * n ≤ d) : √n ≤ √(2 / α) * √d := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  linarith

/-- The union bound over six events. -/
private theorem measureReal_le_of_subset_union₆ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E A B C D F G : Set Ω} (h : E ⊆ A ∪ B ∪ C ∪ D ∪ F ∪ G) {a b c d f g : ℝ}
    (hA : P.real A ≤ a) (hB : P.real B ≤ b) (hC : P.real C ≤ c) (hD : P.real D ≤ d)
    (hF : P.real F ≤ f) (hG : P.real G ≤ g) : P.real E ≤ a + b + c + d + f + g := by
  refine (measureReal_mono h (measure_ne_top _ _)).trans ?_
  iterate 5 refine (measureReal_union_le _ _).trans (add_le_add ?_ (by assumption))
  exact hA

private theorem measurePreserving_noise_coord {ι κ Z : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Z] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] (i : ι) :
    MeasurePreserving (fun p => p.1.1 i)
      (((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => ν)).prod ρ) μ :=
  (measurePreserving_eval (fun _ : ι => μ) i).comp
    (measurePreserving_fst.comp measurePreserving_fst)

private theorem measurePreserving_signal_coord {ι κ Z : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Z] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] (j : κ) :
    MeasurePreserving (fun p => p.1.2 j)
      (((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => ν)).prod ρ) ν :=
  (measurePreserving_eval (fun _ : κ => ν) j).comp
    (measurePreserving_snd.comp measurePreserving_fst)

private theorem integrable_sq_sub_clamp {μ : Measure ℝ} (hμ : MemLp id 2 μ)
    (m : ℕ) : Integrable (fun x => (x - max (-(m : ℝ)) (min (m : ℝ) x)) ^ 2) μ :=
  (hμ.sub (hμ.mono (by fun_prop) (.of_forall fun x => abs_clamp_le m x))).integrable_sq

/-- **State evolution for signals and noise with a finite second moment.** For smooth denoisers
with bounded Lipschitz derivatives and a jointly pseudo-Lipschitz test function `ψ`, the average of
`ψ` over the effective observation `Aᵀ z^t + x^t` and the signal converges in probability to its
expectation under `(X + τ t Z, X)`. -/
theorem tendsto_measureReal_csAmp_of_memLp {α : ℝ} (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw]
    (hμx : MemLp id 2 μx) (hμw : MemLp id 2 μw) {η η' : ℕ → ℝ → ℝ} {L : ℝ≥0} {M : ℕ → ℝ≥0}
    (hη : IsAmpDenoiser η η' (fun _ => L) M) (t : ℕ) {ψ : ℝ × ℝ → ℝ} {Lψ : ℝ≥0}
    (hψ : ∀ p q, |ψ p - ψ q| ≤ Lψ * (1 + ‖p‖ + ‖q‖) * ‖p - q‖) {ε : ℝ} (hε : 0 < ε) :
    letI τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' t j, p.1.2 j) -
        ∫ q, ψ (q.1 + τ * q.2, q.1) ∂μx.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun N => hb.trans_le measureReal_nonneg,
    fun β hβ => ?_⟩
  obtain ⟨a, ha, hop⟩ := exists_tendsto_measureReal_csAmp_opNorm_gt (μx := μx) (μw := μw)
    (κ := κ) hα hn hmn
  set γ := β / 8 with hγ
  have hγ0 : 0 < γ := by positivity
  set Mx := (∫ x, x ^ 2 ∂μx) / γ + 1 with hMx
  set Mw := (∫ x, x ^ 2 ∂μw) / γ + 1 with hMw
  have hMx0 : 0 < Mx := integral_sq_div_add_one_pos μx hγ0
  have hMw0 : 0 < Mw := integral_sq_div_add_one_pos μw hγ0
  obtain ⟨τ, hτ, hdet⟩ := exists_abs_average_csAmp_sub_le hη hψ (a := a) (c := α + 1)
    (q := √(2 / α)) (Mx := Mx) (Mw := Mw) ha.le (by positivity) (Real.sqrt_nonneg _) hMx0.le t
    (show 0 < ε / 3 by positivity)
  obtain ⟨m, hex, hew, hEm⟩ := (((tendsto_integral_sq_sub_clamp hμx).eventually_le_const
    (show 0 < γ * τ by positivity)).and (((tendsto_integral_sq_sub_clamp hμw).eventually_le_const
    (show 0 < γ * τ by positivity)).and ((tendsto_integral_clamp hμx hμw (α := α) hη.lipschitzWith
    hψ t).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))))).exists
  have htr := tendsto_measureReal_csAmp_clamp hα hn hmn (μx := μx) (μw := μw) hη t hψ m
    (show 0 < ε / 3 by positivity)
  filter_upwards [hop.eventually_lt_const hγ0, htr.eventually_lt_const hγ0,
    hn.eventually_gt_atTop 0, hmn.eventually (eventually_le_nhds (lt_add_one α)),
    hmn.eventually (eventually_ge_nhds (half_lt_self hα))] with N hopN htrN h0 h1 h2
  have hfw := measurePreserving_noise_coord (ι := ι N) (κ := κ N) (μ := μw) (ν := μx)
    (ρ := stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
  have hfx := measurePreserving_signal_coord (ι := ι N) (κ := κ N) (μ := μw) (ν := μx)
    (ρ := stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
  have m1 := measureReal_le_average_comp_le_of_integral_le hfw hμw.integrable_sq
    (fun _ => sq_nonneg _) hMw0 (le_mul_div_add_one hγ0 _)
  have m2 := measureReal_le_average_comp_le_of_integral_le hfx hμx.integrable_sq
    (fun _ => sq_nonneg _) hMx0 (le_mul_div_add_one hγ0 _)
  have m3 := measureReal_le_average_comp_le_of_integral_le hfw (integrable_sq_sub_clamp hμw m)
    (fun _ => sq_nonneg _) hτ hew
  have m4 := measureReal_le_average_comp_le_of_integral_le hfx (integrable_sq_sub_clamp hμx m)
    (fun _ => sq_nonneg _) hτ hex
  have hk : (0 : ℝ) < Fintype.card (ι N) := by exact_mod_cast h0
  have hnq := sqrt_le_sqrt_two_div_mul hα ((le_div_iff₀ hk).1 h2)
  refine lt_of_le_of_lt (measureReal_le_of_subset_union₆ (fun p hp => ?_) hopN.le m1 m2 m3 m4
    htrN.le) (by linarith : γ + γ + γ + γ + γ + γ < β)
  by_contra hc
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  simp only [Set.mem_ofPred_eq, not_lt, not_le] at c0 c1 c2 c3 c4 hp
  obtain ⟨hA, hAt⟩ := norm_mulVec_le_of_l2_opNorm_le c0
  have hd := hdet (ι N) (κ N) _ p.1.2 (fun j => max (-(m : ℝ)) (min (m : ℝ) (p.1.2 j))) p.1.1
    (fun i => max (-(m : ℝ)) (min (m : ℝ) (p.1.1 i))) h0 ((div_le_iff₀ hk).1 h1) hnq hA hAt
    c2.le c1.le (fun j => abs_clamp_le m _) (fun i => abs_clamp_le m _) c4.le c3.le
  rw [Real.dist_eq] at hEm
  refine hp.not_gt ((abs_sub_le _ _ _).trans_lt (lt_of_lt_of_le (add_lt_add_of_le_of_lt hd
    ((abs_sub_le _ _ _).trans_lt (add_lt_add (not_le.1 c5) hEm))) (by linarith)))

end ProbabilityTheory

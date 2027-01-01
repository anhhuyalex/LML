/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.FrameDecomposition
public import LeanMachineLearning.ForMathlib.Order.TendstoBiSup
public import
  LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianProductSingularValue
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LowRankRidgeless
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The first case of (12.23) for deep random layers

Deep linear random features through widths `n₀, …, n_{l+u}`, whose narrowest width `r = n_l` is
larger than the number `p` of samples. The feature covariance is `K = M Mᵀ`, where `M` is the
transpose of the product of the layers, and it has rank `r`. We show that in the proportional regime
its nonzero spectrum lies in a fixed interval with high probability, and deduce the limit of the
minimum norm risk from the statement for deterministic features.

The layers are split at the narrowest width: `M = (W_l ⋯ W₁)ᵀ (W_{l+u} ⋯ W_{l+1})ᵀ`.

## Main results

* `exists_tendsto_measure_not_frame_layers`: the spectrum of `K`.
* `exists_tendsto_measure_lowRankRisk_layers`: outside a set of layers of vanishing probability,
  the risk is close to its equivalent with data probability close to one, uniformly.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  Proposition 12.3.2, the first case of (12.23), derived there with the replica method.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

/-- The law of the layers below and above the level `l`. -/
local notation "ν[" n ", " l ", " u "]" =>
  Measure.prod (Γ[n, l]) (Γ[fun j => n (l + j), u])

/-- The matrix of the deep linear features `M = (W_l ⋯ W₁)ᵀ (W_{l+u} ⋯ W_{l+1})ᵀ`. -/
local notation "𝐌[" n ", " l ", " u ", " y "]" =>
  ((matrixProduct n l (Prod.fst y))ᵀ * (matrixProduct (fun j => n (l + j)) u (Prod.snd y))ᵀ)

/-- `T = K (K + κ)⁻¹`. -/
local notation "𝐓[" K ", " κ "]" => (K * (K + κ • 1)⁻¹)

/-- The equivalent `p / (p - S) · |κ (K + κ)⁻¹ θ|² + σ² S / (p - S)` of the risk, `S = tr T²`. -/
local notation "𝐄[" σ ", " p ", " K ", " θ ", " κ "]" =>
  ((p : ℝ) / (p - Matrix.trace (𝐓[K, κ] * 𝐓[K, κ])) *
      ((κ • ((K + κ • 1)⁻¹ *ᵥ θ)) ⬝ᵥ (κ • ((K + κ • 1)⁻¹ *ᵥ θ))) +
    σ * (Matrix.trace (𝐓[K, κ] * 𝐓[K, κ]) / (p - Matrix.trace (𝐓[K, κ] * 𝐓[K, κ]))))

/-- Two sequences proportional to `p → ∞` have a proportional quotient. -/
private lemma tendsto_div_of_tendsto_div {a b p : ℕ → ℕ} {x y : ℝ} (hp : Tendsto p atTop atTop)
    (hy : y ≠ 0) (ha : Tendsto (fun k => (a k : ℝ) / p k) atTop (𝓝 x))
    (hb : Tendsto (fun k => (b k : ℝ) / p k) atTop (𝓝 y)) :
    Tendsto (fun k => (a k : ℝ) / b k) atTop (𝓝 (x / y)) := by
  refine (ha.div hb hy).congr' ?_
  filter_upwards [hp.eventually_gt_atTop 0] with k hk
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 hk.ne') _ _

/-- A sequence with a positive ratio to `p → ∞` tends to infinity. -/
private lemma tendsto_atTop_of_tendsto_div {a p : ℕ → ℕ} {x : ℝ} (hp : Tendsto p atTop atTop)
    (hx : 0 < x) (ha : Tendsto (fun k => (a k : ℝ) / p k) atTop (𝓝 x)) :
    Tendsto a atTop atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
  refine (Tendsto.pos_mul_atTop hx ha (tendsto_natCast_atTop_atTop.comp hp)).congr' ?_
  filter_upwards [hp.eventually_gt_atTop 0] with k hk
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne')

/-- Consecutive widths proportional to `p` are comparable. -/
private lemma exists_growth_bound {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ} {L : ℕ}
    (hp : Tendsto p atTop atTop) (hα0 : ∀ j ≤ L, 0 < α j)
    (hratio : ∀ j ≤ L, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) :
    ∃ A : ℝ, 0 < A ∧
      ∀ᶠ k in atTop, ∀ j < L, 0 < n k (j + 1) ∧ (n k (j + 1) : ℝ) ≤ A * n k j := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range L) : 0 ≤ α (j + 1) / α j := by
    rw [Finset.mem_range] at hj
    exact (div_pos (hα0 _ (by omega)) (hα0 _ (by omega))).le
  set A := 1 + ∑ j ∈ Finset.range L, α (j + 1) / α j with hA
  refine ⟨A, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg hterm), ?_⟩
  have h : ∀ᶠ k in atTop, ∀ j ∈ Finset.range L,
      0 < n k (j + 1) ∧ 0 < n k j ∧ (n k (j + 1) : ℝ) / n k j < A := by
    refine (eventually_all_finset _).2 fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have htop (i : ℕ) (hi : i ≤ L) :=
      (tendsto_atTop_of_tendsto_div hp (hα0 i hi) (hratio i hi)).eventually_gt_atTop 0
    have hlt : α (j + 1) / α j < A := by
      have h1 := Finset.single_le_sum hterm hj
      rw [hA]
      linarith
    exact (htop (j + 1) (by omega)).and ((htop j (by omega)).and
      ((tendsto_div_of_tendsto_div hp (hα0 j (by omega)).ne' (hratio (j + 1) (by omega))
        (hratio j (by omega))).eventually_lt_const hlt))
  filter_upwards [h] with k hk j hj
  obtain ⟨h1, h2, h3⟩ := hk j (Finset.mem_range.2 hj)
  exact ⟨h1, ((div_lt_iff₀ (Nat.cast_pos.2 h2)).1 h3).le⟩

/-- In the proportional regime the widths other than the narrowest exceed it by a fixed factor, and
consecutive widths are comparable. -/
private lemma exists_width_bounds {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ} {l u : ℕ}
    (hp : Tendsto p atTop atTop) (hα0 : ∀ j ≤ l + u, 0 < α j)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) :
    ∃ ρ A : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < A ∧
      (∀ᶠ k in atTop, ∀ j ≤ l + u, j ≠ l → (n k l : ℝ) ≤ ρ * n k j) ∧
      (∀ᶠ k in atTop, ∀ j < l + u, 0 < n k (j + 1) ∧ (n k (j + 1) : ℝ) ≤ A * n k j) ∧
      (∀ j ≤ l + u, Tendsto (fun k => n k j) atTop atTop) := by
  have hl : l ≤ l + u := Nat.le_add_right l u
  have hquot (i j : ℕ) (hi : i ≤ l + u) (hj : j ≤ l + u) :
      Tendsto (fun k => (n k i : ℝ) / n k j) atTop (𝓝 (α i / α j)) :=
    tendsto_div_of_tendsto_div hp (hα0 j hj).ne' (hratio i hi) (hratio j hj)
  have htop (j : ℕ) (hj : j ≤ l + u) : Tendsto (fun k => n k j) atTop atTop :=
    tendsto_atTop_of_tendsto_div hp (hα0 j hj) (hratio j hj)
  set s := (Finset.range (l + u + 1)).erase l with hs
  set m := (insert (1 / 2 : ℝ) (s.image fun j => α l / α j)).max' (Finset.insert_nonempty _ _)
    with hm
  have hmem (j : ℕ) (hj : j ∈ s) : j ≤ l + u ∧ j ≠ l := by
    rw [hs, Finset.mem_erase, Finset.mem_range] at hj
    exact ⟨by omega, hj.1⟩
  have hm1 : m < 1 := by
    refine (Finset.max'_lt_iff _ _).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · norm_num
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := hmem j hj
    exact (div_lt_one (hα0 j h1)).2 (hmin j h1 h2)
  have hm0 : (1 / 2 : ℝ) ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  obtain ⟨A, hA0, hgrow⟩ := exists_growth_bound hp hα0 hratio
  refine ⟨(1 + m) / 2, A, by linarith, by linarith, hA0, ?_, hgrow, htop⟩
  have h : ∀ᶠ k in atTop, ∀ j ∈ s, (n k l : ℝ) / n k j < (1 + m) / 2 := by
    refine (eventually_all_finset s).2 fun j hj => ?_
    refine (hquot l j hl (hmem j hj).1).eventually_lt_const (lt_of_le_of_lt ?_
      (show m < (1 + m) / 2 by linarith))
    exact Finset.le_max' _ (α l / α j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun j => α l / α j) hj))
  have hpos : ∀ᶠ k in atTop, ∀ j ∈ s, 0 < n k j :=
    (eventually_all_finset s).2 fun j hj => (htop j (hmem j hj).1).eventually_gt_atTop 0
  filter_upwards [h, hpos] with k hk hk0 j hj hjl
  have hjs : j ∈ s := by
    rw [hs, Finset.mem_erase, Finset.mem_range]
    exact ⟨hjl, by omega⟩
  exact ((div_lt_iff₀ (Nat.cast_pos.2 (hk0 j hjs))).1 (hk j hjs)).le

/-- The norm of a product of layers with widths proportional to `p` is bounded with high
probability. -/
private lemma exists_tendsto_measure_norm_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ} {L : ℕ}
    (hp : Tendsto p atTop atTop) (hα0 : ∀ j ≤ L, 0 < α j)
    (hratio : ∀ j ≤ L, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) :
    ∃ C : ℝ, Tendsto (fun k => Γ[n k, L] {Y | C < ‖matrixProduct (n k) L Y‖}) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_tendsto_measureReal_opNorm_matrixProduct n L
    (c := fun j => α 0 / α (j + 1))
    (fun j hj => div_pos (hα0 0 (Nat.zero_le _)) (hα0 _ (by omega)))
    (tendsto_atTop_of_tendsto_div hp (hα0 0 (Nat.zero_le _)) (hratio 0 (Nat.zero_le _)))
    fun j hj => tendsto_div_of_tendsto_div hp (hα0 _ (by omega)).ne' (hratio 0 (Nat.zero_le _))
      (hratio (j + 1) (by omega))
  simp only [measureReal_def] at hC
  rw [ENNReal.tendsto_toReal_zero_iff fun k => measure_ne_top _ _] at hC
  exact ⟨C, hC⟩

/-- The deterministic step: if the layers below and above the level `l` have bounded norm and do not
collapse the `r`-dimensional middle space, then `M Mᵀ` has a frame decomposition. -/
private lemma exists_frame_of_layer_bounds {d r t : ℕ} (P : Matrix (Fin r) (Fin d) ℝ)
    (Q : Matrix (Fin t) (Fin r) ℝ) {cP cQ CP CQ : ℝ} (hcP : 0 < cP) (hcQ : 0 < cQ)
    (hP : ∀ x, cP * (x ⬝ᵥ x) ≤ (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x))
    (hQ : ∀ x, cQ * (x ⬝ᵥ x) ≤ (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) (hPn : ‖P‖ ≤ CP) (hQn : ‖Q‖ ≤ CQ) :
    ∃ (U : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Set.Icc (cP * cQ) (CP ^ 2 * CQ ^ 2)) ∧
      Pᵀ * Qᵀ * (Pᵀ * Qᵀ)ᵀ = U * diagonal s * Uᵀ := by
  have hsq {a b : ℕ} (C : Matrix (Fin a) (Fin b) ℝ) {c : ℝ} (hC : ‖C‖ ≤ c) (x : Fin b → ℝ) :
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x) :=
    (C.mulVec_dotProduct_mulVec_self_le x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hC 2)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)))
  have hPn' : ‖Pᵀ‖ ≤ CP := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  refine exists_frame_diagonal_mul_of_le Pᵀ Qᵀ hcQ hcP (sq_nonneg CP) hP (hsq _ hPn')
    (fun x => ?_) fun x => ?_
  · rw [transpose_transpose]
    exact hQ x
  · rw [transpose_transpose]
    exact hsq _ hQn x

/-- **The spectrum of the feature covariance of a deep linear network.** In the proportional regime
`n_j / p → α_j` with `α_l` the strictly smallest ratio, there are `0 < s₀ ≤ s₁` such that with
probability tending to one `M Mᵀ = U diag(s) Uᵀ` with `Uᵀ U = 1`, `n_l` directions and every
`sᵢ` in `[s₀, s₁]`. -/
theorem exists_tendsto_measure_not_frame_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ}
    {l u : ℕ} (hp : Tendsto p atTop atTop) (hα0 : ∀ j ≤ l + u, 0 < α j)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) :
    ∃ s0 s1 : ℝ, 0 < s0 ∧ Tendsto (fun k => ν[n k, l, u] {y |
      ¬ ∃ (U : Matrix (Fin (n k 0)) (Fin (n k l)) ℝ) (s : Fin (n k l) → ℝ), Uᵀ * U = 1 ∧
        (∀ i, s i ∈ Set.Icc s0 s1) ∧
        𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ = U * diagonal s * Uᵀ}) atTop (𝓝 0) := by
  obtain ⟨ρ, A, hρ0, hρ1, hA0, hwide, hgrow, htop⟩ := exists_width_bounds hp hα0 hmin hratio
  have hl : l ≤ l + u := Nat.le_add_right l u
  have hr : Tendsto (fun k => n k l) atTop atTop := htop l hl
  obtain ⟨cB, hcB, hB⟩ := exists_tendsto_measure_not_forall_le_matrixProduct_transpose_mulVec
    n l hρ0 hρ1 hA0 hr (fun k => (1 : Matrix (Fin (n k l)) (Fin (n k l)) ℝ)) (fun k => by simp)
    (hwide.mono fun k h j hj => h j (by omega) (by omega))
    (hgrow.mono fun k h j hj => h j (by omega))
  obtain ⟨cA, hcA, hA⟩ := exists_tendsto_measure_not_forall_le_matrixProduct_mulVec
    (fun k j => n k (l + j)) u hρ0 hρ1 hr
    (fun k => (1 : Matrix (Fin (n k l)) (Fin (n k l)) ℝ)) (fun k => by simp)
    (hwide.mono fun k h j hj => h (l + (j + 1)) (by omega) (by omega))
  obtain ⟨C1, hC1⟩ := exists_tendsto_measure_norm_layers (L := l) hp
    (fun j hj => hα0 j (by omega)) fun j hj => hratio j (by omega)
  obtain ⟨C2, hC2⟩ := exists_tendsto_measure_norm_layers (n := fun k j => n k (l + j))
    (α := fun j => α (l + j)) (L := u) hp (fun j hj => hα0 _ (by omega))
    fun j hj => hratio _ (by omega)
  refine ⟨cB * cA, C1 ^ 2 * C2 ^ 2, mul_pos hcB hcA, ?_⟩
  have hsum := ((hB.add hC1).add hA).add hC2
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun k => ?_
  set E : Set (∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) := {Y | ¬ ∀ x,
      cB * (((1 : Matrix (Fin (n k l)) (Fin (n k l)) ℝ) *ᵥ x) ⬝ᵥ (1 *ᵥ x)) ≤
        ((matrixProduct (n k) l Y)ᵀ *ᵥ (1 *ᵥ x)) ⬝ᵥ ((matrixProduct (n k) l Y)ᵀ *ᵥ (1 *ᵥ x))}
    with hE
  set E' := {Y : ∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ |
    C1 < ‖matrixProduct (n k) l Y‖} with hE'
  set F : Set (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ) := {Y | ¬ ∀ x,
      cA * (((1 : Matrix (Fin (n k l)) (Fin (n k l)) ℝ) *ᵥ x) ⬝ᵥ (1 *ᵥ x)) ≤
        (matrixProduct (fun j => n k (l + j)) u Y *ᵥ
            ((1 : Matrix (Fin (n k l)) (Fin (n k l)) ℝ) *ᵥ x)) ⬝ᵥ
          (matrixProduct (fun j => n k (l + j)) u Y *ᵥ
            ((1 : Matrix (Fin (n k l)) (Fin (n k l)) ℝ) *ᵥ x))} with hF
  set F' := {Y : ∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ |
    C2 < ‖matrixProduct (fun j => n k (l + j)) u Y‖} with hF'
  refine le_trans (measure_mono (t := E ×ˢ Set.univ ∪ E' ×ˢ Set.univ ∪ Set.univ ×ˢ F ∪
    Set.univ ×ˢ F') fun y hy => ?_) ?_
  · by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    simp only [hE, hE', hF, hF', Set.mem_ofPred_eq, not_not, not_lt, one_mulVec] at h1 h2 h3 h4
    exact hy (exists_frame_of_layer_bounds (matrixProduct (n k) l y.1)
      (matrixProduct (fun j => n k (l + j)) u y.2) hcB hcA h1 h3 h2 h4)
  · refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
      simp only [Measure.prod_prod, measure_univ, mul_one, one_mul] <;> exact le_rfl

/-- **The first case of (12.23) for deep Gaussian layers.** In the proportional regime with
`α_l = min α_j > 1`, outside a set of layers of probability tending to zero the minimum norm risk is
within `ε` of `p / (p - S) · |κ (K + κ)⁻¹ θ|² + σ² S / (p - S)` with data probability tending to
one, uniformly over that set. Here `K = M Mᵀ`, `tr (K (K + κ)⁻¹) = p` and
`S = tr ((K (K + κ)⁻¹)²)`; `κ` is any choice of a solution. -/
theorem exists_tendsto_measure_lowRankRisk_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ}
    {l u : ℕ} {h : ℝ} (σ_sq : ℝ) (hp : Tendsto p atTop atTop) (hα0 : ∀ j ≤ l + u, 0 < α j)
    (hα1 : 1 < α l) (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j)))
    (θ : ∀ k, Fin (n k 0) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h)
    (κ : ∀ k, (∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ) → ℝ)
    (hκ : ∀ k y, (∃ t : ℝ, 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ)) →
      0 < κ k y ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + κ k y • 1)⁻¹).trace = (p k : ℝ)) :
    ∃ G : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
        (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)),
      Tendsto (fun k => ν[n k, l, u] (G k)ᶜ) atTop (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun k => ⨆ y ∈ G k, γ[p k, n k 0] {Z | ε ≤
        |conditionalRisk σ_sq (θ k) (Matrix.of Z) 𝐌[n k, l, u, y] -
          𝐄[σ_sq, p k, 𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ, θ k, κ k y]|})
        atTop (𝓝 0) := by
  obtain ⟨s0, s1, hs0, hG⟩ := exists_tendsto_measure_not_frame_layers (l := l) (u := u) hp hα0
    hmin hratio
  set G : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)) := fun k => {y |
    ∃ (U : Matrix (Fin (n k 0)) (Fin (n k l)) ℝ) (s : Fin (n k l) → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Set.Icc s0 s1) ∧
      𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ = U * diagonal s * Uᵀ} with hGdef
  have hGc : Tendsto (fun k => ν[n k, l, u] (G k)ᶜ) atTop (𝓝 0) := hG
  refine ⟨G, hGc, fun ε hε => ?_⟩
  refine ENNReal.tendsto_biSup_of_forall_tendsto G _ (fun _ _ => prob_le_one) fun y hy => ?_
  have hne : ∀ᶠ k in atTop, (G k).Nonempty := by
    filter_upwards [hGc.eventually_lt_const one_pos] with k hk
    refine Set.ne_empty_iff_nonempty.1 fun he => ?_
    rw [he, Set.compl_empty, measure_univ] at hk
    exact lt_irrefl _ hk
  have hl : l ≤ l + u := Nat.le_add_right l u
  have hrat : Tendsto (fun k => (p k : ℝ) / n k l) atTop (𝓝 (α l)⁻¹) := by
    simpa only [inv_div] using (hratio l hl).inv₀ (hα0 l hl).ne'
  have hα1' : (α l)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
  obtain ⟨-, -, -, -, -, -, -, htop⟩ := exists_width_bounds hp hα0 hmin hratio
  have hev : ∀ᶠ k in atTop, y k ∈ G k ∧ p k < n k l ∧ 0 < p k := by
    filter_upwards [hy, hne, hrat.eventually_lt_const hα1', hp.eventually_gt_atTop 0,
      (htop l hl).eventually_gt_atTop 0] with k h1 h2 h3 h4 h5
    exact ⟨h1 h2, by exact_mod_cast (div_lt_one (Nat.cast_pos.2 h5)).1 h3, h4⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have hmem (k : ℕ) := (hK (k + K) (Nat.le_add_left K k)).1
  have hframe (k : ℕ) := hmem k
  simp only [hGdef, Set.mem_ofPred_eq] at hframe
  have hκ' (k : ℕ) := hκ (k + K) (y (k + K)) (by
    obtain ⟨U, s, hU, hs, hM⟩ := hframe k
    have hpos (i : Fin (n (k + K) l)) : 0 < s i := hs0.trans_le (hs i).1
    have h := hK (k + K) (Nat.le_add_left K k)
    obtain ⟨t, ⟨ht, hsum⟩, -⟩ := existsUnique_sum_div_add_eq (n := (p (k + K) : ℝ)) hpos
      (Nat.cast_pos.2 h.2.2) (by rw [Fintype.card_fin]; exact_mod_cast h.2.1)
    exact ⟨t, ht, (lowRank_resolvent_statistics hU hpos ht hM 0).1.trans hsum⟩)
  refine (tendsto_add_atTop_iff_nat K).1 ?_
  have hsh := tendsto_add_atTop_nat K
  exact tendsto_measure_lowRankRisk_sub_resolvent σ_sq (p := fun k => p (k + K))
    (n := fun k => n (k + K) 0) (m := fun k => n (k + K) (l + u)) (r := fun k => n (k + K) l)
    (s1 := s1) hα1' (fun k => (hK (k + K) (Nat.le_add_left K k)).2.2)
    ((htop l hl).comp hsh)
    (hrat.comp hsh) hs0 (fun k => 𝐌[n (k + K), l, u, y (k + K)]) hframe
    (fun k => θ (k + K)) (fun k => hθ (k + K)) (fun k => κ (k + K) (y (k + K)))
    (fun k => (hκ' k).1) (fun k => (hκ' k).2) hε

end LinearRegression.DoubleDescent

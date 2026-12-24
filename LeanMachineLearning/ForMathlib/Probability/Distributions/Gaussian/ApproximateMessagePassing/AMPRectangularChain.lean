/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Fintype.BlockIndex
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPIteration
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec

/-!
# The iteration of approximate message passing for a spiked rectangular Gaussian matrix

The data is the `n × m` matrix `W = √(lam / n) u* v*ᵀ + ξ` with i.i.d. standard Gaussian noise `ξ`,
and the iteration is
`u^(k+1) = W gv^k (v^k) / √n - (n⁻¹ ∑ j, gv^k' (v^k_j)) gu^(k-1) (u^(k-1))`,
`v^(k+1) = Wᵀ gu^k (u^k) / √n - (n⁻¹ ∑ i, gu^k' (u^k_i)) gv^(k-1) (v^(k-1))`,
started at `u^0 = u*`, `v^0 = v*`. A denoiser also reads the entry of `u*` or `v*` of its
coordinate, as in `gu^k (u*_i, u^k_i)`; with `lam = 0` these entries are arbitrary side information,
such as the noise of a measurement. An uninformative start is obtained with denoisers at step `0`
which do not depend on the iterate.

The iteration splits into two chains, `u^0, v^1, u^2, …` and `v^0, u^1, v^2, …`. Both are read off
one symmetric iteration on `n + m` coordinates in which the denoiser at time `τ` reads the iterate
at time `τ - 1`: the step `k` of the chain `c` is its iterate at time `2 k + c - 1`
(`rectAmpChainField_eq`). The data of the symmetric model, read on the two blocks, has the law of
the rectangular model (`measurePreserving_rectAmpData`).

## Main definitions

* `ProbabilityTheory.rectAmpField`: the iterates `(u^k, v^k)`.
* `ProbabilityTheory.rectAmpStateEvolution`: the state evolution recursion.
* `ProbabilityTheory.rectAmpCovariance`: the state evolution covariances of two steps.
* `rectAmpChainField`: notation for the symmetric iteration containing one chain.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (12.87)-(12.100).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### The iteration and its state evolution -/

section Iteration

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (lam : ℝ) (gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ)

/-- `rectAmpMulVec n lam u v ξ y` applies the data matrix `√(lam / n) u* v*ᵀ + ξ`, divided by
`√n`, to `y`. -/
scoped macro:max "rectAmpMulVec " n:term:max ppSpace lam:term:max ppSpace u:term:max ppSpace
    v:term:max ppSpace ξ:term:max ppSpace y:term:max : term =>
  `(fun i => (∑ j, (√($lam / ($n : ℝ)) * $u i * $v j + $ξ i j) * $y j) / √($n : ℝ))

/-- `rectAmpVecMul n lam u v ξ y` applies the transposed data matrix, divided by `√n`, to
`y`. -/
scoped macro:max "rectAmpVecMul " n:term:max ppSpace lam:term:max ppSpace u:term:max ppSpace
    v:term:max ppSpace ξ:term:max ppSpace y:term:max : term =>
  `(fun j => (∑ i, (√($lam / ($n : ℝ)) * $u i * $v j + $ξ i j) * $y i) / √($n : ℝ))

/-- **Approximate message passing for the spiked rectangular matrix** (Zdeborová,
(12.87)-(12.89)): the pair `(u^k, v^k)` for the signals `u`, `v` and the noise `ξ`. -/
def rectAmpField (u : ι → ℝ) (v : κ → ℝ) (ξ : ι → κ → ℝ) : ℕ → (ι → ℝ) × (κ → ℝ)
  | 0 => (u, v)
  | 1 => (rectAmpMulVec (Fintype.card ι) lam u v ξ fun j => gv 0 (v j) (v j),
      rectAmpVecMul (Fintype.card ι) lam u v ξ fun i => gu 0 (u i) (u i))
  | k + 2 =>
    let p := rectAmpField u v ξ k
    let q := rectAmpField u v ξ (k + 1)
    (fun i => rectAmpMulVec (Fintype.card ι) lam u v ξ (fun j => gv (k + 1) (v j) (q.2 j)) i -
        (Fintype.card ι : ℝ)⁻¹ * (∑ j, gv' (k + 1) (v j) (q.2 j)) * gu k (u i) (p.1 i),
      fun j => rectAmpVecMul (Fintype.card ι) lam u v ξ (fun i => gu (k + 1) (u i) (q.1 i)) j -
        (Fintype.card ι : ℝ)⁻¹ * (∑ i, gu' (k + 1) (u i) (q.1 i)) * gv k (v j) (p.2 j))

variable (u : ι → ℝ) (v : κ → ℝ) (ξ : ι → κ → ℝ)

theorem rectAmpField_zero : rectAmpField lam gu gv gu' gv' u v ξ 0 = (u, v) := (rfl)

theorem rectAmpField_one : rectAmpField lam gu gv gu' gv' u v ξ 1 =
    (rectAmpMulVec (Fintype.card ι) lam u v ξ fun j => gv 0 (v j) (v j),
      rectAmpVecMul (Fintype.card ι) lam u v ξ fun i => gu 0 (u i) (u i)) := (rfl)

/-- The recursion of the iteration. -/
theorem rectAmpField_add_two (k : ℕ) : rectAmpField lam gu gv gu' gv' u v ξ (k + 2) =
    (fun i => rectAmpMulVec (Fintype.card ι) lam u v ξ
          (fun j => gv (k + 1) (v j) ((rectAmpField lam gu gv gu' gv' u v ξ (k + 1)).2 j)) i -
        (Fintype.card ι : ℝ)⁻¹ *
          (∑ j, gv' (k + 1) (v j) ((rectAmpField lam gu gv gu' gv' u v ξ (k + 1)).2 j)) *
          gu k (u i) ((rectAmpField lam gu gv gu' gv' u v ξ k).1 i),
      fun j => rectAmpVecMul (Fintype.card ι) lam u v ξ
          (fun i => gu (k + 1) (u i) ((rectAmpField lam gu gv gu' gv' u v ξ (k + 1)).1 i)) j -
        (Fintype.card ι : ℝ)⁻¹ *
          (∑ i, gu' (k + 1) (u i) ((rectAmpField lam gu gv gu' gv' u v ξ (k + 1)).1 i)) *
          gv k (v j) ((rectAmpField lam gu gv gu' gv' u v ξ k).2 j)) := (rfl)

end Iteration

/-- Denoisers with bounded Lipschitz derivatives. They are Lipschitz, and need not be bounded. -/
structure IsAmpDenoiser (g g' : ℕ → ℝ → ℝ) (L M : ℕ → ℝ≥0) : Prop where
  hasDerivAt : ∀ k x, HasDerivAt (g k) (g' k x) x
  abs_deriv_le : ∀ k x, |g' k x| ≤ L k
  lipschitzWith_deriv : ∀ k, LipschitzWith (M k) (g' k)

/-- A denoiser of an approximate message passing iteration is measurable. -/
theorem IsAmpDenoiser.measurable {g g' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0}
    (h : IsAmpDenoiser g g' L M) (k : ℕ) : Measurable (g k) :=
  (continuous_iff_continuousAt.2 fun x => (h.hasDerivAt k x).continuousAt).measurable

theorem IsAmpDenoiser.lipschitzWith {g g' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0}
    (h : IsAmpDenoiser g g' L M) (k : ℕ) : LipschitzWith (L k) (g k) :=
  lipschitzWith_of_nnNorm_deriv_le (fun x => (h.hasDerivAt k x).differentiableAt) fun x => by
    rw [(h.hasDerivAt k x).deriv]
    exact_mod_cast h.abs_deriv_le k x

/-- Denoisers which also read one real number of side information per coordinate, such as the
entry of a signal or of the measurement noise: for each value `s` of it they have bounded Lipschitz
derivatives, with constants independent of `s`, they are jointly measurable and bounded at `0`. -/
structure IsAmpSideDenoiser (g g' : ℕ → ℝ → ℝ → ℝ) (B L M : ℕ → ℝ≥0) : Prop where
  isAmpDenoiser : ∀ s, IsAmpDenoiser (fun k => g k s) (fun k => g' k s) L M
  measurable : ∀ k, Measurable fun p : ℝ × ℝ => g k p.1 p.2
  abs_zero_le : ∀ k s, |g k s 0| ≤ B k

/-- Denoisers which ignore the side information. -/
theorem IsAmpDenoiser.isAmpSideDenoiser {g g' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0}
    (h : IsAmpDenoiser g g' L M) :
    IsAmpSideDenoiser (fun k _ => g k) (fun k _ => g' k) (fun k => ‖g k 0‖₊) L M :=
  ⟨fun _ => h, fun k => (h.measurable k).comp measurable_snd, fun _ _ => le_rfl⟩

/-- The derivative of a denoiser with side information is jointly measurable. -/
theorem IsAmpSideDenoiser.measurable_deriv {g g' : ℕ → ℝ → ℝ → ℝ} {B L M : ℕ → ℝ≥0}
    (h : IsAmpSideDenoiser g g' B L M) (k : ℕ) :
    Measurable fun p : ℝ × ℝ => g' k p.1 p.2 := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : ℝ × ℝ) =>
      (1 / ((n : ℝ) + 1))⁻¹ * (g k p.1 (p.2 + 1 / ((n : ℝ) + 1)) - g k p.1 p.2))
    (fun n => ?_) (tendsto_pi_nhds.2 fun p =>
      (((h.isAmpDenoiser p.1).hasDerivAt k p.2).tendsto_slope_zero_right).comp ht)
  exact (((h.measurable k).comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
    (p.1, p.2 + 1 / ((n : ℝ) + 1)))).sub (h.measurable k)).const_mul _

section StateEvolution

variable (μu μv : Measure ℝ) (lam α : ℝ) (gu gv : ℕ → ℝ → ℝ → ℝ)

/-- The state evolution recursion of the rectangular iteration (Zdeborová, (12.97)-(12.100)): the
pairs `((μu_k, τu_k), (μv_k, τv_k))`. -/
def rectAmpStateEvolution : ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => ((1, 0), (1, 0))
  | k + 1 =>
    let c := rectAmpStateEvolution k
    ((√lam * α * ∫ q, q.1 * gv k q.1 (c.2.1 * q.1 + c.2.2 * q.2) ∂μv.prod (gaussianReal 0 1),
        √(α * ∫ q, gv k q.1 (c.2.1 * q.1 + c.2.2 * q.2) ^ 2 ∂μv.prod (gaussianReal 0 1))),
      (√lam * ∫ q, q.1 * gu k q.1 (c.1.1 * q.1 + c.1.2 * q.2) ∂μu.prod (gaussianReal 0 1),
        √(∫ q, gu k q.1 (c.1.1 * q.1 + c.1.2 * q.2) ^ 2 ∂μu.prod (gaussianReal 0 1))))

theorem rectAmpStateEvolution_zero :
    rectAmpStateEvolution μu μv lam α gu gv 0 = ((1, 0), (1, 0)) := (rfl)

/-- The recursion of state evolution. -/
theorem rectAmpStateEvolution_succ (k : ℕ) : rectAmpStateEvolution μu μv lam α gu gv (k + 1) =
    let c := rectAmpStateEvolution μu μv lam α gu gv k
    ((√lam * α * ∫ q, q.1 * gv k q.1 (c.2.1 * q.1 + c.2.2 * q.2) ∂μv.prod (gaussianReal 0 1),
        √(α * ∫ q, gv k q.1 (c.2.1 * q.1 + c.2.2 * q.2) ^ 2 ∂μv.prod (gaussianReal 0 1))),
      (√lam * ∫ q, q.1 * gu k q.1 (c.1.1 * q.1 + c.1.2 * q.2) ∂μu.prod (gaussianReal 0 1),
        √(∫ q, gu k q.1 (c.1.1 * q.1 + c.1.2 * q.2) ^ 2 ∂μu.prod (gaussianReal 0 1)))) := (rfl)

end StateEvolution

section Covariance

variable (μu μv : Measure ℝ) (lam α : ℝ) (gu gv : ℕ → ℝ → ℝ → ℝ)

/-- The covariances of the Gaussian parts of the rectangular iteration at two times: the pair
`(E Zu_k Zu_l, E Zv_k Zv_l)`. -/
def rectAmpCovariance : ℕ → ℕ → ℝ × ℝ
  | k + 1, l + 1 =>
    let s := rectAmpStateEvolution μu μv lam α gu gv k
    let t := rectAmpStateEvolution μu μv lam α gu gv l
    let c := rectAmpCovariance k l
    (α * ∫ q, gv k q.1 (s.2.1 * q.1 + q.2 0) * gv l q.1 (t.2.1 * q.1 + q.2 1) ∂μv.prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![s.2.2 ^ 2, c.2; c.2, t.2.2 ^ 2]),
      ∫ q, gu k q.1 (s.1.1 * q.1 + q.2 0) * gu l q.1 (t.1.1 * q.1 + q.2 1) ∂μu.prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![s.1.2 ^ 2, c.1; c.1, t.1.2 ^ 2]))
  | _, _ => 0

@[simp]
theorem rectAmpCovariance_zero_left (l : ℕ) :
    rectAmpCovariance μu μv lam α gu gv 0 l = 0 := by
  cases l <;> rfl

@[simp]
theorem rectAmpCovariance_zero_right (k : ℕ) :
    rectAmpCovariance μu μv lam α gu gv k 0 = 0 := by
  cases k <;> rfl

/-- The recursion for the covariances. -/
theorem rectAmpCovariance_succ_succ (k l : ℕ) :
    rectAmpCovariance μu μv lam α gu gv (k + 1) (l + 1) =
      let s := rectAmpStateEvolution μu μv lam α gu gv k
      let t := rectAmpStateEvolution μu μv lam α gu gv l
      let c := rectAmpCovariance μu μv lam α gu gv k l
      (α * ∫ q, gv k q.1 (s.2.1 * q.1 + q.2 0) * gv l q.1 (t.2.1 * q.1 + q.2 1) ∂μv.prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
            !![s.2.2 ^ 2, c.2; c.2, t.2.2 ^ 2]),
        ∫ q, gu k q.1 (s.1.1 * q.1 + q.2 0) * gu l q.1 (t.1.1 * q.1 + q.2 1) ∂μu.prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
            !![s.1.2 ^ 2, c.1; c.1, t.1.2 ^ 2])) := (rfl)

/-- The variances of state evolution are the covariances of a time with itself. -/
theorem rectAmpCovariance_self [SFinite μu] [SFinite μv] (hα : 0 ≤ α)
    (hgu : ∀ k, Measurable fun q : ℝ × ℝ => gu k q.1 q.2)
    (hgv : ∀ k, Measurable fun q : ℝ × ℝ => gv k q.1 q.2) (k : ℕ) :
    rectAmpCovariance μu μv lam α gu gv k k =
      ((rectAmpStateEvolution μu μv lam α gu gv k).1.2 ^ 2,
        (rectAmpStateEvolution μu μv lam α gu gv k).2.2 ^ 2) := by
  induction k with
  | zero => simp [rectAmpStateEvolution_zero, Prod.ext_iff]
  | succ k ih =>
    have h (ρ : Measure ℝ) [SFinite ρ] (g : ℝ → ℝ → ℝ)
        (hg : Measurable fun q : ℝ × ℝ => g q.1 q.2) (m τ : ℝ) :
        ∫ q, g q.1 (m * q.1 + q.2 0) * g q.1 (m * q.1 + q.2 1) ∂ρ.prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![τ ^ 2, τ ^ 2; τ ^ 2, τ ^ 2]) =
        ∫ q, g q.1 (m * q.1 + τ * q.2) ^ 2 ∂ρ.prod (gaussianReal 0 1) := by
      have hS : !![τ ^ 2, τ ^ 2; τ ^ 2, τ ^ 2] = Matrix.of fun _ _ : Fin 2 => τ ^ 2 := by
        ext a b
        fin_cases a <;> fin_cases b <;> rfl
      rw [hS, integral_prod_multivariateGaussian_const_sq ρ τ
        (F := fun q => g q.1 (m * q.1 + q.2 0) * g q.1 (m * q.1 + q.2 1))
        ((hg.comp (by fun_prop : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
            (q.1, m * q.1 + q.2 0))).mul
          (hg.comp (by fun_prop : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
            (q.1, m * q.1 + q.2 1))))]
      simp only [sq]
    rw [rectAmpCovariance_succ_succ, rectAmpStateEvolution_succ]
    dsimp only
    rw [ih, h μv _ (hgv k), h μu _ (hgu k),
      Real.sq_sqrt (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _)),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

end Covariance

/-! ### The symmetric iteration containing one chain -/

/-- The denoisers of the symmetric iteration of the chain `c`: at step `k` they act on the block
`c xor (k odd)` of coordinates, with `gu` on the block `false` and `gv` on the block `true`. The
side information `s` of a coordinate is its block and its signal entry. -/
scoped macro:max "rectAmpChainDenoiser " gu:term:max ppSpace gv:term:max ppSpace c:term:max
    ppSpace k:term:max ppSpace s:term:max ppSpace x:term:max : term =>
  `(ite (Prod.fst $s = xor $c (Nat.bodd $k))
    (bif Prod.fst $s then $gv $k (Prod.snd $s) $x
      else $gu $k (Prod.snd $s) $x) 0)

theorem rectAmpChainDenoiser_active {gu gv : ℕ → ℝ → ℝ → ℝ} {c a : Bool} {k : ℕ}
    (h : xor c k.bodd = a) (y x : ℝ) :
    rectAmpChainDenoiser gu gv c k (a, y) x = bif a then gv k y x else gu k y x := by
  simp [h]

theorem rectAmpChainDenoiser_inactive {gu gv : ℕ → ℝ → ℝ → ℝ} {c a : Bool} {k : ℕ}
    (h : xor c k.bodd ≠ a) (y x : ℝ) : rectAmpChainDenoiser gu gv c k (a, y) x = 0 := by
  simp [h.symm]

/-- Denoisers with a bounded Lipschitz derivative keep these properties along a chain. -/
theorem isAmpDenoiser_rectAmpChain {gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ} {L M : ℕ → ℝ≥0}
    (c : Bool) (s : Bool × ℝ)
    (hu : IsAmpDenoiser (fun k => gu k s.2) (fun k => gu' k s.2) L M)
    (hv : IsAmpDenoiser (fun k => gv k s.2) (fun k => gv' k s.2) L M) :
    IsAmpDenoiser (fun k x => rectAmpChainDenoiser gu gv c k s x)
      (fun k x => rectAmpChainDenoiser gu' gv' c k s x) L M := by
  have h (g g' : ℕ → ℝ → ℝ → ℝ) (k : ℕ) : (fun x => rectAmpChainDenoiser g g' c k s x) =
      if s.1 = xor c k.bodd then (bif s.1 then g' k s.2 else g k s.2) else fun _ => 0 := by
    funext x
    split_ifs
    · cases s.1 <;> rfl
    · rfl
  refine ⟨fun k x => ?_, fun k x => ?_, fun k => ?_⟩
  · rw [h gu gv k, show _ = _ from congrFun (h gu' gv' k) x]
    split_ifs <;> cases s.1
    exacts [hu.hasDerivAt k x, hv.hasDerivAt k x, hasDerivAt_const _ _, hasDerivAt_const _ _]
  · rw [show _ = _ from congrFun (h gu' gv' k) x]
    split_ifs <;> cases s.1
    exacts [hu.abs_deriv_le k x, hv.abs_deriv_le k x, by simp, by simp]
  · rw [h gu' gv' k]
    split_ifs <;> cases s.1
    exacts [hu.lipschitzWith_deriv k, hv.lipschitzWith_deriv k, LipschitzWith.const' _,
      LipschitzWith.const' _]

theorem measurable_rectAmpChainDenoiser {gu gv : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ k, Measurable fun q : ℝ × ℝ => gu k q.1 q.2)
    (hv : ∀ k, Measurable fun q : ℝ × ℝ => gv k q.1 q.2) (c : Bool) (k : ℕ) :
    Measurable fun p : ℝ × (Bool × ℝ) => rectAmpChainDenoiser gu gv c k p.2 p.1 := by
  have hb (a : Bool) : MeasurableSet {p : ℝ × (Bool × ℝ) | p.2.1 = a} :=
    measurable_snd.fst (measurableSet_singleton a)
  have hc : Measurable fun p : ℝ × (Bool × ℝ) =>
      bif p.2.1 then gv k p.2.2 p.1 else gu k p.2.2 p.1 := by
    have h : (fun p : ℝ × (Bool × ℝ) => bif p.2.1 then gv k p.2.2 p.1 else gu k p.2.2 p.1) =
        fun p => if p.2.1 = true then gv k p.2.2 p.1 else gu k p.2.2 p.1 := by
      funext p
      cases p.2.1 <;> rfl
    rw [h]
    have hp : Measurable fun p : ℝ × (Bool × ℝ) => (p.2.2, p.1) := by fun_prop
    exact Measurable.ite (hb true) ((hv k).comp hp) ((hu k).comp hp)
  exact Measurable.ite (hb _) hc measurable_const

/-! ### Reading the chain from the symmetric iteration -/

section Embedding

variable {ι κ : Type*}

variable [Fintype ι] [Fintype κ]

/-- `rectAmpCrossNoise G` is the off-diagonal block of the symmetrised noise `G`. -/
scoped macro:max "rectAmpCrossNoise " G:term:max : term =>
  `(WithLp.toLp 2 fun p => ($G (Sum.inl (Prod.fst p), Sum.inr (Prod.snd p)) +
    $G (Sum.inr (Prod.snd p), Sum.inl (Prod.fst p))) / √2)

/-- `rectAmpData p` reads the signals and the noise of the rectangular model from the side
information and noise `p` of the symmetric one. -/
scoped macro:max "rectAmpData " p:term:max : term =>
  `(((fun i => Prod.snd (Prod.fst $p (Sum.inl i)), fun j => Prod.snd (Prod.fst $p (Sum.inr j))),
    rectAmpCrossNoise (Prod.snd $p)))

/-- `rectAmpDenoiser gu gv τ s x` is the denoiser at the time `τ` of the iteration containing both
chains: at the time `2 k + c` it is that of the chain `c` at step `k`. -/
scoped macro:max "rectAmpDenoiser " gu:term:max ppSpace gv:term:max ppSpace τ:term:max ppSpace
    s:term:max ppSpace x:term:max : term =>
  `(rectAmpChainDenoiser $gu $gv (Nat.bodd $τ) ($τ / 2) $s $x)

/-- The denoiser at the time `τ` reads the iterate at the time `τ - 1`, the last one of its
chain. -/
scoped macro:max "rectAmpDelay" : term =>
  `(fun τ : ℕ => (⟨τ - 1, Nat.lt_succ_of_le (Nat.sub_le τ 1)⟩ : Fin (τ + 1)))

/-- `rectAmpJointField r lam gu gv gu' gv' y G` is the symmetric iteration containing both chains,
for the side information `y`, where `r` is the ratio of the number of coordinates to the number of
rows. -/
scoped macro:max "rectAmpJointField " r:term:max ppSpace lam:term:max ppSpace gu:term:max
    ppSpace gv:term:max ppSpace gu':term:max ppSpace gv':term:max ppSpace y:term:max ppSpace
    G:term:max : term =>
  `(ampDelayField rectAmpDelay ($lam * $r) (fun τ i x => √$r * rectAmpDenoiser $gu $gv τ ($y i) x)
    (fun τ i x => √$r * rectAmpDenoiser $gu' $gv' τ ($y i) x) (goeAction $G)
    (WithLp.toLp 2 fun i => Prod.snd ($y i)))

/-- `rectAmpChainField r lam gu gv gu' gv' c y G k` is the `k`-th iterate of the chain `c`: the
iterate of `rectAmpJointField` at the time `2 k + c - 1`, the time `0` being that of the signal. -/
scoped macro:max "rectAmpChainField " r:term:max ppSpace lam:term:max ppSpace gu:term:max
    ppSpace gv:term:max ppSpace gu':term:max ppSpace gv':term:max ppSpace c:term:max ppSpace
    y:term:max ppSpace G:term:max ppSpace k:term:max : term =>
  `(rectAmpJointField $r $lam $gu $gv $gu' $gv' $y $G (2 * $k + Bool.toNat $c - 1))

/-- At the time `2 k + c`, the joint iteration applies the denoiser of the chain `c` at step
`k`. -/
theorem rectAmpDenoiser_two_mul_add (gu gv : ℕ → ℝ → ℝ → ℝ) (c : Bool) (k : ℕ) (s : Bool × ℝ)
    (x : ℝ) :
    rectAmpDenoiser gu gv (2 * k + c.toNat) s x = rectAmpChainDenoiser gu gv c k s x := by
  have h1 : (2 * k + c.toNat).bodd = c := by cases c <;> simp [Nat.bodd_mul]
  have h2 : (2 * k + c.toNat) / 2 = k := by cases c <;> simp; omega
  rw [h1, h2]

/-- `rectAmpBlockLaw μu μv a` is the law of the side information of a coordinate of the block
`a`. -/
scoped macro:max "rectAmpBlockLaw " μu:term:max ppSpace μv:term:max ppSpace a:term:max : term =>
  `(Measure.map (Prod.mk $a) (bif $a then $μv else $μu))

variable {lam : ℝ} {gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ} {c : Bool} {x : ι ⊕ κ → ℝ}
  {G : EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ))}

local notation "𝐫" => ((Fintype.card (ι ⊕ κ) : ℝ) / Fintype.card ι)

/-- The change of normalisation from `N` coordinates to `n`, with the denoisers scaled by
`√(N / n)` and the signal strength by `N / n`. -/
private theorem chain_rescale {N n : ℝ} (hN : 0 < N) (hn : 0 < n) (lam S T z : ℝ) :
    (√N)⁻¹ * (√(N / n) * S) + √(lam * (N / n)) / N * (√(N / n) * T) * z =
      (√(lam / n) * z * T + S) / √n := by
  have hsN := Real.sq_sqrt hN.le
  have h0N : √N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have h0n : √n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  rw [Real.sqrt_mul' lam (by positivity), Real.sqrt_div' _ hn.le, Real.sqrt_div' lam hn.le]
  field_simp
  rw [hsN]
  ring

/-- The Onsager term in the normalisation of `n` coordinates. -/
private theorem onsager_rescale {N n : ℝ} (hN : 0 < N) (hn : 0 < n) (S z : ℝ) :
    N⁻¹ * (√(N / n) * S) * (√(N / n) * z) = n⁻¹ * S * z := by
  have h := Real.mul_self_sqrt (show 0 ≤ N / n by positivity)
  have h' : N⁻¹ * (√(N / n) * √(N / n)) = n⁻¹ := by
    rw [h]
    field_simp
  linear_combination S * z * h'

/-- The next iterate on one block, in terms of the denoised values `y` on the other block: the
coordinate `p` receives the noise entries `ξ i` and the rank-one term. -/
private theorem chain_step {α : Type*} [Fintype α] {N : ℝ} (hN : 0 < N) (hn : 0 < Fintype.card ι)
    (lam z : ℝ) (ξ y w : α → ℝ) :
    (√N)⁻¹ * (∑ i, ξ i * (√(N / Fintype.card ι) * y i)) +
      √(lam * (N / Fintype.card ι)) / N * (∑ i, √(N / Fintype.card ι) * y i * w i) * z =
      (∑ i, (√(lam / Fintype.card ι) * w i * z + ξ i) * y i) / √(Fintype.card ι) := by
  have h1 : ∑ i, √(N / Fintype.card ι) * y i * w i =
      √(N / Fintype.card ι) * ∑ i, w i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (√(lam / Fintype.card ι) * w i * z + ξ i) * y i =
      √(lam / Fintype.card ι) * z * (∑ i, w i * y i) + ∑ i, ξ i * y i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, ξ i * (√(N / Fintype.card ι) * y i) =
      √(N / Fintype.card ι) * ∑ i, ξ i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, chain_rescale hN (Nat.cast_pos.2 hn)]

/-- The noise applied to a vector supported on the block `false`, read on the block
`true`. -/
private theorem goeMul_elim_left (y : ι → ℝ) (j : κ) :
    (∑ i, (G (Sum.inr j, Sum.inl i) + G (Sum.inl i, Sum.inr j)) * y i +
        ∑ l : κ, (G (Sum.inr j, Sum.inr l) + G (Sum.inr l, Sum.inr j)) * 0) / √2 =
      ∑ i, rectAmpCrossNoise G (i, j) * y i := by
  simp only [mul_zero, sum_const_zero, add_zero]
  rw [sum_div]
  exact sum_congr rfl fun i _ => by ring

/-- The noise applied to a vector supported on the block `true`, read on the block
`false`. -/
private theorem goeMul_elim_right (y : κ → ℝ) (i : ι) :
    (∑ l : ι, (G (Sum.inl i, Sum.inl l) + G (Sum.inl l, Sum.inl i)) * 0 +
        ∑ j, (G (Sum.inl i, Sum.inr j) + G (Sum.inr j, Sum.inl i)) * y j) / √2 =
      ∑ j, rectAmpCrossNoise G (i, j) * y j := by
  simp only [mul_zero, sum_const_zero, zero_add]
  rw [sum_div]
  exact sum_congr rfl fun j _ => by ring

omit [Fintype ι] [Fintype κ] in
/-- The chain denoiser of a coordinate whose side information names its block. -/
private theorem chainDenoiser_of_block {gu gv : ℕ → ℝ → ℝ → ℝ} {c : Bool} {k : ℕ}
    {y : ι ⊕ κ → Bool × ℝ} (hy : ∀ i, (y i).1 = Sum.isRight i) (a : ι ⊕ κ) (x : ℝ) :
    rectAmpChainDenoiser gu gv c k (y a) x =
      if Sum.isRight a = xor c k.bodd then
        bif Sum.isRight a then gv k (y a).2 x else gu k (y a).2 x else 0 := by
  rw [hy]

/-- The chains start at the signal. -/
private theorem chainField_zero {gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ} {c : Bool} {y : ι ⊕ κ → Bool × ℝ} :
    rectAmpChainField 𝐫 lam gu gv gu' gv' c y G 0 = WithLp.toLp 2 fun i => (y i).2 := by
  have h : 2 * 0 + c.toNat - 1 = 0 := by cases c <;> rfl
  rw [h, ampMemField_zero]

/-- The recursion of the symmetric iteration of a chain. -/
private theorem chainField_succ {gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ} {c : Bool} {y : ι ⊕ κ → Bool × ℝ}
    (k : ℕ) :
    rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k + 1) =
      goeAction G k (fun j => if j ≤ k then WithLp.toLp 2 (fun a => √𝐫 *
          rectAmpChainDenoiser gu gv c j (y a) (rectAmpChainField 𝐫 lam gu gv gu' gv' c y G j a))
        else 0) +
      (√(lam * 𝐫) / Fintype.card (ι ⊕ κ) * ⟪WithLp.toLp 2 fun i => (y i).2,
          WithLp.toLp 2 fun a => √𝐫 * rectAmpChainDenoiser gu gv c k (y a)
            (rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k a)⟫) •
        (WithLp.toLp 2 fun i => (y i).2) -
      if k = 0 then 0 else
        ((Fintype.card (ι ⊕ κ) : ℝ)⁻¹ * ∑ a, √𝐫 * rectAmpChainDenoiser gu' gv' c k (y a)
            (rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k a)) •
          WithLp.toLp 2 fun a => √𝐫 * rectAmpChainDenoiser gu gv c (k - 1) (y a)
            (rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k - 1) a) := by
  have ht : 2 * (k + 1) + c.toNat - 1 = 2 * k + c.toNat + 1 := by omega
  have h0 : (2 * k + c.toNat - 1 = 0) = (k = 0) := by
    have := c.toNat_le
    exact propext ⟨fun h => by omega, fun h => by cases c <;> simp [h]⟩
  have h := ampDelayField_succ (ι := ι ⊕ κ) (p := rectAmpDelay) (lam := lam * 𝐫)
    (f := fun τ i x => √𝐫 * rectAmpDenoiser gu gv τ (y i) x)
    (f' := fun τ i x => √𝐫 * rectAmpDenoiser gu' gv' τ (y i) x) (A := goeAction G)
    (v := WithLp.toLp 2 fun i => (y i).2) (2 * k + c.toNat)
  rw [ht]
  refine h.trans ?_
  have hc (i : ι ⊕ κ) (n : ℕ) (t : Fin (n + 1)) :
      Fin.cons (α := fun _ => ℝ) (y i).2
          (fun j : Fin n => rectAmpJointField 𝐫 lam gu gv gu' gv' y G (j + 1) i) t =
        rectAmpJointField 𝐫 lam gu gv gu' gv' y G t i :=
    cons_iterate_apply (h := rectAmpJointField 𝐫 lam gu gv gu' gv' y G)
      (v := WithLp.toLp 2 fun i => (y i).2) ampMemField_zero i t
  simp only [le_refl, ↓reduceIte, hc, rectAmpDenoiser_two_mul_add, h0]
  split_ifs with hk
  · rfl
  have h1 : 2 * k + c.toNat - 1 - 1 = 2 * (k - 1) + c.toNat := by omega
  simp only [h1, rectAmpDenoiser_two_mul_add]

omit [Fintype ι] [Fintype κ] in
/-- The denoised values of the symmetric iteration are supported on the active block. -/
private theorem chain_drive {gu gv : ℕ → ℝ → ℝ → ℝ} {c : Bool} {k : ℕ} {y : ι ⊕ κ → Bool × ℝ}
    (hy : ∀ i, (y i).1 = Sum.isRight i) (r : ℝ) (h : EuclideanSpace ℝ (ι ⊕ κ)) :
    (WithLp.toLp 2 fun a => r * rectAmpChainDenoiser gu gv c k (y a) (h a)) =
      WithLp.toLp 2 (if xor c k.bodd = false then
          Sum.elim (fun i => r * gu k (y (Sum.inl i)).2 (h (Sum.inl i))) 0
        else Sum.elim 0 fun j => r * gv k (y (Sum.inr j)).2 (h (Sum.inr j))) := by
  ext a
  change r * rectAmpChainDenoiser gu gv c k (y a) (h a) = _
  rw [chainDenoiser_of_block hy]
  cases a <;> cases h' : xor c k.bodd <;> simp

/-- The Onsager coefficient of the symmetric iteration. -/
private theorem chain_onsager {gu' gv' : ℕ → ℝ → ℝ → ℝ} {c : Bool} {k : ℕ} {y : ι ⊕ κ → Bool × ℝ}
    (hy : ∀ i, (y i).1 = Sum.isRight i) (r : ℝ) (h : EuclideanSpace ℝ (ι ⊕ κ)) :
    ∑ a, r * rectAmpChainDenoiser gu' gv' c k (y a) (h a) =
      if xor c k.bodd = false then ∑ i, r * gu' k (y (Sum.inl i)).2 (h (Sum.inl i))
      else ∑ j, r * gv' k (y (Sum.inr j)).2 (h (Sum.inr j)) := by
  simp only [chainDenoiser_of_block hy, Fintype.sum_sum_type]
  cases h' : xor c k.bodd <;> simp

/-- The first step on the block `false`. -/
private theorem chainField_one_inl (hn : 0 < Fintype.card ι) {y : ι ⊕ κ → Bool × ℝ}
    (hy : ∀ i, (y i).1 = Sum.isRight i) (h0 : xor c (Nat.bodd 0) = true)
    (i : ι) :
    rectAmpChainField 𝐫 lam gu gv gu' gv' c y G 1 (Sum.inl i) =
      rectAmpMulVec (Fintype.card ι) lam (fun i => (y (Sum.inl i)).2) (fun j => (y (Sum.inr j)).2)
        (fun i j => rectAmpCrossNoise G (i, j))
        (fun j => gv 0 (y (Sum.inr j)).2 (y (Sum.inr j)).2) i := by
  have hN : (0 : ℝ) < Fintype.card (ι ⊕ κ) := by
    rw [Fintype.card_sum]
    exact_mod_cast Nat.add_pos_left hn _
  rw [chainField_succ 0]
  rw [ite_eq_left rfl, sub_zero, finrank_euclideanSpace]
  beta_reduce
  rw [ite_eq_left le_rfl, show 2 * 0 + c.toNat - 1 = 0 by cases c <;> rfl, ampMemField_zero,
    chain_drive hy]
  simp only [PiLp.inner_apply, h0, ↓reduceIte,
    Bool.true_eq_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    sum_const_zero, zero_add]
  rw [goeMul_elim_right]
  refine (chain_step hN hn lam (y (Sum.inl i)).2 (fun j => rectAmpCrossNoise G (i, j))
    (fun j => gv 0 (y (Sum.inr j)).2 (y (Sum.inr j)).2) fun j => (y (Sum.inr j)).2).trans ?_
  exact congrArg (· / _) (sum_congr rfl fun j _ => by ring)

/-- The first step on the block `true`. -/
private theorem chainField_one_inr (hn : 0 < Fintype.card ι) {y : ι ⊕ κ → Bool × ℝ}
    (hy : ∀ i, (y i).1 = Sum.isRight i) (h0 : xor c (Nat.bodd 0) = false)
    (j : κ) :
    rectAmpChainField 𝐫 lam gu gv gu' gv' c y G 1 (Sum.inr j) =
      rectAmpVecMul (Fintype.card ι) lam (fun i => (y (Sum.inl i)).2) (fun j => (y (Sum.inr j)).2)
        (fun i j => rectAmpCrossNoise G (i, j))
        (fun i => gu 0 (y (Sum.inl i)).2 (y (Sum.inl i)).2) j := by
  have hN : (0 : ℝ) < Fintype.card (ι ⊕ κ) := by
    rw [Fintype.card_sum]
    exact_mod_cast Nat.add_pos_left hn _
  rw [chainField_succ 0]
  rw [ite_eq_left rfl, sub_zero, finrank_euclideanSpace]
  beta_reduce
  rw [ite_eq_left le_rfl, show 2 * 0 + c.toNat - 1 = 0 by cases c <;> rfl, ampMemField_zero,
    chain_drive hy]
  simp only [PiLp.inner_apply, h0, ↓reduceIte, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rw [goeMul_elim_left]
  exact chain_step hN hn lam (y (Sum.inr j)).2 (fun i => rectAmpCrossNoise G (i, j))
    (fun i => gu 0 (y (Sum.inl i)).2 (y (Sum.inl i)).2) fun i => (y (Sum.inl i)).2

/-- A later step on the block `false`. -/
private theorem chainField_add_two_inl (hn : 0 < Fintype.card ι) {y : ι ⊕ κ → Bool × ℝ}
    (hy : ∀ i, (y i).1 = Sum.isRight i) {k : ℕ} (h0 : xor c k.bodd = false)
    (h1 : xor c (k + 1).bodd = true) {v : κ → ℝ} {u : ι → ℝ}
    (ih1 : ∀ j, rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k + 1) (Sum.inr j) = v j)
    (ih0 : ∀ i, rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k (Sum.inl i) = u i) (i : ι) :
    rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k + 2) (Sum.inl i) =
      rectAmpMulVec (Fintype.card ι) lam (fun i => (y (Sum.inl i)).2) (fun j => (y (Sum.inr j)).2)
          (fun i j => rectAmpCrossNoise G (i, j)) (fun j => gv (k + 1) (y (Sum.inr j)).2 (v j)) i -
        (Fintype.card ι : ℝ)⁻¹ * (∑ j, gv' (k + 1) (y (Sum.inr j)).2 (v j)) *
          gu k (y (Sum.inl i)).2 (u i) := by
  have hN : (0 : ℝ) < Fintype.card (ι ⊕ κ) := by
    rw [Fintype.card_sum]
    exact_mod_cast Nat.add_pos_left hn _
  rw [chainField_succ (k + 1)]
  rw [ite_eq_right k.succ_ne_zero, Nat.add_sub_cancel, chain_onsager hy,
    ite_eq_right (by rw [h1]; decide)]
  beta_reduce at ih0 ih1 ⊢
  rw [ite_eq_left le_rfl, chain_drive hy, chain_drive hy, ite_eq_right (by rw [h1]; decide),
    ite_eq_left h0]
  generalize rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k + 1) = H₁ at ih1 ⊢
  generalize rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k = H₀ at ih0 ⊢
  rw [finrank_euclideanSpace]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, sum_const_zero, zero_add, ih0, ih1]
  rw [goeMul_elim_right, ← mul_sum]
  congr 1
  · refine (chain_step hN hn lam (y (Sum.inl i)).2 (fun j => rectAmpCrossNoise G (i, j))
      (fun j => gv (k + 1) (y (Sum.inr j)).2 (v j)) fun j => (y (Sum.inr j)).2).trans ?_
    exact congrArg (· / _) (sum_congr rfl fun j _ => by ring)
  · exact onsager_rescale hN (Nat.cast_pos.2 hn) _ _

/-- A later step on the block `true`. -/
private theorem chainField_add_two_inr (hn : 0 < Fintype.card ι) {y : ι ⊕ κ → Bool × ℝ}
    (hy : ∀ i, (y i).1 = Sum.isRight i) {k : ℕ} (h0 : xor c k.bodd = true)
    (h1 : xor c (k + 1).bodd = false) {u : ι → ℝ} {v : κ → ℝ}
    (ih1 : ∀ i, rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k + 1) (Sum.inl i) = u i)
    (ih0 : ∀ j, rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k (Sum.inr j) = v j) (j : κ) :
    rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k + 2) (Sum.inr j) =
      rectAmpVecMul (Fintype.card ι) lam (fun i => (y (Sum.inl i)).2) (fun j => (y (Sum.inr j)).2)
          (fun i j => rectAmpCrossNoise G (i, j)) (fun i => gu (k + 1) (y (Sum.inl i)).2 (u i)) j -
        (Fintype.card ι : ℝ)⁻¹ * (∑ i, gu' (k + 1) (y (Sum.inl i)).2 (u i)) *
          gv k (y (Sum.inr j)).2 (v j) := by
  have hN : (0 : ℝ) < Fintype.card (ι ⊕ κ) := by
    rw [Fintype.card_sum]
    exact_mod_cast Nat.add_pos_left hn _
  rw [chainField_succ (k + 1)]
  rw [ite_eq_right k.succ_ne_zero, Nat.add_sub_cancel, chain_onsager hy,
    ite_eq_left h1]
  beta_reduce at ih0 ih1 ⊢
  rw [ite_eq_left le_rfl, chain_drive hy, chain_drive hy,
    ite_eq_left h1, ite_eq_right (by rw [h0]; decide)]
  generalize rectAmpChainField 𝐫 lam gu gv gu' gv' c y G (k + 1) = H₁ at ih1 ⊢
  generalize rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k = H₀ at ih0 ⊢
  rw [finrank_euclideanSpace]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, sum_const_zero, add_zero, ih0, ih1]
  rw [goeMul_elim_left, ← mul_sum]
  congr 1
  · exact chain_step hN hn lam (y (Sum.inr j)).2 (fun i => rectAmpCrossNoise G (i, j))
      (fun i => gu (k + 1) (y (Sum.inl i)).2 (u i)) fun i => (y (Sum.inl i)).2
  · exact onsager_rescale hN (Nat.cast_pos.2 hn) _ _

/-- Each chain is the restriction of the symmetric iteration to the active block. -/
theorem rectAmpChainField_eq (hn : 0 < Fintype.card ι) {y : ι ⊕ κ → Bool × ℝ}
    (hy : ∀ i, (y i).1 = Sum.isRight i) (k : ℕ) :
    let q := rectAmpField lam gu gv gu' gv' (fun i => (y (Sum.inl i)).2)
      (fun j => (y (Sum.inr j)).2) (fun i j => rectAmpCrossNoise G (i, j)) k
    (xor c k.bodd = false →
      ∀ i, rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k (Sum.inl i) = q.1 i) ∧
    (xor c k.bodd = true → ∀ j, rectAmpChainField 𝐫 lam gu gv gu' gv' c y G k (Sum.inr j) = q.2 j)
        := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      refine ⟨fun _ i => ?_, fun _ j => ?_⟩ <;>
        simp only [chainField_zero, rectAmpField_zero]
    | succ k =>
      have hbit : xor c (k + 1).bodd = !xor c k.bodd := by
        rw [Nat.bodd_succ, Bool.xor_not]
      cases k with
      | zero =>
        refine ⟨fun h i => ?_, fun h j => ?_⟩
        · rw [hbit, Bool.not_eq_false'] at h
          exact chainField_one_inl hn hy h i
        · rw [hbit, Bool.not_eq_true'] at h
          exact chainField_one_inr hn hy h j
      | succ k =>
        have hbit' : xor c (k + 1).bodd = !xor c k.bodd := by
          rw [Nat.bodd_succ, Bool.xor_not]
        refine ⟨fun h i => ?_, fun h j => ?_⟩
        · rw [hbit, Bool.not_eq_false'] at h
          rw [hbit', Bool.not_eq_true'] at h
          have h1 : xor c (k + 1).bodd = true := by rw [hbit', h]; rfl
          exact chainField_add_two_inl hn hy h h1 ((ih (k + 1) (by omega)).2 h1)
            ((ih k (by omega)).1 h) i
        · rw [hbit, Bool.not_eq_true'] at h
          rw [hbit', Bool.not_eq_false'] at h
          have h1 : xor c (k + 1).bodd = false := by rw [hbit', h]; rfl
          exact chainField_add_two_inr hn hy h h1 ((ih (k + 1) (by omega)).1 h1)
            ((ih k (by omega)).2 h) j

end Embedding

/-! ### Measurability -/

section Measurable

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {lam : ℝ} {gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ}
  {P : Type*} [MeasurableSpace P] {u : P → ι → ℝ} {v : P → κ → ℝ} {ξ : P → ι → κ → ℝ}

private theorem measurable_rectAmpMulVec (hu : Measurable u) (hv : Measurable v)
    (hξ : Measurable ξ) {y : P → κ → ℝ} (hy : Measurable y) :
    Measurable fun p => rectAmpMulVec (Fintype.card ι) lam (u p) (v p) (ξ p) (y p) :=
  Measurable.of_eval fun i => by
    fun_prop

omit [Fintype κ] in
private theorem measurable_rectAmpVecMul (hu : Measurable u) (hv : Measurable v)
    (hξ : Measurable ξ) {y : P → ι → ℝ} (hy : Measurable y) :
    Measurable fun p => rectAmpVecMul (Fintype.card ι) lam (u p) (v p) (ξ p) (y p) :=
  Measurable.of_eval fun j => by
    fun_prop

private theorem measurable_coordinatewise {α : Type*} {g : ℝ → ℝ → ℝ}
    (hg : Measurable fun q : ℝ × ℝ => g q.1 q.2) {s w : P → α → ℝ} (hs : Measurable s)
    (hw : Measurable w) : Measurable fun p a => g (s p a) (w p a) :=
  Measurable.of_eval fun a => hg.comp
    (((measurable_pi_apply a).comp hs).prodMk ((measurable_pi_apply a).comp hw))

theorem measurable_rectAmpField (hgu : ∀ k, Measurable fun q : ℝ × ℝ => gu k q.1 q.2)
    (hgv : ∀ k, Measurable fun q : ℝ × ℝ => gv k q.1 q.2)
    (hgu' : ∀ k, Measurable fun q : ℝ × ℝ => gu' k q.1 q.2)
    (hgv' : ∀ k, Measurable fun q : ℝ × ℝ => gv' k q.1 q.2) (hu : Measurable u) (hv : Measurable v)
    (hξ : Measurable ξ) :
    ∀ k, Measurable fun p => rectAmpField lam gu gv gu' gv' (u p) (v p) (ξ p) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact hu.prodMk hv
    | 1 =>
      exact (measurable_rectAmpMulVec hu hv hξ (measurable_coordinatewise (hgv 0) hv hv)).prodMk
        (measurable_rectAmpVecMul hu hv hξ (measurable_coordinatewise (hgu 0) hu hu))
    | k + 2 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have hU := measurable_rectAmpMulVec (lam := lam) hu hv hξ
        (measurable_coordinatewise (hgv (k + 1)) hv h1.snd)
      have hV := measurable_rectAmpVecMul (lam := lam) hu hv hξ
        (measurable_coordinatewise (hgu (k + 1)) hu h1.fst)
      have hb' : Measurable fun p => ∑ j, gv' (k + 1) (v p j)
          ((rectAmpField lam gu gv gu' gv' (u p) (v p) (ξ p) (k + 1)).2 j) :=
        Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp
          (measurable_coordinatewise (hgv' (k + 1)) hv h1.snd)
      have hb : Measurable fun p => ∑ i, gu' (k + 1) (u p i)
          ((rectAmpField lam gu gv gu' gv' (u p) (v p) (ξ p) (k + 1)).1 i) :=
        Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp
          (measurable_coordinatewise (hgu' (k + 1)) hu h1.fst)
      simp only [rectAmpField_add_two]
      refine Measurable.prodMk (Measurable.of_eval fun i => ?_)
        (Measurable.of_eval fun j => ?_)
      · exact ((measurable_pi_apply i).comp hU).sub ((hb'.const_mul _).mul
          ((measurable_pi_apply i).comp (measurable_coordinatewise (hgu k) hu h0.fst)))
      · exact ((measurable_pi_apply j).comp hV).sub ((hb.const_mul _).mul
          ((measurable_pi_apply j).comp (measurable_coordinatewise (hgv k) hv h0.snd)))

end Measurable

/-! ### The law of the data -/

section Law

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem measurable_crossNoise {ι κ : Type*} [Finite ι] [Finite κ] :
    Measurable fun G : EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)) => rectAmpCrossNoise G := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p => ?_)
  have h (a : (ι ⊕ κ) × (ι ⊕ κ)) :
      Measurable fun G : EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)) => G a :=
    (PiLp.continuous_apply 2 _ a).measurable
  exact ((h _).add (h _)).div_const _

/-- The off-diagonal block of the symmetrised noise is standard Gaussian. -/
private theorem measurePreserving_crossNoise :
    MeasurePreserving
      (fun G : EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)) => rectAmpCrossNoise G)
      (stdGaussian (EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ))))
      (stdGaussian (EuclideanSpace ℝ (ι × κ))) := by
  classical
  refine ⟨measurable_crossNoise, ?_⟩
  set e₁ : ι × κ → (ι ⊕ κ) × (ι ⊕ κ) := fun p => (Sum.inl p.1, Sum.inr p.2) with he₁
  set e₂ : ι × κ → (ι ⊕ κ) × (ι ⊕ κ) := fun p => (Sum.inr p.2, Sum.inl p.1) with he₂
  set E := fun e : ι × κ → (ι ⊕ κ) × (ι ⊕ κ) =>
    (1 : Matrix ((ι ⊕ κ) × (ι ⊕ κ)) ((ι ⊕ κ) × (ι ⊕ κ)) ℝ).submatrix e id with hE
  set A := (√2)⁻¹ • (E e₁ + E e₂) with hA
  have hmul (e e' : ι × κ → (ι ⊕ κ) × (ι ⊕ κ)) : E e * (E e')ᵀ =
      (1 : Matrix _ _ ℝ).submatrix e e' := by
    rw [hE]
    simp only [transpose_submatrix, transpose_one]
    exact submatrix_mul_equiv 1 1 e (Equiv.refl _) e' |>.trans (by rw [Matrix.mul_one])
  have hinj₁ : Function.Injective e₁ := fun p q h => by
    simp only [he₁, Prod.ext_iff, Sum.inl.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.1 h.2
  have hinj₂ : Function.Injective e₂ := fun p q h => by
    simp only [he₂, Prod.ext_iff, Sum.inl.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.2 h.1
  have h0 (e e' : ι × κ → (ι ⊕ κ) × (ι ⊕ κ)) (h : ∀ p q, e p ≠ e' q) :
      (1 : Matrix _ _ ℝ).submatrix e e' = 0 := by
    ext p q
    exact Matrix.one_apply_ne (h p q)
  have hAA : A * Aᵀ = 1 := by
    have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
    rw [hA, transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2,
      Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, hmul, hmul, hmul, hmul, submatrix_one _ hinj₁,
      submatrix_one _ hinj₂, h0 e₁ e₂ (fun p q => by simp [he₁, he₂]),
      h0 e₂ e₁ (fun p q => by simp [he₁, he₂]), add_zero, zero_add, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hcross : (fun G : EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)) => rectAmpCrossNoise G) ∘
        WithLp.toLp 2 =
      WithLp.toLp 2 ∘ fun x => A *ᵥ x := by
    funext x
    have hEx (e : ι × κ → (ι ⊕ κ) × (ι ⊕ κ)) (p : ι × κ) : (E e *ᵥ x) p = x (e p) := by
      change (1 : Matrix _ _ ℝ) (e p) ⬝ᵥ x = x (e p)
      exact congrFun (one_mulVec x) (e p)
    refine congrArg (WithLp.toLp 2) (funext fun p => ?_)
    dsimp only
    rw [hA, smul_mulVec, add_mulVec, Pi.smul_apply, Pi.add_apply, hEx, hEx, smul_eq_mul,
      inv_mul_eq_div]
  rw [← map_pi_eq_stdGaussian (ι := (ι ⊕ κ) × (ι ⊕ κ)), Measure.map_map measurable_crossNoise
    (PiLp.continuous_toLp 2 _).measurable, hcross, ← Measure.map_map
    (PiLp.continuous_toLp 2 _).measurable (by fun_prop), map_pi_gaussianReal_mulVec A hAA,
    map_pi_eq_stdGaussian]

/-- A coordinate drawn from the law of a block carries the label of that block. -/
theorem ae_fst_rectAmpBlockLaw (μu μv : Measure ℝ) (a : Bool) :
    ∀ᵐ s ∂rectAmpBlockLaw μu μv a, s.1 = a :=
  (ae_map_iff (by fun_prop) (measurable_fst (measurableSet_singleton a))).2
    (ae_of_all _ fun _ => rfl)

theorem isProbabilityMeasure_rectAmpBlockLaw (μu μv : Measure ℝ) [IsProbabilityMeasure μu]
    [IsProbabilityMeasure μv] (a : Bool) : IsProbabilityMeasure (rectAmpBlockLaw μu μv a) := by
  have : IsProbabilityMeasure (bif a then μv else μu) := by cases a <;> assumption
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 this

/-- The data of the rectangular model read from the symmetric one has the law of the rectangular
model. -/
theorem measurePreserving_rectAmpData (μu μv : Measure ℝ) [IsProbabilityMeasure μu]
    [IsProbabilityMeasure μv] :
    MeasurePreserving
      (fun p : (ι ⊕ κ → Bool × ℝ) × EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)) => rectAmpData p)
      ((Measure.pi fun i => rectAmpBlockLaw μu μv (Sum.isRight i)).prod
        (stdGaussian (EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)))))
      (((Measure.pi fun _ : ι => μu).prod (Measure.pi fun _ : κ => μv)).prod
        (stdGaussian (EuclideanSpace ℝ (ι × κ)))) := by
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hsnd (a : Bool) : MeasurePreserving Prod.snd (rectAmpBlockLaw μu μv a)
      (bif a then μv else μu) := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact Measure.map_id
  have (i : ι ⊕ κ) : IsProbabilityMeasure (bif Sum.isRight i then μv else μu) := by
    cases Sum.isRight i <;> assumption
  have h1 := measurePreserving_pi
    (fun i => rectAmpBlockLaw μu μv ((Sum.isRight (α := ι) (β := κ) i)))
    (fun i => bif Sum.isRight i then μv else μu) fun i => hsnd (Sum.isRight i)
  have h2 := measurePreserving_sumPiEquivProdPi
    (X := fun _ : ι ⊕ κ => ℝ) fun i => bif Sum.isRight i then μv else μu
  exact (h2.comp h1).prod measurePreserving_crossNoise

end Law

end ProbabilityTheory

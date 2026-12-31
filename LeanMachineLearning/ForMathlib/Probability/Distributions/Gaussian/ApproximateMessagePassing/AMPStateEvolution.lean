/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPBlocks
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPInduction
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPParameters
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.GramSchmidtExpansion
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Data.Fintype.BlockIndex
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPAverages
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPStep
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Topology.SubseqTendsto

/-!
# State evolution of approximate message passing for the spiked Gaussian matrix

The coordinates of the iteration are split into finitely many blocks. The coordinates of the block
`j` carry independent side information with law `ν j`, the block takes a limiting fraction `c j`
of the coordinates, and each coordinate has signal entry `σ s`. The denoiser at time `k` is a
function of the side information and of the first `k` iterates, and the Onsager correction involves
all its partial derivatives. The signal strength and the denoisers may depend on the size, provided
they converge. Then the empirical averages of the message passing iterates converge in probability
to the expectations given by the state evolution recursion for the mixture `∑ j, c j • ν j`, at
every fixed number of iterations. An i.i.d. signal is the case of one block, and denoisers of the
last iterate give the scalar state evolution.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampMemField_of_isAmpClose`: a statistic which converges
  along every iteration close to its Gaussian approximation converges in probability.
* `ProbabilityTheory.tendsto_measureReal_ampMemField_goeAction`: state evolution for denoisers of
  the whole history.
* `ProbabilityTheory.tendsto_measureReal_ampDelayField_goeAction_joint`: joint state evolution at
  finitely many times when each denoiser reads one earlier iterate.
* `ProbabilityTheory.tendsto_measureReal_ampField_goeAction`: state evolution at one time.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-- The signal vector read from the side information of the coordinates. -/
local notation "𝐯[" σ ", " y "]" => (WithLp.toLp 2 fun i => σ (y i))

/-- The denoisers of the coordinates with side information `y`. -/
local notation "𝐅[" g ", " y "]" => fun k i => g k (y i)

/-- The orthonormalised history of the iteration with side information `y` and answers `w`. -/
local notation "𝐪[" lam ", " g ", " g' ", " σ ", " y ", " w "]" =>
  ampQuery lam 𝐅[g, y] 𝐅[g', y] 𝐯[σ, y] (zeroExt w)

/-- The side information read by the coordinates at the positions `e` of the coupled sample. -/
local notation "𝐲[" e ", " ω "]" => fun i => Prod.fst ((ω : _ → _ × (_ → ℝ)) (e i))

/-- The noise vectors read by the coordinates at the positions `e` of the coupled sample. -/
local notation "𝐳[" e ", " ω "]" =>
  fun j => WithLp.toLp 2 fun i => Prod.snd ((ω : _ → _ × (_ → ℝ)) (e i)) j

/-! ### Typical realisations -/

section Random

variable {K : ℕ} {J S : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0} {e : ∀ n, ι n → J × ℕ}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f : ∀ k, S → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {g : ℕ → ∀ k, S → (Fin k → ℝ) → ℝ}
  {g' : ℕ → ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {B L M : ℕ → ℝ≥0}

local notation "γK" => Measure.pi fun _ : Fin K => gaussianReal 0 1

local notation "𝐏" => Measure.infinitePi fun p : J × ℕ => Measure.prod (ν (Prod.fst p)) γK

local notation "ν̄" => ∑ j, c j • ν j

omit [Fintype J] [DecidableEq J] in
/-- The queries of the iteration have overlaps with the noises tending to zero. -/
private theorem ae_tendsto_overlap (hσ : Measurable σ)
    (hg : ∀ n k, Measurable fun p : (Fin k → ℝ) × S => g n k p.2 p.1)
    (hg' : ∀ n k (j : Fin k), Measurable fun p : (Fin k → ℝ) × S => g' n k p.2 p.1 j)
    (he : ∀ n, Function.Injective (e n)) (heb : ∀ n i, (e n i).1 = b n i)
    (hN : Summable fun n => ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹)
    {Z : ∀ n, (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)) → Fin K → EuclideanSpace ℝ (ι n)}
    (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n y z (k : Fin K), let q := 𝐪[lamSeq n, g n, g' n, σ, y, Z n (y, z)]
      q k ≠ 0 → Z n (y, z) k = z k - ∑ l ∈ range k, ⟪q l, z k⟫ • q l +
        (√2 - 1) • ⟪q k, z k⟫ • q k + ∑ l ∈ range k, ⟪zeroExt (Z n (y, z)) l, q k⟫ • q l)
    (j : Fin K) {l : ℕ} (hl : l ≤ (j : ℕ)) :
    ∀ᵐ ω ∂𝐏, Tendsto (fun n => ⟪𝐪[lamSeq n, g n, g' n, σ, 𝐲[e n, ω],
          Z n (𝐲[e n, ω], 𝐳[e n, ω])] l, 𝐳[e n, ω] j⟫ / √(Fintype.card (ι n)))
      atTop (𝓝 0) := by
  set F := fun (n : ℕ) (p : (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n))) =>
    𝐪[lamSeq n, g n, g' n, σ, p.1, Z n p] l with hF
  have hFm (n) : Measurable (F n) := by
    have hm (k : ℕ) (i : ι n) : Measurable fun q : ((ι n → S) ×
        (Fin K → EuclideanSpace ℝ (ι n))) × (Fin k → ℝ) => (q.2, q.1.1 i) := by fun_prop
    have hx : Measurable fun p : (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)) =>
        𝐯[σ, p.1] := (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
    exact measurable_ampQuery (lam := lamSeq n)
      (P := (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)))
      (F := fun p k i => g n k (p.1 i)) (F' := fun p k i => g' n k (p.1 i))
      (fun k i => (hg n k).comp (hm k i))
      (fun k i => Measurable.of_eval fun a => (hg' n k a).comp (hm k i)) hx (hZm n) l
  set X := fun (n : ℕ) (p : (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n))) =>
    ⟪F n p, p.2 j⟫ / √(Fintype.card (ι n)) with hX
  have hXm (n) : Measurable (X n) :=
    (Measurable.inner (hFm n) ((measurable_pi_apply j).comp measurable_snd)).div_const _
  have hcausal (n : ℕ) (y : ι n → S) (z) (w) : F n (y, Function.update z j w) = F n (y, z) := by
    have hrec (z' : Fin K → EuclideanSpace ℝ (ι n)) (i : ℕ) (hi : i < (j : ℕ)) :=
      zeroExt_recursion (hZ n y z') i (hi.trans j.isLt)
    refine (ampQuery_eq_of_recursion (j := j) (hrec z) (hrec (Function.update z j w))
      (fun i hi => ?_) l hl).symm
    have hiK : i < K := hi.trans j.isLt
    have h1 : zeroExt z i = z ⟨i, hiK⟩ := zeroExt_apply z ⟨i, hiK⟩
    have h2 : zeroExt (Function.update z j w) i = Function.update z j w ⟨i, hiK⟩ :=
      zeroExt_apply (Function.update z j w) ⟨i, hiK⟩
    exact h1.trans ((Function.update_of_ne (Fin.ne_of_val_ne hi.ne) _ _).symm.trans h2.symm)
  have hP (n) := measurePreserving_blockSample (ν := ν) (K := K) (e n) (he n) (b n) (heb n)
  change ∀ᵐ ω ∂𝐏, Tendsto (fun n => X n (𝐲[e n, ω], 𝐳[e n, ω])) atTop (𝓝 0)
  refine ae_tendsto_zero_of_lintegral_pow_four_le (C := 3) (fun n => ?_) hN fun n => ?_
  · exact ((hXm n).comp (hP n).measurable).aemeasurable
  have hm : Measurable fun p => ENNReal.ofReal (X n p ^ 4) :=
    ((hXm n).pow_const 4).ennreal_ofReal
  refine ((hP n).lintegral_comp hm).trans_le ?_
  rw [lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono fun y => ?_).trans
    ((lintegral_const _).trans_le (by rw [measure_univ, mul_one]))
  have hpow (z : Fin K → EuclideanSpace ℝ (ι n)) : ENNReal.ofReal (X n (y, z) ^ 4) =
      ENNReal.ofReal (⟪F n (y, z), z j⟫ ^ 4) *
        ENNReal.ofReal ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), hX]
    simp only [div_pow]
    rw [show (√(Fintype.card (ι n) : ℝ)) ^ 4 = (Fintype.card (ι n) : ℝ) ^ 2 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)], div_eq_mul_inv]
  have hFy : Measurable fun z => F n (y, z) := (hFm n).comp measurable_prodMk_left
  simp only [hpow]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  gcongr
  refine lintegral_inner_pow_four_pi_stdGaussian_le j hFy (hcausal n y) fun z => ?_
  exact norm_gramSchmidtNormed_le _

/-- The functions of the history whose averages are needed in the induction are measurable,
bounded and Lipschitz. -/
private theorem exists_bounds_of_mem (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hf'm : ∀ k (j : Fin k), Measurable fun p : (Fin k → ℝ) × S => f' k p.2 p.1 j)
    (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasFDerivAt (f k s)
      (∑ a, f' k s x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x)
    (hL : ∀ k s x a, |f' k s x a| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) {k : ℕ}
    {Ψ : (Fin k → ℝ) × S → ℝ}
    (hΨ : Ψ = (fun p => f k p.2 p.1) ∨ (∃ j, Ψ = fun p => f' k p.2 p.1 j) ∨
      ∃ (a : ℕ) (h : a ≤ k),
        Ψ = fun p => f a p.2 (fun j => p.1 (Fin.castLE h j)) * f k p.2 p.1) :
    Measurable Ψ ∧ (∃ C : ℝ, ∀ p, |Ψ p| ≤ C) ∧
      ∃ LΨ : ℝ≥0, ∀ v, LipschitzWith LΨ fun t => Ψ (t, v) := by
  have hlip (k : ℕ) (s : S) : LipschitzWith (k * L k) (f k s) :=
    by
    simpa using lipschitzWith_of_abs_partial_le (hf k s) (hL k s)
  rcases hΨ with rfl | ⟨j, rfl⟩ | ⟨a, h, rfl⟩
  · exact ⟨hfm k, ⟨B k, fun p => hB k _ _⟩, _, fun v => hlip k v⟩
  · refine ⟨hf'm k j, ⟨L k, fun p => hL k _ _ _⟩, M k, fun v => ?_⟩
    exact LipschitzWith.of_dist_le_mul fun x y =>
      (dist_le_pi_dist _ _ j).trans ((hM k v).dist_le_mul x y)
  · have hcast : LipschitzWith 1 fun (t : Fin k → ℝ) (j : Fin a) => t (Fin.castLE h j) :=
      LipschitzWith.of_dist_le_mul fun t t' => by
        rw [NNReal.coe_one, one_mul]
        exact (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist t t' _
    refine ⟨((hfm a).comp (by fun_prop : Measurable fun p : (Fin k → ℝ) × S =>
      (fun j : Fin a => p.1 (Fin.castLE h j), p.2))).mul (hfm k), ⟨B a * B k, fun p => ?_⟩, _,
      fun v => LipschitzWith.mul_of_norm_le ((hlip a v).comp hcast) (hlip k v)
        (fun _ => hB a _ _) fun _ => hB k _ _⟩
    rw [abs_mul]
    exact mul_le_mul (hB a _ _) (hB k _ _) (abs_nonneg _) (B a).coe_nonneg

/-- The empirical averages needed in the induction converge uniformly. -/
private theorem ae_average (hσ : Measurable σ) (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hfib : ∀ n (h : J × ℕ → ℝ),
      ∑ i, h (e n i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b n i = j}), h (j, a))
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hf'm : ∀ k (j : Fin k), Measurable fun p : (Fin k → ℝ) × S => f' k p.2 p.1 j)
    (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasFDerivAt (f k s)
      (∑ a, f' k s x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x)
    (hL : ∀ k s x a, |f' k s x a| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    ∀ᵐ ω ∂𝐏, ∀ k < K, ∀ (wt : S × (Fin K → ℝ) → ℝ) (Ψ : (Fin k → ℝ) × S → ℝ),
      (wt = (fun _ => 1) ∨ wt = (fun y => σ y.1) ∨ ∃ j, wt = fun y => y.2 j) →
      (Ψ = (fun p => f k p.2 p.1) ∨ (∃ j, Ψ = fun p => f' k p.2 p.1 j) ∨
        ∃ (a : ℕ) (h : a ≤ k),
          Ψ = fun p => f a p.2 (fun j => p.1 (Fin.castLE h j)) * f k p.2 p.1) →
      ∀ r : ℕ → Fin k → Fin K → ℝ,
        (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, wt (ω (e n i)) *
            Ψ (fun a => ampMemMean (ν̄) σ lam f a * σ (ω (e n i)).1 +
              ∑ j, r n a j * (ω (e n i)).2 j, (ω (e n i)).1)) -
          ∫ y, wt y * Ψ (fun a => ampMemMean (ν̄) σ lam f a * σ y.1 + ∑ j, r n a j * y.2 j, y.1)
            ∂(ν̄).prod γK) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun k => eventually_imp_distrib_left.2 fun _ => ?_
  have hS : ({fun _ => 1, fun y => σ y.1} ∪ Set.range fun (j : Fin K) (y : S × (Fin K → ℝ)) =>
      y.2 j).Countable := ((Set.toFinite _).union (Set.finite_range _)).countable
  have hT : (({fun p => f k p.2 p.1} ∪
      Set.range fun (j : Fin k) (p : (Fin k → ℝ) × S) => f' k p.2 p.1 j) ∪
      Set.range fun (a : Fin (k + 1)) (p : (Fin k → ℝ) × S) =>
        f a p.2 (fun j => p.1 (Fin.castLE (Nat.lt_succ_iff.1 a.isLt) j)) * f k p.2 p.1).Countable :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).countable
  have h := (ae_ball_iff hS).2 fun wt hwt => (ae_ball_iff hT).2 fun Ψ hΨ =>
    show ∀ᵐ ω ∂𝐏, ∀ r : ℕ → Fin k → Fin K → ℝ,
        (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
        Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, wt (ω (e n i)) *
              Ψ (fun a => ampMemMean (ν̄) σ lam f a * σ (ω (e n i)).1 +
                ∑ j, r n a j * (ω (e n i)).2 j, (ω (e n i)).1)) -
            ∫ y, wt y * Ψ (fun a => ampMemMean (ν̄) σ lam f a * σ y.1 + ∑ j, r n a j * y.2 j, y.1)
              ∂(ν̄).prod γK) atTop (𝓝 0) by
      have hwt' : Measurable wt ∧ ∀ j, MemLp wt 2 ((ν j).prod γK) := by
        rcases hwt with (rfl | rfl) | ⟨i, rfl⟩
        · exact ⟨measurable_const, fun _ => memLp_const 1⟩
        · refine ⟨hσ.comp measurable_fst, fun j => MemLp.of_bound
            (hσ.comp measurable_fst).aestronglyMeasurable R ?_⟩
          exact Measure.quasiMeasurePreserving_fst.ae (hR j)
        · exact ⟨by fun_prop, fun _ => memLp_snd_apply_prod_pi_gaussianReal i⟩
      obtain ⟨hΨm, ⟨C, hC⟩, LΨ, hLΨ⟩ := exists_bounds_of_mem hfm hf'm hB hf hL hM (Ψ := Ψ) (by
        rcases hΨ with (rfl | ⟨j, rfl⟩) | ⟨a, rfl⟩
        exacts [Or.inl rfl, Or.inr (Or.inl ⟨j, rfl⟩),
          Or.inr (Or.inr ⟨a, Nat.lt_succ_iff.1 a.isLt, rfl⟩)])
      exact ae_tendsto_average_blocks hcard hfib hc hwt'.1 hwt'.2 hΨm hσ hC hLΨ _ _
  filter_upwards [h] with ω hω wt Ψ hwt hΨ r hr
  refine hω wt ?_ Ψ ?_ r hr
  · rcases hwt with rfl | rfl | ⟨j, rfl⟩
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr ⟨j, rfl⟩]
  · rcases hΨ with rfl | ⟨j, rfl⟩ | ⟨a, ha, rfl⟩
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr ⟨j, rfl⟩),
      Or.inr ⟨⟨a, Nat.lt_succ_of_le ha⟩, rfl⟩]

/-- Almost surely, the simulated iteration is close to its Gaussian approximation. -/
private theorem ae_isAmpClose [Nonempty J] (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hfib : ∀ n (h : J × ℕ → ℝ),
      ∑ i, h (e n i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b n i = j}), h (j, a))
    (he : ∀ n, Function.Injective (e n)) (heb : ∀ n i, (e n i).1 = b n i)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hN : Summable fun n => ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹)
    (hp : IsAmpMemParameters lam lamSeq f f' g g' B L M)
    {Z : ∀ n, (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)) → Fin K → EuclideanSpace ℝ (ι n)}
    (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n y z (k : Fin K), let q := 𝐪[lamSeq n, g n, g' n, σ, y, Z n (y, z)]
      q k ≠ 0 → Z n (y, z) k = z k - ∑ l ∈ range k, ⟪q l, z k⟫ • q l +
        (√2 - 1) • ⟪q k, z k⟫ • q k + ∑ l ∈ range k, ⟪zeroExt (Z n (y, z)) l, q k⟫ • q l) :
    ∀ᵐ ω ∂𝐏, IsAmpClose (⟨σ, lamSeq, g, g', fun n i => ω (e n i),
      fun n => zeroExt (Z n (𝐲[e n, ω], 𝐳[e n, ω]))⟩ : AmpPath S ι K) (ν̄) lam f K := by
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hl := hp.limit
  have hfm (k) : Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1 := hl.measurable 0 k
  have hf'm (k) (j : Fin k) : Measurable fun p : (Fin k → ℝ) × S => f' k p.2 p.1 j :=
    hl.measurable_deriv 0 k j
  have hB : ∀ k s x, |f k s x| ≤ B k := hl.abs_le 0
  have hR' : ∀ᵐ s ∂ν̄, |σ s| ≤ R :=
    ae_finsetSum_measure_iff.2 fun j _ => Measure.ae_smul_measure (hR j) (c j)
  have hov : ∀ᵐ ω ∂𝐏, ∀ j : Fin K, ∀ l ≤ (j : ℕ), Tendsto (fun n =>
      ⟪𝐪[lamSeq n, g n, g' n, σ, 𝐲[e n, ω], Z n (𝐲[e n, ω], 𝐳[e n, ω])] l, 𝐳[e n, ω] j⟫ /
        √(Fintype.card (ι n))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => eventually_imp_distrib_left.2 fun hl => ?_
    exact ae_tendsto_overlap hσ hp.measurable hp.measurable_deriv he heb hN hZm hZ j hl
  filter_upwards [ae_abs_signal_le (K := K) hR, ae_noise_sq_le (K := K) (ν := ν) hcard hfib, hov,
    ae_average (K := K) (lam := lam) hσ hR hcard hfib hc hfm hf'm hB (hl.hasFDerivAt 0)
      (hl.abs_deriv_le 0) (hl.lipschitzWith_deriv 0)] with ω h1 h2 h3 h4
  set P : AmpPath S ι K := ⟨σ, lamSeq, g, g', fun n i => ω (e n i),
    fun n => zeroExt (Z n (𝐲[e n, ω], 𝐳[e n, ω]))⟩ with hP
  have ht : IsAmpTypical P (ν̄) lam R f f' B := by
    refine ⟨fun n i => h1 _, ?_, h2, h3, fun n j h0 => ?_, hp.lam_tendsto, hp.denoiser_tendsto,
      hp.denoiser'_tendsto, hp.abs_le, h4⟩
    · obtain ⟨j₀⟩ := ‹Nonempty J›
      exact tendsto_atTop_mono (fun n => Fintype.card_subtype_le _) (hcard j₀)
    · have hz : P.w n j = Z n (𝐲[e n, ω], 𝐳[e n, ω]) j :=
        zeroExt_apply (Z n (𝐲[e n, ω], 𝐳[e n, ω])) j
      rw [hz]
      exact hZ n 𝐲[e n, ω] 𝐳[e n, ω] j h0
  exact isAmpClose_of_isAmpTypical ht hσ hR' hfm (fun k => Measurable.of_eval (hf'm k)) hB
    (hl.hasFDerivAt 0) (hl.abs_deriv_le 0) (hl.lipschitzWith_deriv 0) K le_rfl

end Random

/-! ### State evolution -/

/-- The event that an average of a test function of several iterates is far from `E` is
measurable. -/
private theorem measurableSet_ampEvent {S m A : Type*} [MeasurableSpace S] [Fintype m] {k : ℕ}
    {ψ : (A → ℝ) × S → ℝ} (hψm : Measurable ψ) (τ : A → Fin k) (E ε : ℝ) :
    MeasurableSet {q : (m → S) × (Fin k → EuclideanSpace ℝ m) |
      ε ≤ |(Fintype.card m : ℝ)⁻¹ * ∑ i, ψ (fun a => q.2 (τ a) i, q.1 i) - E|} := by
  refine measurableSet_le measurable_const
    (continuous_abs.measurable.comp (Measurable.sub_const ?_ _))
  refine (Finset.measurable_sum _ fun i _ => hψm.comp ?_).const_mul _
  have h : Measurable fun y : EuclideanSpace ℝ m => y i :=
    (PiLp.continuous_apply 2 (fun _ : m => ℝ) i).measurable
  exact (Measurable.of_eval fun a => h.comp ((measurable_pi_apply (τ a)).comp
    measurable_snd)).prodMk ((measurable_pi_apply i).comp measurable_fst)

/-- Events about the history of the iteration have the same probability for the matrix iteration
and for its Gaussian representation. -/
private theorem prod_stdGaussian_ampMemField_eq {ι P : Type*} [Fintype ι] [MeasurableSpace P]
    {lam : ℝ} {F : P → ∀ k, ι → (Fin k → ℝ) → ℝ} {F' : P → ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ}
    (hF : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F q.1 k i q.2)
    (hF' : ∀ k i, Measurable fun q : P × (Fin k → ℝ) => F' q.1 k i q.2) {k : ℕ} (ρ : Measure P)
    {x : P → EuclideanSpace ℝ ι} (hx : Measurable x)
    {Z : P × (Fin k → EuclideanSpace ℝ ι) → Fin k → EuclideanSpace ℝ ι} (hZm : Measurable Z)
    (hmap : ∀ p, (stdGaussian (EuclideanSpace ℝ (ι × ι))).map
          (fun G (j : Fin (k + 1)) => ampMemField lam (F p) (F' p) (goeAction G) (x p) j) =
      (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ ι)).map
        fun z (j : Fin (k + 1)) =>
          ampMemField lam (F p) (F' p) (answerAction (zeroExt (Z (p, z)))) (x p) j)
    {T : Set (P × (Fin (k + 1) → EuclideanSpace ℝ ι))} (hT : MeasurableSet T) :
    (ρ.prod (stdGaussian (EuclideanSpace ℝ (ι × ι))))
        {q | (q.1, fun j : Fin (k + 1) =>
          ampMemField lam (F q.1) (F' q.1) (goeAction q.2) (x q.1) j) ∈ T} =
      (ρ.prod (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ ι)))
        {q | (q.1, fun j : Fin (k + 1) =>
          ampMemField lam (F q.1) (F' q.1) (answerAction (zeroExt (Z q))) (x q.1) j) ∈ T} := by
  have hgoe : Measurable fun q : P × EuclideanSpace ℝ (ι × ι) =>
      fun j : Fin (k + 1) => ampMemField lam (F q.1) (F' q.1) (goeAction q.2) (x q.1) j := by
    refine Measurable.of_eval fun j => ?_
    refine measurable_ampMemField (F := fun q : P × EuclideanSpace ℝ (ι × ι) => F q.1)
      (F' := fun q => F' q.1)
      (fun k i => (hF k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (fun k i => (hF' k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (hx.comp measurable_fst) (fun w hw i => ?_) j
    simp only [finrank_euclideanSpace]
    exact (measurable_goeMul measurable_snd (hw i)).const_smul (√(Fintype.card ι))⁻¹
  have hans : Measurable fun q : P × (Fin k → EuclideanSpace ℝ ι) => fun j : Fin (k + 1) =>
      ampMemField lam (F q.1) (F' q.1) (answerAction (zeroExt (Z q))) (x q.1) j :=
    Measurable.of_eval fun j => measurable_ampMemField_answerAction
      (F := fun q : P × (Fin k → EuclideanSpace ℝ ι) => F q.1) (F' := fun q => F' q.1)
      (fun k i => (hF k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (fun k i => (hF' k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (hx.comp measurable_fst) hZm j
  have h := Measure.map_prodMk_prod_congr ρ hgoe hans (ae_of_all _ hmap)
  have h' := congrArg (fun m : Measure (P × (Fin (k + 1) → EuclideanSpace ℝ ι)) => m T) h
  rw [Measure.map_apply (measurable_fst.prodMk hgoe) hT,
    Measure.map_apply (measurable_fst.prodMk hans) hT] at h'
  exact h'

section Random

variable {J S : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f : ∀ k, S → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {g : ℕ → ∀ k, S → (Fin k → ℝ) → ℝ}
  {g' : ℕ → ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {B L M : ℕ → ℝ≥0}

local notation "ν̄" => ∑ j, c j • ν j

/-- Transfer to the matrix iteration along sizes whose inverse squares are summable. -/
private theorem tendsto_measureReal_of_summable (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hN : Summable fun n => ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹)
    (hp : IsAmpMemParameters lam lamSeq f f' g g' B L M) {K : ℕ}
    {Φ : ∀ n, (ι n → S) → (Fin K → ι n → ℝ) → ℝ}
    (hΦm : ∀ n, Measurable fun p : (ι n → S) × (Fin K → ι n → ℝ) => Φ n p.1 p.2) {E : ℝ}
    (hΦ : ∀ e : ∀ n, ι n → J × ℕ, (∀ n, Function.Injective (e n)) → (∀ n i, (e n i).1 = b n i) →
      (∀ n (h : J × ℕ → ℝ),
        ∑ i, h (e n i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b n i = j}), h (j, a)) →
      ∀ᵐ ω ∂Measure.infinitePi fun p : J × ℕ =>
        (ν p.1).prod (Measure.pi fun _ : Fin K => gaussianReal 0 1),
        ∀ w : ∀ n, ℕ → EuclideanSpace ℝ (ι n),
          IsAmpClose (⟨σ, lamSeq, g, g', fun n i => ω (e n i), w⟩ : AmpPath S ι K) (ν̄) lam f K →
          Tendsto (fun n => Φ n 𝐲[e n, ω] fun a i =>
            ampMemField (lamSeq n) 𝐅[g n, 𝐲[e n, ω]] 𝐅[g' n, 𝐲[e n, ω]] (answerAction (w n))
              𝐯[σ, 𝐲[e n, ω]] (a + 1) i) atTop (𝓝 E))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |Φ n p.1 (fun a i =>
              ampMemField (lamSeq n) 𝐅[g n, p.1] 𝐅[g' n, p.1] (goeAction p.2) 𝐯[σ, p.1]
                (a + 1) i) - E|}) atTop (𝓝 0) := by
  have hF (n k : ℕ) (i : ι n) :
      Measurable fun q : (ι n → S) × (Fin k → ℝ) => g n k (q.1 i) q.2 :=
    (hp.measurable n k).comp (by fun_prop : Measurable fun q : (ι n → S) × (Fin k → ℝ) =>
      (q.2, q.1 i))
  have hF' (n k : ℕ) (i : ι n) :
      Measurable fun q : (ι n → S) × (Fin k → ℝ) => g' n k (q.1 i) q.2 :=
    Measurable.of_eval fun a => (hp.measurable_deriv n k a).comp
      (by fun_prop : Measurable fun q : (ι n → S) × (Fin k → ℝ) => (q.2, q.1 i))
  have hx (n : ℕ) : Measurable fun y : ι n → S => 𝐯[σ, y] :=
    (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
  choose Z hZm hZ hmap using fun n => exists_ampMemField_representation (ι := ι n)
    (lam := lamSeq n) (P := ι n → S) (F := fun y k i => g n k (y i))
    (F' := fun y k i => g' n k (y i)) (hF n) (hF' n) (hx n) K
  choose e he heb hfib using fun n => Fintype.exists_blockIndex (b n)
  set P := Measure.infinitePi fun p : J × ℕ =>
    (ν (Prod.fst p)).prod (Measure.pi fun _ : Fin K => gaussianReal 0 1) with hP
  set Y := fun (n : ℕ) (p : (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n))) =>
    Φ n p.1 fun a i => ampMemField (lamSeq n) 𝐅[g n, p.1] 𝐅[g' n, p.1]
      (answerAction (zeroExt (Z n p))) 𝐯[σ, p.1] (a + 1) i with hY
  have hYm (n) : Measurable (Y n) := by
    have hans (k : ℕ) := measurable_ampMemField_answerAction (lam := lamSeq n)
      (P := (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)))
      (F := fun p k i => g n k (p.1 i)) (F' := fun p k i => g' n k (p.1 i))
      (fun k i => (hF n k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (fun k i => (hF' n k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (x := fun p => 𝐯[σ, p.1]) (w := Z n) ((hx n).comp measurable_fst) (hZm n) k
    exact (hΦm n).comp (measurable_fst.prodMk (Measurable.of_eval fun a => Measurable.of_eval
      fun i => (PiLp.continuous_apply 2 _ i).measurable.comp (hans (a + 1))))
  have hsample (n) := measurePreserving_blockSample (ν := ν) (K := K) (e n) (he n) (b n) (heb n)
  have hXae : ∀ᵐ ω ∂P, Tendsto (fun n => Y n (𝐲[e n, ω], 𝐳[e n, ω])) atTop (𝓝 E) :=
    (hΦ e he heb fun n h => hfib n h).mp
      ((ae_isAmpClose hσ hR hcard (fun n h => hfib n h) he heb hc hN hp hZm hZ).mono
        fun ω hcl h => h _ hcl)
  have hmeas := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae (fun n =>
    ((hYm n).comp (hsample n).measurable).aestronglyMeasurable) hXae) ε hε
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas).congr fun n => ?_
  set T := {q : (ι n → S) × (Fin (K + 1) → EuclideanSpace ℝ (ι n)) |
    ε ≤ |Φ n q.1 (fun a i => q.2 a.succ i) - E|} with hT
  have hTm : MeasurableSet T := by
    have h : Measurable fun q : (ι n → S) × (Fin (K + 1) → EuclideanSpace ℝ (ι n)) =>
        Φ n q.1 fun a i => q.2 a.succ i := (hΦm n).comp (measurable_fst.prodMk (by fun_prop))
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (h.sub_const _))
  have h1 := prod_stdGaussian_ampMemField_eq (lam := lamSeq n) (F := fun y k i => g n k (y i))
    (F' := fun y k i => g' n k (y i)) (hF n) (hF' n) (Measure.pi fun i => ν (b n i)) (hx n)
    (hZm n) (hmap n) hTm
  have h2 := (hsample n).measure_preimage
    (measurableSet_le (f := fun _ => ε) (g := fun p => |Y n p - E|) measurable_const
      (continuous_abs.measurable.comp ((hYm n).sub_const _))).nullMeasurableSet
  exact congrArg ENNReal.toReal (h2.trans h1.symm)

/-- **Transfer from the Gaussian approximation**: a statistic of the history of the iteration with
a Gaussian matrix converges in probability as soon as it converges almost surely for every
simulated iteration which is close to its Gaussian approximation. The hypothesis `hΦ` is asked
for every sequence of sizes `χ n`, with the coordinates read from one i.i.d. sample. -/
theorem tendsto_measureReal_ampMemField_of_isAmpClose (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hp : IsAmpMemParameters lam lamSeq f f' g g' B L M) {K : ℕ}
    {Φ : ∀ n, (ι n → S) → (Fin K → ι n → ℝ) → ℝ}
    (hΦm : ∀ n, Measurable fun p : (ι n → S) × (Fin K → ι n → ℝ) => Φ n p.1 p.2) {E : ℝ}
    (hΦ : ∀ χ : ℕ → ℕ, Tendsto χ atTop atTop → ∀ e : ∀ n, ι (χ n) → J × ℕ,
      (∀ n, Function.Injective (e n)) → (∀ n i, (e n i).1 = b (χ n) i) →
      (∀ n (h : J × ℕ → ℝ),
        ∑ i, h (e n i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b (χ n) i = j}), h (j, a)) →
      ∀ᵐ ω ∂Measure.infinitePi fun p : J × ℕ =>
        (ν p.1).prod (Measure.pi fun _ : Fin K => gaussianReal 0 1),
        ∀ w : ∀ n, ℕ → EuclideanSpace ℝ (ι (χ n)),
          IsAmpClose (⟨σ, fun n => lamSeq (χ n), fun n => g (χ n), fun n => g' (χ n),
            fun n i => ω (e n i), w⟩ : AmpPath S (fun n => ι (χ n)) K) (ν̄) lam f K →
          Tendsto (fun n => Φ (χ n) 𝐲[e n, ω] fun a i =>
            ampMemField (lamSeq (χ n)) 𝐅[g (χ n), 𝐲[e n, ω]] 𝐅[g' (χ n), 𝐲[e n, ω]]
              (answerAction (w n)) 𝐯[σ, 𝐲[e n, ω]] (a + 1) i) atTop (𝓝 E))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |Φ n p.1 (fun a i =>
              ampMemField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i) - E|})
      atTop (𝓝 0) := by
  refine tendsto_of_forall_strictMono_exists_tendsto fun χ hχ => ?_
  have hN : Tendsto (fun n => Fintype.card (ι (χ n))) atTop atTop := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact (tendsto_atTop_mono (fun n => Fintype.card_subtype_le _) (hcard j₀)).comp
      hχ.tendsto_atTop
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop hN
  have hsub : Tendsto (fun n => χ (φ n)) atTop atTop :=
    hχ.tendsto_atTop.comp hφ.tendsto_atTop
  have hsum : Summable fun n => ((Fintype.card (ι (χ (φ n))) : ℝ) ^ 2)⁻¹ := by
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => ?_) ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)))
    have h : ((n + 1 : ℕ) : ℝ) ≤ Fintype.card (ι (χ (φ (n + 1)))) :=
      Nat.cast_le.2 (hmono.id_le (n + 1))
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 2)
  exact ⟨φ, hφ, tendsto_measureReal_of_summable (ι := fun n => ι (χ (φ n)))
    (b := fun n => b (χ (φ n))) (lamSeq := fun n => lamSeq (χ (φ n)))
    (g := fun n => g (χ (φ n))) (g' := fun n => g' (χ (φ n))) (c := c) hσ hR
    (fun j => (hcard j).comp hsub) (fun j => (hc j).comp hsub) hsum (hp.comp hsub)
    (Φ := fun n => Φ (χ (φ n))) (fun n => hΦm _) (hΦ _ hsub) hε⟩

/-- **State evolution for approximate message passing with memory**: for the spiked Gaussian matrix
and side information, with denoisers of the whole history, the empirical average of a test function
of the iterates at the times `1, …, K` and of the side information converges in probability to its
expectation under `μ_a σ(s) + Z_a`, where `s` is drawn from the mixture of the block laws and `Z` is
a centered Gaussian vector with the state evolution covariances. -/
theorem tendsto_measureReal_ampMemField_goeAction (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hp : IsAmpMemParameters lam lamSeq f f' g g' B L M) {K : ℕ}
    {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C)
    {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampMemField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i) -
            ∫ q, ψ (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0
                (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))|}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hl := hp.limit
  have hfm (k) : Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1 := hl.measurable 0 k
  have hB : ∀ k s x, |f k s x| ≤ B k := hl.abs_le 0
  refine tendsto_measureReal_ampMemField_of_isAmpClose (ν := ν) (b := b) (c := c) hσ hR hcard hc hp
    (Φ := fun n y h => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a => h a i, y i))
    (fun n => ?_) (fun χ hχ e he heb hfib => ?_) hε
  · refine (Finset.measurable_sum _ fun i _ => hψm.comp ?_).const_mul _
    exact (Measurable.of_eval fun a => (measurable_pi_apply i).comp
      ((measurable_pi_apply a).comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp measurable_fst)
  filter_upwards [ae_tendsto_average_blocks (K := K) (ν := ν) (fun j => (hcard j).comp hχ) hfib
    (fun j => (hc j).comp hχ) (wt := fun _ => 1) measurable_const (fun _ => memLp_const 1) hψm hσ
    hψC hψL (fun a : Fin K => ampMemMean (ν̄) σ lam f a) (∑ i ∈ range K, (B i : ℝ))]
    with ω h w hcl
  have h' := tendsto_average_of_isAmpClose hσ hfm hB (fun n => hp.abs_le (χ n)) le_rfl hcl
    (a := fun _ => 1) measurable_const (A := 1) (ae_of_all _ fun _ => by simp)
    (.of_forall fun n => inv_card_mul_sum_le (sq_nonneg 1) fun _ => le_rfl) hψm hψC hψL h
  simpa only [one_mul] using h'

end Random

/-! ### Denoisers of the last iterate -/

section Scalar

variable {J S : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ} {g g' : ℕ → ℕ → S → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0}

local notation "ν̄" => ∑ j, c j • ν j

/-- **Joint state evolution** for approximate message passing with the spiked Gaussian matrix and
side information, when the denoiser at time `k` reads the iterate at time `d k` (`d = Fin.last` is
the iteration without memory): the empirical average of a test function of the iterates at finitely
many times `τ a` and of the side information converges in probability to its expectation under
`μ_{τ a} σ(s) + Z_a`, where `s` is drawn from the mixture of the block laws and `Z` is a centered
Gaussian vector with the state evolution covariances. -/
theorem tendsto_measureReal_ampDelayField_goeAction_joint (d : ∀ k : ℕ, Fin (k + 1))
    (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hp : IsAmpParameters lam lamSeq f f' g g' B L M) {A : Type*} [Fintype A] [DecidableEq A]
    (τ : A → ℕ) {ψ : (A → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C)
    {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampDelayField d (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (τ a) i, p.1 i) -
            ∫ q, ψ (fun a => (ampStateEvolutionAt d (ν̄) σ lam f (τ a)).1 * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' =>
                ampCovarianceAt d (ν̄) σ lam f (τ a) (τ a')))|}) atTop (𝓝 0) := by
  set K := univ.sup τ
  have hτ (a) : τ a < K + 1 := Nat.lt_succ_of_le (le_sup (mem_univ a))
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hm := hp.toMem hσ d
  have hfm (k) : Measurable fun p : ℝ × S => f k p.2 p.1 :=
    measurable_of_tendsto_metrizable (fun n => hp.measurable n k)
      (tendsto_pi_nhds.2 fun p => (hp.denoiser_tendsto k).tendsto_at p)
  have hB (k s x) : |f k s x| ≤ B k :=
    le_of_tendsto' ((hp.denoiser_tendsto k).tendsto_at (x, s)).abs fun n => hp.abs_le n k s x
  have hcons : Measurable fun q : (Fin K → ℝ) × S =>
      (Fin.cons (α := fun _ => ℝ) (σ q.2) q.1 : Fin (K + 1) → ℝ) := by
    refine Measurable.of_eval fun t => ?_
    induction t using Fin.cases with
    | zero => exact hσ.comp measurable_snd
    | succ j => exact (measurable_pi_apply j).comp measurable_fst
  set Φ := fun q : (Fin K → ℝ) × S =>
    ψ (fun a => Fin.cons (α := fun _ => ℝ) (σ q.2) q.1 ⟨τ a, hτ a⟩, q.2) with hΦ
  have hΦm : Measurable Φ := hψm.comp ((Measurable.of_eval fun a =>
    (measurable_pi_apply _).comp hcons).prodMk measurable_snd)
  have hΦL (v : S) : LipschitzWith Lψ fun t => Φ (t, v) := by
    refine LipschitzWith.of_dist_le_mul fun t t' => ((hψL v).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left ((dist_pi_le_iff dist_nonneg).2 fun a => ?_) Lψ.coe_nonneg)
    change dist (Fin.cons (α := fun _ => ℝ) (σ v) t ⟨τ a, hτ a⟩)
      (Fin.cons (α := fun _ => ℝ) (σ v) t' ⟨τ a, hτ a⟩) ≤ dist t t'
    induction (⟨τ a, hτ a⟩ : Fin (K + 1)) using Fin.cases with
    | zero => simp
    | succ j => simpa only [Fin.cons_succ] using dist_le_pi_dist t t' j
  have h := tendsto_measureReal_ampMemField_goeAction (ν := ν) (b := b) (c := c) hσ hR hcard hc hm
    (ψ := Φ) hΦm (fun _ => hψC _) hΦL hε
  have hE := integral_prod_ampMemCov_ampAt (p := d) (ν := ν̄) (lam := lam) (g := f) (n := K)
    hσ hfm (posSemidef_ampMemCov hσ (fun k =>
      measurable_of_tendsto_metrizable (fun n => hm.measurable n k)
        (tendsto_pi_nhds.2 fun p => (hm.denoiser_tendsto k).tendsto_at p))
      (B := B) fun _ _ _ => hB _ _ _) (fun a => ⟨τ a, hτ a⟩) hψm
  refine h.congr fun n => congrArg _ (Set.ext fun p => ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hE]
  refine iff_of_eq (congrArg (fun y => ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * y - _|)
    (sum_congr rfl fun i _ => congrArg ψ (Prod.ext (funext fun a => ?_) rfl)))
  exact cons_iterate_apply (h := ampDelayField d (lamSeq n) (fun k i => g n k (p.1 i))
    (fun k i => g' n k (p.1 i)) (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)))
    ampMemField_zero i ⟨τ a, hτ a⟩

/-- **State evolution** for approximate message passing with the spiked Gaussian matrix and side
information: the empirical average of a test function of the `k`-th iterate and the side
information converges in probability to its expectation under `μ_k σ(s) + τ_k Z`. -/
theorem tendsto_measureReal_ampField_goeAction (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hp : IsAmpParameters lam lamSeq f f' g g' B L M) (k : ℕ) {ψ : ℝ × S → ℝ}
    (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (ampField (lamSeq n)
              (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i)) (goeAction p.2)
              (WithLp.toLp 2 fun i => σ (p.1 i)) k i, p.1 i) -
            ∫ q, ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ q.1 +
              (ampStateEvolution (ν̄) σ lam f k).2 * q.2, q.1) ∂(ν̄).prod (gaussianReal 0 1)|})
      atTop (𝓝 0) := by
  have h := tendsto_measureReal_ampDelayField_goeAction_joint (ν := ν) (b := b) (c := c) Fin.last
    hσ hR hcard hc hp (A := Unit) (fun _ => k) (ψ := fun p => ψ (p.1 (), p.2))
    (hψm.comp (by fun_prop)) (fun p => hψC _)
    (fun v => ((hψL v).comp (LipschitzWith.eval ())).weaken (mul_one _).le) hε
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hfm (k) : Measurable fun p : ℝ × S => f k p.2 p.1 :=
    measurable_of_tendsto_metrizable (fun n => hp.measurable n k)
      (tendsto_pi_nhds.2 fun p => (hp.denoiser_tendsto k).tendsto_at p)
  set τ := (ampStateEvolution (ν̄) σ lam f k).2 with hτ
  have hS : (Matrix.of fun _ _ : Unit => ampCovariance (ν̄) σ lam f k k) =
      Matrix.of fun _ _ : Unit => τ ^ 2 := by
    rw [ampCovarianceAt_self Fin.last (ν̄) lam hσ fun k => (hfm k).comp measurable_swap]
  have hE : ∫ q, ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ q.1 + q.2 (), q.1)
        ∂(ν̄).prod (multivariateGaussian (0 : EuclideanSpace ℝ Unit)
          (Matrix.of fun _ _ => ampCovariance (ν̄) σ lam f k k)) =
      ∫ q, ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ q.1 + τ * q.2, q.1)
        ∂(ν̄).prod (gaussianReal 0 1) := by
    rw [hS, integral_prod_multivariateGaussian_const_sq (ν̄) τ
      (F := fun q => ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ q.1 + q.2 (), q.1))
      (hψm.comp (by fun_prop))]
  simpa only [hE] using h

end Scalar

end ProbabilityTheory

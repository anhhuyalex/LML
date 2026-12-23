/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDerivProdMeasurable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MixtureProd
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPInduction
public import LeanMachineLearning.ForMathlib.Topology.SubseqTendsto
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Probability.Independence.InfinitePi

/-!
# State evolution of approximate message passing for the spiked Gaussian matrix

The coordinates of the iteration are split into finitely many blocks. The coordinates of the block
`j` carry independent side information with law `ν j`, the block takes a limiting fraction `c j`
of the coordinates, and each coordinate has signal entry `σ s` and denoiser `f k s`. The signal
strength and the denoisers may depend on the size, provided they converge. Then the empirical
averages of the message passing iterates converge in probability to the expectations given by the
state evolution recursion for the mixture `∑ j, c j • ν j`, at every fixed number of iterations.
An i.i.d. signal is the case of one block.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampField_goeAction_joint`: joint state evolution at
  finitely many times.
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

/-! ### The coupled sample of all sizes -/

section Blocks

variable {J ι : Type*} [DecidableEq J] [Fintype ι] (b : ι → J)

/-- The coordinates listed block by block. -/
private def blockEquiv : ι ≃ Σ j, Fin (Fintype.card {i // b i = j}) :=
  (Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

/-- The position of a coordinate in an array indexed by the block and the rank within it. -/
private def blockIndex (i : ι) : J × ℕ := ((blockEquiv b i).1, (blockEquiv b i).2)

private theorem blockIndex_fst (i : ι) : (blockIndex b i).1 = b i := rfl

private theorem blockIndex_injective : Function.Injective (blockIndex b) := by
  refine Function.Injective.comp (g := fun p : Σ j, Fin (Fintype.card {i // b i = j}) =>
    (p.1, (p.2 : ℕ))) ?_ (blockEquiv b).injective
  rintro ⟨j, a⟩ ⟨j', a'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  dsimp only at h1 h2
  subst h1
  rw [Fin.ext h2]

private theorem sum_blockIndex [Fintype J] {M : Type*} [AddCommMonoid M] (h : J × ℕ → M) :
    ∑ i, h (blockIndex b i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b i = j}), h (j, a) := by
  unfold blockIndex
  rw [(blockEquiv b).sum_comp fun p => h (p.1, (p.2 : ℕ)), Fintype.sum_sigma]
  exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun a => h (j, a)) _

end Blocks

attribute [local irreducible] blockIndex

section Random

variable {K : ℕ} {J S : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ} {g g' : ℕ → ℕ → S → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0}

local notation "γK" => Measure.pi fun _ : Fin K => gaussianReal 0 1

local notation "𝐏" => Measure.infinitePi fun p : J × ℕ => Measure.prod (ν (Prod.fst p)) γK

local notation "ν̄" => ∑ j, c j • ν j

omit [Fintype J] [DecidableEq J] in
/-- The samples of one block are i.i.d. -/
private theorem measurePreserving_block (j : J) :
    MeasurePreserving (fun (ω : J × ℕ → S × (Fin K → ℝ)) a => ω (j, a)) 𝐏
      (Measure.infinitePi fun _ : ℕ => (ν j).prod γK) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun p : J × ℕ => (ν p.1).prod γK) (Prod.mk_right_injective j)⟩

omit [Fintype J] [DecidableEq J] in
/-- The signal entries are almost surely bounded. -/
private theorem ae_abs_signal_le [Finite J] (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R) :
    ∀ᵐ ω ∂𝐏, ∀ p, |σ (ω p).1| ≤ R := by
  refine ae_all_iff.2 fun p => ?_
  have h : MeasurePreserving (fun ω : J × ℕ → S × (Fin K → ℝ) => (ω p).1) 𝐏 (ν p.1) :=
    measurePreserving_fst.comp
      (measurePreserving_eval_infinitePi (fun p : J × ℕ => (ν p.1).prod γK) p)
  exact ae_of_ae_map h.aemeasurable (h.map_eq.symm ▸ hR p.1)

omit [Fintype J] [DecidableEq J] in
/-- The strong law for the squares of the noises of one block. -/
private theorem ae_noise_sq_le_block (j : J) :
    ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ => (ν j).prod γK, ∀ k : Fin K, ∃ C, 0 ≤ C ∧
      ∀ᶠ m : ℕ in atTop, (m : ℝ)⁻¹ * ∑ a ∈ range m, (x a).2 k ^ 2 ≤ C := by
  refine ae_all_iff.2 fun k => ?_
  set Q := Measure.infinitePi fun _ : ℕ => (ν j).prod γK with hQ
  set F := fun y : S × (Fin K → ℝ) => y.2 k ^ 2 with hF
  have hFm : Measurable F := by fun_prop
  have hFi : Integrable F ((ν j).prod γK) :=
    (memLp_snd_apply_prod_pi_gaussianReal k).integrable_sq
  have heval (i : ℕ) : MeasurePreserving (fun x : ℕ → S × (Fin K → ℝ) => x i) Q
      ((ν j).prod γK) := measurePreserving_eval_infinitePi _ i
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → S × (Fin K → ℝ)) => x i) Q :=
    iIndepFun_infinitePi fun _ => measurable_id
  have h := strong_law_ae_real (μ := Q) (fun i x => F (x i))
    ((heval 0).integrable_comp_of_integrable hFi)
    (fun i i' hii => (hind.indepFun hii).comp hFm hFm)
    fun i => IdentDistrib.comp ⟨(heval i).aemeasurable, (heval 0).aemeasurable,
      by rw [(heval i).map_eq, (heval 0).map_eq]⟩ hFm
  filter_upwards [h] with x hx
  have h0 : 0 ≤ ∫ y, F (y 0) ∂Q := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(∫ y, F (y 0) ∂Q) + 1, by positivity,
    (hx.eventually_le_const (lt_add_one _)).mono fun m hm => ?_⟩
  rw [inv_mul_eq_div]
  exact hm

omit [Fintype J] in
/-- The noise vectors have bounded mean square. -/
private theorem ae_noise_sq_le [Finite J]
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop) :
    ∀ᵐ ω ∂𝐏, ∀ k : Fin K, ∃ C, ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i : ι n, (ω (blockIndex (b n) i)).2 k ^ 2 ≤ C := by
  have := Fintype.ofFinite J
  have h : ∀ᵐ ω ∂𝐏, ∀ j, ∀ k : Fin K, ∃ C, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      (m : ℝ)⁻¹ * ∑ a ∈ range m, (ω (j, a)).2 k ^ 2 ≤ C :=
    ae_all_iff.2 fun j => ae_of_ae_map (measurePreserving_block j).aemeasurable
      ((measurePreserving_block (ν := ν) (K := K) j).map_eq.symm ▸ ae_noise_sq_le_block j)
  filter_upwards [h] with ω hω k
  choose C hC0 hC using fun j => hω j k
  refine ⟨∑ j, C j, ?_⟩
  filter_upwards [eventually_all.2 fun j => (hcard j).eventually (hC j)] with n hn
  rw [sum_blockIndex (b n) fun p => (ω p).2 k ^ 2, mul_sum]
  refine sum_le_sum fun j _ => ?_
  set d := Fintype.card {i // b n i = j}
  set X := ∑ a ∈ range d, (ω (j, a)).2 k ^ 2
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hd : d ≤ Fintype.card (ι n) := Fintype.card_subtype_le _
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · have : X = 0 := by simp [X, h0]
    rw [this, mul_zero]
    exact hC0 j
  refine le_trans ?_ (hn j)
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Nat.cast_pos.2 h0) (Nat.cast_le.2 hd)) hX

/-- **The uniform law of large numbers over the blocks**: almost surely, weighted empirical
averages of a Lipschitz function of finitely many linear forms of the noises are close to their
expectations under the mixture, along every bounded sequence of coefficients. -/
private theorem ae_tendsto_average_blocks {A : Type*} [Fintype A]
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    {wt : S × (Fin K → ℝ) → ℝ} (hwtm : Measurable wt) (hwt : ∀ j, MemLp wt 2 ((ν j).prod γK))
    {Ψ : (A → ℝ) × S → ℝ} (hΨm : Measurable Ψ) (hσ : Measurable σ) {C : ℝ} {L : ℝ≥0}
    (hC : ∀ p, |Ψ p| ≤ C) (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) (cA : A → ℝ) (R : ℝ) :
    ∀ᵐ ω ∂𝐏, ∀ r : ℕ → A → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 R) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
            wt (ω (blockIndex (b n) i)) *
              Ψ (fun a => cA a * σ (ω (blockIndex (b n) i)).1 +
                ∑ k, r n a k * (ω (blockIndex (b n) i)).2 k, (ω (blockIndex (b n) i)).1)) -
          ∫ y, wt y * Ψ (fun a => cA a * σ y.1 + ∑ k, r n a k * y.2 k, y.1) ∂(ν̄).prod γK)
        atTop (𝓝 0) := by
  set F := fun (r : A → Fin K → ℝ) (y : S × (Fin K → ℝ)) =>
    wt y * Ψ (fun a => cA a * σ y.1 + ∑ k, r a k * y.2 k, y.1) with hF
  have hC0 (j : J) (r : A → Fin K → ℝ) : Integrable (F r) ((ν j).prod γK) := by
    refine ((hwt j).integrable one_le_two).mul_bdd (c := C)
      (hΨm.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    exact hC _
  set I := fun (j : J) (r : A → Fin K → ℝ) => ∫ y, F r y ∂(ν j).prod γK with hI
  have hIb (j : J) (r : A → Fin K → ℝ) : |I j r| ≤ ∫ y, |wt y| * C ∂(ν j).prod γK := by
    refine (abs_integral_le_integral_abs).trans (integral_mono (hC0 j r).abs
      (((hwt j).integrable one_le_two).abs.mul_const _) fun y => ?_)
    simp only [hF, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  have h : ∀ᵐ ω ∂𝐏, ∀ j, ∀ r : ℕ → A → Fin K → ℝ, (∀ m, r m ∈ Metric.closedBall 0 R) →
      Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * (∑ a ∈ range m, F (r m) (ω (j, a))) - I j (r m))
        atTop (𝓝 0) :=
    ae_all_iff.2 fun j => ae_of_ae_map (measurePreserving_block j).aemeasurable
      ((measurePreserving_block (ν := ν) (K := K) j).map_eq.symm ▸
        ae_tendsto_average_comp_sum_mul (μ := ν j) hwtm (hwt j) hΨm hσ hC hL cA R)
  filter_upwards [h] with ω hω r hr
  have hblock (j : J) : Tendsto (fun n =>
      ((Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n)) *
        ((Fintype.card {i // b n i = j} : ℝ)⁻¹ *
          (∑ a ∈ range (Fintype.card {i // b n i = j}), F (r n) (ω (j, a))) - I j (r n)) +
      ((Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n) - c j) * I j (r n))
      atTop (𝓝 0) := by
    have hu := tendstoUniformlyOn_const_of_forall_seq (F := fun (m : ℕ) (r : A → Fin K → ℝ) =>
      (m : ℝ)⁻¹ * (∑ a ∈ range m, F r (ω (j, a))) - I j r) (hω j)
    have h1 : Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ)⁻¹ *
        (∑ a ∈ range (Fintype.card {i // b n i = j}), F (r n) (ω (j, a))) - I j (r n))
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [(hcard j).eventually (Metric.tendstoUniformlyOn_iff.1 hu ε hε)] with n hn
      rw [dist_comm]
      exact hn _ (hr n)
    have h2 := (hc j).mul h1
    rw [mul_zero] at h2
    have h3 := isBoundedUnder_le_mul_tendsto_zero (f := fun n => I j (r n))
      (isBoundedUnder_of ⟨_, fun n => hIb j (r n)⟩)
      (by simpa only [sub_self] using (hc j).sub_const (c j : ℝ))
    simpa only [add_zero, mul_comm (I j _)] using h2.add h3
  have hsum := tendsto_finsetSum univ fun j _ => hblock j
  refine (sum_const_zero (M := ℝ) (s := univ (α := J)) ▸ hsum).congr' ?_
  filter_upwards [eventually_all.2 fun j => (hcard j).eventually_gt_atTop 0] with n hn
  rw [integral_sum_smul_prod c ν γK (F := F (r n)) fun j => hC0 j (r n),
    sum_blockIndex (b n) fun p => F (r n) (ω p), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hd : (Fintype.card {i // b n i = j} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn j).ne'
  simp only [NNReal.smul_def, smul_eq_mul, hI]
  field_simp
  ring

/-- The uniform law of large numbers over the blocks for one linear form of the noises. -/
private theorem ae_tendsto_average_blocks_one
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    {wt : S × (Fin K → ℝ) → ℝ} (hwtm : Measurable wt) (hwt : ∀ j, MemLp wt 2 ((ν j).prod γK))
    {Ψ : ℝ × S → ℝ} (hΨm : Measurable Ψ) (hσ : Measurable σ) {C : ℝ} {L : ℝ≥0}
    (hC : ∀ p, |Ψ p| ≤ C) (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) (a R : ℝ) :
    ∀ᵐ ω ∂𝐏, ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 R) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
            wt (ω (blockIndex (b n) i)) *
              Ψ (a * σ (ω (blockIndex (b n) i)).1 +
                ∑ k, r n k * (ω (blockIndex (b n) i)).2 k, (ω (blockIndex (b n) i)).1)) -
          ∫ y, wt y * Ψ (a * σ y.1 + ∑ k, r n k * y.2 k, y.1) ∂(ν̄).prod γK)
        atTop (𝓝 0) := by
  have h := ae_tendsto_average_blocks (ν := ν) (A := Unit) hcard hc hwtm hwt
    (Ψ := fun p => Ψ (p.1 (), p.2)) (hΨm.comp (by fun_prop)) hσ (C := C) (L := L) (fun p => hC _)
    (fun v => LipschitzWith.of_dist_le_mul fun t t' => ((hL v).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist t t' ()) L.coe_nonneg)) (fun _ => a) R
  filter_upwards [h] with ω hω r hr
  refine hω (fun n _ => r n) fun n => ?_
  rw [mem_closedBall_zero_iff, pi_norm_const]
  exact mem_closedBall_zero_iff.1 (hr n)

/-! ### The iteration read through the side information -/

/-- The signal built from the side information of the coordinates. -/
private def sideSignal {m : Type*} (σ : S → ℝ) (y : m → S) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i => σ (y i)

/-- The orthonormalised history of the iteration with side information `y` and answers `w`. -/
private def sideQuery {m : Type*} [Fintype m] (lam : ℝ) (g g' : ℕ → S → ℝ → ℝ) (σ : S → ℝ)
    (y : m → S) (w : Fin K → EuclideanSpace ℝ m) (l : ℕ) : EuclideanSpace ℝ m :=
  ampQuery lam (fun k i => g k (y i)) (fun k i => g' k (y i)) (sideSignal σ y) (zeroExt w) l

/-- The answers `w` are the ones built from the Gaussian vectors `z`. -/
private def IsSideRecursion {m : Type*} [Fintype m] (lam : ℝ) (g g' : ℕ → S → ℝ → ℝ)
    (σ : S → ℝ) (y : m → S) (z w : Fin K → EuclideanSpace ℝ m) : Prop :=
  ∀ k : Fin K, sideQuery lam g g' σ y w k ≠ 0 → w k = z k -
    ∑ l ∈ range k, ⟪sideQuery lam g g' σ y w l, z k⟫ • sideQuery lam g g' σ y w l +
    (√2 - 1) • ⟪sideQuery lam g g' σ y w k, z k⟫ • sideQuery lam g g' σ y w k +
    ∑ l ∈ range k, ⟪zeroExt w l, sideQuery lam g g' σ y w k⟫ • sideQuery lam g g' σ y w l

/-- The side information and noises read by the coordinates from the coupled sample. -/
private def ampSample {m : Type*} [Fintype m] (b : m → J) (ω : J × ℕ → S × (Fin K → ℝ)) :
    (m → S) × (Fin K → EuclideanSpace ℝ m) :=
  (fun i => (ω (blockIndex b i)).1, fun j => WithLp.toLp 2 fun i => (ω (blockIndex b i)).2 j)

omit [Fintype J] in
/-- The samples read by the coordinates of size `n` are independent side information and standard
Gaussian noise vectors. -/
private theorem measurePreserving_ampSample (n : ℕ) :
    MeasurePreserving (ampSample (K := K) (S := S) (b n)) 𝐏
      ((Measure.pi fun i => ν (b n i)).prod
        (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ (ι n)))) := by
  have h1 : MeasurePreserving
      (fun (ω : J × ℕ → S × (Fin K → ℝ)) (i : ι n) => ω (blockIndex (b n) i)) 𝐏
      (Measure.pi fun i => (ν (b n i)).prod γK) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun p : J × ℕ => (ν p.1).prod γK)
      (blockIndex_injective (b n)), Measure.infinitePi_eq_pi]
    simp only [blockIndex_fst]
  have h2 := measurePreserving_arrowProdEquivProdArrow S (Fin K → ℝ) (ι n) (fun i => ν (b n i))
    fun _ => γK
  have h3 := (MeasurePreserving.id (Measure.pi fun i => ν (b n i))).prod
    (measurePreserving_pi_pi_swap fun (_ : ι n) (_ : Fin K) => gaussianReal 0 1)
  have h4 : MeasurePreserving
      (fun (g : Fin K → ι n → ℝ) j => (WithLp.toLp 2 (g j) : EuclideanSpace ℝ (ι n)))
      (Measure.pi fun _ : Fin K => Measure.pi fun _ : ι n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ (ι n))) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact ((MeasurePreserving.id _).prod h4).comp (h3.comp (h2.comp h1))

omit [Fintype J] [DecidableEq J] in
private theorem measurable_sideSignal {m : Type*} [Finite m] (hσ : Measurable σ) :
    Measurable fun y : m → S => sideSignal σ y :=
  (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)

omit [Fintype J] [DecidableEq J] in
private theorem measurable_sideQuery {m P : Type*} [Fintype m] [MeasurableSpace P] {lam : ℝ}
    {g g' : ℕ → S → ℝ → ℝ} (hσ : Measurable σ)
    (hg : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1)
    (hg' : ∀ k, Measurable fun p : ℝ × S => g' k p.2 p.1) {y : P → m → S} (hy : Measurable y)
    {w : P → Fin K → EuclideanSpace ℝ m} (hw : Measurable w) (l : ℕ) :
    Measurable fun p => sideQuery lam g g' σ (y p) (w p) l := by
  have h (g : ℕ → S → ℝ → ℝ) (hg : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1) (k : ℕ)
      (i : m) : Measurable fun q : P × ℝ => g k (y q.1 i) q.2 :=
    (hg k).comp (by fun_prop : Measurable fun q : P × ℝ => (q.2, y q.1 i))
  exact measurable_ampQuery (lam := lam) (P := P) (F := fun p k i => g k (y p i))
    (F' := fun p k i => g' k (y p i)) (x := fun p => sideSignal σ (y p)) (w := w)
    (h g hg) (h g' hg') ((measurable_sideSignal hσ).comp hy) hw l

/-! ### Typical realisations -/

omit [Fintype J] in
/-- The queries of the iteration have overlaps with the noises tending to zero. -/
private theorem ae_tendsto_overlap (hσ : Measurable σ)
    (hg : ∀ n k, Measurable fun p : ℝ × S => g n k p.2 p.1)
    (hg' : ∀ n k, Measurable fun p : ℝ × S => g' n k p.2 p.1)
    (hN : Summable fun n => ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹)
    {Z : ∀ n, (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)) → Fin K → EuclideanSpace ℝ (ι n)}
    (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n y z, IsSideRecursion (lamSeq n) (g n) (g' n) σ y z (Z n (y, z)))
    (j : Fin K) {l : ℕ} (hl : l ≤ (j : ℕ)) :
    ∀ᵐ ω ∂𝐏, Tendsto (fun n => ⟪sideQuery (lamSeq n) (g n) (g' n) σ (ampSample (b n) ω).1
      (Z n (ampSample (b n) ω)) l, (ampSample (b n) ω).2 j⟫ / √(Fintype.card (ι n)))
      atTop (𝓝 0) := by
  set F := fun (n : ℕ) (p : (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n))) =>
    sideQuery (lamSeq n) (g n) (g' n) σ p.1 (Z n p) l with hF
  have hFm (n) : Measurable (F n) :=
    measurable_sideQuery hσ (hg n) (hg' n) measurable_fst (hZm n) l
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
    rw [h1, h2, Function.update_of_ne (Fin.ne_of_val_ne hi.ne)]
  change ∀ᵐ ω ∂𝐏, Tendsto (fun n => X n (ampSample (b n) ω)) atTop (𝓝 0)
  refine ae_tendsto_zero_of_lintegral_pow_four_le (C := 3) (fun n => ?_) hN fun n => ?_
  · exact (hXm n).comp (measurePreserving_ampSample (ν := ν) (b := b) n).measurable
  have hm : Measurable fun p => ENNReal.ofReal (X n p ^ 4) :=
    ((hXm n).pow_const 4).ennreal_ofReal
  refine ((measurePreserving_ampSample (ν := ν) (b := b) n).lintegral_comp hm).trans_le ?_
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
  simp only [hF, sideQuery, ampQuery_def]
  exact norm_gramSchmidtNormed_le _

/-- The empirical averages needed in the induction converge uniformly. -/
private theorem ae_average (hσ : Measurable σ) (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hf'm : ∀ k, Measurable fun p : ℝ × S => f' k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    ∀ᵐ ω ∂𝐏, ∀ k ≤ K, ∀ (wt : S × (Fin K → ℝ) → ℝ) (Ψ : ℝ × S → ℝ),
      (wt = (fun _ => 1) ∨ wt = (fun y => σ y.1) ∨ ∃ j, wt = fun y => y.2 j) →
      (Ψ = (fun p => f k p.2 p.1) ∨ Ψ = (fun p => f k p.2 p.1 ^ 2) ∨ Ψ = fun p => f' k p.2 p.1) →
      k < K →
      ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
          wt (ω (blockIndex (b n) i)) * Ψ ((ampStateEvolution (ν̄) σ lam f k).1 *
              σ (ω (blockIndex (b n) i)).1 + ∑ j, r n j * (ω (blockIndex (b n) i)).2 j,
            (ω (blockIndex (b n) i)).1)) -
        ∫ y, wt y * Ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ y.1 + ∑ j, r n j * y.2 j, y.1)
          ∂(ν̄).prod γK) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun k => eventually_imp_distrib_left.2 fun _ => ?_
  have hS : ({fun _ => 1, fun y => σ y.1} ∪ Set.range fun (j : Fin K) (y : S × (Fin K → ℝ)) =>
      y.2 j).Countable := ((Set.toFinite _).union (Set.finite_range _)).countable
  have hT : ({fun p => f k p.2 p.1, fun p => f k p.2 p.1 ^ 2, fun p => f' k p.2 p.1} :
      Set (ℝ × S → ℝ)).Countable := (Set.toFinite _).countable
  have h := (ae_ball_iff hS).2 fun wt hwt => (ae_ball_iff hT).2 fun Ψ hΨ =>
    show ∀ᵐ ω ∂𝐏, ∀ r : ℕ → Fin K → ℝ,
        (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
        Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
            wt (ω (blockIndex (b n) i)) * Ψ ((ampStateEvolution (ν̄) σ lam f k).1 *
                σ (ω (blockIndex (b n) i)).1 + ∑ j, r n j * (ω (blockIndex (b n) i)).2 j,
              (ω (blockIndex (b n) i)).1)) -
          ∫ y, wt y * Ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ y.1 +
              ∑ j, r n j * y.2 j, y.1) ∂(ν̄).prod γK) atTop (𝓝 0) by
      have hwt' : Measurable wt ∧ ∀ j, MemLp wt 2 ((ν j).prod γK) := by
        rcases hwt with (rfl | rfl) | ⟨i, rfl⟩
        · exact ⟨measurable_const, fun _ => memLp_const 1⟩
        · refine ⟨hσ.comp measurable_fst, fun j => MemLp.of_bound
            (hσ.comp measurable_fst).aestronglyMeasurable R ?_⟩
          exact Measure.quasiMeasurePreserving_fst.ae (hR j)
        · exact ⟨by fun_prop, fun _ => memLp_snd_apply_prod_pi_gaussianReal i⟩
      have hlip (s : S) := lipschitzWith_denoiser (f := fun k => f k s) (f' := fun k => f' k s)
        (fun k => hB k s) (fun k => hf k s) (fun k => hL k s) k
      rcases hΨ with rfl | rfl | rfl
      · exact ae_tendsto_average_blocks_one hcard hc hwt'.1 hwt'.2 (hfm k) hσ (C := B k)
          (L := L k) (fun p => hB k _ _) (fun s => (hlip s).1) _ _
      · refine ae_tendsto_average_blocks_one hcard hc hwt'.1 hwt'.2 ((hfm k).pow_const 2) hσ
          (C := (B k : ℝ) ^ 2) (L := 2 * B k * L k) (fun p => ?_) (fun s => (hlip s).2) _ _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB k _ _) 2
      · exact ae_tendsto_average_blocks_one hcard hc hwt'.1 hwt'.2 (hf'm k) hσ (C := L k)
          (L := M k) (fun p => hL k _ _) (fun s => hM k s) _ _
  filter_upwards [h] with ω hω wt Ψ hwt hΨ _ r hr
  refine hω wt ?_ Ψ ?_ r hr
  · rcases hwt with rfl | rfl | ⟨j, rfl⟩
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr ⟨j, rfl⟩]
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hΨ

/-- The mixture of the block laws is a probability measure. -/
private theorem isProbabilityMeasure_mixture [Nonempty J]
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j))) : IsProbabilityMeasure (ν̄) := by
  have hsum (n : ℕ) : ∑ j, Fintype.card {i // b n i = j} = Fintype.card (ι n) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (b n))
  have h1 : (∑ j, (c j : ℝ)) = 1 := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    refine tendsto_nhds_unique (tendsto_finsetSum univ fun j _ => hc j)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [(hcard j₀).eventually_gt_atTop 0] with n hn
    have hN : 0 < Fintype.card (ι n) := hn.trans_le (Fintype.card_subtype_le _)
    rw [← sum_div, ← Nat.cast_sum, hsum, div_self (Nat.cast_ne_zero.2 hN.ne')]
  have h2 : ∑ j, c j = 1 := NNReal.coe_injective (by push_cast; exact h1)
  refine ⟨?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.ofNNReal_finsetSum, h2, ENNReal.coe_one]

/-- The hypotheses on the parameters of approximate message passing with side information: the
signal strengths and the denoisers of size `n` converge to `lam`, `f` and `f'`. -/
structure IsAmpParameters (lam : ℝ) (lamSeq : ℕ → ℝ) (f f' : ℕ → S → ℝ → ℝ)
    (g g' : ℕ → ℕ → S → ℝ → ℝ) (B L M : ℕ → ℝ≥0) : Prop where
  lam_tendsto : Tendsto lamSeq atTop (𝓝 lam)
  denoiser_tendsto : ∀ k, TendstoUniformly (fun n (p : ℝ × S) => g n k p.2 p.1)
    (fun p => f k p.2 p.1) atTop
  denoiser'_tendsto : ∀ k, TendstoUniformly (fun n (p : ℝ × S) => g' n k p.2 p.1)
    (fun p => f' k p.2 p.1) atTop
  measurable : ∀ n k, Measurable fun p : ℝ × S => g n k p.2 p.1
  abs_le : ∀ n k s x, |g n k s x| ≤ B k
  hasDerivAt : ∀ n k s x, HasDerivAt (g n k s) (g' n k s x) x
  abs_deriv_le : ∀ n k s x, |g' n k s x| ≤ L k
  lipschitzWith_deriv : ∀ n k s, LipschitzWith (M k) (g' n k s)

omit [Fintype J] [DecidableEq J] in
/-- Parameters that do not depend on the size. -/
theorem IsAmpParameters.const {lam : ℝ} {f f' : ℕ → S → ℝ → ℝ} {B L M : ℕ → ℝ≥0}
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1) (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x) (hL : ∀ k s x, |f' k s x| ≤ L k)
    (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    IsAmpParameters lam (fun _ => lam) f f' (fun _ => f) (fun _ => f') B L M where
  lam_tendsto := tendsto_const_nhds
  denoiser_tendsto _ := Metric.tendstoUniformly_iff.2 fun ε hε =>
    Eventually.of_forall fun _ _ => by rwa [dist_self]
  denoiser'_tendsto _ := Metric.tendstoUniformly_iff.2 fun ε hε =>
    Eventually.of_forall fun _ _ => by rwa [dist_self]
  measurable _ := hfm
  abs_le _ := hB
  hasDerivAt _ := hf
  abs_deriv_le _ := hL
  lipschitzWith_deriv _ := hM

omit [Fintype J] [DecidableEq J] in
/-- Denoisers multiplied by a convergent sequence of factors. -/
theorem IsAmpParameters.of_mul {lam a : ℝ} {lamSeq aSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ}
    {B L M : ℕ → ℝ≥0} (hlam : Tendsto lamSeq atTop (𝓝 lam)) (ha : Tendsto aSeq atTop (𝓝 a))
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1) (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x) (hL : ∀ k s x, |f' k s x| ≤ L k)
    (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    ∃ B' L' M' : ℕ → ℝ≥0, IsAmpParameters lam lamSeq (fun k s x => a * f k s x)
      (fun k s x => a * f' k s x) (fun n k s x => aSeq n * f k s x)
      (fun n k s x => aSeq n * f' k s x) B' L' M' := by
  obtain ⟨C, hC⟩ := ha.abs.bddAbove_range
  have hC (n : ℕ) : |aSeq n| ≤ C.toNNReal :=
    (hC ⟨n, rfl⟩).trans (Real.le_coe_toNNReal C)
  have hu (d : ℕ → S → ℝ → ℝ) (D : ℕ → ℝ≥0) (hD : ∀ k s x, |d k s x| ≤ D k) (k : ℕ) :
      TendstoUniformly (fun n (p : ℝ × S) => aSeq n * d k p.2 p.1) (fun p => a * d k p.2 p.1)
        atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 ha (ε / (D k + 1)) (by positivity)] with n hn p
    rw [dist_comm, Real.dist_eq, ← sub_mul, abs_mul]
    rw [Real.dist_eq] at hn
    refine (mul_le_mul hn.le (hD k _ _) (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  have hmul (D : ℕ → ℝ≥0) (n k : ℕ) (y : ℝ) (hy : |y| ≤ D k) :
      |aSeq n * y| ≤ (C.toNNReal * D k : ℝ≥0) := by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hC n) hy (abs_nonneg _) (NNReal.coe_nonneg _)
  refine ⟨fun k => C.toNNReal * B k, fun k => C.toNNReal * L k, fun k => C.toNNReal * M k,
    hlam, hu f B hB, hu f' L hL, fun n k => (hfm k).const_mul _,
    fun n k s x => hmul B n k _ (hB k s x), fun n k s x => (hf k s x).const_mul _,
    fun n k s x => hmul L n k _ (hL k s x), fun n k s => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc, ← Real.dist_eq]
  exact mul_le_mul (hC n) ((hM k s).dist_le_mul x y) dist_nonneg (NNReal.coe_nonneg _)

namespace IsAmpParameters

variable {lam : ℝ} {lamSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ} {g g' : ℕ → ℕ → S → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0}

omit [Fintype J] [DecidableEq J] in
theorem measurable_deriv (h : IsAmpParameters lam lamSeq f f' g g' B L M) (n k : ℕ) :
    Measurable fun p : ℝ × S => g' n k p.2 p.1 :=
  (measurable_uncurry_of_hasDerivAt (G := g n k) (G' := g' n k)
    ((h.measurable n k).comp measurable_swap) (h.hasDerivAt n k)).comp measurable_swap

omit [Fintype J] [DecidableEq J] in
private theorem tendsto_denoiser (h : IsAmpParameters lam lamSeq f f' g g' B L M) (k : ℕ)
    (s : S) (x : ℝ) : Tendsto (fun n => g n k s x) atTop (𝓝 (f k s x)) :=
  (h.denoiser_tendsto k).tendsto_at (x, s)

omit [Fintype J] [DecidableEq J] in
private theorem tendsto_deriv (h : IsAmpParameters lam lamSeq f f' g g' B L M) (k : ℕ)
    (s : S) (x : ℝ) : Tendsto (fun n => g' n k s x) atTop (𝓝 (f' k s x)) :=
  (h.denoiser'_tendsto k).tendsto_at (x, s)

omit [Fintype J] [DecidableEq J] in
/-- The parameters along a subsequence of the sizes. -/
theorem comp (h : IsAmpParameters lam lamSeq f f' g g' B L M) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : IsAmpParameters lam (fun n => lamSeq (χ n)) f f'
      (fun n => g (χ n)) (fun n => g' (χ n)) B L M where
  lam_tendsto := h.lam_tendsto.comp hχ
  denoiser_tendsto k := Metric.tendstoUniformly_iff.2 fun ε hε =>
    hχ.eventually (Metric.tendstoUniformly_iff.1 (h.denoiser_tendsto k) ε hε)
  denoiser'_tendsto k := Metric.tendstoUniformly_iff.2 fun ε hε =>
    hχ.eventually (Metric.tendstoUniformly_iff.1 (h.denoiser'_tendsto k) ε hε)
  measurable n := h.measurable (χ n)
  abs_le n := h.abs_le (χ n)
  hasDerivAt n := h.hasDerivAt (χ n)
  abs_deriv_le n := h.abs_deriv_le (χ n)
  lipschitzWith_deriv n := h.lipschitzWith_deriv (χ n)

omit [Fintype J] [DecidableEq J] in
/-- The limit parameters inherit the properties of the parameters. -/
theorem limit (h : IsAmpParameters lam lamSeq f f' g g' B L M) :
    IsAmpParameters lam (fun _ => lam) f f' (fun _ => f) (fun _ => f') B L M := by
  refine IsAmpParameters.const (fun k => ?_) (fun k s x => ?_) (fun k s x => ?_)
    (fun k s x => ?_) fun k s => ?_
  · exact measurable_of_tendsto_metrizable (fun n => h.measurable n k)
      (tendsto_pi_nhds.2 fun p => h.tendsto_denoiser k p.2 p.1)
  · exact le_of_tendsto' (h.tendsto_denoiser k s x).abs fun n => h.abs_le n k s x
  · have hu : TendstoUniformly (fun n => g' n k s) (f' k s) atTop :=
      (h.denoiser'_tendsto k).comp fun x => (x, s)
    exact hasDerivAt_of_tendstoUniformly hu
      (Eventually.of_forall fun n y => h.hasDerivAt n k s y)
      (fun y => h.tendsto_denoiser k s y) x
  · exact le_of_tendsto' (h.tendsto_deriv k s x).abs fun n => h.abs_deriv_le n k s x
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact le_of_tendsto' ((h.tendsto_deriv k s x).dist (h.tendsto_deriv k s y)) fun n =>
      (h.lipschitzWith_deriv n k s).dist_le_mul x y

end IsAmpParameters

/-- The uniform law of large numbers for the products of two denoisers. -/
private theorem ae_tendsto_pair (hσ : Measurable σ)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) :
    ∀ᵐ ω ∂𝐏, ∀ s < K, ∀ t < K, ∀ r : ℕ → Fin 2 → Fin K → ℝ,
      (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, 1 *
          (f s (ω (blockIndex (b n) i)).1 ((ampStateEvolution (ν̄) σ lam f (![s, t] 0)).1 *
              σ (ω (blockIndex (b n) i)).1 + ∑ j, r n 0 j * (ω (blockIndex (b n) i)).2 j) *
            f t (ω (blockIndex (b n) i)).1 ((ampStateEvolution (ν̄) σ lam f (![s, t] 1)).1 *
              σ (ω (blockIndex (b n) i)).1 + ∑ j, r n 1 j * (ω (blockIndex (b n) i)).2 j))) -
        ∫ y, 1 * (f s y.1 ((ampStateEvolution (ν̄) σ lam f (![s, t] 0)).1 * σ y.1 +
              ∑ j, r n 0 j * y.2 j) *
            f t y.1 ((ampStateEvolution (ν̄) σ lam f (![s, t] 1)).1 * σ y.1 +
              ∑ j, r n 1 j * y.2 j)) ∂(ν̄).prod γK) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun s => eventually_imp_distrib_left.2 fun _ =>
    ae_all_iff.2 fun t => eventually_imp_distrib_left.2 fun _ => ?_
  have hlip (k : ℕ) (s : S) := lipschitzWith_denoiser_mul (f := fun k => f k s)
    (f' := fun k => f' k s) (fun k => hB k s) (fun k => hf k s) (fun k => hL k s)
  exact ae_tendsto_average_blocks (ν := ν) (A := Fin 2) hcard hc (wt := fun _ => 1)
    measurable_const (fun _ => memLp_const 1)
    (Ψ := fun p => f s p.2 (p.1 0) * f t p.2 (p.1 1))
    (((hfm s).comp (by fun_prop : Measurable fun p : (Fin 2 → ℝ) × S => (p.1 0, p.2))).mul
      ((hfm t).comp (by fun_prop : Measurable fun p : (Fin 2 → ℝ) × S => (p.1 1, p.2))))
    hσ (C := B s * B t)
    (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hB s _ _) (hB t _ _) (abs_nonneg _) (B s).coe_nonneg)
    (fun v => hlip 0 v s t) (fun a => (ampStateEvolution (ν̄) σ lam f (![s, t] a)).1) _

/-- Almost surely, the average of a test function of the simulated iteration at several times
converges to its joint state evolution value. -/
private theorem ae_tendsto_joint_average [Nonempty J] {A : Type*} [Fintype A] [DecidableEq A]
    (τ : A → ℕ) (hτ : ∀ a, τ a ≤ K) (hσ : Measurable σ) (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hN : Summable fun n => ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹)
    (hp : IsAmpParameters lam lamSeq f f' g g' B L M)
    {Z : ∀ n, (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)) → Fin K → EuclideanSpace ℝ (ι n)}
    (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n y z, IsSideRecursion (lamSeq n) (g n) (g' n) σ y z (Z n (y, z)))
    {ψ : (A → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) :
    ∀ᵐ ω ∂𝐏, Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n,
        ψ (fun a => ampField (lamSeq n) (fun k i => g n k ((ampSample (b n) ω).1 i))
            (fun k i => g' n k ((ampSample (b n) ω).1 i))
            (answerAction (zeroExt (Z n (ampSample (b n) ω))))
            (sideSignal σ (ampSample (b n) ω).1) (τ a) i, (ampSample (K := K) (b n) ω).1 i))
      atTop (𝓝 (∫ q, ψ (fun a => (ampStateEvolution (ν̄) σ lam f (τ a)).1 * σ q.1 + q.2 a, q.1)
        ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' =>
          ampCovariance (ν̄) σ lam f (τ a) (τ a'))))) := by
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hl := hp.limit
  have hfm (k) : Measurable fun p : ℝ × S => f k p.2 p.1 := hl.measurable 0 k
  have hf'm (k) : Measurable fun p : ℝ × S => f' k p.2 p.1 := hl.measurable_deriv 0 k
  have hB : ∀ k s x, |f k s x| ≤ B k := hl.abs_le 0
  have hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x := hl.hasDerivAt 0
  have hL : ∀ k s x, |f' k s x| ≤ L k := hl.abs_deriv_le 0
  have hM : ∀ k s, LipschitzWith (M k) (f' k s) := hl.lipschitzWith_deriv 0
  have hR' : ∀ᵐ s ∂ν̄, |σ s| ≤ R := by
    rw [ae_iff, FunLike.coe_sum, Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    rw [_root_.smul_apply, ae_iff.1 (hR j), smul_zero]
  have hov : ∀ᵐ ω ∂𝐏, ∀ j : Fin K, ∀ l ≤ (j : ℕ), Tendsto (fun n =>
      ⟪sideQuery (lamSeq n) (g n) (g' n) σ (ampSample (b n) ω).1 (Z n (ampSample (b n) ω)) l,
        (ampSample (b n) ω).2 j⟫ / √(Fintype.card (ι n))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => eventually_imp_distrib_left.2 fun hl => ?_
    exact ae_tendsto_overlap hσ hp.measurable hp.measurable_deriv hN hZm hZ j hl
  have hpair := ae_tendsto_pair (K := K) (ν := ν) (lam := lam) hσ hcard hc hfm hB hf hL
  filter_upwards [ae_abs_signal_le (K := K) hR, ae_noise_sq_le (K := K) (ν := ν) hcard, hov,
    ae_average (K := K) (lam := lam) hσ hR hcard hc hfm hf'm hB hf hL hM, hpair,
    ae_tendsto_average_blocks (K := K) (ν := ν) hcard hc (wt := fun _ => 1) measurable_const
      (fun _ => memLp_const 1) hψm hσ hψC hψL
      (fun a => (ampStateEvolution (ν̄) σ lam f (τ a)).1) (∑ i ∈ range K, (B i : ℝ))]
    with ω h1 h2 h3 h4 h5 h6
  set P : AmpPath S ι K := ⟨σ, lamSeq, g, g', fun n i => ω (blockIndex (b n) i),
    fun n => zeroExt (Z n (ampSample (b n) ω))⟩ with hP
  have ht : IsAmpTypical (ν̄) lam R f f' B P := by
    refine ⟨fun n i => h1 _, ?_, h2, h3, fun n j h0 => ?_, hp.lam_tendsto, hp.denoiser_tendsto,
      hp.denoiser'_tendsto, hp.abs_le, h4⟩
    · obtain ⟨j₀⟩ := ‹Nonempty J›
      exact tendsto_atTop_mono (fun n => Fintype.card_subtype_le _) (hcard j₀)
    · have hz : P.w n j = Z n (ampSample (b n) ω) j := zeroExt_apply (Z n (ampSample (b n) ω)) j
      rw [hz]
      exact hZ n (ampSample (b n) ω).1 (ampSample (b n) ω).2 j h0
  have hcl := isAmpClose_of_isAmpTypical ht hσ hR' hfm hf'm hB hf hL hM
  refine tendsto_joint_average (P := P) τ hτ hσ hp.abs_le (fun a => hcl _ (hτ a)) ?_ hψm hψC
    hψL h6
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun a' => ?_
  exact tendsto_ampCoeff_dotProduct ht hσ hfm hB hf hL hcl h5 _ _ (hτ a) (hτ a')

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
private theorem prod_stdGaussian_ampField_eq {ι P : Type*} [Fintype ι] [MeasurableSpace P]
    {lam : ℝ} {F F' : P → ℕ → ι → ℝ → ℝ}
    (hF : ∀ k i, Measurable fun q : P × ℝ => F q.1 k i q.2)
    (hF' : ∀ k i, Measurable fun q : P × ℝ => F' q.1 k i q.2) {k : ℕ} (ρ : Measure P)
    {x : P → EuclideanSpace ℝ ι} (hx : Measurable x)
    {Z : P × (Fin k → EuclideanSpace ℝ ι) → Fin k → EuclideanSpace ℝ ι} (hZm : Measurable Z)
    (hmap : ∀ p, (stdGaussian (EuclideanSpace ℝ (ι × ι))).map
          (fun G (j : Fin (k + 1)) => ampField lam (F p) (F' p) (goeAction G) (x p) j) =
      (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ ι)).map
        fun z (j : Fin (k + 1)) =>
          ampField lam (F p) (F' p) (answerAction (zeroExt (Z (p, z)))) (x p) j)
    {T : Set (P × (Fin (k + 1) → EuclideanSpace ℝ ι))} (hT : MeasurableSet T) :
    (ρ.prod (stdGaussian (EuclideanSpace ℝ (ι × ι))))
        {q | (q.1, fun j : Fin (k + 1) =>
          ampField lam (F q.1) (F' q.1) (goeAction q.2) (x q.1) j) ∈ T} =
      (ρ.prod (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ ι)))
        {q | (q.1, fun j : Fin (k + 1) =>
          ampField lam (F q.1) (F' q.1) (answerAction (zeroExt (Z q))) (x q.1) j) ∈ T} := by
  have hgoe : Measurable fun q : P × EuclideanSpace ℝ (ι × ι) =>
      fun j : Fin (k + 1) => ampField lam (F q.1) (F' q.1) (goeAction q.2) (x q.1) j := by
    refine Measurable.of_eval fun j => ?_
    refine measurable_ampField (F := fun q : P × EuclideanSpace ℝ (ι × ι) => F q.1)
      (F' := fun q => F' q.1) (fun k i => (hF k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (fun k i => (hF' k i).comp (measurable_fst.fst.prodMk measurable_snd))
      (hx.comp measurable_fst) (fun w hw i => ?_) j
    simp only [goeAction_apply]
    exact (measurable_goeMul measurable_snd (hw i)).const_smul (√(Fintype.card ι))⁻¹
  have hans : Measurable fun q : P × (Fin k → EuclideanSpace ℝ ι) => fun j : Fin (k + 1) =>
      ampField lam (F q.1) (F' q.1) (answerAction (zeroExt (Z q))) (x q.1) j :=
    Measurable.of_eval fun j => measurable_ampField_answerAction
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
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ} {g g' : ℕ → ℕ → S → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0}

local notation "ν̄" => ∑ j, c j • ν j

/-- Joint state evolution along sizes whose inverse squares are summable. -/
private theorem tendsto_measureReal_ampField_of_summable (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hN : Summable fun n => ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹)
    (hp : IsAmpParameters lam lamSeq f f' g g' B L M) {A : Type*} [Fintype A] [DecidableEq A]
    (τ : A → ℕ) {ψ : (A → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C)
    {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (sideSignal σ p.1) (τ a) i, p.1 i) -
            ∫ q, ψ (fun a => (ampStateEvolution (ν̄) σ lam f (τ a)).1 * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' =>
                ampCovariance (ν̄) σ lam f (τ a) (τ a')))|}) atTop (𝓝 0) := by
  set K := univ.sup τ
  have hτ (a) : τ a ≤ K := le_sup (mem_univ a)
  have hF (g : ℕ → ℕ → S → ℝ → ℝ) (hg : ∀ n k, Measurable fun p : ℝ × S => g n k p.2 p.1)
      (n k : ℕ) (i : ι n) : Measurable fun q : (ι n → S) × ℝ => g n k (q.1 i) q.2 :=
    (hg n k).comp (by fun_prop : Measurable fun q : (ι n → S) × ℝ => (q.2, q.1 i))
  have hx (n : ℕ) := measurable_sideSignal (m := ι n) hσ
  choose Z hZm hZ hmap using fun n => exists_ampField_representation (ι := ι n)
    (lam := lamSeq n) (P := ι n → S) (F := fun y k i => g n k (y i))
    (F' := fun y k i => g' n k (y i)) (hF g hp.measurable n) (hF g' hp.measurable_deriv n)
    (hx n) K
  set E := ∫ q, ψ (fun a => (ampStateEvolution (ν̄) σ lam f (τ a)).1 * σ q.1 + q.2 a, q.1)
    ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' =>
      ampCovariance (ν̄) σ lam f (τ a) (τ a'))) with hE
  set P := Measure.infinitePi fun p : J × ℕ =>
    (ν (Prod.fst p)).prod (Measure.pi fun _ : Fin K => gaussianReal 0 1) with hP
  set Y := fun (n : ℕ) (p : (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n))) =>
    (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
      ampField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
        (answerAction (zeroExt (Z n p))) (sideSignal σ p.1) (τ a) i, p.1 i) with hY
  have hans (n : ℕ) (k : ℕ) := measurable_ampField_answerAction (lam := lamSeq n)
    (P := (ι n → S) × (Fin K → EuclideanSpace ℝ (ι n)))
    (F := fun p k i => g n k (p.1 i)) (F' := fun p k i => g' n k (p.1 i))
    (fun k i => (hF g hp.measurable n k i).comp (measurable_fst.fst.prodMk measurable_snd))
    (fun k i => (hF g' hp.measurable_deriv n k i).comp
      (measurable_fst.fst.prodMk measurable_snd))
    (x := fun p => sideSignal σ p.1) (w := Z n) ((hx n).comp measurable_fst) (hZm n) k
  have hYm (n) : Measurable (Y n) := by
    refine (Finset.measurable_sum _ fun i _ => hψm.comp ?_).const_mul _
    exact (Measurable.of_eval fun a => (PiLp.continuous_apply 2 _ i).measurable.comp
      (hans n (τ a))).prodMk (by fun_prop)
  set X := fun (n : ℕ) (ω : J × ℕ → S × (Fin K → ℝ)) => Y n (ampSample (b n) ω) with hX
  have hXae : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 E) :=
    ae_tendsto_joint_average τ hτ hσ hR hcard hc hN hp hZm hZ hψm hψC hψL
  have hmeas := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae (fun n =>
    ((hYm n).comp
      (measurePreserving_ampSample (ν := ν) (b := b) n).measurable).aestronglyMeasurable)
    hXae) ε hε
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas).congr fun n => ?_
  set T := {q : (ι n → S) × (Fin (K + 1) → EuclideanSpace ℝ (ι n)) |
    ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i, ψ (fun a => q.2 ⟨τ a, Nat.lt_succ_of_le (hτ a)⟩ i, q.1 i) - E|} with hT
  have hTm : MeasurableSet T :=
    measurableSet_ampEvent (ψ := ψ) hψm (fun a => ⟨τ a, Nat.lt_succ_of_le (hτ a)⟩) E ε
  have h1 := prod_stdGaussian_ampField_eq (lam := lamSeq n) (F := fun y k i => g n k (y i))
    (F' := fun y k i => g' n k (y i)) (hF g hp.measurable n) (hF g' hp.measurable_deriv n)
    (Measure.pi fun i => ν (b n i)) (hx n) (hZm n) (hmap n) hTm
  have h2 := (measurePreserving_ampSample (ν := ν) (b := b) (K := K) n).measure_preimage
    (measurableSet_le (f := fun _ => ε) (g := fun p => |Y n p - E|) measurable_const
      (continuous_abs.measurable.comp ((hYm n).sub_const _))).nullMeasurableSet
  exact congrArg ENNReal.toReal (h2.trans h1.symm)

/-- **Joint state evolution** for approximate message passing with the spiked Gaussian matrix and
side information: the empirical average of a test function of the iterates at finitely many times
`τ a` and of the side information converges in probability to its expectation under
`μ_{τ a} σ(s) + Z_a`, where `s` is drawn from the mixture of the block laws and `Z` is a centered
Gaussian vector with the state evolution covariances. -/
theorem tendsto_measureReal_ampField_goeAction_joint (hσ : Measurable σ)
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
              ampField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (τ a) i, p.1 i) -
            ∫ q, ψ (fun a => (ampStateEvolution (ν̄) σ lam f (τ a)).1 * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' =>
                ampCovariance (ν̄) σ lam f (τ a) (τ a')))|}) atTop (𝓝 0) := by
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
  exact ⟨φ, hφ, tendsto_measureReal_ampField_of_summable (ι := fun n => ι (χ (φ n)))
    (b := fun n => b (χ (φ n))) (lamSeq := fun n => lamSeq (χ (φ n)))
    (g := fun n => g (χ (φ n))) (g' := fun n => g' (χ (φ n))) (c := c) hσ hR
    (fun j => (hcard j).comp hsub) (fun j => (hc j).comp hsub) hsum (hp.comp hsub) τ hψm hψC
    hψL hε⟩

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
  have h := tendsto_measureReal_ampField_goeAction_joint (ν := ν) (b := b) (c := c) hσ hR hcard
    hc hp (A := Unit) (fun _ => k) (ψ := fun p => ψ (p.1 (), p.2)) (hψm.comp (by fun_prop))
    (fun p => hψC _) (fun v => LipschitzWith.of_dist_le_mul fun t t' =>
      ((hψL v).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist t t' ()) Lψ.coe_nonneg)) hε
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hfm (k) : Measurable fun p : ℝ × S => f k p.2 p.1 := hp.limit.measurable 0 k
  set τ := (ampStateEvolution (ν̄) σ lam f k).2 with hτ
  have hS : (Matrix.of fun _ _ : Unit => ampCovariance (ν̄) σ lam f k k) =
      Matrix.of fun _ _ : Unit => τ ^ 2 := by
    rw [ampCovariance_self (ν̄) lam hσ fun k => (hfm k).comp measurable_swap]
  have hm : Measurable fun z : ℝ => (WithLp.toLp 2 fun _ : Unit => τ * z) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
  have hmap := Measure.map_prod_map (ν̄) (gaussianReal 0 1) measurable_id hm
  rw [Measure.map_id] at hmap
  have hE : ∫ q, ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ q.1 + q.2 (), q.1)
        ∂(ν̄).prod (multivariateGaussian (0 : EuclideanSpace ℝ Unit)
          (Matrix.of fun _ _ => ampCovariance (ν̄) σ lam f k k)) =
      ∫ q, ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ q.1 + τ * q.2, q.1)
        ∂(ν̄).prod (gaussianReal 0 1) := by
    have hF : Measurable fun q : S × EuclideanSpace ℝ Unit =>
        ψ ((ampStateEvolution (ν̄) σ lam f k).1 * σ q.1 + q.2 (), q.1) :=
      hψm.comp (by fun_prop)
    rw [hS, multivariateGaussian_const_sq, hmap,
      integral_map (measurable_id.prodMap hm).aemeasurable hF.aestronglyMeasurable]
    rfl
  simpa only [hE] using h

end Random

end ProbabilityTheory

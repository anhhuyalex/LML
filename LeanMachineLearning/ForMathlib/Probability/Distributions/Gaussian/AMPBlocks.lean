/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MixtureProd
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPAverages
public import LeanMachineLearning.ForMathlib.Topology.SubseqTendsto
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Laws of large numbers for coordinates split into blocks

The coordinates are split into finitely many blocks. The coordinates of the block `j` carry
independent side information with law `ν j` and independent standard Gaussian noises, and the block
takes a limiting fraction `c j` of the coordinates. All sizes are sampled from one array indexed by
the block and the rank within it, so that the empirical averages converge almost surely to the
expectations under the mixture `∑ j, c j • ν j`.

## Main results

* `ProbabilityTheory.exists_blockIndex`: the positions of the coordinates in the array.
* `ProbabilityTheory.ae_tendsto_average_blocks`: the uniform law of large numbers over the blocks.
* `ProbabilityTheory.measurePreserving_blockSample`: the law of the sample read by the coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-- The coordinates of a finite type split into blocks can be given distinct positions in an array
indexed by the block and the rank within it, and sums over the coordinates are sums over the array.
-/
theorem exists_blockIndex {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] (b : ι → J) :
    ∃ e : ι → J × ℕ, Function.Injective e ∧ (∀ i, (e i).1 = b i) ∧ ∀ h : J × ℕ → ℝ,
      ∑ i, h (e i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b i = j}), h (j, a) := by
  set E : ι ≃ Σ j, Fin (Fintype.card {i // b i = j}) :=
    (Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)
  refine ⟨fun i => ((E i).1, (E i).2), ?_, fun i => rfl, fun h => ?_⟩
  · refine Function.Injective.comp (g := fun p : Σ j, Fin (Fintype.card {i // b i = j}) =>
      (p.1, (p.2 : ℕ))) ?_ E.injective
    rintro ⟨j, a⟩ ⟨j', a'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2
    subst h1
    rw [Fin.ext h2]
  · rw [E.sum_comp fun p => h (p.1, (p.2 : ℕ)), Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun a => h (j, a)) _

section Blocks

variable {K : ℕ} {J S : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0} {e : ∀ n, ι n → J × ℕ}

local notation "γK" => Measure.pi fun _ : Fin K => gaussianReal 0 1

local notation "𝐏" => Measure.infinitePi fun p : J × ℕ => Measure.prod (ν (Prod.fst p)) γK

local notation "ν̄" => ∑ j, c j • ν j

omit [Fintype J] [DecidableEq J] in
/-- The samples of one block are i.i.d. -/
theorem measurePreserving_block (j : J) :
    MeasurePreserving (fun (ω : J × ℕ → S × (Fin K → ℝ)) a => ω (j, a)) 𝐏
      (Measure.infinitePi fun _ : ℕ => (ν j).prod γK) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun p : J × ℕ => (ν p.1).prod γK) (Prod.mk_right_injective j)⟩

omit [Fintype J] [DecidableEq J] in
/-- The signal entries are almost surely bounded. -/
theorem ae_abs_signal_le [Finite J] (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R) :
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

/-- The noise vectors have bounded mean square. -/
theorem ae_noise_sq_le
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hfib : ∀ n (h : J × ℕ → ℝ),
      ∑ i, h (e n i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b n i = j}), h (j, a)) :
    ∀ᵐ ω ∂𝐏, ∀ k : Fin K, ∃ C, ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i : ι n, (ω (e n i)).2 k ^ 2 ≤ C := by
  have h : ∀ᵐ ω ∂𝐏, ∀ j, ∀ k : Fin K, ∃ C, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      (m : ℝ)⁻¹ * ∑ a ∈ range m, (ω (j, a)).2 k ^ 2 ≤ C :=
    ae_all_iff.2 fun j => ae_of_ae_map (measurePreserving_block j).aemeasurable
      ((measurePreserving_block (ν := ν) (K := K) j).map_eq.symm ▸ ae_noise_sq_le_block j)
  filter_upwards [h] with ω hω k
  choose C hC0 hC using fun j => hω j k
  refine ⟨∑ j, C j, ?_⟩
  filter_upwards [eventually_all.2 fun j => (hcard j).eventually (hC j)] with n hn
  rw [hfib n fun p => (ω p).2 k ^ 2, mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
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
theorem ae_tendsto_average_blocks {A : Type*} [Fintype A]
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hfib : ∀ n (h : J × ℕ → ℝ),
      ∑ i, h (e n i) = ∑ j, ∑ a ∈ range (Fintype.card {i // b n i = j}), h (j, a))
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    {wt : S × (Fin K → ℝ) → ℝ} (hwtm : Measurable wt) (hwt : ∀ j, MemLp wt 2 ((ν j).prod γK))
    {Ψ : (A → ℝ) × S → ℝ} (hΨm : Measurable Ψ) (hσ : Measurable σ) {C : ℝ} {L : ℝ≥0}
    (hC : ∀ p, |Ψ p| ≤ C) (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) (cA : A → ℝ) (R : ℝ) :
    ∀ᵐ ω ∂𝐏, ∀ r : ℕ → A → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 R) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
            wt (ω (e n i)) *
              Ψ (fun a => cA a * σ (ω (e n i)).1 +
                ∑ k, r n a k * (ω (e n i)).2 k, (ω (e n i)).1)) -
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
    hfib n fun p => F (r n) (ω p), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hd : (Fintype.card {i // b n i = j} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn j).ne'
  simp only [NNReal.smul_def, smul_eq_mul, hI]
  field_simp
  ring

/-- The mixture of the block laws is a probability measure. -/
theorem isProbabilityMeasure_mixture [Nonempty J]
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

omit [Fintype J] [DecidableEq J] in
/-- The side information and noises read by coordinates from the coupled sample, at distinct
positions, are independent side information and standard Gaussian noise vectors. -/
theorem measurePreserving_blockSample {m : Type*} [Fintype m] (e : m → J × ℕ)
    (he : Function.Injective e) (b : m → J) (heb : ∀ i, (e i).1 = b i) :
    MeasurePreserving (fun ω : J × ℕ → S × (Fin K → ℝ) => (fun i => (ω (e i)).1,
        fun j => (WithLp.toLp 2 fun i => (ω (e i)).2 j : EuclideanSpace ℝ m))) 𝐏
      ((Measure.pi fun i => ν (b i)).prod
        (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ m))) := by
  have h1 : MeasurePreserving (fun (ω : J × ℕ → S × (Fin K → ℝ)) i => ω (e i)) 𝐏
      (Measure.pi fun i => (ν (b i)).prod γK) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun p : J × ℕ => (ν p.1).prod γK) he,
      Measure.infinitePi_eq_pi]
    simp only [heb]
  have h2 := measurePreserving_arrowProdEquivProdArrow S (Fin K → ℝ) m (fun i => ν (b i))
    fun _ => γK
  have h3 := (MeasurePreserving.id (Measure.pi fun i => ν (b i))).prod
    (measurePreserving_pi_pi_swap fun (_ : m) (_ : Fin K) => gaussianReal 0 1)
  have h4 : MeasurePreserving
      (fun (g : Fin K → m → ℝ) j => (WithLp.toLp 2 (g j) : EuclideanSpace ℝ m))
      (Measure.pi fun _ : Fin K => Measure.pi fun _ : m => gaussianReal 0 1)
      (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ m)) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact ((MeasurePreserving.id _).prod h4).comp (h3.comp (h2.comp h1))

end Blocks

end ProbabilityTheory

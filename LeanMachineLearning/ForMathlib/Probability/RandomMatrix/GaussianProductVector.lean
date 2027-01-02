/-
Copyright (c) 2027 Anh H. Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh H. Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# The end-to-end weights of a deep linear network with Gaussian layers

For independent standard Gaussian layers `X ℓ` of widths `n ℓ` and a standard Gaussian readout `w`,
the end-to-end weight vector `(matrixProduct n L X)ᵀ *ᵥ w` has the law of `√R • g`, where `g` is a
standard Gaussian vector and `R` is a product of `L` independent averages `χ² (n ℓ) / n ℓ`.

## Main results

* `ProbabilityTheory.map_inv_sqrt_smul_transpose_mulVec_gaussian`: one layer.
* `ProbabilityTheory.map_transpose_matrixProduct_mulVec`: any depth.

The one-layer statement is the classical scale mixture identity; neither statement is taken from a
particular source.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Matrix ENNReal NNReal

namespace ProbabilityTheory

/-- The law of the squared norm of a standard Gaussian vector divided by its dimension. -/
private lemma map_dotProduct_self_div_pi_gaussianReal {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun f => (m : ℝ)⁻¹ * (f ⬝ᵥ f)) =
      gammaMeasure ((m : ℝ) / 2) ((m : ℝ) / 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun f => f ⬝ᵥ f) =
      gammaMeasure ((m : ℝ) / 2) (1 / 2) := by
    have e : (fun f : Fin m → ℝ => f ⬝ᵥ f) = fun f => ∑ i, f i ^ 2 := by
      funext f
      simp [dotProduct, sq]
    rw [e, TauCeti.Probability.map_sum_sq_pi_gaussianReal,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by simpa using hm')]
    simp
  have hq : Measurable fun f : Fin m → ℝ => f ⬝ᵥ f := by
    unfold dotProduct
    fun_prop
  rw [show (fun f : Fin m → ℝ => (m : ℝ)⁻¹ * (f ⬝ᵥ f)) = (((m : ℝ)⁻¹ * ·) ∘ fun f => f ⬝ᵥ f)
    from rfl, ← Measure.map_map (by fun_prop) hq, h2,
    TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.2 hm')]
  congr 1
  field_simp

/-- **One layer.** For an `m × k` matrix with i.i.d. standard Gaussian entries and an independent
standard Gaussian `w`, the vector `Xᵀ w / √m` has the law of `√χ • g` with `χ` a gamma variable of
shape and rate `m / 2` and `g` an independent standard Gaussian vector. -/
theorem map_inv_sqrt_smul_transpose_mulVec_gaussian {m k : ℕ} (hm : 0 < m) :
    ((Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m => gaussianReal 0 1)).map
        (fun p => (√(m : ℝ))⁻¹ • (Matrix.of p.1)ᵀ *ᵥ p.2) =
      ((gammaMeasure ((m : ℝ) / 2) ((m : ℝ) / 2)).prod
        (Measure.pi fun _ : Fin k => gaussianReal 0 1)).map fun q => √q.1 • q.2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := isProbabilityMeasure_gammaMeasure (half_pos hm') (half_pos hm')
  set N := Measure.pi fun _ : Fin m => gaussianReal 0 1 with hN
  have hswap := (measurePreserving_pi_pi_swap (X := ℝ)
    fun (_ : Fin m) (_ : Fin k) => gaussianReal 0 1).prod (MeasurePreserving.id N)
  have hq : Measurable fun f : Fin m → ℝ => f ⬝ᵥ f := by
    unfold dotProduct
    fun_prop
  have hd : Measurable fun p : (Fin k → Fin m → ℝ) × (Fin m → ℝ) => fun i => p.1 i ⬝ᵥ p.2 := by
    unfold dotProduct
    fun_prop
  have hr : Measurable fun q : ℝ × (Fin k → ℝ) => √q.1 • q.2 := by fun_prop
  have hc : Measurable fun v : Fin k → ℝ => (√(m : ℝ))⁻¹ • v := by fun_prop
  have e : (fun p : (Fin m → Fin k → ℝ) × (Fin m → ℝ) => (√(m : ℝ))⁻¹ • (Matrix.of p.1)ᵀ *ᵥ p.2) =
      ((fun v => (√(m : ℝ))⁻¹ • v) ∘ fun p : (Fin k → Fin m → ℝ) × (Fin m → ℝ) =>
        fun i => p.1 i ⬝ᵥ p.2) ∘ Prod.map (fun W i j => W j i) id := by
    rfl
  rw [e, ← Measure.map_map (hc.comp hd) hswap.measurable, hswap.map_eq,
    ← Measure.map_map hc hd, map_prod_gaussianMatrix_mulVec N, Measure.map_map hc hr,
    ← map_dotProduct_self_div_pi_gaussianReal hm, ← hN]
  have hscale : Measurable fun s : ℝ => (m : ℝ)⁻¹ * s := by fun_prop
  have hqm : (N.map fun f => (m : ℝ)⁻¹ * (f ⬝ᵥ f)) =
      (N.map fun f => f ⬝ᵥ f).map fun s => (m : ℝ)⁻¹ * s := (Measure.map_map hscale hq).symm
  have hprod := Measure.map_prod_map (N.map fun f => f ⬝ᵥ f)
    (Measure.pi fun _ : Fin k => gaussianReal 0 1) hscale measurable_id
  rw [Measure.map_id] at hprod
  rw [hqm, hprod, Measure.map_map hr (hscale.prodMap measurable_id)]
  congr 1
  funext q
  simp [smul_smul, Real.sqrt_mul (inv_nonneg.2 hm'.le), Real.sqrt_inv]

/-- The law of the independent standard Gaussian layers. -/
local notation "Γ[" n ", " L "]" => (Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1)

/-- The law of the layer averages `χ² (n ℓ) / n ℓ`. -/
local notation "G[" n ", " L "]" => (Measure.pi fun ℓ : Fin L =>
  gammaMeasure ((n (Fin.val ℓ + 1) : ℝ) / 2) ((n (Fin.val ℓ + 1) : ℝ) / 2))

/-- The standard Gaussian law on `ℝ ^ d`. -/
local notation "N[" d "]" => (Measure.pi fun _ : Fin d => gaussianReal 0 1)

/-- Splitting off the last layer, which only enters through `Xᵀ w / √m`. -/
private lemma lintegral_matrixProduct_succ (n : ℕ → ℕ) {L : ℕ} (hm : 0 < n (L + 1))
    {h : (Fin (n 0) → ℝ) → ℝ≥0∞} (hh : Measurable h)
    (hY' : Measurable fun p : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin (n (L + 1)) → ℝ) => (matrixProduct n (L + 1) p.1)ᵀ *ᵥ p.2)
    (hΦ : Measurable (Function.uncurry fun (X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ)
      (v : Fin (n L) → ℝ) => h ((matrixProduct n L X)ᵀ *ᵥ v))) :
    ∫⁻ p, h ((matrixProduct n (L + 1) p.1)ᵀ *ᵥ p.2) ∂Γ[n, L + 1].prod N[n (L + 1)] =
      ∫⁻ X, ∫⁻ c, ∫⁻ g, h ((matrixProduct n L X)ᵀ *ᵥ (√c • g)) ∂N[n L]
        ∂gammaMeasure ((n (L + 1) : ℝ) / 2) ((n (L + 1) : ℝ) / 2) ∂Γ[n, L] := by
  have hm' : (0 : ℝ) < n (L + 1) := by exact_mod_cast hm
  set γ := gammaMeasure ((n (L + 1) : ℝ) / 2) ((n (L + 1) : ℝ) / 2) with hγ
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (half_pos hm') (half_pos hm')
  set W := Measure.pi fun _ : Fin (n (L + 1)) => Measure.pi fun _ : Fin (n L) =>
    gaussianReal 0 1 with hW
  set Φ : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) → (Fin (n L) → ℝ) → ℝ≥0∞ :=
    fun X v => h ((matrixProduct n L X)ᵀ *ᵥ v) with hΦdef
  have hlayer := map_inv_sqrt_smul_transpose_mulVec_gaussian (k := n L) hm
  have hv : Measurable fun q : (Fin (n (L + 1)) → Fin (n L) → ℝ) × (Fin (n (L + 1)) → ℝ) =>
      (√(n (L + 1) : ℝ))⁻¹ • (Matrix.of q.1)ᵀ *ᵥ q.2 := by
    refine Measurable.of_eval fun i => ?_
    simp only [Pi.smul_apply, mulVec, dotProduct, transpose_apply, of_apply]
    fun_prop
  have hs : Measurable fun q : ℝ × (Fin (n L) → ℝ) => √q.1 • q.2 := by fun_prop
  have hF : Measurable fun p : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin (n (L + 1)) → ℝ) => h ((matrixProduct n (L + 1) p.1)ᵀ *ᵥ p.2) := hh.comp hY'
  rw [lintegral_prod _ hF.aemeasurable]
  have hsplit := measurePreserving_split_last n L
  set H : (Fin (n (L + 1)) → Fin (n L) → ℝ) × (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) →
      ℝ≥0∞ := fun z => ∫⁻ w, Φ z.2 ((√(n (L + 1) : ℝ))⁻¹ • (Matrix.of z.1)ᵀ *ᵥ w)
        ∂N[n (L + 1)] with hH
  have hHm : Measurable H := by
    refine Measurable.lintegral_prod_right' (f := fun u : ((Fin (n (L + 1)) → Fin (n L) → ℝ) ×
      (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ)) × (Fin (n (L + 1)) → ℝ) =>
        Φ u.1.2 ((√(n (L + 1) : ℝ))⁻¹ • (Matrix.of u.1.1)ᵀ *ᵥ u.2)) ?_
    -- elaborated before it is unified with the goal, which is much cheaper
    have h := hΦ.comp ((measurable_snd.comp measurable_fst).prodMk
      (hv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    exact h
  have h1 : ∫⁻ X, ∫⁻ w, h ((matrixProduct n (L + 1) X)ᵀ *ᵥ w) ∂N[n (L + 1)] ∂Γ[n, L + 1] =
      ∫⁻ z, H z ∂W.prod Γ[n, L] := by
    refine Eq.trans (lintegral_congr fun X => lintegral_congr fun w => ?_)
      (hsplit.lintegral_comp hHm)
    simp only [hΦdef, matrixProduct, transpose_smul, transpose_mul, smul_mulVec, mulVec_smul,
      mulVec_mulVec]
  rw [h1, lintegral_prod_symm _ hHm.aemeasurable]
  refine lintegral_congr fun X => ?_
  have hΦX : Measurable (Φ X) := hΦ.comp (f := fun v => (X, v)) measurable_prodMk_left
  have hl : Measurable fun q : (Fin (n (L + 1)) → Fin (n L) → ℝ) × (Fin (n (L + 1)) → ℝ) =>
      Φ X ((√(n (L + 1) : ℝ))⁻¹ • (Matrix.of q.1)ᵀ *ᵥ q.2) := hΦX.comp hv
  have hr : Measurable fun q : ℝ × (Fin (n L) → ℝ) => Φ X (√q.1 • q.2) := hΦX.comp hs
  have := congrArg (fun μ => ∫⁻ v, Φ X v ∂μ) hlayer
  simp only [lintegral_map hΦX hv, lintegral_map hΦX hs] at this
  rw [lintegral_prod _ hl.aemeasurable, lintegral_prod _ hr.aemeasurable] at this
  exact this

private lemma isProbabilityMeasure_gammaMeasure_layers {n : ℕ → ℕ} {L : ℕ}
    (hn : ∀ ℓ < L, 0 < n (ℓ + 1)) (ℓ : Fin L) :
    IsProbabilityMeasure
      (gammaMeasure ((n (Fin.val ℓ + 1) : ℝ) / 2) ((n (Fin.val ℓ + 1) : ℝ) / 2)) := by
  have : (0 : ℝ) < n (Fin.val ℓ + 1) := by exact_mod_cast hn _ ℓ.isLt
  exact isProbabilityMeasure_gammaMeasure (half_pos this) (half_pos this)

/-- Adding one more independent average multiplies the product. -/
private lemma lintegral_pi_gammaMeasure_succ {n : ℕ → ℕ} {L : ℕ}
    (hn : ∀ ℓ < L + 1, 0 < n (ℓ + 1)) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (∏ ℓ, x ℓ) ∂G[n, L + 1] =
      ∫⁻ c, ∫⁻ x, F (c * ∏ ℓ, x ℓ) ∂G[n, L]
        ∂gammaMeasure ((n (L + 1) : ℝ) / 2) ((n (L + 1) : ℝ) / 2) := by
  have := isProbabilityMeasure_gammaMeasure_layers hn
  have hmp := measurePreserving_piFinSuccAbove (fun ℓ : Fin (L + 1) =>
    gammaMeasure ((n (Fin.val ℓ + 1) : ℝ) / 2) ((n (Fin.val ℓ + 1) : ℝ) / 2)) (Fin.last L)
  have e : (fun x : Fin (L + 1) → ℝ => F (∏ ℓ, x ℓ)) = (fun q : ℝ × (Fin L → ℝ) =>
      F (q.1 * ∏ ℓ, q.2 ℓ)) ∘ MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last L) := by
    funext x
    simp only [Function.comp_apply]
    rw [Fin.prod_univ_succAbove _ (Fin.last L)]
    rfl
  have hG : Measurable fun q : ℝ × (Fin L → ℝ) => F (q.1 * ∏ ℓ, q.2 ℓ) := by fun_prop
  have hgen : (Measure.pi fun j : Fin L => gammaMeasure
      ((n (Fin.val ((Fin.last L).succAbove j) + 1) : ℝ) / 2)
      ((n (Fin.val ((Fin.last L).succAbove j) + 1) : ℝ) / 2)) = G[n, L] := by
    refine congrArg Measure.pi (funext fun j => ?_)
    simp [Fin.succAbove_last]
  rw [e]
  refine (hmp.lintegral_comp hG).trans ?_
  have : SigmaFinite (G[n, L]) := by
    have := fun ℓ => isProbabilityMeasure_gammaMeasure_layers (L := L)
      (fun ℓ h => hn ℓ (h.trans (Nat.lt_succ_self L))) ℓ
    infer_instance
  rw [hgen, lintegral_prod _ hG.aemeasurable]
  rfl

/-- The induction step: the last layer contributes one independent average. -/
private lemma map_transpose_matrixProduct_mulVec_succ (n : ℕ → ℕ) {L : ℕ}
    (hn : ∀ ℓ < L + 1, 0 < n (ℓ + 1))
    (hY' : Measurable fun p : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin (n (L + 1)) → ℝ) => (matrixProduct n (L + 1) p.1)ᵀ *ᵥ p.2)
    (hY : Measurable fun p : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin (n L) → ℝ) => (matrixProduct n L p.1)ᵀ *ᵥ p.2)
    (hR' : Measurable fun q : (Fin (L + 1) → ℝ) × (Fin (n 0) → ℝ) => √(∏ ℓ, q.1 ℓ) • q.2)
    (hR : Measurable fun q : (Fin L → ℝ) × (Fin (n 0) → ℝ) => √(∏ ℓ, q.1 ℓ) • q.2)
    (ih : (Γ[n, L].prod N[n L]).map (fun p => (matrixProduct n L p.1)ᵀ *ᵥ p.2) =
      (G[n, L].prod N[n 0]).map fun q => √(∏ ℓ, q.1 ℓ) • q.2) :
    (Γ[n, L + 1].prod N[n (L + 1)]).map (fun p => (matrixProduct n (L + 1) p.1)ᵀ *ᵥ p.2) =
      (G[n, L + 1].prod N[n 0]).map fun q => √(∏ ℓ, q.1 ℓ) • q.2 := by
  have hm : 0 < n (L + 1) := hn L (Nat.lt_succ_self L)
  have hm' : (0 : ℝ) < n (L + 1) := by exact_mod_cast hm
  set γ := gammaMeasure ((n (L + 1) : ℝ) / 2) ((n (L + 1) : ℝ) / 2) with hγ
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (half_pos hm') (half_pos hm')
  have : IsProbabilityMeasure (G[n, L]) := by
    have := fun ℓ => isProbabilityMeasure_gammaMeasure_layers (L := L)
      (fun ℓ h => hn ℓ (h.trans (Nat.lt_succ_self L))) ℓ
    infer_instance
  have : IsProbabilityMeasure (G[n, L + 1]) := by
    have := isProbabilityMeasure_gammaMeasure_layers hn
    infer_instance
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [lintegral_map hh hY', lintegral_map hh hR']
  -- split off the last layer
  set Φ : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) → (Fin (n L) → ℝ) → ℝ≥0∞ :=
    fun X v => h ((matrixProduct n L X)ᵀ *ᵥ v) with hΦ
  have hΦm : Measurable (Function.uncurry Φ) := hh.comp hY
  have h1 : ∫⁻ p, h ((matrixProduct n (L + 1) p.1)ᵀ *ᵥ p.2) ∂Γ[n, L + 1].prod N[n (L + 1)] =
      ∫⁻ X, ∫⁻ c, ∫⁻ g, Φ X (√c • g) ∂N[n L] ∂γ ∂Γ[n, L] :=
    lintegral_matrixProduct_succ n hm hh hY' hΦm
  have h2 : ∫⁻ X, ∫⁻ c, ∫⁻ g, Φ X (√c • g) ∂N[n L] ∂γ ∂Γ[n, L] =
      ∫⁻ c, ∫⁻ x, ∫⁻ g, h (√(c * ∏ ℓ, x ℓ) • g) ∂N[n 0] ∂G[n, L] ∂γ := by
    have hj : Measurable fun z : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) × ℝ =>
        ∫⁻ g, Φ z.1 (√z.2 • g) ∂N[n L] := by
      refine Measurable.lintegral_prod_right' (f := fun w : ((∀ ℓ : Fin L,
        Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) × ℝ) × (Fin (n L) → ℝ) =>
          Φ w.1.1 (√w.1.2 • w.2)) ?_
      exact hΦm.comp (f := fun w : (_ × ℝ) × (Fin (n L) → ℝ) => (w.1.1, √w.1.2 • w.2))
        (by fun_prop)
    rw [lintegral_lintegral_swap hj.aemeasurable]
    have hpos : ∀ᵐ c ∂γ, 0 < c := TauCeti.Probability.ae_pos_gammaMeasure _ _
    refine lintegral_congr_ae (hpos.mono fun c hc => ?_)
    have hc' : Measurable fun y : Fin (n 0) → ℝ => h (√c • y) := hh.comp (by fun_prop)
    have hih := congrArg (fun μ => ∫⁻ y, h (√c • y) ∂μ) ih
    simp only [lintegral_map hc' hY, lintegral_map hc' hR] at hih
    have hl : Measurable fun p : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
        (Fin (n L) → ℝ) => h (√c • (matrixProduct n L p.1)ᵀ *ᵥ p.2) := hc'.comp hY
    have hr : Measurable fun q : (Fin L → ℝ) × (Fin (n 0) → ℝ) =>
        h (√c • √(∏ ℓ, q.1 ℓ) • q.2) := hc'.comp hR
    rw [lintegral_prod _ hl.aemeasurable, lintegral_prod _ hr.aemeasurable] at hih
    simp only [hΦ, mulVec_smul]
    refine hih.trans (lintegral_congr fun x => lintegral_congr fun g => ?_)
    rw [smul_smul, Real.sqrt_mul hc.le]
  have h3 : ∫⁻ q, h (√(∏ ℓ, q.1 ℓ) • q.2) ∂G[n, L + 1].prod N[n 0] =
      ∫⁻ x, (fun r => ∫⁻ g, h (√r • g) ∂N[n 0]) (∏ ℓ, x ℓ) ∂G[n, L + 1] :=
    lintegral_prod _ (hh.comp hR').aemeasurable
  have hF : Measurable fun r : ℝ => ∫⁻ g, h (√r • g) ∂N[n 0] :=
    Measurable.lintegral_prod_right' (f := fun w : ℝ × (Fin (n 0) → ℝ) => h (√w.1 • w.2))
      (hh.comp (by fun_prop))
  rw [h1, h2, h3, lintegral_pi_gammaMeasure_succ hn hF]

/-- **The end-to-end weights of a deep linear network** with standard Gaussian layers and readout
have the law of `√R • g`, where `R` is the product of independent averages `χ² (n ℓ) / n ℓ` and
`g` is an independent standard Gaussian vector. -/
theorem map_transpose_matrixProduct_mulVec (n : ℕ → ℕ) (L : ℕ) (hn : ∀ ℓ < L, 0 < n (ℓ + 1)) :
    (Γ[n, L].prod N[n L]).map (fun p => (matrixProduct n L p.1)ᵀ *ᵥ p.2) =
      (G[n, L].prod N[n 0]).map fun q => √(∏ ℓ, q.1 ℓ) • q.2 := by
  have hY (L : ℕ) : Measurable fun p : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
      (Fin (n L) → ℝ) => (matrixProduct n L p.1)ᵀ *ᵥ p.2 := by
    refine Measurable.of_eval fun i => ?_
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.measurable_sum _ fun j _ =>
      (((measurable_matrixProduct n L).comp measurable_fst).eval_matrix).mul (by fun_prop)
  have hR (L : ℕ) : Measurable fun q : (Fin L → ℝ) × (Fin (n 0) → ℝ) =>
      √(∏ ℓ, q.1 ℓ) • q.2 := by fun_prop
  induction L with
  | zero =>
    have : IsProbabilityMeasure (Γ[n, 0]) := by infer_instance
    have : IsProbabilityMeasure (G[n, 0]) := by
      have := isProbabilityMeasure_gammaMeasure_layers (n := n) (L := 0) (by simp)
      infer_instance
    have e1 : (fun p : (∀ ℓ : Fin 0, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) × (Fin (n 0) → ℝ) =>
        (matrixProduct n 0 p.1)ᵀ *ᵥ p.2) = Prod.snd := by
      funext p
      simp [matrixProduct]
    have e2 : (fun q : (Fin 0 → ℝ) × (Fin (n 0) → ℝ) => √(∏ ℓ, q.1 ℓ) • q.2) = Prod.snd := by
      funext q
      simp
    rw [e1, e2, measurePreserving_snd.map_eq, measurePreserving_snd.map_eq]
  | succ L ih =>
    exact map_transpose_matrixProduct_mulVec_succ n hn (hY (L + 1)) (hY L) (hR (L + 1)) (hR L)
      (ih fun ℓ h => hn ℓ (h.trans (Nat.lt_succ_self L)))

end ProbabilityTheory

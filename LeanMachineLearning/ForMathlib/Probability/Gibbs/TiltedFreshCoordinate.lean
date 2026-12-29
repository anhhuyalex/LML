/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# A fresh coordinate in a tilted product

Model-free steps behind the second moment of the energy speed in Talagrand's Proposition 5.5.1,
(5.75) and (5.65). Let `z_i ∼ μ`, `ξ_i ∼ ν` be independent, `θ(z_i, ξ_i)` the "fresh" coordinates,
and tilt the product law of `ξ` by `∑_{i ∈ J} γ(θ(z_i, ξ_i))`. Only the coordinates `i ∈ J` are
tilted, each by a bounded energy, so one tilted coordinate has a density at most `exp (2 B)` against
`ν`.

* `MeasureTheory.integral_pi_tilted_comp_eval_le_exp_mul`: one coordinate of the tilted product law
  is at most `exp (2 B)` times its untilted average;
* `MeasureTheory.integral_integral_prod_pi_tilted_comp_le`: the same after averaging over `z`; the
  result is expressed with the law `θ_*(μ ⊗ ν)` of the fresh coordinate (for a Gaussian-stable `θ`
  this is again the base law), the extra variable `a` of the observable carrying an independent
  law `τ`;
* `MeasureTheory.integral_integral_integral_kernel_comm`: Fubini for a bounded observable, an
  environment average of a kernel and a fixed law; `integral_integral_integral_tilted_comm` is the
  case of tilted laws;
* `MeasureTheory.integral_integral_integral_prod_pi_tilted_comp_le`: the combination, with the
  environment `ω` of the energy `E ω` of the variable `a` (spins), and a bound given for each value
  `y` of the fresh coordinate.
-/

@[expose] public section

open MeasureTheory
open scoped ProbabilityTheory

namespace MeasureTheory

/-- **One coordinate of a tilted product law.** If `j ∈ J` and the coordinate energies `e i`,
`i ∈ J`, are bounded by `B`, the average of a nonnegative `G(ξ_j)` under the product law of `ν`
tilted by `∑_{i ∈ J} e_i(ξ_i)` is at most `exp (2 B)` times its `ν`-average: the other tilted
coordinates integrate out. -/
theorem integral_pi_tilted_comp_eval_le_exp_mul {Ξ κ : Type*} [MeasurableSpace Ξ] [Fintype κ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {J : Finset κ} {j : κ} (hj : j ∈ J)
    {e : κ → Ξ → ℝ} (he : ∀ i, Measurable (e i)) {B : ℝ} (heb : ∀ i ∈ J, ∀ ξ, |e i ξ| ≤ B)
    {G : Ξ → ℝ} (hG0 : ∀ ξ, 0 ≤ G ξ) (hG : Integrable G ν) :
    ∫ ξ : κ → Ξ, G (ξ j) ∂((Measure.pi fun _ : κ => ν).tilted fun ξ => ∑ i ∈ J, e i (ξ i)) ≤
      Real.exp (2 * B) * ∫ ξ, G ξ ∂ν := by
  obtain ⟨ρ, hρ, hρe, h⟩ := Measure.exists_tilted_pi_sum_eq_pi (fun _ : κ => ν) e fun i hi =>
    integrable_exp_of_ae_le (he i).aemeasurable (ae_of_all _ fun ξ =>
      (le_abs_self _).trans (heb i hi ξ))
  rw [h, integral_comp_eval (μ := ρ) (i := j) (f := G)
    (hρe j hj ▸ hG.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous ν (e j))), hρe j hj]
  simpa only [abs_of_nonneg (hG0 _), probReal_univ, div_one] using (le_abs_self _).trans
    (abs_integral_tilted_le_exp_mul_integral_abs (he j).aemeasurable (ae_of_all _ (heb j hj)) hG)

/-- **A fresh coordinate in a tilted product, averaged over `z`.** The fresh coordinates are
`θ(z_i, ξ_i)`, `z ∼ μ^κ`; the product law of `ξ ∼ ν^κ` is tilted by `∑_{i ∈ J} γ(θ(z_i, ξ_i))` with
`|γ| ≤ B`, and independently of it an extra variable `a ∼ τ` is drawn. A nonnegative bounded
observable `g(a, θ(z_j, ξ_j))`, `j ∈ J`, has average at most `exp (2 B)` times its average when
the fresh coordinate is drawn from `θ_*(μ ⊗ ν)`. -/
theorem integral_integral_prod_pi_tilted_comp_le
    {α Z Ξ T κ : Type*} [MeasurableSpace α] [MeasurableSpace Z] [MeasurableSpace Ξ]
    [MeasurableSpace T] [Fintype κ] {τ : Measure α} [IsProbabilityMeasure τ]
    {μ : Measure Z} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {θ : Z × Ξ → T} (hθ : Measurable θ) {γ : T → ℝ} (hγ : Measurable γ) {B : ℝ}
    (hγb : ∀ x, |γ x| ≤ B) {J : Finset κ} {j : κ} (hj : j ∈ J) {g : α → T → ℝ}
    (hg : Measurable (Function.uncurry g)) {C : ℝ} (hg0 : ∀ a y, 0 ≤ g a y)
    (hgC : ∀ a y, g a y ≤ C) :
    ∫ z : κ → Z, ∫ x : α × (κ → Ξ), g x.1 (θ (z j, x.2 j))
        ∂(τ.prod ((Measure.pi fun _ : κ => ν).tilted fun ξ => ∑ i ∈ J, γ (θ (z i, ξ i))))
        ∂(Measure.pi fun _ : κ => μ) ≤
      Real.exp (2 * B) * ∫ a, ∫ y, g a y ∂(Measure.map θ (μ.prod ν)) ∂τ := by
  have hgb (a : α) (y : T) : |g a y| ≤ C := (abs_of_nonneg (hg0 a y)).trans_le (hgC a y)
  have hgθ : Measurable fun q : (Z × α) × Ξ => g q.1.2 (θ (q.1.1, q.2)) :=
    hg.comp (f := fun q : (Z × α) × Ξ => (q.1.2, θ (q.1.1, q.2)))
      (measurable_fst.snd.prodMk
        (hθ.comp (f := fun q : (Z × α) × Ξ => (q.1.1, q.2)) (by fun_prop)))
  -- the average over the fresh coordinate, for given `z_j = z'` and `a`
  let H (z' : Z) (a : α) : ℝ := ∫ ξ, g a (θ (z', ξ)) ∂ν
  have hHm : Measurable fun q : Z × α => H q.1 q.2 :=
    (hgθ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hHb (z' : Z) (a : α) : |H z' a| ≤ C := abs_integral_le_of_forall_abs_le _ fun _ => hgb _ _
  have hKm : Measurable fun z' : Z => ∫ a, H z' a ∂τ :=
    (hHm.stronglyMeasurable.integral_prod_right' (ν := τ)).measurable
  have hstep (z : κ → Z) : ∫ x : α × (κ → Ξ), g x.1 (θ (z j, x.2 j))
        ∂(τ.prod ((Measure.pi fun _ : κ => ν).tilted fun ξ => ∑ i ∈ J, γ (θ (z i, ξ i)))) ≤
      Real.exp (2 * B) * ∫ a, H (z j) a ∂τ := by
    have hm : Measurable fun x : α × (κ → Ξ) => g x.1 (θ (z j, x.2 j)) :=
      hgθ.comp (f := fun x : α × (κ → Ξ) => ((z j, x.1), x.2 j)) (by fun_prop)
    rw [integral_prod _ (integrable_of_measurable_bound hm fun _ => hgb _ _), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => integral_nonneg fun ξ => hg0 _ _)
      ((integrable_of_measurable_bound (hHm.comp measurable_prodMk_left) (hHb _)).const_mul _)
      (ae_of_all _ fun a => integral_pi_tilted_comp_eval_le_exp_mul hj
        (e := fun i ξ => γ (θ (z i, ξ))) (fun i => (hγ.comp hθ).comp measurable_prodMk_left)
        (fun i _ ξ => hγb _) (G := fun y => g a (θ (z j, y))) (fun _ => hg0 _ _)
        (integrable_of_measurable_bound
          (hgθ.comp (f := fun ξ : Ξ => ((z j, a), ξ)) measurable_prodMk_left) fun _ => hgb _ _))
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun x => hg0 _ _)
    ((integrable_of_measurable_bound (hKm.comp (f := fun z : κ → Z => z j) (measurable_pi_apply j))
      fun z => abs_integral_le_of_forall_abs_le _ (hHb (z j))).const_mul _)
    (ae_of_all _ hstep)).trans_eq ?_
  rw [integral_const_mul]
  simp only [Function.comp_apply]
  rw [integral_comp_eval (μ := fun _ : κ => μ) (i := j)
    (f := fun z' => ∫ a, H z' a ∂τ) hKm.aestronglyMeasurable,
    integral_integral_swap (integrable_of_measurable_bound hHm fun q => hHb _ _)]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun a => ?_))
  have hga : Measurable (g a) := hg.comp measurable_prodMk_left
  exact ((integral_map hθ.aemeasurable hga.aestronglyMeasurable).trans (integral_prod _
    (integrable_of_measurable_bound (hga.comp hθ) fun _ => hgb _ _))).symm

/-- **Fubini for a kernel average.** For a bounded measurable observable `g(ω, a, y)`, the
integral against a finite law `ρ` of `y` commutes with the average of `a ∼ κ ω` over `ω ∼ P`. The
proof writes the iterated average as an integral against `P ⊗ₘ κ`. -/
theorem integral_integral_integral_kernel_comm {Ω α T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace T] {P : Measure Ω} [IsFiniteMeasure P]
    {κ : ProbabilityTheory.Kernel Ω α} [ProbabilityTheory.IsFiniteKernel κ] {ρ : Measure T}
    [IsFiniteMeasure ρ] {g : Ω → α → T → ℝ}
    (hg : Measurable fun p : (Ω × α) × T => g p.1.1 p.1.2 p.2) {C : ℝ}
    (hgC : ∀ ω a y, |g ω a y| ≤ C) :
    ∫ ω, ∫ a, ∫ y, g ω a y ∂ρ ∂κ ω ∂P = ∫ y, ∫ ω, ∫ a, g ω a y ∂κ ω ∂P ∂ρ := by
  have hint : Integrable (fun p : (Ω × α) × T => g p.1.1 p.1.2 p.2) ((P ⊗ₘ κ).prod ρ) :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun p => hgC _ _ _)
  have hsec (y : T) : Integrable (fun p : Ω × α => g p.1 p.2 y) (P ⊗ₘ κ) :=
    Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (ae_of_all _ fun p => hgC _ _ _)
  rw [← Measure.integral_compProd (f := fun p : Ω × α => ∫ y, g p.1 p.2 y ∂ρ)
    hint.integral_prod_left, integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ fun y => Measure.integral_compProd (hsec y))

/-- **Fubini for a tilted environment average.** For a bounded measurable observable
`g(ω, a, y)`, the integral against a fixed finite law `ρ` of `y` commutes with the average over the
environment `ω` of the tilted law of `a`: the case `κ ω = μ.tilted (E ω)` of
`integral_integral_integral_kernel_comm`. -/
theorem integral_integral_integral_tilted_comm {Ω α T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace T] {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure α} {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {ρ : Measure T} [IsFiniteMeasure ρ]
    {g : Ω → α → T → ℝ} (hg : Measurable fun p : (Ω × α) × T => g p.1.1 p.1.2 p.2) {C : ℝ}
    (hgC : ∀ ω a y, |g ω a y| ≤ C) :
    ∫ ω, ∫ a, ∫ y, g ω a y ∂ρ ∂(μ.tilted (E ω)) ∂P =
      ∫ y, ∫ ω, ∫ a, g ω a y ∂(μ.tilted (E ω)) ∂P ∂ρ :=
  have : ProbabilityTheory.IsMarkovKernel ⟨fun ω => μ.tilted (E ω), μ.measurable_tilted hE⟩ :=
    ⟨hprob⟩
  integral_integral_integral_kernel_comm
    (κ := ⟨fun ω => μ.tilted (E ω), μ.measurable_tilted hE⟩) hg hgC

/-- **A fresh coordinate in a tilted product, averaged over the environment.** The energy of the
variable `a` depends on an environment `ω ∼ P`; the product law of `(a, ξ)` is tilted by
`E_ω(a) + ∑_{i ∈ J} γ(θ(z_i, ξ_i))`. If for every value `y` of the fresh coordinate the
`ω`-averaged tilted average of `g(ω, ·, y)` is at most `S`, then the average of
`g(ω, a, θ(z_j, ξ_j))` is at most `exp (2 B) S` (`|γ| ≤ B`, `j ∈ J`). The law of `θ(z, ξ)` plays no
role: `y` is integrated against it, which is at most `S`. -/
theorem integral_integral_integral_prod_pi_tilted_comp_le
    {Ω α Z Ξ T κ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Z]
    [MeasurableSpace Ξ] [MeasurableSpace T] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μα : Measure α} [SFinite μα] {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μα.tilted (E ω)))
    {μ : Measure Z} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {θ : Z × Ξ → T} (hθ : Measurable θ) {γ : T → ℝ} (hγ : Measurable γ) {B : ℝ}
    (hγb : ∀ x, |γ x| ≤ B) {J : Finset κ} {j : κ} (hj : j ∈ J) {g : Ω → α → T → ℝ}
    (hg : Measurable fun p : (Ω × α) × T => g p.1.1 p.1.2 p.2) {C : ℝ}
    (hg0 : ∀ ω a y, 0 ≤ g ω a y) (hgC : ∀ ω a y, g ω a y ≤ C) {S : ℝ}
    (hS : ∀ y, ∫ ω, ∫ a, g ω a y ∂(μα.tilted (E ω)) ∂P ≤ S) :
    ∫ ω, ∫ z : κ → Z, ∫ x : α × (κ → Ξ), g ω x.1 (θ (z j, x.2 j))
        ∂((μα.prod (Measure.pi fun _ : κ => ν)).tilted fun x =>
          E ω x.1 + ∑ i ∈ J, γ (θ (z i, x.2 i)))
        ∂(Measure.pi fun _ : κ => μ) ∂P ≤ Real.exp (2 * B) * S := by
  have hsec : ∀ ω, Measurable (Function.uncurry (g ω)) := fun ω =>
    hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hpt : ∀ ω, ∫ z : κ → Z, ∫ x : α × (κ → Ξ), g ω x.1 (θ (z j, x.2 j))
        ∂((μα.prod (Measure.pi fun _ : κ => ν)).tilted fun x =>
          E ω x.1 + ∑ i ∈ J, γ (θ (z i, x.2 i)))
        ∂(Measure.pi fun _ : κ => μ) ≤
      Real.exp (2 * B) * ∫ a, ∫ y, g ω a y ∂(Measure.map θ (μ.prod ν)) ∂(μα.tilted (E ω)) :=
    fun ω => by
      have h := integral_integral_prod_pi_tilted_comp_le (τ := μα.tilted (E ω)) (μ := μ) (ν := ν)
        hθ hγ hγb hj (hsec ω) (hg0 ω) (hgC ω)
      simpa only [Measure.prod_tilted] using h
  -- the right-hand side is a bounded measurable function of the environment
  set ρ : Measure T := Measure.map θ (μ.prod ν) with hρdef
  have hh : Measurable fun q : Ω × α => ∫ y, g q.1 q.2 y ∂ρ :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hW : Measurable fun ω => ∫ a, ∫ y, g ω a y ∂ρ ∂(μα.tilted (E ω)) :=
    measurable_integral_tilted_dep (μ := μα) (e := E) (Y := fun ω a => ∫ y, g ω a y ∂ρ) hE hh
  have hWb : ∀ ω, 0 ≤ ∫ a, ∫ y, g ω a y ∂ρ ∂(μα.tilted (E ω)) ∧
      ∫ a, ∫ y, g ω a y ∂ρ ∂(μα.tilted (E ω)) ≤ C := fun ω => by
    refine ⟨integral_nonneg fun a => integral_nonneg fun y => hg0 _ _ _, ?_⟩
    have h1 : ∀ a, ∫ y, g ω a y ∂ρ ≤ C := fun a => by
      simpa using integral_mono_of_nonneg (μ := ρ) (f := fun y => g ω a y) (g := fun _ => C)
        (ae_of_all _ fun y => hg0 _ _ _) (integrable_const C) (ae_of_all _ fun y => hgC _ _ _)
    simpa using integral_mono_of_nonneg (μ := μα.tilted (E ω))
      (f := fun a => ∫ y, g ω a y ∂ρ) (g := fun _ => C)
      (ae_of_all _ fun a => integral_nonneg fun y => hg0 _ _ _) (integrable_const C)
      (ae_of_all _ h1)
  have hnn : ∀ ω, 0 ≤ ∫ z : κ → Z, ∫ x : α × (κ → Ξ), g ω x.1 (θ (z j, x.2 j))
        ∂((μα.prod (Measure.pi fun _ : κ => ν)).tilted fun x =>
          E ω x.1 + ∑ i ∈ J, γ (θ (z i, x.2 i)))
        ∂(Measure.pi fun _ : κ => μ) := fun ω =>
    integral_nonneg fun z => integral_nonneg fun x => hg0 _ _ _
  refine (integral_mono_of_nonneg (ae_of_all _ hnn)
    ((Integrable.of_bound (C := C) hW.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hWb ω).1]; exact (hWb ω).2)).const_mul _)
    (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [integral_integral_integral_tilted_comm hE hprob (ρ := ρ) hg
    fun ω a y => (abs_of_nonneg (hg0 ω a y)).trans_le (hgC ω a y)]
  simpa using integral_mono_of_nonneg (μ := ρ)
    (f := fun y => ∫ ω, ∫ a, g ω a y ∂(μα.tilted (E ω)) ∂P) (g := fun _ => S)
    (ae_of_all _ fun y => integral_nonneg fun ω => integral_nonneg fun a => hg0 _ _ _)
    (integrable_const S) (ae_of_all _ hS)

end MeasureTheory

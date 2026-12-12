/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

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
  classical
  have hsum : (fun ξ : κ → Ξ => ∑ i ∈ J, e i (ξ i)) =
      fun ξ => ∑ i, (if i ∈ J then e i else fun _ => 0) (ξ i) := by
    funext ξ
    have : ∀ i, (if i ∈ J then e i else fun _ => (0 : ℝ)) (ξ i) =
        if i ∈ J then e i (ξ i) else 0 := fun i => by split_ifs <;> rfl
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, ← Measure.pi_tilted (fun _ : κ => ν) (fun i => if i ∈ J then e i else fun _ => 0)]
  have hbound : ∀ i, ∀ ξ, |(if i ∈ J then e i else fun _ => 0) ξ| ≤ |B| := by
    intro i ξ
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte]
      exact (heb i hi ξ).trans (le_abs_self B)
    · simp [hi]
  have hprob : ∀ i, IsProbabilityMeasure (ν.tilted (if i ∈ J then e i else fun _ => 0)) := by
    intro i
    refine isProbabilityMeasure_tilted_of_ae_le (C := |B|) ?_ (ae_of_all _ fun ξ => ?_)
    · by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte]; exact (he i).aemeasurable
      · simp only [hi, ↓reduceIte]; exact aemeasurable_const
    · exact (le_abs_self _).trans (hbound i ξ)
  rw [integral_comp_eval (μ := fun i => ν.tilted (if i ∈ J then e i else fun _ => 0))
    (i := j) (f := G) ?_]
  · simp only [hj, ↓reduceIte]
    have := abs_integral_tilted_le_exp_mul_integral_abs (μ := ν) (e := e j) (Y := G)
      (he j).aemeasurable (C := B) (ae_of_all _ (heb j hj)) hG
    have hG' : ∫ ξ, |G ξ| ∂ν = ∫ ξ, G ξ ∂ν :=
      integral_congr_ae (ae_of_all _ fun ξ => abs_of_nonneg (hG0 ξ))
    rw [hG', probReal_univ, div_one] at this
    exact (le_abs_self _).trans this
  · by_cases hi : j ∈ J
    · simp only [hj, ↓reduceIte]
      exact hG.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous ν (e j))
    · exact absurd hj hi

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
  -- the section functions
  have hgθ : Measurable fun q : (Z × α) × Ξ => g q.1.2 (θ (q.1.1, q.2)) :=
    hg.comp (measurable_snd.comp measurable_fst |>.prodMk
      (hθ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hbd : ∀ z' a, Integrable (fun ξ => g a (θ (z', ξ))) ν := fun z' a =>
    Integrable.of_bound (C := C)
      ((hg.comp (measurable_const.prodMk (hθ.comp (measurable_const.prodMk measurable_id))))
        |>.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (hg0 _ _)]; exact hgC _ _)
  set H : Z → α → ℝ := fun z' a => ∫ ξ, g a (θ (z', ξ)) ∂ν with hH
  have hHm : Measurable fun q : Z × α => H q.1 q.2 :=
    (hgθ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hHb : ∀ z' a, 0 ≤ H z' a ∧ H z' a ≤ C := fun z' a => by
    refine ⟨integral_nonneg fun ξ => hg0 _ _, ?_⟩
    have := integral_mono (f := fun ξ => g a (θ (z', ξ))) (g := fun _ => C) (hbd z' a)
      (integrable_const C) fun ξ => hgC _ _
    simpa using this
  -- the integral over `y` of `g a`
  have hmap : ∀ a, ∫ y, g a y ∂(Measure.map θ (μ.prod ν)) =
      ∫ z', H z' a ∂μ := fun a => by
    have hga : Measurable (g a) := hg.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hθ.aemeasurable hga.aestronglyMeasurable, integral_prod]
    exact Integrable.of_bound (C := C)
      ((hg.comp (measurable_const.prodMk hθ)).aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hg0 _ _)]; exact hgC _ _)
  -- bound for a fixed `z` and `a`
  have hpt : ∀ (z : κ → Z) (a : α),
      ∫ ξ : κ → Ξ, g a (θ (z j, ξ j)) ∂((Measure.pi fun _ : κ => ν).tilted
        fun ξ => ∑ i ∈ J, γ (θ (z i, ξ i))) ≤ Real.exp (2 * B) * H (z j) a := fun z a =>
    integral_pi_tilted_comp_eval_le_exp_mul hj (e := fun i ξ => γ (θ (z i, ξ)))
      (fun i => hγ.comp (hθ.comp (measurable_const.prodMk measurable_id)))
      (fun i _ ξ => hγb _) (G := fun y => g a (θ (z j, y))) (fun _ => hg0 _ _) (hbd (z j) a)
  have hgm : ∀ a, Measurable (g a) := fun a => hg.comp (measurable_const.prodMk measurable_id)
  have hprob : ∀ z : κ → Z, IsProbabilityMeasure ((Measure.pi fun _ : κ => ν).tilted
      fun ξ => ∑ i ∈ J, γ (θ (z i, ξ i))) := fun z => by
    refine isProbabilityMeasure_tilted_of_ae_le (C := J.card * B)
      (Finset.measurable_sum _ fun i _ => hγ.comp (hθ.comp (measurable_const.prodMk
        (measurable_pi_apply i)))).aemeasurable (ae_of_all _ fun ξ => ?_)
    calc ∑ i ∈ J, γ (θ (z i, ξ i)) ≤ ∑ i ∈ J, B :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hγb _)
      _ = J.card * B := by simp
  -- the integrand over `α × (κ → Ξ)` for fixed `z`
  have hxm : ∀ z : κ → Z, Measurable fun x : α × (κ → Ξ) => g x.1 (θ (z j, x.2 j)) := fun z =>
    hg.comp (measurable_fst.prodMk (hθ.comp (measurable_const.prodMk
      ((measurable_pi_apply j).comp measurable_snd))))
  have hxi : ∀ z : κ → Z, Integrable (fun x : α × (κ → Ξ) => g x.1 (θ (z j, x.2 j)))
      (τ.prod ((Measure.pi fun _ : κ => ν).tilted fun ξ => ∑ i ∈ J, γ (θ (z i, ξ i)))) :=
    fun z => by
      have := hprob z
      exact Integrable.of_bound (C := C) (hxm z).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg0 _ _)]; exact hgC _ _)
  have hHint : ∀ z' : Z, Integrable (fun a => H z' a) τ := fun z' =>
    Integrable.of_bound (C := C)
      (hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hHb z' a).1]; exact (hHb z' a).2)
  have hKm : Measurable fun z' : Z => Real.exp (2 * B) * ∫ a, H z' a ∂τ :=
    ((hHm.stronglyMeasurable.integral_prod_right' (ν := τ)).measurable).const_mul _
  have hKb : ∀ z', |Real.exp (2 * B) * ∫ a, H z' a ∂τ| ≤ Real.exp (2 * B) * C := fun z' => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [abs_of_nonneg (integral_nonneg fun a => (hHb z' a).1)]
    simpa using integral_mono (hHint z') (integrable_const C) fun a => (hHb z' a).2
  have hstep : ∀ z : κ → Z,
      ∫ x : α × (κ → Ξ), g x.1 (θ (z j, x.2 j))
        ∂(τ.prod ((Measure.pi fun _ : κ => ν).tilted fun ξ => ∑ i ∈ J, γ (θ (z i, ξ i)))) ≤
      Real.exp (2 * B) * ∫ a, H (z j) a ∂τ := fun z => by
    have := hprob z
    rw [integral_prod _ (hxi z), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => integral_nonneg fun ξ => hg0 _ _)
      ((hHint (z j)).const_mul _) (ae_of_all _ fun a => hpt z a)
  have hout : ∫ z : κ → Z, ∫ x : α × (κ → Ξ), g x.1 (θ (z j, x.2 j))
        ∂(τ.prod ((Measure.pi fun _ : κ => ν).tilted fun ξ => ∑ i ∈ J, γ (θ (z i, ξ i))))
        ∂(Measure.pi fun _ : κ => μ) ≤
      ∫ z : κ → Z, Real.exp (2 * B) * ∫ a, H (z j) a ∂τ ∂(Measure.pi fun _ : κ => μ) :=
    integral_mono_of_nonneg
      (ae_of_all _ fun z => integral_nonneg fun x => hg0 _ _)
      (Integrable.of_bound (C := Real.exp (2 * B) * C)
        (hKm.comp (measurable_pi_apply j)).aestronglyMeasurable
        (ae_of_all _ fun z => hKb (z j)))
      (ae_of_all _ hstep)
  refine hout.trans (le_of_eq ?_)
  rw [integral_comp_eval (μ := fun _ : κ => μ) (i := j)
    (f := fun z' => Real.exp (2 * B) * ∫ a, H z' a ∂τ) hKm.aestronglyMeasurable,
    integral_const_mul]
  congr 1
  rw [integral_integral_swap]
  · exact integral_congr_ae (ae_of_all _ fun a => (hmap a).symm)
  · exact Integrable.of_bound (C := C) hHm.aestronglyMeasurable
      (ae_of_all _ fun q => by
        change ‖H q.1 q.2‖ ≤ C
        rw [Real.norm_of_nonneg (hHb _ _).1]; exact (hHb _ _).2)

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
      have := hprob ω
      have h := integral_integral_prod_pi_tilted_comp_le (τ := μα.tilted (E ω)) (μ := μ) (ν := ν)
        hθ hγ hγb hj (hsec ω) (hg0 ω) (hgC ω)
      simpa only [Measure.tilted_prod_tilted] using h
  -- the right-hand side is a bounded measurable function of the environment
  set ρ : Measure T := Measure.map θ (μ.prod ν) with hρdef
  have hgy : Measurable fun p : (Ω × α) × T => g p.1.1 p.1.2 p.2 := hg
  have hh : Measurable fun q : Ω × α => ∫ y, g q.1 q.2 y ∂ρ :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hW : Measurable fun ω => ∫ a, ∫ y, g ω a y ∂ρ ∂(μα.tilted (E ω)) :=
    measurable_integral_tilted_dep (μ := μα) (e := E) (Y := fun ω a => ∫ y, g ω a y ∂ρ) hE hh
  have hWb : ∀ ω, 0 ≤ ∫ a, ∫ y, g ω a y ∂ρ ∂(μα.tilted (E ω)) ∧
      ∫ a, ∫ y, g ω a y ∂ρ ∂(μα.tilted (E ω)) ≤ C := fun ω => by
    have := hprob ω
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

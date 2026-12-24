/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityCloudLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityRatioRegularization
public import LeanMachineLearning.ForMathlib.Algebra.Order.Field.ProdDivRegularization
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiOptionMul

/-!
# The cavity ratios and the decoupled cloud, `δ → 0`

Talagrand's proofs of Lemmas 6.7.11 and 6.7.12 compare `E ∏_s ⟨Av φ_s ℰ⟩ / ⟨Av ℰ⟩` with the
decoupled quantity of the cloud weights `⟨U_s⟩_X / ⟨U⟩_X`, by regularizing the denominators
(`δ + ⟨Av ℰ⟩`, `δ + ⟨U⟩_X`), applying (6.216) for fixed `δ`, and letting `δ → 0` with Lemma 6.7.10
((6.217) for the cavity side, (6.218) for the decoupled side).

Here the decoupled side is regularized without a second Jensen argument: the error of the
regularization is at most `n (1 - ⟨U⟩_X / (δ + ⟨U⟩_X))` on both sides
(`abs_prod_div_add_abs_sub_prod_div_le`), and the mean of this error on the decoupled side is
asymptotically its mean on the cavity side, by (6.216) applied to `V(y) = 1 - |y| / (δ + |y|)`,
which Lemma 6.7.10 bounds uniformly in `N`.

## Main declarations

* `SpinGlasses.measurable_decoupledAt_integrand`
* `SpinGlasses.abs_decoupledAt_prod_div_add_sub_le`: the decoupled regularization, one cloud.
* `SpinGlasses.MarkLawSymmetric.tendsto_integral_cavity_prod_div_sub_decoupledAt_cloud`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.216)--(6.218).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function Filter Topology
open scoped NNReal ENNReal

universe u1

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T]

section Decoupled

variable {κ J S : Type*} [Fintype κ] [LinearOrder κ] [Fintype S] {p : ℕ}
  {θ : T → (Fin p → ℝ) → ℝ}

/-- The integrand of the decoupled quantity is measurable in the independent disorders. -/
theorem measurable_decoupledAt_integrand (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (w : ℝ≥0) {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ}
    (hV : Measurable V) (i : S → κ) :
    Measurable fun ω : S → {I : Finset κ // I.card = p} → ℕ × (ℕ → T) =>
      V (fun j => ∫ τ : S → κ → ℝ, U j (fun s => τ s (i s))
        ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) := by
  set Ω := {I : Finset κ // I.card = p} → ℕ × (ℕ → T)
  have : ∀ (s : S) (ω : S → Ω), IsProbabilityMeasure (dilutedGibbs p θ w (ω s)) :=
    fun s ω => isProbabilityMeasure_dilutedGibbs hθm hθ0 _
  have hGm : Measurable fun ω : Ω => dilutedGibbs p θ w ω :=
    Measure.measurable_tilted _ (measurable_dilutedEnergy_prod_disorder hθm)
  let k : ProbabilityTheory.Kernel (S → Ω) (S → κ → ℝ) :=
    ⟨fun ω => Measure.pi fun s => dilutedGibbs p θ w (ω s),
      Measure.measurable_pi_family (ν := fun (s : S) (ω : S → Ω) => dilutedGibbs p θ w (ω s))
        fun s => hGm.comp (measurable_pi_apply s)⟩
  have : ProbabilityTheory.IsFiniteKernel k :=
    ⟨1, ENNReal.one_lt_top, fun ω => prob_le_one (μ := Measure.pi fun s =>
      dilutedGibbs p θ w (ω s))⟩
  refine hV.comp (measurable_pi_iff.2 fun j => ?_)
  have hm : Measurable fun x : (S → Ω) × (S → κ → ℝ) => U j (fun s => x.2 s (i s)) :=
    (hU j).comp (measurable_pi_iff.2 fun s => (measurable_pi_apply (i s)).comp
      ((measurable_pi_apply s).comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable

/-- The cloud averages `⟨U_j⟩_X` inherit `0 < U_∅` and `|U_j| ≤ U_∅ ≤ C`. -/
theorem integral_pi_dilutedGibbs_pos_and_abs_le (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0) {U : Option J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j))
    (hpos : ∀ y, 0 < U none y) (hle : ∀ j y, |U (some j) y| ≤ U none y) {C : ℝ}
    (hC : ∀ y, U none y ≤ C) (i : S → κ) (ω : S → {I : Finset κ // I.card = p} → ℕ × (ℕ → T)) :
    0 < ∫ τ : S → κ → ℝ, U none (fun s => τ s (i s))
        ∂Measure.pi (fun s => dilutedGibbs p θ w (ω s)) ∧
      ∀ j, |∫ τ : S → κ → ℝ, U (some j) (fun s => τ s (i s))
        ∂Measure.pi (fun s => dilutedGibbs p θ w (ω s))| ≤
        ∫ τ : S → κ → ℝ, U none (fun s => τ s (i s))
          ∂Measure.pi (fun s => dilutedGibbs p θ w (ω s)) := by
  have : ∀ s, IsProbabilityMeasure (dilutedGibbs p θ w (ω s)) := fun s =>
    isProbabilityMeasure_dilutedGibbs hθm hθ0 _
  exact integral_pos_and_abs_integral_le (F := fun j (τ : S → κ → ℝ) => U j (fun s => τ s (i s)))
    (fun j => ((hU j).comp (measurable_pi_iff.2 fun s =>
      (measurable_pi_apply (i s)).comp (measurable_pi_apply s))).aestronglyMeasurable)
    (fun τ => hpos _) (fun j τ => hle j _) fun τ => hC _

/-- The decoupled quantity of `V` is bounded by `M` if `|V y| ≤ M` whenever
`0 < y_∅` and `|y_j| ≤ y_∅`, for cloud weights with `0 < U_∅` and `|U_j| ≤ U_∅ ≤ C`. -/
theorem abs_decoupledAt_le_of_ratio (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    {ν : Measure T} [IsProbabilityMeasure ν] (lam w : ℝ≥0) {U : Option J → (S → ℝ) → ℝ}
    (hU : ∀ j, Measurable (U j)) (hpos : ∀ y, 0 < U none y)
    (hle : ∀ j y, |U (some j) y| ≤ U none y) {C : ℝ} (hC : ∀ y, U none y ≤ C)
    {V : (Option J → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hVb : ∀ y : Option J → ℝ, 0 < y none → (∀ j, |y (some j)| ≤ y none) → |V y| ≤ M)
    (i : S → κ) :
    |decoupledAt p θ w (dilutedDisorder κ p ν lam) U V i| ≤ M := by
  have := norm_integral_le_of_forall_norm_le
    (ρ := Measure.pi fun _ : S => dilutedDisorder κ p ν lam) hM
    (Y := fun ω : S → {I : Finset κ // I.card = p} → ℕ × (ℕ → T) => V (fun j =>
      ∫ τ : S → κ → ℝ, U j (fun s => τ s (i s)) ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)))
    fun ω => by
    obtain ⟨h1, h2⟩ := integral_pi_dilutedGibbs_pos_and_abs_le hθm hθ0 w hU hpos hle hC i ω
    rw [Real.norm_eq_abs]
    exact hVb _ h1 h2
  simpa only [Real.norm_eq_abs, decoupledAt] using this

/-- **The regularization of the decoupled cloud ratios, for one cloud.** If `0 < U_∅` and
`|U_s| ≤ U_∅ ≤ C`, replacing `⟨U_∅⟩_X` by `δ + ⟨U_∅⟩_X` in `∏_s ⟨U_s⟩_X / ⟨U_∅⟩_X` changes the
decoupled quantity by at most `n` times the decoupled quantity of `1 - |y| / (δ + |y|)`. -/
theorem abs_decoupledAt_prod_div_add_sub_le (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) {ν : Measure T} [IsProbabilityMeasure ν] (lam w : ℝ≥0)
    {U : Option J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j)) (hpos : ∀ y, 0 < U none y)
    (hle : ∀ j y, |U (some j) y| ≤ U none y) {C : ℝ} (hC : ∀ y, U none y ≤ C) {δ : ℝ}
    (hδ : 0 < δ) [Fintype J] (i : S → κ) :
    |decoupledAt p θ w (dilutedDisorder κ p ν lam) U
        (fun y => ∏ j, y (some j) / (δ + |y none|)) i -
      decoupledAt p θ w (dilutedDisorder κ p ν lam) U (fun y => ∏ j, y (some j) / y none) i| ≤
      Fintype.card J * decoupledAt p θ w (dilutedDisorder κ p ν lam) U
        (fun y => 1 - |y none| / (δ + |y none|)) i :=
  abs_integral_prod_div_add_abs_sub_integral_prod_div_le
    (y := fun j (ω : S → {I : Finset κ // I.card = p} → ℕ × (ℕ → T)) =>
      ∫ τ : S → κ → ℝ, U j (fun s => τ s (i s)) ∂Measure.pi fun s => dilutedGibbs p θ w (ω s))
    (fun j => measurable_decoupledAt_integrand hθm hθ0 w hU (measurable_pi_apply j) i)
    (fun ω => (integral_pi_dilutedGibbs_pos_and_abs_le hθm hθ0 w hU hpos hle hC i ω).1)
    (fun j ω => (integral_pi_dilutedGibbs_pos_and_abs_le hθm hθ0 w hU hpos hle hC i ω).2 j) hδ

end Decoupled

section Weights

variable {R : Type*} {q r : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ}

/-- The cloud weights of `φ` with `φ_∅ = 1` and `|φ_j| ≤ 1` satisfy `0 < U_∅` and `|U_j| ≤ U_∅`. -/
theorem integral_mul_exp_cloud_pos_and_abs_le (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (η : Measure ℝ) [IsProbabilityMeasure η]
    {φ : Option R → ℝ → ℝ → ℝ} (hφ : ∀ j, Measurable (uncurry (φ j)))
    (hφ1 : ∀ x y, φ none x y = 1) (hφb : ∀ j x y, |φ j x y| ≤ 1) (u : Fin r → T)
    (y : Option (Fin r × Fin q) → ℝ) :
    0 < ∫ ε, φ none (y none) ε * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂η ∧
      ∀ s, |∫ ε, φ (some s) (y none) ε * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂η| ≤
        ∫ ε, φ none (y none) ε * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂η := by
  refine integral_pos_and_abs_integral_le (F := fun j ε => φ j (y none) ε * exp (∑ k, θ (u k)
    (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε))) (fun j => ?_) (fun ε => ?_)
    (fun j ε => ?_) (C := 1) fun ε => ?_
  · refine ((hφ j).comp (f := fun ε : ℝ => (y none, ε)) (measurable_const.prodMk measurable_id)
      |>.mul (measurable_exp.comp (Finset.measurable_sum _ fun k _ => ?_))).aestronglyMeasurable
    exact hθm.comp (f := fun ε : ℝ => (u k, (Fin.snoc (α := fun _ => ℝ)
      (fun l => y (some (k, l))) ε : Fin (q + 1) → ℝ))) (measurable_const.prodMk
        ((measurable_fin_snoc_pair (α := fun _ => _)).comp (f := fun ε : ℝ =>
          ((fun l => y (some (k, l)), ε) : (Fin q → ℝ) × ℝ))
          (measurable_const.prodMk measurable_id)))
  · rw [hφ1, one_mul]; exact exp_pos _
  · rw [abs_mul, abs_of_pos (exp_pos _), hφ1, one_mul]
    exact mul_le_of_le_one_left (exp_pos _).le (hφb _ _ _)
  · rw [hφ1, one_mul]; exact exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hθ0 _ _)

omit [MeasurableSpace T] in
/-- The cavity averages of `φ` with `φ_∅ = 1` and `|φ_j| ≤ 1` satisfy `0 < ⟨Av φ_∅ ℰ⟩` and
`|⟨Av φ_j ℰ⟩| ≤ ⟨Av φ_∅ ℰ⟩`. -/
theorem integral_mul_exp_cavityLaw_pos_and_abs_le {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} (hθm : ∀ t, Measurable (θ t)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (η : Measure ℝ) [IsProbabilityMeasure η] (A : Finset ι)
    (r₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ)
    (t₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ → T)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) (a b : ι)
    {φ : Option R → ℝ → ℝ → ℝ} (hφ : ∀ j, Measurable (uncurry (φ j)))
    (hφ1 : ∀ x y, φ none x y = 1) (hφb : ∀ j x y, |φ j x y| ≤ 1) :
    0 < ∫ σ, φ none (σ b) (σ a) * exp (dilutedEnergy p θ r t σ) ∂cavityLaw p θ η A r₀ t₀ ∧
      ∀ s, |∫ σ, φ (some s) (σ b) (σ a) * exp (dilutedEnergy p θ r t σ)
        ∂cavityLaw p θ η A r₀ t₀| ≤
        ∫ σ, φ none (σ b) (σ a) * exp (dilutedEnergy p θ r t σ) ∂cavityLaw p θ η A r₀ t₀ := by
  have := isProbabilityMeasure_cavityLaw hθm hθ0 η A r₀ t₀
  refine integral_pos_and_abs_integral_le
    (F := fun j σ => φ j (σ b) (σ a) * exp (dilutedEnergy p θ r t σ)) (fun j => ?_)
    (fun σ => ?_) (fun j σ => ?_) (C := 1) fun σ => ?_
  · exact ((hφ j).comp (f := fun σ : ι → ℝ => (σ b, σ a))
      ((measurable_pi_apply b).prodMk (measurable_pi_apply a))).mul
      (measurable_exp.comp (measurable_dilutedEnergy p hθm r t)) |>.aestronglyMeasurable
  · rw [hφ1, one_mul]; exact exp_pos _
  · rw [abs_mul, abs_of_pos (exp_pos _), hφ1, one_mul]
    exact mul_le_of_le_one_left (exp_pos _).le (hφb _ _ _)
  · rw [hφ1, one_mul]; exact exp_le_one_iff.2 (dilutedEnergy_nonpos hθ0 _ _ _)

/-- **The decoupled cloud ratios of a function of `σ_b` (end of the proof of Lemma 6.7.11).**
For `φ_∅ = 1` and `φ_s(x, ε) = f_s(x)`, the cloud weights are `U_s(y) = f_s(y_∅) U_∅(y)` with
`U_∅` independent of `y_∅`, so in the decoupled quantity `⟨U_s⟩_X / ⟨U_∅⟩_X = ⟨f_s(σ_b)⟩` (the
slot `∅` carries its own disorder), and the decoupled quantity of `∏_s y_s / y_∅` is
`E ∏_s ⟨f_s(σ_b)⟩`, whatever the cloud. -/
theorem decoupledAt_cloud_eq_integral_prod {κ : Type*} [Fintype κ] [LinearOrder κ] {q r : ℕ}
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (ν : Measure T) [IsProbabilityMeasure ν] (lam w : ℝ≥0) {R : Type*} [Fintype R]
    {f : R → ℝ → ℝ} (hf : ∀ s, Measurable (f s)) (hfb : ∀ s x, |f s x| ≤ 1) (u : Fin r → T)
    (b : κ) :
    decoupledAt (q + 1) θ w (dilutedDisorder κ (q + 1) ν lam)
        (fun j y => ∫ ε, Option.elim j 1 (fun s => f s (y none)) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
        (fun y => ∏ s, y (some s) / y none) (fun _ => b) =
      ∫ ω, ∏ s, ∫ σ, f s (σ b) ∂dilutedGibbs (q + 1) θ w ω ∂dilutedDisorder κ (q + 1) ν lam := by
  set φ : Option R → ℝ → ℝ → ℝ := fun j x _ => Option.elim j 1 fun s => f s x with hφdef
  have hφ : ∀ j, Measurable (uncurry (φ j)) := fun j => by
    cases j with
    | none => exact measurable_const
    | some s => exact (hf s).comp measurable_fst
  have hφb : ∀ j x y, |φ j x y| ≤ 1 := fun j x y => by
    cases j with
    | none => simp [hφdef]
    | some s => exact hfb s x
  have hU : ∀ j, Measurable fun y : Option (Fin r × Fin q) → ℝ => ∫ ε, φ j (y none) ε *
      exp (∑ k, θ (u k) (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε))
      ∂gaussianReal 0 w := fun j =>
    (measurable_integral_mul_exp_cloud _ hθm (hφ j)).comp (measurable_const.prodMk measurable_id)
  have hWf := fun y => integral_mul_exp_cloud_pos_and_abs_le hθm hθ0 (gaussianReal 0 w) hφ
    (fun x y => rfl) hφb u y
  have hWC : ∀ y : Option (Fin r × Fin q) → ℝ, ∫ ε, φ none (y none) ε * exp (∑ k, θ (u k)
      (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w ≤ 1 :=
    fun y => (le_abs_self _).trans (abs_integral_mul_exp_cloud_le _ hθ0 (hφb none) u y)
  -- the part of the cloud weight that does not depend on the slot `∅`
  set G : (Fin r × Fin q → κ → ℝ) → ℝ := fun τ => ∫ ε, exp (∑ k, θ (u k)
    (Fin.snoc (α := fun _ => ℝ) (fun l => τ (k, l) b) ε)) ∂gaussianReal 0 w with hG
  have hfac : ∀ (ω : Option (Fin r × Fin q) → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T))
      (g : (κ → ℝ) → ℝ), (∫ τ : Option (Fin r × Fin q) → κ → ℝ,
        G (fun k => τ (some k)) * g (τ none)
        ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c)) =
      (∫ τ, G τ ∂Measure.pi fun k => dilutedGibbs (q + 1) θ w (ω (some k))) *
        ∫ x, g x ∂dilutedGibbs (q + 1) θ w (ω none) := fun ω g => by
    have : ∀ c, IsProbabilityMeasure (dilutedGibbs (q + 1) θ w (ω c)) := fun c =>
      isProbabilityMeasure_dilutedGibbs hθm hθ0 _
    exact integral_pi_option_mul (fun c => dilutedGibbs (q + 1) θ w (ω c)) G g
  rw [decoupledAt]
  have h1 : ∀ ω : Option (Fin r × Fin q) → {I : Finset κ // I.card = q + 1} → ℕ × (ℕ → T),
      ∏ s, (∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, Option.elim (some s) 1
          (fun s => f s (τ none b)) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
          ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c)) /
        ∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, Option.elim none 1
          (fun s => f s (τ none b)) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
          ∂Measure.pi (fun c => dilutedGibbs (q + 1) θ w (ω c)) =
      1 * ∏ s, ∫ σ, f s (σ b) ∂dilutedGibbs (q + 1) θ w (ω none) := fun ω => by
    have hpos := (integral_pi_dilutedGibbs_pos_and_abs_le hθm hθ0 w hU (fun y => (hWf y).1)
      (fun j y => (hWf y).2 j) hWC (fun _ => b) ω).1
    have hs : ∀ s, (∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, Option.elim (some s) 1
          (fun s => f s (τ none b)) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
          ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c)) =
        ∫ τ : Option (Fin r × Fin q) → κ → ℝ, G (fun k => τ (some k)) * f s (τ none b)
          ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c) := fun s => by
      refine integral_congr_ae (ae_of_all _ fun τ => ?_)
      simp only [Option.elim, hG, integral_const_mul]
      ring
    have hn : (∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, Option.elim none 1
          (fun s => f s (τ none b)) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
          ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c)) =
        ∫ τ : Option (Fin r × Fin q) → κ → ℝ, G (fun k => τ (some k)) * (fun _ => 1) (τ none)
          ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c) := by
      refine integral_congr_ae (ae_of_all _ fun τ => ?_)
      simp only [Option.elim, hG, one_mul, mul_one]
    change 0 < ∫ τ : Option (Fin r × Fin q) → κ → ℝ, (∫ ε, Option.elim none 1
          (fun s => f s (τ none b)) * exp (∑ k, θ (u k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => τ (some (k, l)) b) ε)) ∂gaussianReal 0 w)
          ∂Measure.pi fun c => dilutedGibbs (q + 1) θ w (ω c) at hpos
    have : IsProbabilityMeasure (dilutedGibbs (q + 1) θ w (ω none)) :=
      isProbabilityMeasure_dilutedGibbs hθm hθ0 _
    rw [hn, hfac ω (fun _ => 1)] at hpos ⊢
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hpos ⊢
    rw [one_mul]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hs s, hfac ω (fun x => f s (x b))]
    exact mul_div_cancel_left₀ _ hpos.ne'
  simp_rw [h1]
  exact integral_pi_option_mul (fun _ => dilutedDisorder κ (q + 1) ν lam) (fun _ => 1)
    (fun ω₀ => ∏ s, ∫ σ, f s (σ b) ∂dilutedGibbs (q + 1) θ w ω₀) |>.trans (by simp)

end Weights

/-- **(6.216)--(6.218): the cavity ratios against the decoupled cloud ratios.** Under the
hypotheses of claim (6.216), let `φ_j`, `j ∈ Option R`, be continuous with `|φ_j| ≤ 1` and
`φ_∅ = 1`. Then the mean of the product of cavity ratios `∏_s ⟨Av φ_s(σ_b, ε) ℰ⟩ / ⟨Av ℰ⟩` minus
the Poisson mixture over the clouds of the decoupled quantity of `∏_s ⟨U_s⟩_X / ⟨U_∅⟩_X` tends
to `0`. The denominators are regularized by `δ` for (6.216), the cavity side is controlled by
Lemma 6.7.10, and the decoupled side by the same quantity through (6.216) itself. -/
theorem MarkLawSymmetric.tendsto_integral_cavity_prod_div_sub_decoupledAt_cloud
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] {q : ℕ} (hq : 1 ≤ q)
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric (q + 1) θ ν) {w : ℝ≥0}
    (hw : w ≠ 0) {R : Type*} [Fintype R] {φ : Option R → ℝ → ℝ → ℝ}
    (hφ : ∀ j, Continuous (uncurry (φ j))) (hφ1 : ∀ x y, φ none x y = 1)
    (hφb : ∀ j x y, |φ j x y| ≤ 1) (a b : ∀ N, ι N) (ha : ∀ N j, j ≤ a N)
    (hb : ∀ N, b N ∉ ({a N} : Finset (ι N)))
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ₀ : ℝ≥0}
    (hlam : ∀ N, lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0) ≤ γ₀) :
    Tendsto (fun N =>
      ∫ z : ({I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.val {a N}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} → ℕ × (ℕ → T)),
        ∏ s, (∫ σ, φ (some s) (σ (b N)) (σ (a N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)) /
          ∫ σ, φ none (σ (b N)) (σ (a N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)
        ∂((Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} //
              ¬ Disjoint I.val {a N}} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν))) -
      ∫ r, ∫ u : Fin r → T,
          decoupledAt (q + 1) θ w
            (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N))
            (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
              (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
            (fun y => ∏ s, y (some s) / y none) (fun _ => ⟨b N, hb N⟩)
          ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.val {a N}} * lam N)) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθjoint.comp measurable_prodMk_left
  obtain ⟨K, hK⟩ := exists_integral_abs_div_sub_div_add_le.{u1} hw A (γ₀ : ℝ) 1 (q + 1)
    hθjoint hA hθ0 ν hM
  -- the cloud weights
  set W : ∀ r, (Fin r → T) → Option R → (Option (Fin r × Fin q) → ℝ) → ℝ := fun r u j y =>
    ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
      (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w with hW
  have hWm : ∀ r j, Measurable fun z : (Fin r → T) × (Option (Fin r × Fin q) → ℝ) =>
      W r z.1 j z.2 := fun r j => measurable_integral_mul_exp_cloud _ hθjoint (hφ j).measurable
  have hWu : ∀ r u j, Measurable (W r u j) := fun r u j =>
    (hWm r j).comp (measurable_const.prodMk measurable_id)
  have hWf := fun r u y => integral_mul_exp_cloud_pos_and_abs_le hθjoint hθ0 (gaussianReal 0 w)
    (fun j => (hφ j).measurable) hφ1 hφb (r := r) u y
  have hWC : ∀ r u y, W r u none y ≤ 1 := fun r u y =>
    (le_abs_self _).trans (abs_integral_mul_exp_cloud_le _ hθ0 (hφb none) u y)
  -- the decoupled means are integrable
  have hdec : ∀ N {V : (Option R → ℝ) → ℝ}, Measurable V →
      (∀ y : Option R → ℝ, 0 < y none → (∀ j, |y (some j)| ≤ y none) → |V y| ≤ 1) →
      Integrable (fun r => ∫ u : Fin r → T, decoupledAt (q + 1) θ w
          (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
          (fun _ => ⟨b N, hb N⟩) ∂Measure.pi (fun _ : Fin r => ν))
        (poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.val {a N}} * lam N)) ∧
      ∀ r, Integrable (fun u : Fin r → T => decoupledAt (q + 1) θ w
          (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
          (fun _ => ⟨b N, hb N⟩)) (Measure.pi (fun _ : Fin r => ν)) := fun N V hV hVb => by
    have hb1 : ∀ r u, ‖decoupledAt (q + 1) θ w
        (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
        (fun _ => ⟨b N, hb N⟩)‖ ≤ 1 := fun r u => by
      rw [Real.norm_eq_abs]
      exact abs_decoupledAt_le_of_ratio hθjoint hθ0 (lam N) w (hWu r u) (fun y => (hWf r u y).1)
        (fun j y => (hWf r u y).2 j) (hWC r u) zero_le_one hVb _
    refine ⟨Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun r => norm_integral_le_of_norm_le_const (ae_of_all _ (hb1 r)) |>.trans
        (by simp)), fun r => Integrable.of_bound ?_ 1 (ae_of_all _ (hb1 r))⟩
    exact (measurable_decoupledAt_param hθjoint hθ0 w
      (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (hWm r) hV
      (fun _ => ⟨b N, hb N⟩)).aestronglyMeasurable
  have hVδ : ∀ δ > 0, (Measurable fun y : Option R → ℝ => ∏ s, y (some s) / (δ + |y none|)) ∧
      ∀ y : Option R → ℝ, 0 < y none → (∀ j, |y (some j)| ≤ y none) →
        |∏ s, y (some s) / (δ + |y none|)| ≤ 1 := fun δ hδ => by
    refine ⟨Finset.measurable_prod _ fun s _ => (measurable_pi_apply _).div
      (measurable_const.add (continuous_abs.measurable.comp (measurable_pi_apply none))),
      fun y hy hle => abs_prod_div_le_one (by positivity) fun j => ?_⟩
    rw [abs_of_pos hy]; linarith [hle j]
  have habs : Measurable fun y : Option R → ℝ => |y none| :=
    continuous_abs.measurable.comp (measurable_pi_apply none)
  have hV' : ∀ δ > 0, (Measurable fun y : Option R → ℝ => 1 - |y none| / (δ + |y none|)) ∧
      ∀ y : Option R → ℝ, 0 < y none → (∀ j, |y (some j)| ≤ y none) →
        |1 - |y none| / (δ + |y none|)| ≤ 1 := fun δ hδ => by
    refine ⟨measurable_const.sub (habs.div (measurable_const.add habs)), fun y hy hle => ?_⟩
    have hd : 0 < δ + |y none| := by positivity
    rw [abs_le]
    constructor <;> nlinarith [div_nonneg (abs_nonneg (y none)) hd.le,
      (div_le_one hd).2 (by linarith : |y none| ≤ δ + |y none|)]
  have hV0m : Measurable fun y : Option R → ℝ => ∏ s, y (some s) / y none :=
    Finset.measurable_prod _ fun s _ => (measurable_pi_apply _).div (measurable_pi_apply none)
  have hV0 : ∀ y : Option R → ℝ, 0 < y none → (∀ j, |y (some j)| ≤ y none) →
      |∏ s, y (some s) / y none| ≤ 1 := fun y hy hle => abs_prod_div_le_one hy hle
  refine tendsto_prod_div_sub_of_regularization
    (C := fun N V => ∫ z : ({I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.val {a N}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} → ℕ × (ℕ → T)),
        V (fun j => ∫ σ, φ j (σ (b N)) (σ (a N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} //
              ¬ Disjoint I.val {a N}} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν))))
    (D := fun N V => ∫ r, ∫ u : Fin r → T,
          decoupledAt (q + 1) θ w
            (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
            (fun _ => ⟨b N, hb N⟩)
          ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.val {a N}} * lam N))
    (tendsto_sqrt_add_div_log_nhdsGT_zero K) (fun δ hδ N => ?_) (fun δ hδ N => ?_) ?_
    (fun V hV => hsym.tendsto_integral_cavity_sub_integral_decoupledAt_cloud hq hθm hθc hA hθ0 ν
      hM hw hφ hφb hV a b ha hb hcard lam hlam)
  · -- the cavity side
    beta_reduce
    exact abs_integral_prod_div_add_abs_sub_integral_prod_div_le
      (fun j => measurable_integral_mul_exp_cavityLaw_glue hθjoint hθ0 w (a N) (b N)
        (hφ j).measurable (hφb j))
      (fun z => (integral_mul_exp_cavityLaw_pos_and_abs_le hθmeas hθ0 _ _ _ _ _ _ _ _
        (fun j => (hφ j).measurable) hφ1 hφb).1)
      (fun j z => (integral_mul_exp_cavityLaw_pos_and_abs_le hθmeas hθ0 _ _ _ _ _ _ _ _
        (fun j => (hφ j).measurable) hφ1 hφb).2 j) hδ
  · -- the decoupled side
    obtain ⟨hi1, hu1⟩ := hdec N (hVδ δ hδ).1 (hVδ δ hδ).2
    obtain ⟨hi2, hu2⟩ := hdec N hV0m hV0
    obtain ⟨hi3, hu3⟩ := hdec N (hV' δ hδ).1 (hV' δ hδ).2
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hi1.sub hi2).abs (hi3.const_mul _)
      fun r => ?_)
    dsimp only
    rw [← integral_sub (hu1 r) (hu2 r), ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono ((hu1 r).sub (hu2 r)).abs
      ((hu3 r).const_mul _) fun u => abs_decoupledAt_prod_div_add_sub_le hθjoint hθ0 (lam N) w
        (hWu r u) (fun y => (hWf r u y).1) (fun j y => (hWf r u y).2 j) (hWC r u) hδ _)
  · -- Lemma 6.7.10 on the cavity side
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with δ hδ N
    have hlamR : (lam N : ℝ) * ((Fintype.card (ι N) - 1).choose (q + 1 - 1) : ℝ) ≤ γ₀ := by
      rw [Nat.add_sub_cancel]; exact_mod_cast hlam N
    have h := hK (ι N) (lam N) hlamR {a N} (by simp) (fun _ => 1) zero_le_one (fun _ => by simp)
      hδ.1 hδ.2
    simp only [one_mul] at h
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) h
    have hY := (integral_mul_exp_cavityLaw_pos_and_abs_le hθmeas hθ0 (gaussianReal 0 w) {a N}
      (fun J => (z.2 J).1) (fun J => (z.2 J).2)
      (fun I => if Disjoint I.val {a N} then 0 else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
      (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) (a N) (b N)
      (fun j => (hφ j).measurable) hφ1 hφb).1
    simp only [hφ1, one_mul] at hY ⊢
    rw [div_self hY.ne', abs_of_pos hY]
    have hd := add_pos hδ.1 hY
    rw [abs_of_nonneg (sub_nonneg.2 ((div_le_one hd).2 (by linarith [hδ.1])))]

/-- **Lemma 6.7.11.** Under the hypotheses of Theorem 6.7.8 and `p ≥ 2`, let the systems `ι N`
grow, with largest site `a N` (the cavity spin `ε = σ_{a N}`), another site `b N`, and
`lam N binom(|ι N| - 1, p - 1) ≤ γ₀`. For continuous `f_s` with `|f_s| ≤ 1`,
`E ∏_s ⟨f_s(σ_b) Av ℰ⟩ / ⟨Av ℰ⟩ - E ∏_s ⟨f_s(σ_b)⟩ → 0`, where `⟨·⟩` is the Gibbs average of
the system of the sites other than `a N`, with its own disorder (6.209). -/
theorem MarkLawSymmetric.tendsto_integral_cavity_prod_div_sub_integral_prod_gibbs
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] {q : ℕ} (hq : 1 ≤ q)
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric (q + 1) θ ν) {w : ℝ≥0}
    (hw : w ≠ 0) {R : Type*} [Fintype R] {f : R → ℝ → ℝ} (hf : ∀ s, Continuous (f s))
    (hfb : ∀ s x, |f s x| ≤ 1) (a b : ∀ N, ι N) (ha : ∀ N j, j ≤ a N)
    (hb : ∀ N, b N ∉ ({a N} : Finset (ι N)))
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ₀ : ℝ≥0}
    (hlam : ∀ N, lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0) ≤ γ₀) :
    Tendsto (fun N =>
      ∫ z : ({I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.val {a N}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} → ℕ × (ℕ → T)),
        ∏ s, (∫ σ, f s (σ (b N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)) /
          ∫ σ, exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2)
        ∂((Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} //
              ¬ Disjoint I.val {a N}} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν))) -
      ∫ ω, ∏ s, ∫ σ, f s (σ ⟨b N, hb N⟩) ∂dilutedGibbs (q + 1) θ w ω
        ∂dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  have h := hsym.tendsto_integral_cavity_prod_div_sub_decoupledAt_cloud hq hθm hθc hA hθ0 ν hM hw
    (φ := fun j x _ => Option.elim j 1 fun s => f s x)
    (fun j => by
      cases j with
      | none => exact continuous_const
      | some s => exact (hf s).comp continuous_fst)
    (fun x y => rfl)
    (fun j x y => by
      cases j with
      | none => simp
      | some s => exact hfb s x) a b ha hb hcard lam hlam
  refine h.congr fun N => ?_
  congr 1
  · simp only [Option.elim, one_mul]
  · simp_rw [decoupledAt_cloud_eq_integral_prod hθjoint hθ0 ν (lam N) w
      (fun s => (hf s).measurable) hfb]
    simp

end SpinGlasses

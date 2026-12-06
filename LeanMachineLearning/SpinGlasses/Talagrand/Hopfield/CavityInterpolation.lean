/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupled
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsReplicaAffineDerivative
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv

/-!
# The cavity interpolation of Talagrand, Section 4.6

Talagrand, *Spin Glasses*, Section 4.6, (4.180)–(4.187). Fix the cavity data: a finite set `α` of
cavity configurations `ρ` (the first `N - 1` spins) with cavity energy `A` (the book's
`-H_{N-1,M}`), field components `u_k(ρ)` for the patterns `k ∈ s` (the book's `n_k(ρ)`,
`2 ≤ k ≤ M`) and the pivot component `w(ρ)` (the book's `n₁(ρ)`). For `t ∈ [0, 1]`, a pattern row
`η` and a Gaussian `z`, `hopfieldCavityPath` is the probability on `α × ℤˣ` (cavity configuration
and last spin `ε`) tilted by
`A(ρ) + ε (β (√t ∑_{k ∈ s} η_k u_k(ρ) + √(1-t) a z + t w(ρ) + (1-t) μ) + h)`.

The book's interpolation (4.181) also contains independent Gaussians `ξ^ℓ`, one per replica, with
coefficient `√(1-t) √(ρ - r)`. They enter the exponent linearly, so they can be integrated out
exactly; for the four observables of Lemma 4.6.3 this replaces `ν_t(f_t)` by an average under
`hopfieldCavityPath` plus explicit terms `β (1 - t) b²` with `b² = ρ - r` (see the Section 4.6 plan,
Section 2.3). With `ξ` removed, the energy is bounded for fixed `η` and `z`, which is what the
replica derivative lemmas need.

* `hopfieldCavityPath`, `hopfieldCavityPath_def`: the path measure.
* `integral_hopfieldCavityPath_zero`: the endpoint `t = 0` for the four observables
  (Lemma 4.6.3 in the `ξ`-free form).
* `integral_gaussianReal_mul_integral_pi_hopfieldCavityPath`: Gaussian integration by parts in `z`
  for observables `Φ + Θ ĝ_t(σ^j)`.
* `hasDerivAt_integral_pi_hopfieldCavityPath`: the derivative in `t ∈ (0, 1)` at fixed `η, z`
  (Lemma 4.6.4 in the `ξ`-free form), for observables `Φ + Θ ĝ_t(σ^j)` with
  `ĝ_t = √t ∑_k η_k u_k + √(1-t) a z`.
* `hopfieldCavityPath_deriv_eq_sum_directions`, `hopfieldCavityBracket`,
  `hopfieldCavityMainTerm`: the derivative split into brackets of the directions `u_k` and `1`,
  and their integration by parts (`abs_integral_pi_hopfieldCavity_directions_sub_le`,
  `sum_hopfieldCavityMainTerm_sub_eq`).
* `continuousOn_integral_gaussianReal_integral_pi_hopfieldCavityPath`,
  `hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath`: the path averaged over `z` is
  continuous on `[0, 1]` and differentiable on `(0, 1)`;
  `exists_abs_integral_pi_hopfieldCavityPath_sub_le` is the resulting mean-value form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {α κ : Type*} [MeasurableSpace α]

/-- **The cavity path measure (Talagrand (4.181)–(4.182), with `ξ` integrated out).** The
probability on `α × ℤˣ` tilted by
`A(ρ) + ε (β (√t ∑_{k ∈ s} η_k u_k(ρ) + √(1-t) a z + t w(ρ) + (1-t) μ) + h)`. -/
noncomputable def hopfieldCavityPath (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ)
    (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ) : Measure (α × ℤˣ) :=
  Measure.count.tilted fun x => A x.1 + ((x.2 : ℤ) : ℝ) *
    (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h)

/-- The defining formula of `hopfieldCavityPath`, for rewriting. -/
theorem hopfieldCavityPath_def (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ)
    (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ) :
    hopfieldCavityPath A u w s β h μ a t η z =
      Measure.count.tilted fun x => A x.1 + ((x.2 : ℤ) : ℝ) *
        (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h) :=
  rfl

/-- **The bracket of one direction `v`** (Talagrand (4.194)–(4.197)): for a measure `P` on
`α × ℤˣ` (configuration, last spin), the average over `|R| + 1` replicas of
`β Ψ (∑_r ε_r v(ρ^r) - |R| ε_* v(ρ^*)) + Θ v(ρ^j)`, where `*` is a fresh replica. For the cavity
path and the observable `Ψ = Φ + Θ ĝ_t(σ^j)` this is the coefficient of the direction `v` in the
derivative (`hopfieldCavityPath_deriv_eq_sum_directions`). -/
noncomputable def hopfieldCavityBracket {R : Type*} [Fintype R] (P : Measure (α × ℤˣ)) (β : ℝ)
    (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R) (v : α → ℝ) : ℝ :=
  ∫ τ : Option R → α × ℤˣ,
    β * Ψ (fun r => τ (some r)) * (∑ r, (((τ (some r)).2 : ℤ) : ℝ) * v (τ (some r)).1 -
      Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * v (τ none).1)) +
      Θ (fun r => τ (some r)) * v (τ (some j)).1 ∂(Measure.pi fun _ => P)

theorem hopfieldCavityBracket_def {R : Type*} [Fintype R] (P : Measure (α × ℤˣ)) (β : ℝ)
    (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R) (v : α → ℝ) :
    hopfieldCavityBracket P β Ψ Θ j v = ∫ τ : Option R → α × ℤˣ,
      β * Ψ (fun r => τ (some r)) * (∑ r, (((τ (some r)).2 : ℤ) : ℝ) * v (τ (some r)).1 -
        Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * v (τ none).1)) +
        Θ (fun r => τ (some r)) * v (τ (some j)).1 ∂(Measure.pi fun _ => P) := rfl

/-- **The main term of one direction `v`**: with `X = ε v` and `F = Θ v(ρ^j)`,
`β (β (2 ⟨Ψ; X ⊗ X⟩_pair + D[Ψ; X²]) + 2 D[F; X])`, where `⟨·⟩_pair = replicaPairAverage` and
`D = replicaDiff`. Integration by parts of the bracket of `v` along its own direction produces it
(`integral_pi_option_hopfieldCavityBracket_eq`). -/
noncomputable def hopfieldCavityMainTerm {R : Type*} [Fintype R] [LinearOrder R]
    (P : Measure (α × ℤˣ)) (β : ℝ) (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R) (v : α → ℝ) : ℝ :=
  β * (β * (2 * replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * v x.1 *
      (((y.2 : ℤ) : ℝ) * v y.1)) +
    replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * v x.1 * (((x.2 : ℤ) : ℝ) * v x.1))) +
    2 * replicaDiff P (fun y => Θ y * v (y j).1) (fun x => ((x.2 : ℤ) : ℝ) * v x.1))

theorem hopfieldCavityMainTerm_def {R : Type*} [Fintype R] [LinearOrder R]
    (P : Measure (α × ℤˣ)) (β : ℝ) (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R) (v : α → ℝ) :
    hopfieldCavityMainTerm P β Ψ Θ j v =
      β * (β * (2 * replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * v x.1 *
          (((y.2 : ℤ) : ℝ) * v y.1)) +
        replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * v x.1 * (((x.2 : ℤ) : ℝ) * v x.1))) +
        2 * replicaDiff P (fun y => Θ y * v (y j).1) (fun x => ((x.2 : ℤ) : ℝ) * v x.1)) := rfl

/-- **The error integrand of the approximate integration by parts in `η_k`** (Talagrand
(4.203)–(4.210)). With `η_k` replaced by `x`, the path `P_x`, `U = ε β √t u_k`, its mean `m` and
centred moments `c_i` under `P_x`, `V = ∑_o U(σ^o) - (|R| + 1) m` over `|R| + 1` replicas and
`W = ∑_r ε_r u_k(ρ^r) - |R| ε_* u_k(ρ^*)`, this is the average of
`|Ψ̃| (|V|³ + 3 (|R| + 1) c₂ |V| + (|R| + 1) |c₃|) + 3 |β Θ W √t u_k(ρ^j)| (V² + (|R| + 1) c₂)`,
where `Ψ̃ = β Ψ W + Θ u_k(ρ^j)` is the bracket observable of `u_k` for `Ψ = Φ + Θ ĝ(σ^j)`.
It bounds the third derivative in `x` of the bracket average
(`hasDerivAt_integral_pi_count_tilted_affine`). -/
noncomputable def hopfieldCavitySignError [DecidableEq κ] {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) (k : κ) (x : ℝ) : ℝ :=
  let P := hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z
  let U : α × ℤˣ → ℝ := fun y => ((y.2 : ℤ) : ℝ) * (β * √t * u k y.1)
  let m := ∫ y, U y ∂P
  let c : ℕ → ℝ := fun i => ∫ y, (U y - m) ^ i ∂P
  let V : (Option R → α × ℤˣ) → ℝ := fun τ => ∑ o, U (τ o) - Fintype.card (Option R) * m
  let W : (Option R → α × ℤˣ) → ℝ := fun τ =>
    ∑ r, (((τ (some r)).2 : ℤ) : ℝ) * u k (τ (some r)).1 -
      Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * u k (τ none).1)
  let g : α × ℤˣ → ℝ := fun y =>
    √t * ∑ k' ∈ s, Function.update η k x k' * u k' y.1 + √(1 - t) * a * z
  ∫ τ, |(β * Φ (fun r => τ (some r)) * W τ + Θ (fun r => τ (some r)) * u k (τ (some j)).1) +
      β * Θ (fun r => τ (some r)) * W τ * g (τ (some j))| * (|V τ| ^ 3 +
      3 * Fintype.card (Option R) * c 2 * |V τ| + Fintype.card (Option R) * |c 3|) +
      3 * |β * Θ (fun r => τ (some r)) * W τ * (√t * u k (τ (some j)).1)| *
        (V τ ^ 2 + Fintype.card (Option R) * c 2) ∂(Measure.pi fun _ : Option R => P)

theorem hopfieldCavitySignError_def [DecidableEq κ] {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) (k : κ) (x : ℝ) :
    hopfieldCavitySignError A u w s β h μ a t η z Φ Θ j k x =
    let P := hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z
    let U : α × ℤˣ → ℝ := fun y => ((y.2 : ℤ) : ℝ) * (β * √t * u k y.1)
    let m := ∫ y, U y ∂P
    let c : ℕ → ℝ := fun i => ∫ y, (U y - m) ^ i ∂P
    let V : (Option R → α × ℤˣ) → ℝ := fun τ => ∑ o, U (τ o) - Fintype.card (Option R) * m
    let W : (Option R → α × ℤˣ) → ℝ := fun τ =>
      ∑ r, (((τ (some r)).2 : ℤ) : ℝ) * u k (τ (some r)).1 -
        Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * u k (τ none).1)
    let g : α × ℤˣ → ℝ := fun y =>
      √t * ∑ k' ∈ s, Function.update η k x k' * u k' y.1 + √(1 - t) * a * z
    ∫ τ, |(β * Φ (fun r => τ (some r)) * W τ + Θ (fun r => τ (some r)) * u k (τ (some j)).1) +
        β * Θ (fun r => τ (some r)) * W τ * g (τ (some j))| * (|V τ| ^ 3 +
        3 * Fintype.card (Option R) * c 2 * |V τ| + Fintype.card (Option R) * |c 3|) +
        3 * |β * Θ (fun r => τ (some r)) * W τ * (√t * u k (τ (some j)).1)| *
          (V τ ^ 2 + Fintype.card (Option R) * c 2) ∂(Measure.pi fun _ : Option R => P) := rfl

/-- The observable `φ + θ (√t S + √(1-t) a z)` of the cavity path is bounded by
`C_φ + C_θ (B + |a| |z|)` for `t ∈ [0, 1]`. -/
theorem abs_add_mul_sqrt_add_sqrt_le {φ θ S a z Cφ Cθ B t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : |φ| ≤ Cφ) (hθ : |θ| ≤ Cθ) (hS : |S| ≤ B) :
    |φ + θ * (√t * S + √(1 - t) * a * z)| ≤ Cφ + Cθ * (B + |a| * |z|) := by
  have h1 : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  have h2 : √(1 - t) ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith [ht.1] : 1 - t ≤ 1)
  have hB : 0 ≤ B := (abs_nonneg S).trans hS
  have hθ0 : 0 ≤ Cθ := (abs_nonneg θ).trans hθ
  refine (abs_add_le _ _).trans (add_le_add hφ ?_)
  rw [abs_mul]
  refine mul_le_mul hθ ((abs_add_le _ _).trans ?_) (abs_nonneg _) hθ0
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine add_le_add ((mul_le_mul h1 hS (abs_nonneg _) zero_le_one).trans_eq (one_mul B)) ?_
  rw [mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) h2)

/-- The field derivative `S / (2√t) - a z / (2√(1-t))` is bounded by `(B + |a| |z|) / (2√δ)`
when `δ ≤ t`, `δ ≤ 1 - t` and `|S| ≤ B`. -/
theorem abs_div_two_sqrt_sub_div_two_sqrt_le {S a z B t δ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hδt' : δ ≤ 1 - t) (hS : |S| ≤ B) :
    |S / (2 * √t) - a * z / (2 * √(1 - t))| ≤ 1 / (2 * √δ) * (B + |a| * |z|) := by
  have ht : 0 < t := hδ.trans_le hδt
  have ht' : 0 < 1 - t := hδ.trans_le hδt'
  have hB : 0 ≤ B := (abs_nonneg S).trans hS
  have k1 : 1 / (2 * √t) ≤ 1 / (2 * √δ) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have k2 : 1 / (2 * √(1 - t)) ≤ 1 / (2 * √δ) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  calc |S / (2 * √t) - a * z / (2 * √(1 - t))|
      ≤ |S / (2 * √t)| + |a * z / (2 * √(1 - t))| := abs_sub _ _
    _ = |S| * (1 / (2 * √t)) + |a| * |z| * (1 / (2 * √(1 - t))) := by
        rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √t),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * √(1 - t)), abs_mul]
        ring
    _ ≤ B * (1 / (2 * √δ)) + |a| * |z| * (1 / (2 * √δ)) :=
        add_le_add (mul_le_mul hS k1 (by positivity) hB) (mul_le_mul_of_nonneg_left k2
          (by positivity))
    _ = _ := by ring

variable [Finite α] [MeasurableSingletonClass α]

instance [Nonempty α] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ)
    (η : κ → ℝ) (z : ℝ) : IsProbabilityMeasure (hopfieldCavityPath A u w s β h μ a t η z) := by
  rw [hopfieldCavityPath_def]
  infer_instance

omit [Finite α] [MeasurableSingletonClass α] in
/-- At `t = 0` the cavity path is the decoupled tilt `A(ρ) + ε Y` with `Y = β a z + β μ + h`. -/
theorem hopfieldCavityPath_zero (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ)
    (β h μ a : ℝ) (η : κ → ℝ) (z : ℝ) :
    hopfieldCavityPath A u w s β h μ a 0 η z =
      Measure.count.tilted fun x => A x.1 + ((x.2 : ℤ) : ℝ) * (β * a * z + (β * μ + h)) := by
  rw [hopfieldCavityPath_def]
  congr 1
  funext x
  simp only [Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, one_mul, zero_add]
  ring

omit [Finite α] [MeasurableSingletonClass α] in
/-- At `t = 1` the cavity path is the tilt `A(ρ) + ε (β (∑_{k ∈ s} η_k u_k(ρ) + w(ρ)) + h)`,
which is the Gibbs measure of (4.178) (`hopfieldGibbs_option_eq`). -/
theorem hopfieldCavityPath_one (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ)
    (β h μ a : ℝ) (η : κ → ℝ) (z : ℝ) :
    hopfieldCavityPath A u w s β h μ a 1 η z =
      Measure.count.tilted fun x => A x.1 + ((x.2 : ℤ) : ℝ) *
        (β * (∑ k ∈ s, η k * u k x.1 + w x.1) + h) := by
  rw [hopfieldCavityPath_def]
  congr 1
  funext x
  simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero]

variable [Nonempty α]

/-- **The endpoint `t = 0` (Talagrand, Lemma 4.6.3, with `ξ` integrated out).** With
`Y = β a z + β μ + h` and two replicas of `hopfieldCavityPath` at `t = 0`, whose field is
`ĝ₀ = a z` in both replicas:
(a) `E ⟨ε¹⟩ = E tanh Y`; (b) `E ⟨ε¹ε²⟩ = E tanh² Y`;
(c) `E ⟨ε¹ a z⟩ + β b² = β b² + β a² (1 - E tanh² Y)`;
(d) `E ⟨ε¹ a z⟩ + β b² E ⟨ε¹ε²⟩ = β b² E tanh² Y + β a² (1 - E tanh² Y)`.
These are (4.184)–(4.187), the book's `q` in (4.187) being `E tanh² Y` at this point. -/
theorem integral_hopfieldCavityPath_zero (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a b : ℝ) (η : κ → ℝ) :
    let ν : ℝ → Measure (Fin 2 → α × ℤˣ) := fun z =>
      Measure.pi fun _ => hopfieldCavityPath A u w s β h μ a 0 η z
    let Y : ℝ → ℝ := fun z => β * a * z + (β * μ + h)
    ∫ z, ∫ x, (((x 0).2 : ℤ) : ℝ) ∂(ν z) ∂(gaussianReal 0 1) =
        ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1) ∧
      ∫ z, ∫ x, (((x 0).2 : ℤ) : ℝ) * (((x 1).2 : ℤ) : ℝ) ∂(ν z) ∂(gaussianReal 0 1) =
        ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1) ∧
      (∫ z, ∫ x, (((x 0).2 : ℤ) : ℝ) * (a * z) ∂(ν z) ∂(gaussianReal 0 1)) + β * b ^ 2 =
        β * b ^ 2 + β * a ^ 2 * (1 - ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)) ∧
      (∫ z, ∫ x, (((x 0).2 : ℤ) : ℝ) * (a * z) ∂(ν z) ∂(gaussianReal 0 1)) +
          β * b ^ 2 * ∫ z, ∫ x, (((x 0).2 : ℤ) : ℝ) * (((x 1).2 : ℤ) : ℝ) ∂(ν z)
            ∂(gaussianReal 0 1) =
        β * b ^ 2 * (∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)) +
          β * a ^ 2 * (1 - ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)) := by
  intro ν Y
  -- the replica averages at fixed `z`, by the decoupled-spin factorization
  have hspin : ∀ (z : ℝ) (I : Finset (Fin 2)),
      ∫ x, ∏ r ∈ I, (((x r).2 : ℤ) : ℝ) ∂(ν z) = Real.tanh (Y z) ^ I.card := fun z I => by
    have h := integral_pi_count_tilted_decoupled_spin A (Y z) (fun _ => (1 : ℝ)) I
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, probReal_univ] at h
    simpa only [ν, hopfieldCavityPath_zero, Y] using h
  have h1 : ∀ z, ∫ x, (((x 0).2 : ℤ) : ℝ) ∂(ν z) = Real.tanh (Y z) := fun z => by
    simpa using hspin z {0}
  have h2 : ∀ z, ∫ x, (((x 0).2 : ℤ) : ℝ) * (((x 1).2 : ℤ) : ℝ) ∂(ν z) = Real.tanh (Y z) ^ 2 :=
    fun z => by simpa [Fin.prod_univ_two] using hspin z Finset.univ
  have h3 : ∀ z, ∫ x, (((x 0).2 : ℤ) : ℝ) * (a * z) ∂(ν z) = a * (z * Real.tanh (Y z)) :=
    fun z => by rw [integral_mul_const, h1]; ring
  have hstein : ∫ z, a * (z * Real.tanh (Y z)) ∂(gaussianReal 0 1) =
      β * a ^ 2 * (1 - ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)) := by
    rw [integral_const_mul, integral_id_mul_tanh_affine_gaussianReal,
      integral_sub (integrable_const 1)
        (integrable_id_mul_tanh_and_tanh_sq_gaussianReal (β * a) (β * μ + h)).2]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    ring
  simp_rw [h1, h2, h3, hstein]
  exact ⟨trivial, trivial, by ring, by ring⟩

/-- **The derivative of the cavity interpolation (Talagrand, Lemma 4.6.4, with `ξ` integrated
out).** At fixed `η` and `z`, for `t ∈ (0, 1)` and an observable `Φ + Θ ĝ_t(σ^j)` of `R` replicas,
where `ĝ_t = √t ∑_{k ∈ s} η_k u_k + √(1-t) a z` is the field of replica `j`, the derivative of its
average is `⟨Θ ĝ_t'(σ^j)⟩` (the book's term I) plus the covariance of the observable with
`∑_r ε_r β (ĝ_t'(σ^r) + w(ρ^r) - μ)` (the terms II and III), written with a fresh replica as
`⟨Ψ (∑_r E'(σ^r) - |R| ⟨E'⟩)⟩`. Here `ĝ_t' = ∑_k η_k u_k / (2√t) - a z / (2√(1-t))` (4.193). -/
theorem hasDerivAt_integral_pi_hopfieldCavityPath {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ) (η : κ → ℝ) (z : ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let g : ℝ → α × ℤˣ → ℝ := fun t x => √t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z
    let g' : α × ℤˣ → ℝ := fun x =>
      (∑ k ∈ s, η k * u k x.1) / (2 * √t) - a * z / (2 * √(1 - t))
    let E' : α × ℤˣ → ℝ := fun x => ((x.2 : ℤ) : ℝ) * (β * (g' x + w x.1 - μ))
    HasDerivAt (fun t => ∫ y, Φ y + Θ y * g t (y j)
        ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t η z))
      ((∫ y, (Φ y + Θ y * g t (y j)) * (∑ r, E' (y r) -
          Fintype.card R * ∫ x, E' x ∂(hopfieldCavityPath A u w s β h μ a t η z))
          ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t η z)) +
        ∫ y, Θ y * g' (y j)
          ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t η z)) t := by
  intro g g' E'
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hsq : HasDerivAt (fun t => √t) (1 / (2 * √t)) t := by
    simpa using Real.hasDerivAt_sqrt ht0.ne'
  have hsq1 : HasDerivAt (fun t => √(1 - t)) (-(1 / (2 * √(1 - t)))) t := by
    have := (Real.hasDerivAt_sqrt h1t.ne').comp t ((hasDerivAt_id t).const_sub 1)
    simpa [Function.comp_def] using this
  have hg : ∀ x, HasDerivAt (fun t => g t x) (g' x) t := fun x => by
    have := (hsq.mul_const (∑ k ∈ s, η k * u k x.1)).add ((hsq1.mul_const a).mul_const z)
    convert this using 1
    simp only [g']
    ring
  have hf : ∀ x : α × ℤˣ, HasDerivAt (fun t => A x.1 + ((x.2 : ℤ) : ℝ) *
      (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h))
      (E' x) t := fun x => by
    have hlin : HasDerivAt (fun t => t * w x.1 + (1 - t) * μ) (w x.1 - μ) t := by
      have := ((hasDerivAt_id t).mul_const (w x.1 - μ)).add_const μ
      convert this using 1
      · funext t
        simp only [id]
        ring
      · simp only [one_mul]
    have := ((((hg x).add hlin).const_mul β).add_const h).const_mul ((x.2 : ℤ) : ℝ)
      |>.const_add (A x.1)
    convert this using 1
    · funext t
      simp only [g, Pi.add_apply]
      ring
    · simp only [E']
      ring
  simp only [hopfieldCavityPath_def]
  exact hasDerivAt_integral_pi_count_tilted_path_moving (fun t y => Φ y + Θ y * g t (y j))
    (fun y => Θ y * g' (y j)) _ E' t (fun y => ((hg (y j)).const_mul (Θ y)).const_add (Φ y)) hf

omit [Finite α] [MeasurableSingletonClass α] [Nonempty α] in
/-- The cavity path is an affine tilt in `z`: the energy at `z = 0` plus `z ε β √(1-t) a`. -/
theorem hopfieldCavityPath_eq_tilted_affine (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ) :
    hopfieldCavityPath A u w s β h μ a t η z =
      Measure.count.tilted fun x => (A x.1 + ((x.2 : ℤ) : ℝ) *
        (β * (√t * ∑ k ∈ s, η k * u k x.1 + t * w x.1 + (1 - t) * μ) + h)) +
        z * (((x.2 : ℤ) : ℝ) * (β * √(1 - t) * a)) := by
  rw [hopfieldCavityPath_def]
  congr 1
  funext x
  ring

/-- **Gaussian integration by parts in `z` for the cavity path.** For an observable
`Φ + Θ ĝ_t(σ^j)` of `R` replicas, with `ĝ_t = √t ∑_k η_k u_k + √(1-t) a z`,
`E_z z ⟨Φ + Θ ĝ_t(σ^j)⟩ = E_z ⟨(Φ + Θ ĝ_t(σ^j)) β √(1-t) a (∑_r ε_r - |R| ⟨ε⟩) + Θ √(1-t) a⟩`:
`z` enters the energy through `ε β √(1-t) a z` and the observable through `Θ √(1-t) a z`. -/
theorem integral_gaussianReal_mul_integral_pi_hopfieldCavityPath {R : Type*} [Fintype R]
    (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) :
    let ν : ℝ → Measure (R → α × ℤˣ) := fun z =>
      Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t η z
    let g : ℝ → α × ℤˣ → ℝ := fun z x => √t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z
    ∫ z, z * ∫ y, Φ y + Θ y * g z (y j) ∂(ν z) ∂(gaussianReal 0 1) =
      ∫ z, ∫ y, (Φ y + Θ y * g z (y j)) * (β * √(1 - t) * a *
          (∑ r, (((y r).2 : ℤ) : ℝ) - Fintype.card R *
            ∫ x, ((x.2 : ℤ) : ℝ) ∂(hopfieldCavityPath A u w s β h μ a t η z))) +
        Θ y * (√(1 - t) * a) ∂(ν z) ∂(gaussianReal 0 1) := by
  intro ν g
  have h := integral_gaussianReal_mul_integral_pi_count_tilted_affine
    (fun x : α × ℤˣ => A x.1 + ((x.2 : ℤ) : ℝ) *
      (β * (√t * ∑ k ∈ s, η k * u k x.1 + t * w x.1 + (1 - t) * μ) + h))
    (fun x => ((x.2 : ℤ) : ℝ) * (β * √(1 - t) * a))
    (fun y => Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1)) (fun y => Θ y * (√(1 - t) * a))
  simp only [integral_mul_const] at h
  simp only [ν, g, hopfieldCavityPath_eq_tilted_affine]
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans
    (h.trans (integral_congr_ae (ae_of_all _ fun z => ?_)))
  · congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  · exact integral_congr_ae (ae_of_all _ fun y => by beta_reduce; rw [← Finset.sum_mul]; ring)

omit [Finite α] [MeasurableSingletonClass α] [Nonempty α] in
/-- Replacing one sign `η_k`, `k ∈ s`, by `x` in a sum over `s` splits off `x g_k`. -/
theorem sum_update_mul_eq_add_sum_erase {s : Finset κ} {k : κ} (hk : k ∈ s) (η g : κ → ℝ)
    (x : ℝ) [DecidableEq κ] :
    ∑ k' ∈ s, Function.update η k x k' * g k' = x * g k + ∑ k' ∈ s.erase k, η k' * g k' := by
  rw [← s.add_sum_erase _ hk, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun k' hk' => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]

omit [Finite α] [MeasurableSingletonClass α] [Nonempty α] in
/-- **The cavity path is an affine tilt in each sign `η_k`, `k ∈ s`.** With `η_k` replaced by
`x`, the energy is the energy without the `k`-th term plus `x ε β √t u_k`. -/
theorem hopfieldCavityPath_update_eq_tilted_affine [DecidableEq κ] (A : α → ℝ) (u : κ → α → ℝ)
    (w : α → ℝ) {s : Finset κ} (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ) {k : κ} (hk : k ∈ s)
    (x : ℝ) :
    hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z =
      Measure.count.tilted fun y => (A y.1 + ((y.2 : ℤ) : ℝ) *
        (β * (√t * ∑ k' ∈ s.erase k, η k' * u k' y.1 + √(1 - t) * a * z + t * w y.1 +
          (1 - t) * μ) + h)) + x * (((y.2 : ℤ) : ℝ) * (β * √t * u k y.1)) := by
  rw [hopfieldCavityPath_def]
  congr 1
  funext y
  rw [sum_update_mul_eq_add_sum_erase hk η (fun k' => u k' y.1)]
  ring

/-- **Approximate integration by parts in a sign `η_k` for the cavity path** (Talagrand
(4.201)–(4.203), the error term of (4.199)). Fix `k ∈ s` and an observable `Φ + Θ ĝ(σ^j)` of `R`
replicas. As a function of `x = η_k ∈ [-1, 1]` the path is the affine tilt by
`U = ε β √t u_k` and the observable is affine with slope `Θ √t u_k(σ^j)`, so for a uniform sign
`η_k` the identity `E η_k ⟨Ψ⟩ = E ⟨Ψ V + Θ √t u_k(σ^j)⟩` holds up to `C / 3`, where
`V = ∑_r U(σ^r) - |R| ⟨U⟩` and `C` bounds the third-derivative integrand on `[-1, 1]`. -/
theorem abs_integral_units_mul_integral_pi_hopfieldCavityPath_sub_le [DecidableEq κ]
    {R : Type*} [Fintype R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) {s : Finset κ}
    (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ) {k : κ} (hk : k ∈ s) (Φ Θ : (R → α × ℤˣ) → ℝ)
    (j : R) {C : ℝ} :
    let U : α × ℤˣ → ℝ := fun y => ((y.2 : ℤ) : ℝ) * (β * √t * u k y.1)
    let P : ℝ → Measure (α × ℤˣ) := fun x =>
      hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z
    let m : ℝ → ℝ := fun x => ∫ y, U y ∂(P x)
    let c : ℕ → ℝ → ℝ := fun i x => ∫ y, (U y - m x) ^ i ∂(P x)
    let V : ℝ → (R → α × ℤˣ) → ℝ := fun x σ => ∑ r, U (σ r) - Fintype.card R * m x
    let g : ℝ → α × ℤˣ → ℝ := fun x y =>
      √t * ∑ k' ∈ s, Function.update η k x k' * u k' y.1 + √(1 - t) * a * z
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∫ σ, |Φ σ + Θ σ * g x (σ j)| * (|V x σ| ^ 3 +
        3 * Fintype.card R * c 2 x * |V x σ| + Fintype.card R * |c 3 x|) +
        3 * |Θ σ * (√t * u k (σ j).1)| * (V x σ ^ 2 + Fintype.card R * c 2 x)
          ∂(Measure.pi fun _ : R => P x) ≤ C) →
    |∫ e, ((e : ℤ) : ℝ) * ∫ σ, Φ σ + Θ σ * g ((e : ℤ) : ℝ) (σ j)
          ∂(Measure.pi fun _ : R => P ((e : ℤ) : ℝ)) ∂(uniformOn (Set.univ : Set ℤˣ)) -
      ∫ e, ∫ σ, (Φ σ + Θ σ * g ((e : ℤ) : ℝ) (σ j)) * V ((e : ℤ) : ℝ) σ +
          Θ σ * (√t * u k (σ j).1) ∂(Measure.pi fun _ : R => P ((e : ℤ) : ℝ))
        ∂(uniformOn (Set.univ : Set ℤˣ))| ≤ C / 3 := by
  intro U P m c V g hC
  have hobs : ∀ x σ, Φ σ + Θ σ * g x (σ j) =
      (Φ σ + Θ σ * (√t * ∑ k' ∈ s.erase k, η k' * u k' (σ j).1 + √(1 - t) * a * z)) +
        x * (Θ σ * (√t * u k (σ j).1)) := fun x σ => by
    simp only [g, sum_update_mul_eq_add_sum_erase hk η (fun k' => u k' (σ j).1)]
    ring
  have key := abs_integral_units_mul_integral_pi_count_tilted_affine_sub_le (R := R) (C := C)
    (fun y : α × ℤˣ => A y.1 + ((y.2 : ℤ) : ℝ) *
      (β * (√t * ∑ k' ∈ s.erase k, η k' * u k' y.1 + √(1 - t) * a * z + t * w y.1 +
        (1 - t) * μ) + h)) U
    (fun σ => Φ σ + Θ σ * (√t * ∑ k' ∈ s.erase k, η k' * u k' (σ j).1 + √(1 - t) * a * z))
    (fun σ => Θ σ * (√t * u k (σ j).1))
  simp only [hobs] at hC ⊢
  simp only [V, c, m, P, hopfieldCavityPath_update_eq_tilted_affine A u w β h μ a t η z hk]
    at hC ⊢
  exact key hC

/-- **The derivative of the cavity interpolation, split into directions** (Talagrand
(4.194)–(4.197), before integration by parts). The derivative of
`hasDerivAt_integral_pi_hopfieldCavityPath` for the observable `Ψ = Φ + Θ ĝ_t(σ^j)` is
`∑_{k ∈ s} η_k / (2√t) T(u_k) - a z / (2√(1-t)) T(1) + β D[Ψ; ε (w - μ)]`, where for a direction
`v` the bracket `T(v) = ⟨β Ψ (∑_r ε_r v(ρ^r) - |R| ε_* v(ρ^*)) + Θ v(ρ^j)⟩` is an average over
`|R| + 1` replicas (`*` is a fresh replica) and `D = replicaDiff`. The brackets `T(u_k)` are
integrated by parts in `η_k` and `T(1)` in `z`; the last term is the book's III. -/
theorem hopfieldCavityPath_deriv_eq_sum_directions {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) :
    let P := hopfieldCavityPath A u w s β h μ a t η z
    let g : α × ℤˣ → ℝ := fun x => √t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z
    let Ψ : (R → α × ℤˣ) → ℝ := fun y => Φ y + Θ y * g (y j)
    let g' : α × ℤˣ → ℝ := fun x =>
      (∑ k ∈ s, η k * u k x.1) / (2 * √t) - a * z / (2 * √(1 - t))
    let E' : α × ℤˣ → ℝ := fun x => ((x.2 : ℤ) : ℝ) * (β * (g' x + w x.1 - μ))
    (∫ y, Ψ y * (∑ r, E' (y r) - Fintype.card R * ∫ x, E' x ∂P) ∂(Measure.pi fun _ => P)) +
        ∫ y, Θ y * g' (y j) ∂(Measure.pi fun _ => P) =
      ∑ k ∈ s, η k / (2 * √t) * hopfieldCavityBracket P β Ψ Θ j (u k) -
          a * z / (2 * √(1 - t)) * hopfieldCavityBracket P β Ψ Θ j (fun _ => 1) +
        β * replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ)) := by
  intro P g Ψ g' E'
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite Ψ
  have hΨ : AEStronglyMeasurable Ψ (Measure.pi fun _ : R => P) :=
    (measurable_of_finite Ψ).aestronglyMeasurable
  have hsome : ∀ G : (R → α × ℤˣ) → ℝ, ∫ τ : Option R → α × ℤˣ, G (fun r => τ (some r))
      ∂(Measure.pi fun _ => P) = ∫ σ, G σ ∂(Measure.pi fun _ : R => P) := fun G =>
    integral_pi_comp_injective P (Option.some_injective R) G
      (measurable_of_finite G).aestronglyMeasurable
  have hT : ∀ v : α → ℝ, hopfieldCavityBracket P β Ψ Θ j v =
      β * replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * v x.1) +
      ∫ y, Θ y * v (y j).1 ∂(Measure.pi fun _ : R => P) := fun v => by
    rw [hopfieldCavityBracket_def]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      replicaDiff_eq_integral_of_integrable P Ψ _ fun _ => Integrable.of_finite,
      ← integral_const_mul, hsome (fun y => Θ y * v (y j).1)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun τ => by ring)
  have hE' : E' = fun x => ∑ k ∈ s, η k / (2 * √t) * (β * (((x.2 : ℤ) : ℝ) * u k x.1)) +
      ((-(a * z / (2 * √(1 - t)))) * (β * (((x.2 : ℤ) : ℝ) * 1)) +
        β * (((x.2 : ℤ) : ℝ) * (w x.1 - μ))) := funext fun x => by
    have hs : ∑ k ∈ s, η k / (2 * √t) * (β * (((x.2 : ℤ) : ℝ) * u k x.1)) =
        β * ((x.2 : ℤ) : ℝ) * ((∑ k ∈ s, η k * u k x.1) / (2 * √t)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [E', g']
    rw [hs]
    ring
  have hg' : ∀ y : R → α × ℤˣ, Θ y * g' (y j) = ∑ k ∈ s, η k / (2 * √t) * (Θ y * u k (y j).1) +
      (-(a * z / (2 * √(1 - t)))) * (Θ y * 1) := fun y => by
    have hs : ∑ k ∈ s, η k / (2 * √t) * (Θ y * u k (y j).1) =
        Θ y * ((∑ k ∈ s, η k * u k (y j).1) / (2 * √t)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [g']
    rw [hs]
    ring
  rw [← replicaDiff_eq_integral_sub_card_mul, hE', replicaDiff_add P Ψ hΨ hC Integrable.of_finite
    Integrable.of_finite, replicaDiff_add P Ψ hΨ hC Integrable.of_finite Integrable.of_finite,
    replicaDiff_finset_sum P Ψ hΨ hC s _ fun _ _ => Integrable.of_finite]
  simp only [replicaDiff_const_mul, hg']
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp only [integral_const_mul, hT, mul_add, Finset.sum_add_distrib]
  ring

omit [Nonempty α] in
/-- **Integration by parts of a bracket along its own direction**, the algebraic part: the
covariance of the bracket observable of `v` with `c β (∑_o ε_o v(ρ^o) - (|R| + 1) ⟨ε v⟩)`, plus the
term `β Θ W c v(ρ^j)` from the moving observable, is `c` times the main term of `v`. -/
theorem integral_pi_option_hopfieldCavityBracket_eq {R : Type*} [Fintype R] [LinearOrder R]
    (P : Measure (α × ℤˣ)) [IsProbabilityMeasure P] (β c : ℝ) (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    (v : α → ℝ) :
    let W : (Option R → α × ℤˣ) → ℝ := fun τ =>
      ∑ r, (((τ (some r)).2 : ℤ) : ℝ) * v (τ (some r)).1 -
        Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * v (τ none).1)
    ∫ τ : Option R → α × ℤˣ,
        (β * Ψ (fun r => τ (some r)) * W τ + Θ (fun r => τ (some r)) * v (τ (some j)).1) *
          (c * β * (∑ o, (((τ o).2 : ℤ) : ℝ) * v (τ o).1 -
            (Fintype.card R + 1) * ∫ x, ((x.2 : ℤ) : ℝ) * v x.1 ∂P)) +
        β * Θ (fun r => τ (some r)) * W τ * (c * v (τ (some j)).1)
        ∂(Measure.pi fun _ => P) = c * hopfieldCavityMainTerm P β Ψ Θ j v := by
  intro W
  rw [hopfieldCavityMainTerm_def, ← integral_pi_option_replicaDiff_affine_eq P Ψ
    (fun y => Θ y * v (y j).1) (fun x => ((x.2 : ℤ) : ℝ) * v x.1) β, ← integral_const_mul β,
    ← integral_const_mul c]
  exact integral_congr_ae (ae_of_all _ fun τ => by simp only [W]; ring)


/-- **Gaussian integration by parts of the `z`-bracket** (Talagrand (4.199) in `z`, exact). For the
observable `Ψ_z = Φ + Θ ĝ_t(σ^j)`, `E_z z T_z(1) = √(1-t) a E_z M_z(1)`, where `T` is
`hopfieldCavityBracket` and `M` is `hopfieldCavityMainTerm` for the direction `1`. -/
theorem integral_gaussianReal_mul_hopfieldCavityBracket_one {R : Type*} [Fintype R]
    [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ)
    (η : κ → ℝ) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) :
    let P : ℝ → Measure (α × ℤˣ) := fun z => hopfieldCavityPath A u w s β h μ a t η z
    let Ψ : ℝ → (R → α × ℤˣ) → ℝ := fun z y =>
      Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 + √(1 - t) * a * z)
    ∫ z, z * hopfieldCavityBracket (P z) β (Ψ z) Θ j (fun _ => 1) ∂(gaussianReal 0 1) =
      √(1 - t) * a * ∫ z, hopfieldCavityMainTerm (P z) β (Ψ z) Θ j (fun _ => 1)
        ∂(gaussianReal 0 1) := by
  intro P Ψ
  let W : (Option R → α × ℤˣ) → ℝ := fun τ =>
    ∑ r, (((τ (some r)).2 : ℤ) : ℝ) * 1 - Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * 1)
  have key := integral_gaussianReal_mul_integral_pi_hopfieldCavityPath (R := Option R) A u w s β
    h μ a t η (fun τ => β * Φ (fun r => τ (some r)) * W τ + Θ (fun r => τ (some r)) * 1)
    (fun τ => β * Θ (fun r => τ (some r)) * W τ) (some j)
  rw [← integral_const_mul (√(1 - t) * a)]
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans
    (key.trans (integral_congr_ae (ae_of_all _ fun z => ?_)))
  · congr 1
    rw [hopfieldCavityBracket_def]
    exact integral_congr_ae (ae_of_all _ fun τ => by simp only [Ψ, W]; ring)
  · beta_reduce
    rw [← integral_pi_option_hopfieldCavityBracket_eq]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [Ψ, W, P, Fintype.card_option, Nat.cast_add, Nat.cast_one, mul_one]
    ring

/-- **Approximate integration by parts of the `η_k`-bracket** (Talagrand (4.199)–(4.203)). For
`k ∈ s` and a uniform sign `η_k`, `E η_k T(u_k) = √t E M(u_k)` up to `C / 3`, where `C` bounds the
third-derivative integrand of `abs_integral_units_mul_integral_pi_hopfieldCavityPath_sub_le` for
the bracket observable of `u_k` over `|R| + 1` replicas. -/
theorem abs_integral_units_mul_hopfieldCavityBracket_sub_le [DecidableEq κ] {R : Type*}
    [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) {s : Finset κ}
    (β h μ a t : ℝ) (η : κ → ℝ) (z : ℝ) {k : κ} (hk : k ∈ s) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    {C : ℝ} :
    let P : ℝ → Measure (α × ℤˣ) := fun x =>
      hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z
    let Ψ : ℝ → (R → α × ℤˣ) → ℝ := fun x y => Φ y + Θ y *
      (√t * ∑ k' ∈ s, Function.update η k x k' * u k' (y j).1 + √(1 - t) * a * z)
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, hopfieldCavitySignError A u w s β h μ a t η z Φ Θ j k x ≤ C) →
    |∫ e, ((e : ℤ) : ℝ) * hopfieldCavityBracket (P ((e : ℤ) : ℝ)) β (Ψ ((e : ℤ) : ℝ)) Θ j (u k)
          ∂(uniformOn (Set.univ : Set ℤˣ)) -
      √t * ∫ e, hopfieldCavityMainTerm (P ((e : ℤ) : ℝ)) β (Ψ ((e : ℤ) : ℝ)) Θ j (u k)
          ∂(uniformOn (Set.univ : Set ℤˣ))| ≤ C / 3 := by
  intro P Ψ hC
  let W : (Option R → α × ℤˣ) → ℝ := fun τ =>
    ∑ r, (((τ (some r)).2 : ℤ) : ℝ) * u k (τ (some r)).1 -
      Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * u k (τ none).1)
  have key := abs_integral_units_mul_integral_pi_hopfieldCavityPath_sub_le (R := Option R) (C := C)
    A u w β h μ a t η z hk
    (fun τ => β * Φ (fun r => τ (some r)) * W τ + Θ (fun r => τ (some r)) * u k (τ (some j)).1)
    (fun τ => β * Θ (fun r => τ (some r)) * W τ) (some j)
  have hm : ∀ x, ∫ y, ((y.2 : ℤ) : ℝ) * (β * √t * u k y.1) ∂(P x) =
      β * √t * ∫ y, ((y.2 : ℤ) : ℝ) * u k y.1 ∂(P x) := fun x => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  have h1 := key hC
  rw [← integral_const_mul]
  refine le_of_eq_of_le (congrArg abs ?_) h1
  congr 1
  · exact integral_congr_ae (ae_of_all _ fun e => by
      beta_reduce
      rw [hopfieldCavityBracket_def]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun τ => by simp only [Ψ]; ring))
  · refine integral_congr_ae (ae_of_all _ fun e => ?_)
    beta_reduce
    rw [← integral_pi_option_hopfieldCavityBracket_eq]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have hsum : ∑ o, (((τ o).2 : ℤ) : ℝ) * (β * √t * u k (τ o).1) =
        β * √t * ∑ o, (((τ o).2 : ℤ) : ℝ) * u k (τ o).1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [P] at hm
    simp only [hm, hsum, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    ring


/-- The bracket of the cavity path, and the bracket times `z`, are integrable against the
standard Gaussian in `z`: the path is an affine tilt in `z` and the bracket observable is affine in
`z` (`integrable_integral_pi_count_tilted_of_affine`). -/
theorem integrable_hopfieldCavityBracket {R : Type*} [Fintype R] (A : α → ℝ) (u : κ → α → ℝ)
    (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    (v : α → ℝ) :
    let P : ℝ → Measure (α × ℤˣ) := fun z => hopfieldCavityPath A u w s β h μ a t η z
    let Ψ : ℝ → (R → α × ℤˣ) → ℝ := fun z y =>
      Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 + √(1 - t) * a * z)
    Integrable (fun z => hopfieldCavityBracket (P z) β (Ψ z) Θ j v) (gaussianReal 0 1) ∧
      Integrable (fun z => z * hopfieldCavityBracket (P z) β (Ψ z) Θ j v) (gaussianReal 0 1) := by
  intro P Ψ
  let E : ℝ → α × ℤˣ → ℝ := fun z x => A x.1 + ((x.2 : ℤ) : ℝ) *
    (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h)
  let Ψ' : ℝ → (Option R → α × ℤˣ) → ℝ := fun z τ =>
    β * Ψ z (fun r => τ (some r)) * (∑ r, (((τ (some r)).2 : ℤ) : ℝ) * v (τ (some r)).1 -
      Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * v (τ none).1)) +
      Θ (fun r => τ (some r)) * v (τ (some j)).1
  have hE : ∀ y x, E y x = E 0 x + y * (E 1 x - E 0 x) := fun y x => by simp only [E]; ring
  have hΨ : ∀ y τ, Ψ' y τ = Ψ' 0 τ + y * (Ψ' 1 τ - Ψ' 0 τ) := fun y τ => by
    simp only [Ψ', Ψ]; ring
  exact ⟨integrable_integral_pi_count_tilted_of_affine E Ψ' hE hΨ,
    integrable_mul_integral_pi_count_tilted_of_affine E Ψ' hE hΨ⟩

/-- **Gaussian integrability of path averages.** A replica average along the cavity path of an
observable continuous in `z` with linear growth `c₀ + c₁ |z|` is integrable against the standard
Gaussian in `z`. -/
theorem integrable_integral_pi_hopfieldCavityPath {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ)
    (Ξ : ℝ → (R → α × ℤˣ) → ℝ) (hΞ : ∀ τ, Continuous fun z => Ξ z τ) {c₀ c₁ : ℝ}
    (hb : ∀ z τ, |Ξ z τ| ≤ c₀ + c₁ * |z|) :
    Integrable (fun z => ∫ τ, Ξ z τ
      ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t η z)) (gaussianReal 0 1) := by
  have hz1 : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  let E : ℝ → α × ℤˣ → ℝ := fun z x => A x.1 + ((x.2 : ℤ) : ℝ) *
    (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h)
  have hE : ∀ x, AEMeasurable (fun z => E z x) (gaussianReal 0 1) := fun x =>
    (by fun_prop : Continuous fun z => E z x).measurable.aemeasurable
  exact memLp_one_iff_integrable.1 (memLp_integral_pi_count_tilted_of_dominated E hE Ξ
    (fun τ => (hΞ τ).measurable.aemeasurable)
    (memLp_one_iff_integrable.2 ((integrable_const c₀).add (hz1.const_mul c₁)))
    (ae_of_all _ fun z τ => hb z τ))

/-- A replica difference along the cavity path, with an observable affine in `z`, is integrable
against the standard Gaussian in `z`. -/
theorem integrable_replicaDiff_hopfieldCavityPath {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ)
    (G : ℝ → (R → α × ℤˣ) → ℝ) (hG : ∀ y σ, G y σ = G 0 σ + y * (G 1 σ - G 0 σ))
    (f : α × ℤˣ → ℝ) :
    Integrable (fun z => replicaDiff (hopfieldCavityPath A u w s β h μ a t η z) (G z) f)
      (gaussianReal 0 1) := by
  let E : ℝ → α × ℤˣ → ℝ := fun z x => A x.1 + ((x.2 : ℤ) : ℝ) *
    (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h)
  have hE : ∀ y x, E y x = E 0 x + y * (E 1 x - E 0 x) := fun y x => by simp only [E]; ring
  simp only [replicaDiff_eq]
  refine Integrable.sub (integrable_finsetSum _ fun i _ => ?_) (Integrable.const_mul ?_ _)
  · exact integrable_integral_pi_count_tilted_of_affine (R := Option R) E
      (fun z τ => G z (fun r => τ (some r)) * f (τ (some i))) hE
      (fun y τ => by rw [hG y]; ring)
  · exact integrable_integral_pi_count_tilted_of_affine (R := Option R) E
      (fun z τ => G z (fun r => τ (some r)) * f (τ none)) hE
      (fun y τ => by rw [hG y]; ring)

/-- The main term of the cavity path is integrable against the standard Gaussian in `z`. -/
theorem integrable_hopfieldCavityMainTerm {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a t : ℝ) (η : κ → ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) (v : α → ℝ) :
    let P : ℝ → Measure (α × ℤˣ) := fun z => hopfieldCavityPath A u w s β h μ a t η z
    let Ψ : ℝ → (R → α × ℤˣ) → ℝ := fun z y =>
      Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 + √(1 - t) * a * z)
    Integrable (fun z => hopfieldCavityMainTerm (P z) β (Ψ z) Θ j v) (gaussianReal 0 1) := by
  intro P Ψ
  let E : ℝ → α × ℤˣ → ℝ := fun z x => A x.1 + ((x.2 : ℤ) : ℝ) *
    (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h)
  have hE : ∀ y x, E y x = E 0 x + y * (E 1 x - E 0 x) := fun y x => by simp only [E]; ring
  have hΨ : ∀ y σ, Ψ y σ = Ψ 0 σ + y * (Ψ 1 σ - Ψ 0 σ) := fun y σ => by simp only [Ψ]; ring
  simp only [hopfieldCavityMainTerm_def, replicaPairAverage_eq]
  refine ((((Integrable.const_mul ?_ 2).add
    (integrable_replicaDiff_hopfieldCavityPath A u w s β h μ a t η Ψ hΨ _)).const_mul β).add
    ((integrable_replicaDiff_hopfieldCavityPath A u w s β h μ a t η (fun _ => fun y =>
      Θ y * v (y j).1) (fun _ _ => by ring) _).const_mul 2)).const_mul β
  exact integrable_integral_pi_count_tilted_of_affine (R := Option (Option R)) E
    (fun z τ => Ψ z (fun r => τ (some (some r))) * replicaPairCombination
      (fun x y => ((x.2 : ℤ) : ℝ) * v x.1 * (((y.2 : ℤ) : ℝ) * v y.1)) τ) hE
    (fun y τ => by rw [hΨ y]; ring)


/-- **Approximate integration by parts in `η_k`, averaged over `z`.** If the error integrand
`hopfieldCavitySignError` is bounded by `C z` for all `x ∈ [-1, 1]`, with `C` Gaussian-integrable,
then `|E_{η_k} η_k E_z T(u_k) - √t E_{η_k} E_z M(u_k)| ≤ E_z C / 3`. -/
theorem abs_integral_units_mul_integral_hopfieldCavityBracket_sub_le [DecidableEq κ] {R : Type*}
    [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) {s : Finset κ}
    (β h μ a t : ℝ) (η : κ → ℝ) {k : κ} (hk : k ∈ s) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    (C : ℝ → ℝ) (hCi : Integrable C (gaussianReal 0 1))
    (hC : ∀ z, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      hopfieldCavitySignError A u w s β h μ a t η z Φ Θ j k x ≤ C z) :
    let P : ℝ → ℝ → Measure (α × ℤˣ) := fun x z =>
      hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z
    let Ψ : ℝ → ℝ → (R → α × ℤˣ) → ℝ := fun x z y => Φ y + Θ y *
      (√t * ∑ k' ∈ s, Function.update η k x k' * u k' (y j).1 + √(1 - t) * a * z)
    |∫ e, ((e : ℤ) : ℝ) * ∫ z, hopfieldCavityBracket (P ((e : ℤ) : ℝ) z) β
          (Ψ ((e : ℤ) : ℝ) z) Θ j (u k) ∂(gaussianReal 0 1) ∂(uniformOn (Set.univ : Set ℤˣ)) -
      √t * ∫ e, ∫ z, hopfieldCavityMainTerm (P ((e : ℤ) : ℝ) z) β (Ψ ((e : ℤ) : ℝ) z) Θ j (u k)
          ∂(gaussianReal 0 1) ∂(uniformOn (Set.univ : Set ℤˣ))| ≤
      (∫ z, C z ∂(gaussianReal 0 1)) / 3 := by
  intro P Ψ
  have hz := fun z => abs_integral_units_mul_hopfieldCavityBracket_sub_le A u w β h μ a t η z hk
    Φ Θ j (C := C z) (hC z)
  simp only [integral_units_uniformOn_eq, smul_eq_mul, inv_mul_eq_div] at hz
  simp only [integral_units_uniformOn_eq, smul_eq_mul, inv_mul_eq_div]
  have hT : ∀ x, Integrable (fun z => hopfieldCavityBracket (P x z) β (Ψ x z) Θ j (u k))
      (gaussianReal 0 1) := fun x =>
    (integrable_hopfieldCavityBracket A u w s β h μ a t (Function.update η k x) Φ Θ j (u k)).1
  have hM : ∀ x, Integrable (fun z => hopfieldCavityMainTerm (P x z) β (Ψ x z) Θ j (u k))
      (gaussianReal 0 1) := fun x =>
    integrable_hopfieldCavityMainTerm A u w s β h μ a t (Function.update η k x) Φ Θ j (u k)
  set p : ℝ := (((1 : ℤˣ) : ℤ) : ℝ)
  set q : ℝ := (((-1 : ℤˣ) : ℤ) : ℝ)
  have hrepr : (p * ∫ z, hopfieldCavityBracket (P p z) β (Ψ p z) Θ j (u k) ∂(gaussianReal 0 1) +
        q * ∫ z, hopfieldCavityBracket (P q z) β (Ψ q z) Θ j (u k) ∂(gaussianReal 0 1)) / 2 -
      √t * ((∫ z, hopfieldCavityMainTerm (P p z) β (Ψ p z) Θ j (u k) ∂(gaussianReal 0 1) +
        ∫ z, hopfieldCavityMainTerm (P q z) β (Ψ q z) Θ j (u k) ∂(gaussianReal 0 1)) / 2) =
      ∫ z, (p * hopfieldCavityBracket (P p z) β (Ψ p z) Θ j (u k) +
          q * hopfieldCavityBracket (P q z) β (Ψ q z) Θ j (u k)) / 2 -
        √t * ((hopfieldCavityMainTerm (P p z) β (Ψ p z) Θ j (u k) +
          hopfieldCavityMainTerm (P q z) β (Ψ q z) Θ j (u k)) / 2) ∂(gaussianReal 0 1) := by
    rw [integral_sub ?_ ?_, integral_div, integral_const_mul, integral_div,
      integral_add ?_ ?_, integral_add (hM p) (hM q), integral_const_mul, integral_const_mul]
    all_goals first
      | exact (hT p).const_mul p | exact (hT q).const_mul q
      | exact (((hT p).const_mul p).add ((hT q).const_mul q)).div_const 2
      | exact (((hM p).add (hM q)).div_const 2).const_mul _
  rw [hrepr]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hCi.div_const 3) (ae_of_all _ fun z => hz z)
    |>.trans_eq (integral_div _ _))

/-- **Approximate integration by parts in `η_k` under the uniform law of all signs.** For
`e ∈ {±1}^κ` uniform and `η = e`, `|E_e e_k E_z T(u_k) - √t E_e E_z M(u_k)| ≤ E_e E_z C / 3`: the
other signs are frozen while `e_k` is integrated out (`abs_integral_pi_sub_le_of_update`). -/
theorem abs_integral_pi_units_hopfieldCavityBracket_sub_le [Fintype κ] [DecidableEq κ]
    {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    {s : Finset κ} (β h μ a t : ℝ) {k : κ} (hk : k ∈ s) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    (C : (κ → ℤˣ) → ℝ → ℝ) (hCi : ∀ e, Integrable (C e) (gaussianReal 0 1))
    (hC : ∀ e z, ∀ x ∈ Set.Icc (-1 : ℝ) 1, hopfieldCavitySignError A u w s β h μ a t
      (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤ C e z) :
    let P : (κ → ℤˣ) → ℝ → Measure (α × ℤˣ) := fun e z =>
      hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z
    let Ψ : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ := fun e z y => Φ y + Θ y *
      (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z)
    let L : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)
    |∫ e, ((e k : ℤ) : ℝ) * ∫ z, hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k)
          ∂(gaussianReal 0 1) ∂L -
      √t * ∫ e, ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1) ∂L| ≤
      (∫ e, ∫ z, C e z ∂(gaussianReal 0 1) ∂L) / 3 := by
  intro P Ψ L
  rw [← integral_const_mul, ← integral_div]
  refine abs_integral_pi_sub_le_of_update (fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) k
    Integrable.of_finite Integrable.of_finite Integrable.of_finite fun e => ?_
  have key := abs_integral_units_mul_integral_hopfieldCavityBracket_sub_le A u w β h μ a t
    (fun k' => ((e k' : ℤ) : ℝ)) hk Φ Θ j (C e) (hCi e) (hC e)
  have hη : ∀ (x : ℤˣ) k', ((Function.update e k x k' : ℤ) : ℝ) =
      Function.update (fun k' => ((e k' : ℤ) : ℝ)) k ((x : ℤ) : ℝ) k' := fun x k' => by
    by_cases hk' : k' = k
    · subst hk'; simp
    · simp [Function.update_of_ne hk']
  simp only [P, Ψ, hη, Function.update_self, integral_const_mul]
  exact key

/-- **The averaged cavity derivative after integration by parts** (Talagrand (4.199)–(4.203)).
For `t ∈ (0, 1)`, uniform signs `e` and a standard Gaussian `z`, the direction part of the
derivative (`hopfieldCavityPath_deriv_eq_sum_directions`),
`E[∑_{k ∈ s} e_k / (2√t) T(u_k) - a z / (2√(1-t)) T(1)]`, equals
`E[∑_{k ∈ s} M(u_k) / 2 - a² / 2 M(1)]` up to `∑_{k ∈ s} E C_k / (6√t)`: exactly in `z` (Stein) and
up to the third-derivative error in each `e_k`. -/
theorem abs_integral_pi_hopfieldCavity_directions_sub_le [Fintype κ] [DecidableEq κ]
    {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) (C : κ → (κ → ℤˣ) → ℝ → ℝ)
    (hCi : ∀ k ∈ s, ∀ e, Integrable (C k e) (gaussianReal 0 1))
    (hC : ∀ k ∈ s, ∀ e z, ∀ x ∈ Set.Icc (-1 : ℝ) 1, hopfieldCavitySignError A u w s β h μ a t
      (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤ C k e z) :
    let P : (κ → ℤˣ) → ℝ → Measure (α × ℤˣ) := fun e z =>
      hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z
    let Ψ : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ := fun e z y => Φ y + Θ y *
      (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z)
    let L : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)
    |∫ e, ∫ z, ∑ k ∈ s, ((e k : ℤ) : ℝ) / (2 * √t) *
            hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) -
          a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (fun _ => 1)
          ∂(gaussianReal 0 1) ∂L -
      ∫ e, ∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k) / 2 -
          a ^ 2 / 2 * hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1)
          ∂(gaussianReal 0 1) ∂L| ≤
      ∑ k ∈ s, (∫ e, ∫ z, C k e z ∂(gaussianReal 0 1) ∂L) / (6 * √t) := by
  intro P Ψ L
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hst1 : 0 < √(1 - t) := Real.sqrt_pos.2 (sub_pos.2 ht1)
  have hT : ∀ (v : α → ℝ) e, Integrable
      (fun z => hopfieldCavityBracket (P e z) β (Ψ e z) Θ j v) (gaussianReal 0 1) := fun v e =>
    (integrable_hopfieldCavityBracket A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j v).1
  have hT0 : ∀ e, Integrable
      (fun z => z * hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (fun _ => 1))
      (gaussianReal 0 1) := fun e =>
    (integrable_hopfieldCavityBracket A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j
      (fun _ => 1)).2
  have hM : ∀ (v : α → ℝ) e, Integrable
      (fun z => hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j v) (gaussianReal 0 1) := fun v e =>
    integrable_hopfieldCavityMainTerm A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j v
  have h1 : ∀ e, ∫ z, ∑ k ∈ s, ((e k : ℤ) : ℝ) / (2 * √t) *
        hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) -
      a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (fun _ => 1)
        ∂(gaussianReal 0 1) =
      ∑ k ∈ s, 1 / (2 * √t) * (((e k : ℤ) : ℝ) *
        ∫ z, hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1)) -
      a / (2 * √(1 - t)) * (√(1 - t) * a *
        ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1) ∂(gaussianReal 0 1)) := by
    intro e
    rw [← integral_gaussianReal_mul_hopfieldCavityBracket_one A u w s β h μ a t
      (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j]
    rw [← integral_const_mul (a / (2 * √(1 - t)))]
    simp only [← integral_const_mul (((_ : ℤˣ) : ℤ) : ℝ), ← integral_const_mul (1 / (2 * √t))]
    rw [← integral_finsetSum _ fun k _ => ((hT (u k) e).const_mul _).const_mul _,
      ← integral_sub (integrable_finsetSum _ fun k _ => ((hT (u k) e).const_mul _).const_mul _)
        ((hT0 e).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  have h2 : ∀ e, ∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k) / 2 -
      a ^ 2 / 2 * hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1) ∂(gaussianReal 0 1) =
      ∑ k ∈ s, 1 / 2 * ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k)
        ∂(gaussianReal 0 1) -
      a ^ 2 / 2 * ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1)
        ∂(gaussianReal 0 1) := by
    intro e
    simp only [← integral_const_mul (1 / 2 : ℝ), ← integral_const_mul (a ^ 2 / 2)]
    rw [← integral_finsetSum _ fun k _ => (hM (u k) e).const_mul _,
      ← integral_sub (integrable_finsetSum _ fun k _ => (hM (u k) e).const_mul _)
        ((hM _ e).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_congr_ae (ae_of_all _ h2),
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp only [integral_const_mul]
  have hc : ∀ J : ℝ, a / (2 * √(1 - t)) * (√(1 - t) * a * J) = a ^ 2 / 2 * J := fun J => by
    field_simp
  rw [hc, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hb := abs_integral_pi_units_hopfieldCavityBracket_sub_le A u w β h μ a t hk Φ Θ j (C k)
    (hCi k hk) (hC k hk)
  have he : 1 / (2 * √t) * (∫ e, ((e k : ℤ) : ℝ) * ∫ z,
        hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1) ∂L) -
      1 / 2 * ∫ e, ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k)
        ∂(gaussianReal 0 1) ∂L =
      1 / (2 * √t) * ((∫ e, ((e k : ℤ) : ℝ) * ∫ z,
        hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1) ∂L) -
      √t * ∫ e, ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k)
        ∂(gaussianReal 0 1) ∂L) := by
    field_simp
  rw [he, abs_mul, abs_of_pos (by positivity)]
  calc 1 / (2 * √t) * |_| ≤ 1 / (2 * √t) * ((∫ e, ∫ z, C k e z ∂(gaussianReal 0 1) ∂L) / 3) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp; ring


omit [Nonempty α] in
/-- **Summing the main terms over the directions** (Talagrand (4.199)–(4.201)). With
`S(x, y) = ∑_{k ∈ s} u_k(x) u_k(y)` and constants `q₀, ρ₀` (later `q₀ = a² = r`, `ρ₀ = ρ`),
`∑_{k ∈ s} M(u_k) - q₀ M(1)` is `β (β (2 ⟨Ψ; ε ⊗ ε (S - q₀)⟩_pair + D[Ψ; S_diag - ρ₀]) + 2 ⟨Θ G⟩)`
plus `2 β (ρ₀ - q₀) ⟨Θ ε_j⟩`, where `G = ∑_r ε_r (S(ρ^j, ρ^r) - c_r) - |R| ε_* (S(ρ^j, ρ^*) - q₀)`
with `c_j = ρ₀` and `c_r = q₀` for `r ≠ j`. Every term except the last carries a factor
`S - q₀` off the diagonal or `S - ρ₀` on it, which the book bounds by IV; the last term is the
`b² = ρ - r` remainder that cancels the explicit `β (1 - t) b²` terms. -/
theorem sum_hopfieldCavityMainTerm_sub_eq {R : Type*} [Fintype R] [LinearOrder R]
    (P : Measure (α × ℤˣ)) [IsProbabilityMeasure P] (β : ℝ) (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    (s : Finset κ) (u : κ → α → ℝ) (q₀ ρ₀ : ℝ) :
    let S : α × ℤˣ → α × ℤˣ → ℝ := fun x y => ∑ k ∈ s, u k x.1 * u k y.1
    ∑ k ∈ s, hopfieldCavityMainTerm P β Ψ Θ j (u k) -
        q₀ * hopfieldCavityMainTerm P β Ψ Θ j (fun _ => 1) =
      β * (β * (2 * replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) *
            (S x y - q₀)) + replicaDiff P Ψ (fun x => S x x - ρ₀)) +
        2 * ∫ τ : Option R → α × ℤˣ, Θ (fun r => τ (some r)) *
          (∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
              (S (τ (some j)) (τ (some r)) - if r = j then ρ₀ else q₀) -
            Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * (S (τ (some j)) (τ none) - q₀)))
          ∂(Measure.pi fun _ => P)) +
      2 * β * (ρ₀ - q₀) * ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P) := by
  intro S
  have hsq : ∀ (e : ℤˣ) (c : ℝ), ((e : ℤ) : ℝ) * c * (((e : ℤ) : ℝ) * c) = c * c := fun e c => by
    rw [mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have hD : ∀ (F : (R → α × ℤˣ) → ℝ) (f : α × ℤˣ → ℝ), replicaDiff P F f =
      ∫ τ : Option R → α × ℤˣ, F (fun r => τ (some r)) *
        (∑ i, f (τ (some i)) - Fintype.card R * f (τ none)) ∂(Measure.pi fun _ => P) :=
    fun F f => replicaDiff_eq_integral_of_integrable P F f fun _ => Integrable.of_finite
  have hP : ∑ k ∈ s, replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * u k x.1 *
        (((y.2 : ℤ) : ℝ) * u k y.1)) -
      q₀ * replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * 1 * (((y.2 : ℤ) : ℝ) * 1)) =
      replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) * (S x y - q₀)) := by
    simp only [replicaPairAverage_eq]
    rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite, ← integral_const_mul,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have hK : (fun x y : α × ℤˣ => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) * (S x y - q₀)) =
        fun x y => ∑ k ∈ s, ((x.2 : ℤ) : ℝ) * u k x.1 * (((y.2 : ℤ) : ℝ) * u k y.1) +
          (-q₀) * (((x.2 : ℤ) : ℝ) * 1 * (((y.2 : ℤ) : ℝ) * 1)) := by
      funext x y
      have : ∑ k ∈ s, ((x.2 : ℤ) : ℝ) * u k x.1 * (((y.2 : ℤ) : ℝ) * u k y.1) =
          ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) * S x y := by
        simp only [S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      ring
    beta_reduce
    rw [hK, replicaPairCombination_add, replicaPairCombination_finset_sum,
      replicaPairCombination_const_mul, mul_add, Finset.mul_sum]
    ring
  have hDg : ∑ k ∈ s, replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * u k x.1 *
        (((x.2 : ℤ) : ℝ) * u k x.1)) -
      q₀ * replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * 1 * (((x.2 : ℤ) : ℝ) * 1)) =
      replicaDiff P Ψ (fun x => S x x - ρ₀) := by
    simp only [hD]
    rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite, ← integral_const_mul,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [hsq, S, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_sub]
    rw [Finset.sum_comm (s := s)]
    ring
  have hG : ∑ k ∈ s, replicaDiff P (fun y => Θ y * u k (y j).1)
        (fun x => ((x.2 : ℤ) : ℝ) * u k x.1) -
      q₀ * replicaDiff P (fun y => Θ y * 1) (fun x => ((x.2 : ℤ) : ℝ) * 1) =
      (∫ τ : Option R → α × ℤˣ, Θ (fun r => τ (some r)) *
          (∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
              (S (τ (some j)) (τ (some r)) - if r = j then ρ₀ else q₀) -
            Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * (S (τ (some j)) (τ none) - q₀)))
          ∂(Measure.pi fun _ => P)) +
        (ρ₀ - q₀) * ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P) := by
    rw [← integral_pi_comp_injective P (Option.some_injective R)
      (fun y => Θ y * (((y j).2 : ℤ) : ℝ)) Integrable.of_finite.aestronglyMeasurable]
    simp only [hD]
    rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite, ← integral_const_mul q₀,
      ← integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul (ρ₀ - q₀),
      ← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have hite : ∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
        (S (τ (some j)) (τ (some r)) - if r = j then ρ₀ else q₀) =
        ∑ r, (((τ (some r)).2 : ℤ) : ℝ) * (S (τ (some j)) (τ (some r)) - q₀) -
          (((τ (some j)).2 : ℤ) : ℝ) * (ρ₀ - q₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_congr rfl (g := fun r => (((τ (some r)).2 : ℤ) : ℝ) *
          (S (τ (some j)) (τ (some r)) - q₀)) fun r hr => by
          simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]]
      simp only [↓reduceIte]
      ring
    beta_reduce
    rw [hite]
    simp only [S, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_one]
    rw [Finset.sum_comm (s := s)]
    have e1 : ∀ y, ∑ x ∈ s, Θ (fun r => τ (some r)) * u x (τ (some j)).1 *
        ((((τ (some y)).2 : ℤ) : ℝ) * u x (τ (some y)).1) =
        ∑ i ∈ s, Θ (fun r => τ (some r)) * ((((τ (some y)).2 : ℤ) : ℝ) *
          (u i (τ (some j)).1 * u i (τ (some y)).1)) := fun y =>
      Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x ∈ s, Θ (fun r => τ (some r)) * u x (τ (some j)).1 *
        (Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * u x (τ none).1)) =
        ∑ i ∈ s, Θ (fun r => τ (some r)) * (Fintype.card R * ((((τ none).2 : ℤ) : ℝ) *
          (u i (τ (some j)).1 * u i (τ none).1))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ i, q₀ * (Θ (fun r => τ (some r)) * (((τ (some i)).2 : ℤ) : ℝ)) =
        ∑ i, Θ (fun r => τ (some r)) * ((((τ (some i)).2 : ℤ) : ℝ) * q₀) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun y _ => e1 y, e2, e3]
    ring
  have hG' := eq_sub_of_add_eq hG.symm
  simp only [hopfieldCavityMainTerm_def]
  rw [← hP, ← hDg, hG']
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Nonempty α] in
/-- **Joint continuity of the cavity average** in `(t, z)`: the energy and the observable are
continuous in `(t, z)` (`√` is continuous on `ℝ`). -/
theorem continuous_integral_pi_hopfieldCavityPath {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ) (η : κ → ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) :
    Continuous fun p : ℝ × ℝ => ∫ y, Φ y + Θ y * (√p.1 * ∑ k ∈ s, η k * u k (y j).1 +
      √(1 - p.1) * a * p.2)
        ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a p.1 η p.2) := by
  simp only [hopfieldCavityPath_def]
  exact continuous_integral_pi_count_tilted (fun x => by fun_prop) (fun y => by fun_prop)

/-- **Continuity of the averaged cavity path on `[0, 1]`.** At fixed signs `η`,
`t ↦ E_z ⟨Φ + Θ ĝ_t(σ^j)⟩_t` is continuous on `[0, 1]`, by dominated convergence with the envelope
`C_Φ + C_Θ (B + |a| |z|)`. -/
theorem continuousOn_integral_gaussianReal_integral_pi_hopfieldCavityPath {R : Type*}
    [Fintype R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ)
    (η : κ → ℝ) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) :
    ContinuousOn (fun t => ∫ z, ∫ y, Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 +
      √(1 - t) * a * z) ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t η z)
        ∂(gaussianReal 0 1)) (Set.Icc 0 1) := by
  have hc := continuous_integral_pi_hopfieldCavityPath A u w s β h μ a η Φ Θ j
  obtain ⟨CΦ, hΦ⟩ := exists_abs_le_of_finite Φ
  obtain ⟨CΘ, hΘ⟩ := exists_abs_le_of_finite Θ
  obtain ⟨B, hB⟩ := exists_abs_le_of_finite fun x : α => ∑ k ∈ s, η k * u k x
  refine continuousOn_of_dominated (bound := fun z => CΦ + CΘ * (B + |a| * |z|))
    (fun t _ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht => ae_of_all _ fun z => ?_)
    ((integrable_const _).add (((integrable_const _).add
      (integrable_abs_id_gaussianReal.const_mul _)).const_mul _))
    (ae_of_all _ fun z => (hc.comp (continuous_id.prodMk continuous_const)).continuousOn)
  rw [Real.norm_eq_abs]
  exact abs_integral_le_of_forall_abs_le _ fun y =>
    abs_add_mul_sqrt_add_sqrt_le ht (hΦ y) (hΘ y) (hB (y j).1)

/-- **Differentiation of the averaged cavity path** (Talagrand, Lemma 4.6.4, with `ξ` integrated
out, averaged over `z`). At fixed signs `η` and `t ∈ (0, 1)`, `t ↦ E_z ⟨Ψ_t⟩_t` with
`Ψ_t = Φ + Θ ĝ_t(σ^j)` has derivative
`E_z [∑_{k ∈ s} η_k / (2√t) T(u_k) - a z / (2√(1-t)) T(1) + β D[Ψ_t; ε (w - μ)]]`
(`hopfieldCavityPath_deriv_eq_sum_directions`). The derivative at fixed `z` is dominated by
`C (1 + |z|)²` for `t` in a compact subinterval of `(0, 1)`. -/
theorem hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath {R : Type*} [Fintype R]
    (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ) (η : κ → ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let P : ℝ → ℝ → Measure (α × ℤˣ) := fun t z => hopfieldCavityPath A u w s β h μ a t η z
    let Ψ : ℝ → ℝ → (R → α × ℤˣ) → ℝ := fun t z y =>
      Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 + √(1 - t) * a * z)
    HasDerivAt (fun t => ∫ z, ∫ y, Ψ t z y ∂(Measure.pi fun _ => P t z) ∂(gaussianReal 0 1))
      (∫ z, ∑ k ∈ s, η k / (2 * √t) * hopfieldCavityBracket (P t z) β (Ψ t z) Θ j (u k) -
          a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P t z) β (Ψ t z) Θ j (fun _ => 1) +
        β * replicaDiff (P t z) (Ψ t z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
        ∂(gaussianReal 0 1)) t := by
  intro P Ψ
  let g' : ℝ → ℝ → α × ℤˣ → ℝ := fun t z x =>
    (∑ k ∈ s, η k * u k x.1) / (2 * √t) - a * z / (2 * √(1 - t))
  let E' : ℝ → ℝ → α × ℤˣ → ℝ := fun t z x => ((x.2 : ℤ) : ℝ) * (β * (g' t z x + w x.1 - μ))
  let D : ℝ → ℝ → ℝ := fun t z =>
    (∫ y, Ψ t z y * (∑ r, E' t z (y r) - Fintype.card R * ∫ x, E' t z x ∂(P t z))
      ∂(Measure.pi fun _ => P t z)) + ∫ y, Θ y * g' t z (y j) ∂(Measure.pi fun _ => P t z)
  have hc := continuous_integral_pi_hopfieldCavityPath A u w s β h μ a η Φ Θ j
  have hdiff : ∀ z, ∀ t' ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
      (fun t => ∫ y, Ψ t z y ∂(Measure.pi fun _ => P t z)) (D t' z) t' := fun z t' ht' =>
    hasDerivAt_integral_pi_hopfieldCavityPath A u w s β h μ a η z Φ Θ j ht'.1 ht'.2
  obtain ⟨CΦ, hΦ⟩ := exists_abs_le_of_finite Φ
  obtain ⟨CΘ, hΘ⟩ := exists_abs_le_of_finite Θ
  obtain ⟨B, hB⟩ := exists_abs_le_of_finite fun x : α => ∑ k ∈ s, η k * u k x
  obtain ⟨Cw, hw⟩ := exists_abs_le_of_finite w
  have hΘ0 : 0 ≤ CΘ := (abs_nonneg _).trans (hΘ fun _ => Classical.arbitrary _)
  set δ : ℝ := min (t / 2) ((1 - t) / 2) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  set c : ℝ := 1 / (2 * √δ) with hc_def
  have hc0 : 0 ≤ c := by positivity
  let I : Set ℝ := Set.Ioo (t / 2) ((1 + t) / 2)
  have hI : I ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hIs : ∀ t' ∈ I, t' ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ≤ t' ∧ δ ≤ 1 - t' := fun t' ht' =>
    ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, (min_le_left _ _).trans (by linarith [ht'.1]),
      (min_le_right _ _).trans (by linarith [ht'.2])⟩
  let X : ℝ → ℝ := fun z => CΦ + CΘ * (B + |a| * |z|)
  let H : ℝ → ℝ := fun z => |β| * (c * (B + |a| * |z|) + Cw + |μ|)
  have hbound : ∀ z, ∀ t' ∈ I, ‖D t' z‖ ≤
      X z * (Fintype.card R * H z + Fintype.card R * H z) + CΘ * (c * (B + |a| * |z|)) := by
    intro z t' ht'
    obtain ⟨⟨h0, h1⟩, hδt, hδt'⟩ := hIs t' ht'
    have hg' : ∀ x, |g' t' z x| ≤ c * (B + |a| * |z|) := fun x =>
      abs_div_two_sqrt_sub_div_two_sqrt_le hδ hδt hδt' (hB x.1)
    rw [Real.norm_eq_abs]
    simp only [D]
    rw [← replicaDiff_eq_integral_sub_card_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine abs_replicaDiff_le (P t' z) (Ψ t' z) (measurable_of_finite _)
        (fun y => abs_add_mul_sqrt_add_sqrt_le ⟨h0.le, h1.le⟩ (hΦ y) (hΘ y) (hB (y j).1))
        (E' t' z) (measurable_of_finite _) fun x => ?_
      simp only [E']
      rw [abs_mul, abs_units_cast_eq_one, one_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hg' x) (hw x.1))) le_rfl)
    · refine abs_integral_le_of_forall_abs_le _ fun y => ?_
      rw [abs_mul]
      exact mul_le_mul (hΘ y) (hg' (y j)) (abs_nonneg _) hΘ0
  have hint : Integrable (fun z => X z * (Fintype.card R * H z + Fintype.card R * H z) +
      CΘ * (c * (B + |a| * |z|))) (gaussianReal 0 1) := by
    have e : (fun z => X z * (Fintype.card R * H z + Fintype.card R * H z) +
        CΘ * (c * (B + |a| * |z|))) = fun z =>
          ((CΦ + CΘ * B) * (2 * Fintype.card R * (|β| * (c * B + Cw + |μ|))) + CΘ * c * B) +
          ((CΦ + CΘ * B) * (2 * Fintype.card R * (|β| * c * |a|)) +
            CΘ * |a| * (2 * Fintype.card R * (|β| * (c * B + Cw + |μ|))) + CΘ * c * |a|) * |z| +
          CΘ * |a| * (2 * Fintype.card R * (|β| * c * |a|)) * z ^ 2 := by
      funext z
      simp only [X, H]
      rw [← sq_abs z]
      ring
    rw [e]
    exact ((integrable_const _).add (integrable_abs_id_gaussianReal.const_mul _)).add
      ((integrable_pow_gaussianReal 0 1 2).const_mul _)
  have hmeas : ∀ t', AEStronglyMeasurable (fun z => ∫ y, Ψ t' z y ∂(Measure.pi fun _ => P t' z))
      (gaussianReal 0 1) := fun t' =>
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF0 : Integrable (fun z => ∫ y, Ψ t z y ∂(Measure.pi fun _ => P t z))
      (gaussianReal 0 1) := by
    let E : ℝ → α × ℤˣ → ℝ := fun z x => A x.1 + ((x.2 : ℤ) : ℝ) *
      (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h)
    have hE : ∀ y x, E y x = E 0 x + y * (E 1 x - E 0 x) := fun y x => by simp only [E]; ring
    have hΨ : ∀ y σ, Ψ t y σ = Ψ t 0 σ + y * (Ψ t 1 σ - Ψ t 0 σ) := fun y σ => by
      simp only [Ψ]; ring
    exact integrable_integral_pi_count_tilted_of_affine E (Ψ t) hE hΨ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Filter.Eventually.of_forall hmeas) hF0
    (aestronglyMeasurable_of_hasDerivAt_param
      (G := fun z t' => ∫ y, Ψ t' z y ∂(Measure.pi fun _ => P t' z))
      (ae_of_all _ fun z => hdiff z t ⟨ht0, ht1⟩) hmeas)
    (ae_of_all _ hbound) hint (ae_of_all _ fun z t' ht' => hdiff z t' (hIs t' ht').1)
  refine key.2.congr_deriv (integral_congr_ae (ae_of_all _ fun z => ?_))
  exact hopfieldCavityPath_deriv_eq_sum_directions A u w s β h μ a t η z Φ Θ j

/-- **The cavity interpolation in mean-value form** (Talagrand, Lemma 4.6.4 combined with the
integration by parts (4.199)–(4.203)). For uniform signs `e`, a standard Gaussian `z`,
`F(t) = E_{e,z} ⟨Φ + Θ ĝ_t(σ^j)⟩_t` and `0 ≤ t₀ < t₁ ≤ 1`, there is `t ∈ (t₀, t₁)` with
`|F(t₁) - F(t₀) - (t₁ - t₀) (E[∑_{k ∈ s} M(u_k) / 2 - a² / 2 M(1)] + E[β D[Ψ_t; ε (w - μ)]])|`
at most `(t₁ - t₀) ∑_{k ∈ s} E C_k(t) / (6√t)`, where `C_k(t)` bounds the sign error integrand of
`η_k` at time `t`. This is the mean value theorem applied to the function `F`, continuous on
`[0, 1]` and differentiable on `(0, 1)`
(`hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath`), with the derivative
integrated by parts (`abs_integral_pi_hopfieldCavity_directions_sub_le`).
The book uses `[t₀, t₁] = [0, 1]`; subintervals are needed to compare the remainder at the
intermediate time with its value at `t = 0`. -/
theorem exists_abs_integral_pi_hopfieldCavityPath_sub_le [Fintype κ] [DecidableEq κ]
    {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) {t₀ t₁ : ℝ}
    (h₀ : 0 ≤ t₀) (h₀₁ : t₀ < t₁) (h₁ : t₁ ≤ 1) (C : ℝ → κ → (κ → ℤˣ) → ℝ → ℝ)
    (hCi : ∀ t ∈ Set.Ioo t₀ t₁, ∀ k ∈ s, ∀ e, Integrable (C t k e) (gaussianReal 0 1))
    (hC : ∀ t ∈ Set.Ioo t₀ t₁, ∀ k ∈ s, ∀ e z, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      hopfieldCavitySignError A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤
        C t k e z) :
    let P : ℝ → (κ → ℤˣ) → ℝ → Measure (α × ℤˣ) := fun t e z =>
      hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z
    let Ψ : ℝ → (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ := fun t e z y => Φ y + Θ y *
      (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z)
    let L : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)
    let F : ℝ → ℝ := fun t =>
      ∫ e, ∫ z, ∫ y, Ψ t e z y ∂(Measure.pi fun _ => P t e z) ∂(gaussianReal 0 1) ∂L
    ∃ t ∈ Set.Ioo t₀ t₁, |F t₁ - F t₀ - (t₁ - t₀) *
        ((∫ e, ∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P t e z) β (Ψ t e z) Θ j (u k) / 2 -
          a ^ 2 / 2 * hopfieldCavityMainTerm (P t e z) β (Ψ t e z) Θ j (fun _ => 1)
          ∂(gaussianReal 0 1) ∂L) +
        ∫ e, ∫ z, β * replicaDiff (P t e z) (Ψ t e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
          ∂(gaussianReal 0 1) ∂L)| ≤
      (t₁ - t₀) * ∑ k ∈ s, (∫ e, ∫ z, C t k e z ∂(gaussianReal 0 1) ∂L) / (6 * √t) := by
  intro P Ψ L F
  let Dir : ℝ → (κ → ℤˣ) → ℝ → ℝ := fun t e z =>
    ∑ k ∈ s, ((e k : ℤ) : ℝ) / (2 * √t) * hopfieldCavityBracket (P t e z) β (Ψ t e z) Θ j (u k) -
      a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P t e z) β (Ψ t e z) Θ j (fun _ => 1)
  let D₃ : ℝ → (κ → ℤˣ) → ℝ → ℝ := fun t e z =>
    β * replicaDiff (P t e z) (Ψ t e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
  let F' : ℝ → ℝ := fun t => ∫ e, ∫ z, Dir t e z + D₃ t e z ∂(gaussianReal 0 1) ∂L
  have hfin : ∀ f : (κ → ℤˣ) → ℝ, ∫ e, f e ∂L = ∑ e, L.real {e} • f e := fun f =>
    integral_fintype Integrable.of_finite
  have hFc : ContinuousOn F (Set.Icc 0 1) := by
    simp only [F, hfin, smul_eq_mul]
    exact continuousOn_finsetSum _ fun e _ => continuousOn_const.mul
      (continuousOn_integral_gaussianReal_integral_pi_hopfieldCavityPath A u w s β h μ a
        (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j)
  have hFd : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt F (F' t) t := fun t ht => by
    simp only [F, F', hfin, smul_eq_mul]
    exact HasDerivAt.fun_sum fun e _ =>
      (hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath A u w s β h μ a
        (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j (h₀.trans_lt ht.1) (ht.2.trans_le h₁)).const_mul _
  obtain ⟨t, ht, hF'⟩ := exists_hasDerivAt_eq_slope F F' h₀₁
    (hFc.mono (Set.Icc_subset_Icc h₀ h₁)) hFd
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀.trans_lt ht.1, ht.2.trans_le h₁⟩
  refine ⟨t, ht, ?_⟩
  have hd : 0 < t₁ - t₀ := sub_pos.2 h₀₁
  rw [eq_div_iff hd.ne'] at hF'
  have hDir : ∀ e, Integrable (Dir t e) (gaussianReal 0 1) := fun e => by
    refine Integrable.sub (integrable_finsetSum _ fun k _ => ?_) ?_
    · exact (integrable_hopfieldCavityBracket A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ))
        Φ Θ j (u k)).1.const_mul _
    · refine ((integrable_hopfieldCavityBracket A u w s β h μ a t
        (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j (fun _ => 1)).2.const_mul
        (a / (2 * √(1 - t)))).congr (ae_of_all _ fun z => ?_)
      beta_reduce
      ring
  have hD₃ : ∀ e, Integrable (D₃ t e) (gaussianReal 0 1) := fun e =>
    (integrable_replicaDiff_hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ))
      (Ψ t e) (fun y σ => by simp only [Ψ]; ring) _).const_mul β
  have hsplit : F' t = (∫ e, ∫ z, Dir t e z ∂(gaussianReal 0 1) ∂L) +
      ∫ e, ∫ z, D₃ t e z ∂(gaussianReal 0 1) ∂L := by
    simp only [F']
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    exact integral_congr_ae (ae_of_all _ fun e => integral_add (hDir e) (hD₃ e))
  rw [← hF', mul_comm _ (t₁ - t₀), ← mul_sub, abs_mul, abs_of_pos hd]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [hsplit]
  have hb := abs_integral_pi_hopfieldCavity_directions_sub_le A u w s β h μ a ht'.1 ht'.2 Φ Θ j
    (C t) (hCi t ht) (hC t ht)
  have e : ∀ x y z : ℝ, x + y - (z + y) = x - z := fun _ _ _ => by ring
  rw [e]
  exact hb

end SpinGlasses

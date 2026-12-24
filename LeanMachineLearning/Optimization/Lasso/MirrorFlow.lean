/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Dynamic
public import LeanMachineLearning.Optimization.Lasso.LCP
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LinearODEScalar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# Mirror Flow Interpretation of Diagonal Linear Networks

This file formalizes the mirror flow interpretation of the DLN dynamics.
-/

open scoped Matrix

@[expose] public section

namespace Lasso

open Filter Topology Asymptotics

variable {ι : Type*} [Fintype ι]

/-- The gradient of the entropy mirror map, `∇h(x) = 1/4 * log x`, coordinatewise. -/
noncomputable def entropyMirrorGradient (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  euclideanOf (fun i => (1 / 4 : ℝ) * Real.log (x i))

/-- The closed-form positive-DLN vector field in the effective parameter `x = u²`. -/
noncomputable def positiveEffectiveVectorField
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  euclideanOf (fun i => -4 * x i * ((matVec M x) i - r i + lambda))


/-- Multiplication by `v` is self-adjoint: it moves across an inner product, in the same way as
a symmetric matrix does in `inner_matVec_comm_of_isSymm`. -/
private lemma inner_hadamard_comm (a v h : EuclideanSpace ℝ ι) :
    inner ℝ a (hadamard h v) = inner ℝ (hadamard v a) h := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hadamard, euclideanOf]
  ring

omit [Fintype ι] in
private lemma hadamard_sub_right (v a b : EuclideanSpace ℝ ι) :
    hadamard v (a - b) = hadamard v a - hadamard v b := by
  simp only [hadamard_comm v, hadamard_sub_left]

/-- The quadratic loss `ℓ(x) = ½ ⟨x, M x⟩ - ⟨r, x⟩` of a symmetric matrix has gradient `M x - r`. -/
theorem hasGradientAt_quadraticLoss {M : Matrix ι ι ℝ} (hM : M.IsSymm) (r x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadraticLoss M r) (matVec M x - r) x := by
  have hsymm : ((matVecLM M).toContinuousLinearMap :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
    fun y z => (inner_matVec_comm_of_isSymm M hM y z).symm
  have h := (hsymm.hasGradientAt_inner_apply_self_div_two x).hasFDerivAt.sub
    (innerSL ℝ r).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · funext y
    simp [quadraticLoss, matVecLM, real_inner_comm, div_eq_inv_mul]
  · ext d
    simp [matVecLM]

set_option linter.unusedFintypeInType false
/-- The coordinate square `u ↦ u ∘ u` has derivative `d ↦ 2 (d ∘ u)`. -/
theorem hasFDerivAt_coordinateSquare (u : EuclideanSpace ℝ ι) :
    HasFDerivAt coordinateSquare
      ((2 : ℝ) • (hadamardLM u).toContinuousLinearMap) u := by
  refine (hasStrictFDerivAt_euclidean.2 fun i => ?_).hasFDerivAt
  have h := (PiLp.proj 2 (fun _ : ι => ℝ) i : _ →L[ℝ] ℝ).hasStrictFDerivAt (x := u)
  refine (h.mul h).congr_fderiv ?_
  ext d
  simp [hadamardLM, hadamard, euclideanOf]
  ring

/--
The derivative of the coordinate square of a function `u`.

Informal proof reference: `docs/Lasso.md`, Section 3, Eq. (3.3).
Coordinatewise, this is just the chain/product rule:
`d (u_i(t)^2) / dt = 2 * u_i(t) * u_i'(t)`.
-/
lemma hasDerivAt_coordinateSquare
    (u : ℝ → EuclideanSpace ℝ ι) (t : ℝ) (u' : EuclideanSpace ℝ ι)
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ => coordinateSquare (u τ))
      (euclideanOf (fun i => 2 * u t i * u' i)) t := by
  refine ((hasFDerivAt_coordinateSquare (u t)).comp_hasDerivAt t hu).congr_deriv ?_
  ext i
  simp [hadamardLM, hadamard, euclideanOf]
  ring

/--
The gradient of the positive DLN objective function.

Informal proof reference: `docs/Lasso.md`, Section 3, Eq. (3.3).
The objective is $L(u) = \ell(u^2) + \lambda\|u\|^2$ where
$\ell(x) = \frac{1}{2}\langle x, Mx \rangle - \langle r, x \rangle$.
Taking the differential, we have
$d\ell(v) = \frac{1}{2}(\langle v, Mx \rangle + \langle x, Mv \rangle)
  - \langle r, v \rangle$.
Since $M$ is assumed to be symmetric, $\langle x, Mv \rangle = \langle Mx, v \rangle$.
Thus the gradient is $\nabla \ell(x) = Mx - r$.
Applying the chain rule with respect to $u$, we obtain
$\frac{\partial L}{\partial u_i}
  = 2 u_i \frac{\partial \ell}{\partial x_i} + 2 \lambda u_i
  = 2 u_i ( (M x)_i - r_i + \lambda)$.
-/
lemma hasGradientAt_posDlnObjective
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (u : EuclideanSpace ℝ ι) :
    HasGradientAt (fun u' => posDlnObjective M r lambda u')
      (euclideanOf
        (fun i => 2 * u i * ((matVec M (coordinateSquare u)) i - r i + lambda))) u := by
  have h := ((hasGradientAt_quadraticLoss hM r (coordinateSquare u)).hasFDerivAt.comp u
    (hasFDerivAt_coordinateSquare u)).add
      ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul lambda)
  refine hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv ?_)
  ext d
  have hgrad : (euclideanOf fun i => 2 * u i * ((matVec M (coordinateSquare u)) i - r i + lambda)) =
      (2 : ℝ) • hadamard u (matVec M (coordinateSquare u) - r) + (2 * lambda) • u := by
    ext i
    simp [hadamard, euclideanOf]
    ring
  simp [hgrad, hadamardLM, inner_hadamard_comm, hadamard_sub_right]
  ring

/-- The gradient of the positive-DLN objective in weight coordinates. -/
lemma gradient_posDlnObjective
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (u : EuclideanSpace ℝ ι) :
    gradient (fun u' => posDlnObjective M r lambda u') u =
      euclideanOf
        (fun i => 2 * u i * ((matVec M (coordinateSquare u)) i - r i + lambda)) :=
  (hasGradientAt_posDlnObjective M r lambda hM u).gradient

/-!
### The `u ∘ v` DLN objective's gradient (Section 5.1.2 of `docs/Lasso.md`)

`dlnObjective M r lambda u v = quadraticLoss M r (hadamard u v) + (lambda/2)(‖u‖²+‖v‖²)` is,
for fixed `v`, the quadratic loss composed with the linear map `hadamard · v`, plus weight decay.
Its gradient therefore follows from `hasGradientAt_quadraticLoss` and the chain rule.
-/

/--
Section 5.1.2 of `docs/Lasso.md`: the partial gradient of the `u ∘ v` DLN objective in `u`
(with `v` fixed) is `v ∘ (M(u∘v) - r) + lambda • u`.

Informal proof: apply the chain rule to `hasGradientAt_quadraticLoss` and the linear map
`hadamard · v`, which is self-adjoint (`inner_hadamard_comm`).
-/
lemma hasGradientAt_dlnObjective_left
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    HasGradientAt (fun u' => dlnObjective M r lambda u' v)
      (hadamard v (matVec M (hadamard u v) - r) + lambda • u) u := by
  have h := ((hasGradientAt_quadraticLoss hM r (hadamard u v)).hasFDerivAt.comp u
    (hadamardLM v).toContinuousLinearMap.hasFDerivAt).add
      (((hasStrictFDerivAt_norm_sq u).hasFDerivAt.add_const (‖v‖ ^ 2)).const_mul (lambda / 2))
  refine hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv ?_)
  ext d
  simp [hadamardLM, inner_hadamard_comm, hadamard_sub_right]
  ring

/-- `dlnObjective` is symmetric in `u` and `v` (both `hadamard` and `‖u‖²+‖v‖²` are). -/
lemma dlnObjective_comm (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (u v : EuclideanSpace ℝ ι) :
    dlnObjective M r lambda u v = dlnObjective M r lambda v u := by
  dsimp [dlnObjective]
  rw [hadamard_comm u v]
  ring

/-- Section 5.1.2 of `docs/Lasso.md`: the partial gradient in `v` (with `u` fixed), obtained
from `hasGradientAt_dlnObjective_left` by the `u ↔ v` symmetry `dlnObjective_comm`. -/
lemma hasGradientAt_dlnObjective_right
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    HasGradientAt (fun v' => dlnObjective M r lambda u v')
      (hadamard u (matVec M (hadamard u v) - r) + lambda • v) v := by
  have h := hasGradientAt_dlnObjective_left M r lambda hM v u
  rw [hadamard_comm v u] at h
  have hfun :
      (fun v' => dlnObjective M r lambda v' u) = (fun v' => dlnObjective M r lambda u v') := by
    funext v'; exact dlnObjective_comm M r lambda v' u
  rwa [hfun] at h

/-- Explicit formula for the `u ∘ v` DLN vector field, obtained from
`hasGradientAt_dlnObjective_left`/`_right`. This is the Lean counterpart of the
right-hand sides of `du/dt = -∇_u L(u,v)`, `dv/dt = -∇_v L(u,v)` in Section 5.1.2 of
`docs/Lasso.md`. -/
lemma dlnVectorField_eq (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (t : ℝ) (state : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    dlnVectorField M r lambda t state =
      (WithLp.equiv 2 _).symm
        (-(hadamard (WithLp.equiv 2 _ state).2
              (matVec M (hadamard (WithLp.equiv 2 _ state).1 (WithLp.equiv 2 _ state).2) - r)
            + lambda • (WithLp.equiv 2 _ state).1),
         -(hadamard (WithLp.equiv 2 _ state).1
              (matVec M (hadamard (WithLp.equiv 2 _ state).1 (WithLp.equiv 2 _ state).2) - r)
            + lambda • (WithLp.equiv 2 _ state).2)) := by
  dsimp only [dlnVectorField]
  rw [(hasGradientAt_dlnObjective_left M r lambda hM
        (WithLp.equiv 2 _ state).1 (WithLp.equiv 2 _ state).2).gradient,
      (hasGradientAt_dlnObjective_right M r lambda hM
        (WithLp.equiv 2 _ state).1 (WithLp.equiv 2 _ state).2).gradient]

/-- The mirror-flow ODE `d ∇h(x(t)) / dt = -∇ \widetilde L(x(t))`. -/
def IsEntropyMirrorFlow
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x : ℝ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun τ => entropyMirrorGradient (x τ))
      (-gradient (tiltedLoss M r lambda) (x t)) t

/--
Equation (3.3) from `docs/Lasso.md`: the effective positive parameter
`x = u²` satisfies a closed ODE.

Informal proof reference: `docs/Lasso.md`, Section 3, Eq. (3.3).
Differentiate `x_i = u_i^2`, use the gradient flow equation for `u_i`, and
apply the chain rule to `ell(u²) + lambda ‖u‖²`.
-/
theorem pos_effective_parameter_hasDerivAt
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε α u) (hM : M.IsSymm) :
    ∀ t : ℝ,
      HasDerivAt (fun τ => posEffectiveParameter u τ)
        (positiveEffectiveVectorField M r lambda (posEffectiveParameter u t)) t := by
  intro t
  have hu_ode := hu.ode t
  dsimp [posDlnVectorField] at hu_ode
  rw [gradient_posDlnObjective M r lambda hM] at hu_ode
  exact (hasDerivAt_coordinateSquare u t _ hu_ode).congr_deriv (by
    ext i
    dsimp [positiveEffectiveVectorField, posEffectiveParameter, coordinateSquare, euclideanOf]
    ring)

/--
Section 4.2 from `docs/Lasso.md`: The Mirror Flow interpretation of the positive DLN dynamics.
An informal proof:
The positive DLN dynamics are given by `du/dt = -∇ᵤ L(u)`. By the chain rule,
the effective linear parameter `x = u ∘ u` evolves as
`dx/dt = -4 x ∘ ∇ell(x) - 4 lambda x`.
Using the entropy mirror map `h(x) = (1/4) * Σᵢ (xᵢ log xᵢ - xᵢ)`, we have
`∇h(x) = (1/4) log x`. Thus
`d ∇h(x) / dt = -∇ell(x) - lambda * 𝟙 = -∇L_tilde(x)`.
Thus the DLN dynamics can be written as a mirror flow in the dual space.
-/
lemma dln_is_mirror_flow
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε β u)
    (hu_pos : ∀ t i, posEffectiveParameter u t i ≠ 0) (hM : M.IsSymm) :
    ∀ t,
      HasDerivAt
        (fun t =>
          (WithLp.equiv 2 _).symm
            (fun i => (1 / 4 : ℝ) * Real.log (posEffectiveParameter u t i)))
        ((WithLp.equiv 2 _).symm
          (fun i => -((M.mulVec (posEffectiveParameter u t)) i - r i + lambda))) t := by
  intro t
  have hd := pos_effective_parameter_hasDerivAt M r lambda ε β u hu hM t
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := euclideanToPiEquiv
  have hd_e : HasDerivAt (fun τ => e (posEffectiveParameter u τ))
      (e (positiveEffectiveVectorField M r lambda (posEffectiveParameter u t))) t :=
    e.hasFDerivAt.comp_hasDerivAt t hd
  have h_pi : HasDerivAt (fun τ => (fun i => (1 / 4 : ℝ) * Real.log (posEffectiveParameter u τ i)))
      (fun i => -((M.mulVec (posEffectiveParameter u t)) i - r i + lambda)) t := by
    apply hasDerivAt_pi.2
    intro i
    have hd_i : HasDerivAt (fun τ => posEffectiveParameter u τ i)
      (e (positiveEffectiveVectorField M r lambda (posEffectiveParameter u t)) i) t :=
        hasDerivAt_pi.1 hd_e i
    have hlog : HasDerivAt Real.log (posEffectiveParameter u t i)⁻¹
        (posEffectiveParameter u t i) :=
      Real.hasDerivAt_log (hu_pos t i)
    have hcomp := HasDerivAt.comp t hlog hd_i
    have hmul := HasDerivAt.const_mul (1 / 4 : ℝ) hcomp
    exact hmul.congr_deriv (by
      dsimp [positiveEffectiveVectorField, euclideanOf, matVec, e, euclideanToPiEquiv,
        ContinuousLinearEquiv.coe_coe, Equiv.toFun_as_coe,
        LinearEquiv.coe_toLinearMap, WithLp.linearEquiv, WithLp.equiv, WithLp.toLp]
      change (1 / 4 : ℝ) * ((posEffectiveParameter u t i)⁻¹ *
        (-4 * posEffectiveParameter u t i *
          (((M.mulVec (posEffectiveParameter u t)) i) - r i + lambda))) =
        -(((M.mulVec (posEffectiveParameter u t)) i) - r i + lambda)
      have hp := hu_pos t i
      field_simp [hp]
    )
  exact e.symm.hasFDerivAt.comp_hasDerivAt t h_pi

/-- The quadratic form of a matrix is `o(h)` at the origin. -/
lemma isLittleO_inner_matVec
    (M : Matrix ι ι ℝ) :
    (fun (h : EuclideanSpace ℝ ι) => inner ℝ h (matVec M h)) =o[nhds 0] fun h => h := by
  apply Asymptotics.IsLittleO.of_isBigOWith
  intro c hc
  rw [Asymptotics.isBigOWith_iff]
  have h_cont : Continuous (matVec M) := continuous_matVec M
  have h_tendsto : Tendsto (fun h => ‖matVec M h‖) (nhds 0) (nhds 0) := by
    refine tendsto_norm_zero.comp ?_
    simpa [matVec, euclideanOf] using h_cont.tendsto 0
  have h_eventually : ∀ᶠ h in nhds 0, ‖matVec M h‖ < c := by
    apply (tendsto_order.1 h_tendsto).2 c hc
  apply h_eventually.mono
  intro h hh
  calc ‖inner ℝ h (matVec M h)‖
    _ ≤ ‖h‖ * ‖matVec M h‖ := norm_inner_le_norm h (matVec M h)
    _ ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left (le_of_lt hh) (norm_nonneg _)
    _ = c * ‖h‖ := mul_comm _ _

/--
The gradient of the tilted loss function.

Informal proof reference: `docs/Lasso.md`, Section 4.2.
The objective function is
$\widetilde{L}(x) = \frac{1}{2}\langle x, Mx \rangle - \langle r, x \rangle
  + \lambda \langle \mathbf{1}, x \rangle$.
Taking the differential in the direction $v$:
1. For the quadratic term:
   $d(\frac{1}{2}\langle x, Mx \rangle)(v)
     = \frac{1}{2}(\langle v, Mx \rangle + \langle x, Mv \rangle)$.
   Since $M$ is symmetric, this equals $\langle Mx, v \rangle$.
2. For the linear term $-r$: $d(-\langle r, x \rangle)(v) = -\langle r, v \rangle$.
3. For the linear term $\lambda \mathbf{1}$:
   $d(\lambda \langle \mathbf{1}, x \rangle)(v)
     = \lambda \langle \mathbf{1}, v \rangle
     = \langle \lambda \mathbf{1}, v \rangle$.
Thus, by the Riesz representation theorem, the gradient is $Mx - r + \lambda \mathbf{1}$.
-/
lemma hasGradientAt_tiltedLoss
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (tiltedLoss M r lambda)
      (euclideanOf (fun i => (M.mulVec x) i - r i + lambda)) x := by
  have h := (hasGradientAt_quadraticLoss hM r x).hasFDerivAt.add
    ((innerSL ℝ (ones : EuclideanSpace ℝ ι)).hasFDerivAt.const_mul lambda)
  refine hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv ?_)
  ext d
  have hgrad : (euclideanOf fun i => (M.mulVec x) i - r i + lambda) =
      matVec M x - r + lambda • ones := by
    ext i
    simp [matVec, ones, euclideanOf]
  simp [hgrad]

/-- The gradient of the tilted loss `quadraticLoss M r + lambda * inner ones`. -/
lemma gradient_tiltedLoss
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    gradient (tiltedLoss M r lambda) x =
      euclideanOf (fun i => (M.mulVec x) i - r i + lambda) :=
  (hasGradientAt_tiltedLoss M r lambda hM x).gradient

/-- The exact coordinatewise energy-dissipation identity for the positive effective field. -/
lemma inner_tiltedGradient_positiveEffectiveVectorField
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x : EuclideanSpace ℝ ι) :
    inner ℝ (euclideanOf fun i => (matVec M x) i - r i + lambda)
        (positiveEffectiveVectorField M r lambda x) =
      ∑ i, -4 * x i * ((matVec M x) i - r i + lambda) ^ 2 := by
  dsimp [positiveEffectiveVectorField, euclideanOf]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  dsimp [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

omit [Fintype ι] in
/-- The positive effective parameter `u(t)²` is coordinatewise nonnegative. -/
lemma posEffectiveParameter_nonnegative
    (u : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    Nonnegative (posEffectiveParameter u t) := by
  intro i
  dsimp [posEffectiveParameter, coordinateSquare, euclideanOf]
  exact mul_self_nonneg (u t i)

/-- Evaluating the tilted loss at `u²` gives the positive-DLN objective at `u`. -/
lemma tiltedLoss_coordinateSquare_eq_posDlnObjective
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (u : EuclideanSpace ℝ ι) :
    tiltedLoss M r lambda (coordinateSquare u) = posDlnObjective M r lambda u := by
  dsimp [tiltedLoss, posDlnObjective]
  congr 1
  rw [← real_inner_self_eq_norm_sq]
  dsimp [ones, coordinateSquare, euclideanOf]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  dsimp [dotProduct]
  simp

/-- The weight-space positive-DLN objective decreases along its gradient flow. -/
lemma posDlnObjective_antitone_along_pos_flow
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε α u) (hM : M.IsSymm) :
    Antitone (fun t => posDlnObjective M r lambda (u t)) := by
  have h_differentiable : Differentiable ℝ (posDlnObjective M r lambda) :=
    fun x => (hasGradientAt_posDlnObjective M r lambda hM x).differentiableAt
  have h_gradient_flow : ConvexOpt.GFTrajectory (posDlnObjective M r lambda)
      (Real.sqrt ε • α) u :=
    { init := hu.init
      cont_diff := hu.cont_diff
      ode := fun t => by
        simpa only [posDlnVectorField] using hu.ode t }
  apply antitone_of_hasDerivAt_nonpos
    (f' := fun t => -‖gradient (posDlnObjective M r lambda) (u t)‖ ^ 2)
  · intro t
    convert ConvexOpt.gf_monotone_decrease h_differentiable h_gradient_flow t using 1
    rfl
  · intro t
    exact neg_nonpos.mpr (sq_nonneg _)

/--
Mirror-flow formulation of the positive-DLN dynamics, packaged with the reusable
predicate `IsEntropyMirrorFlow`.

Informal proof reference: `docs/Lasso.md`, Section 4.2, Eq. (4.1).
This is the same chain-rule computation as `dln_is_mirror_flow`, but stated
using the local API for `entropyMirrorGradient` and `tiltedLoss`.
-/
theorem pos_dln_is_entropy_mirror_flow
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε α u)
    (hu_pos : ∀ t i, posEffectiveParameter u t i ≠ 0) (hM : M.IsSymm) :
    IsEntropyMirrorFlow M r lambda (fun t => posEffectiveParameter u t) := by
  intro t
  have hd := dln_is_mirror_flow M r lambda ε α u hu hu_pos hM t
  dsimp [IsEntropyMirrorFlow, entropyMirrorGradient]
  have h_grad := gradient_tiltedLoss M r lambda hM (posEffectiveParameter u t)
  rw [h_grad]
  exact hd

/--
Lemma 4.2 from `docs/Lasso.md`: the tilted loss is nonincreasing along the
positive-DLN effective trajectory.

Informal proof reference: Section 4.3, Lemma 4.2. Differentiate
`\widetilde L(x(t))` and use Eq. (3.3) to obtain
`-4 * Σᵢ xᵢ(t) * (∂ᵢ \widetilde L(x(t)))² ≤ 0`.
-/
theorem tiltedLoss_antitone_along_pos_flow
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε α u) (hM : M.IsSymm) :
    Antitone (fun t => tiltedLoss M r lambda (posEffectiveParameter u t)) := by
  intro s t hst
  simpa only [posEffectiveParameter, tiltedLoss_coordinateSquare_eq_posDlnObjective] using
    posDlnObjective_antitone_along_pos_flow M r lambda ε α u hu hM hst

/-- The effective parameter starts at `ε • α²` along a positive-DLN flow. -/
lemma posEffectiveParameter_zero_eq_smul_coordinateSquare
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε α u) (hε : 0 ≤ ε) :
    posEffectiveParameter u 0 = ε • coordinateSquare α := by
  dsimp [posEffectiveParameter]
  rw [show u 0 = Real.sqrt ε • α from hu.init]
  ext i
  dsimp [coordinateSquare, euclideanOf]
  calc
    Real.sqrt ε * α i * (Real.sqrt ε * α i) =
        (Real.sqrt ε * Real.sqrt ε) * (α i * α i) := by ring
    _ = ε * (α i * α i) := by rw [Real.mul_self_sqrt hε]

/-- Nonzero initialization coordinates never reach zero along a positive-DLN
gradient flow.

Coordinate `uᵢ` solves the scalar linear ODE
`uᵢ' = aᵢ(t) uᵢ`.  Hence `uᵢ(t)=uᵢ(0) exp(∫ aᵢ)`, so a nonzero initial value
cannot vanish; squaring gives the result for `posEffectiveParameter`.  This is
the invariant used implicitly in Lemma 4.4 of
<https://arxiv.org/abs/2509.18766>.  The exponential solution/uniqueness
principle is standard; compare Teschl, *Ordinary Differential Equations and
Dynamical Systems*, Section 2.1
<https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>.
-/
theorem posEffectiveParameter_ne_zero
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε α u) (hε : 0 < ε)
    (hα : NonzeroCoordinates α) (hM : M.IsSymm) :
    ∀ t i, posEffectiveParameter u t i ≠ 0 := by
  -- Initial values are nonzero: u(0) = √ε • α, ε > 0, α_i ≠ 0 ⇒ u_i(0) ≠ 0
  have hu0_ne_zero : ∀ i, u 0 i ≠ 0 := by
    intro i
    rw [hu.init]
    have hsqrt_pos : Real.sqrt ε > 0 := Real.sqrt_pos.mpr hε
    simp [hsqrt_pos.ne', hα i, smul_eq_mul]
  -- Linear equivalence between EuclideanSpace and bare functions
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := euclideanToPiEquiv
  intro t i
  -- Define the coefficient a_i : ℝ → ℝ
  let a : ℝ → ℝ := fun τ => -2 * ((matVec M (coordinateSquare (u τ))) i - r i + lambda)
  -- a is continuous because u is C¹ and matVec, coordinateSquare, etc. are continuous.
  have ha_cont : Continuous a := by
    dsimp [a]
    have hu_cont : Continuous u := hu.cont_diff.continuous
    have h_apply_i : Continuous (fun (x : EuclideanSpace ℝ ι) => x i) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : ι => ℝ) i
    have h_inner : Continuous (fun τ : ℝ =>
        ((matVec M (coordinateSquare (u τ))) i - r i + lambda)) := by
      refine Continuous.add (Continuous.sub ?_ continuous_const) continuous_const
      exact h_apply_i.comp ((continuous_matVec M).comp (continuous_coordinateSquare.comp hu_cont))
    exact Continuous.mul continuous_const h_inner
  -- For each τ, the scalar ODE holds: u_i'(τ) = a(τ) * u_i(τ)
  have h_ode_scalar : ∀ (τ : ℝ), HasDerivAt (fun (s : ℝ) => u s i) (a τ * u τ i) τ := by
    intro τ
    have h_ode := hu.ode τ
    dsimp [posDlnVectorField] at h_ode
    rw [gradient_posDlnObjective M r lambda hM (u τ)] at h_ode
    -- h_ode : HasDerivAt u (-euclideanOf (fun i => 2 * u τ i * ...)) τ
    -- Convert to component form via e
    have h_ode' : HasDerivAt (fun s => e (u s))
        (e (-euclideanOf (fun i => 2 * u τ i *
          ((matVec M (coordinateSquare (u τ))) i - r i + lambda)))) τ :=
      e.hasFDerivAt.comp_hasDerivAt τ h_ode
    have h_pi := (hasDerivAt_pi.1 h_ode') i
    simpa [a, e, euclideanToPiEquiv, WithLp.linearEquiv, euclideanOf, mul_comm, mul_left_comm,
      mul_assoc] using h_pi
  -- Explicit solution `u_i(t) = u_i(0) exp (∫₀ᵗ a)`, hence nonzero
  have hu_t_ne_zero : u t i ≠ 0 := by
    have hsol := eq_mul_exp_intervalIntegral_of_hasDerivAt ha_cont h_ode_scalar t
    simp only at hsol
    rw [hsol]
    exact mul_ne_zero (hu0_ne_zero i) (Real.exp_pos _).ne'
  -- Finally, posEffectiveParameter u t i = (u t i)^2 ≠ 0
  dsimp [posEffectiveParameter, coordinateSquare, euclideanOf]
  exact mul_ne_zero hu_t_ne_zero hu_t_ne_zero

-- Bounds the quadratic loss at the initial-energy scale `ε • a`, for `0 < ε ≤ 1`.
-- Shared by `pos_trajectory_matVec_uniform_bound` and `pos_trajectory_uniform_bound`,
-- both of which need this bound for the same `K := (1/2)⟨a, Ma⟩ + |⟨r, a⟩|`.
private lemma quadraticLoss_smul_le_energy_bound
    (M : Matrix ι ι ℝ) (r a : EuclideanSpace ℝ ι) (hM_psd : IsPositiveSemidefinite M)
    {ε : ℝ} (hε : 0 < ε) (hε_one : ε ≤ 1) :
    quadraticLoss M r (ε • a) ≤ (1 / 2 : ℝ) * inner ℝ a (matVec M a) + |inner ℝ r a| := by
  rw [quadraticLoss_smul]
  have haa : 0 ≤ inner ℝ a (matVec M a) := hM_psd.nonneg a
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  have hquad :
      (1 / 2 : ℝ) * ε ^ 2 * inner ℝ a (matVec M a) ≤
        (1 / 2 : ℝ) * inner ℝ a (matVec M a) := by
    nlinarith
  have hlin₁ : ε * (-inner ℝ r a) ≤ ε * |inner ℝ r a| :=
    mul_le_mul_of_nonneg_left (neg_le_abs _) hε.le
  have hlin₂ : ε * |inner ℝ r a| ≤ |inner ℝ r a| := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hε_one (abs_nonneg (inner ℝ r a))
  nlinarith

/--
Lemma 4.3 from `docs/Lasso.md`: in the non-coercive case, energy decrease still
controls the image `M xᵋ(t)`.

Informal proof reference: Section 4.3, Lemma 4.3. Choose `y` with `M y = r`.
Completing the square controls the quadratic form of `xᵋ(t) - y` by the
initial energy. Semidefinite Cauchy--Schwarz, applied coordinatewise, then
bounds `‖M (xᵋ(t) - y)‖²` by the trace of `M` times that quadratic form.
-/
theorem pos_trajectory_matVec_uniform_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (α : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r 0)
    (hu : ∀ ε > 0, posDlnGradientFlow M r 0 ε α (u ε)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℝ,
        0 ≤ t → ‖matVec M (posEffectiveParameter (u ε) t)‖ ≤ C := by
  obtain ⟨y, hy⟩ := hdata.r_mem_span
  let a := coordinateSquare α
  let K := (1 / 2 : ℝ) * inner ℝ a (matVec M a) + |inner ℝ r a|
  let Q := 2 * K + |inner ℝ y (matVec M y)|
  let A := (∑ i, M i i) * Q
  refine ⟨A + 2 + ‖r‖, ?_, ?_⟩
  · have hK : 0 ≤ K := add_nonneg
      (mul_nonneg (by norm_num) (hdata.psd.nonneg a)) (abs_nonneg _)
    have hQ : 0 ≤ Q := add_nonneg (mul_nonneg (by norm_num) hK) (abs_nonneg _)
    have hA : 0 ≤ A := mul_nonneg hdata.psd.trace_nonnegative hQ
    positivity
  · intro ε hε hε_one t ht
    have hflow := hu ε hε
    have hx0 : posEffectiveParameter (u ε) 0 = ε • a := by
      simpa [a] using
        posEffectiveParameter_zero_eq_smul_coordinateSquare M r 0 ε α (u ε) hflow hε.le
    have henergy : quadraticLoss M r (posEffectiveParameter (u ε) t) ≤ K := by
      have hmono :=
        tiltedLoss_antitone_along_pos_flow M r 0 ε α (u ε) hflow hdata.psd.symm ht
      have hinit : quadraticLoss M r (ε • a) ≤ K :=
        quadraticLoss_smul_le_energy_bound M r a hdata.psd hε hε_one
      have hmono_loss :
          quadraticLoss M r (posEffectiveParameter (u ε) t) ≤
            quadraticLoss M r (ε • a) := by
        simpa [tiltedLoss, hx0] using hmono
      exact hmono_loss.trans hinit
    let x := posEffectiveParameter (u ε) t
    let z := x - y
    have hz_energy : inner ℝ z (matVec M z) ≤ Q := by
      rw [quadraticLoss_complete_square M r x y hdata.psd.symm hy]
      have hxy : quadraticLoss M r x ≤ K := henergy
      dsimp [Q]
      linarith [le_abs_self (inner ℝ y (matVec M y))]
    have hK : 0 ≤ K := add_nonneg
      (mul_nonneg (by norm_num) (hdata.psd.nonneg a)) (abs_nonneg _)
    have hQ : 0 ≤ Q := add_nonneg (mul_nonneg (by norm_num) hK) (abs_nonneg _)
    have htrace : 0 ≤ ∑ i, M i i := hdata.psd.trace_nonnegative
    have hA : 0 ≤ A := mul_nonneg htrace hQ
    have hz_sq : ‖matVec M z‖ ^ 2 ≤ A :=
      (matVec_norm_sq_le_trace_mul M hdata.psd z).trans
        (mul_le_mul_of_nonneg_left hz_energy htrace)
    have hz_norm : ‖matVec M z‖ ≤ A + 1 := by
      nlinarith [sq_nonneg (‖matVec M z‖ - (1 / 2 : ℝ))]
    have hx_decomp : matVec M x = matVec M z + r := by
      rw [show x = z + y by simp [z], matVec_add, hy]
    calc
      ‖matVec M (posEffectiveParameter (u ε) t)‖ = ‖matVec M z + r‖ := by
        rw [show posEffectiveParameter (u ε) t = x from rfl, hx_decomp]
      _ ≤ ‖matVec M z‖ + ‖r‖ := norm_add_le _ _
      _ ≤ A + 2 + ‖r‖ := by linarith

/--
Coordinatewise identity connecting an `entropyBregman` term to the Kullback--Leibler
generator `InformationTheory.klFun t = t * log t + 1 - t`: `a log(a/b) - a + b = b * klFun (a/b)`.

This is the standard fact that the (unnormalized, univariate) relative entropy
`a log(a/b) - a + b` is `b` times the KL generator evaluated at the ratio `a/b`; it lets us
reuse Mathlib's `klFun_nonneg`/`klFun_eq_zero_iff` (built from `strictConvexOn_klFun`) instead of
reproving Gibbs' inequality from scratch.
-/
private lemma entropyBregmanTerm_eq_mul_klFun {a b : ℝ} (hb : b ≠ 0) :
    a * Real.log (a / b) - a + b = b * InformationTheory.klFun (a / b) := by
  dsimp [InformationTheory.klFun]
  field_simp
  ring

/-- Each coordinate of the entropy Bregman divergence is nonnegative once the base point `b`
is positive; the numerator `a` need only be nonnegative (this is the boundary case `a = 0`,
extended by continuity via `Real.log 0 = 0`, mentioned in `docs/Lasso.md` after Lemma 4.4). -/
private lemma entropyBregmanTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  rw [entropyBregmanTerm_eq_mul_klFun hb.ne']
  exact mul_nonneg hb.le (InformationTheory.klFun_nonneg (div_nonneg ha hb.le))

/-- The equality case of `entropyBregmanTerm_nonneg`: the term vanishes exactly at `a = b`. -/
private lemma entropyBregmanTerm_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) - a + b = 0 ↔ a = b := by
  rw [entropyBregmanTerm_eq_mul_klFun hb.ne', mul_eq_zero, or_iff_right hb.ne',
    InformationTheory.klFun_eq_zero_iff (div_nonneg ha hb.le)]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    exact div_self hb.ne'

/--
The Bregman divergence associated with the entropy mirror map is nonnegative.

Informal proof reference: `docs/Lasso.md`, Section 4.2 after Eq. (4.2).
It follows from convexity of `h`; in coordinates this is the usual nonnegativity
of relative entropy. Concretely, coordinate `i` contributes
`x_i log(x_i/y_i) - x_i + y_i = y_i * klFun(x_i/y_i) ≥ 0`, where `klFun t = t log t + 1 - t`
is Mathlib's Kullback--Leibler generator, nonnegative on `[0,∞)` by strict convexity
(`InformationTheory.klFun_nonneg`).

The first argument `x` need only be nonnegative (with the `docs/Lasso.md` convention
`0 log 0 = 0`); only the base point `y` must be positive. This is needed when `x` ranges over a
nonnegative feasible set, as in a Bregman projection.
-/
theorem entropyBregman_nonnegative
    (x y : EuclideanSpace ℝ ι) (hx : Nonnegative x) (hy : Positive y) :
    0 ≤ entropyBregman x y := by
  dsimp [entropyBregman]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  exact entropyBregmanTerm_nonneg (hx i) (hy i)

/--
The entropy Bregman divergence vanishes at `(x, y)` (with `x` nonnegative and `y` positive)
exactly when `x = y`. This is the strict-convexity / uniqueness half of Gibbs' inequality,
used to identify the unique minimizer of a Bregman projection.
-/
lemma entropyBregman_eq_zero_iff
    (x y : EuclideanSpace ℝ ι) (hx : Nonnegative x) (hy : Positive y) :
    entropyBregman x y = 0 ↔ x = y := by
  constructor
  · intro h
    dsimp [entropyBregman] at h
    have hsum : (∑ i, (x i * Real.log (x i / y i) - x i + y i)) = 0 := by linarith
    have hterm : ∀ i ∈ Finset.univ, x i * Real.log (x i / y i) - x i + y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => entropyBregmanTerm_nonneg (hx i) (hy i))).1 hsum
    ext i
    exact (entropyBregmanTerm_eq_zero_iff (hx i) (hy i)).1 (hterm i (Finset.mem_univ i))
  · intro h
    subst h
    dsimp [entropyBregman]
    have : ∀ i, x i * Real.log (x i / x i) - x i + x i = 0 := by
      intro i
      rcases (hx i).lt_or_eq with h0 | h0
      · rw [div_self h0.ne']
        simp
      · simp [← h0]
    simp only [this, Finset.sum_const_zero, mul_zero]

/--
The positive effective parameter trajectory is continuous in time.

Reused from the derivative already computed in `pos_effective_parameter_hasDerivAt`: a
`HasDerivAt` fact at every point of `ℝ` gives continuity for free via `HasDerivAt.continuousAt`.
-/
private lemma continuous_posEffectiveParameter
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε α u) (hM : M.IsSymm) :
    Continuous (posEffectiveParameter u) :=
  continuous_iff_continuousAt.mpr
    (fun τ => (pos_effective_parameter_hasDerivAt M r lambda ε α u hu hM τ).continuousAt)

/--
Chain rule for `matVec M` along a curve, proved coordinatewise (the same
`WithLp`-unfolding pattern as `hasDerivAt_coordinateSquare`).
-/
lemma matVec_hasDerivAt
    (M : Matrix ι ι ℝ) (g : ℝ → EuclideanSpace ℝ ι) (g' : EuclideanSpace ℝ ι) (t : ℝ)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ => matVec M (g τ)) (matVec M g') t := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := euclideanToPiEquiv
  have h1 : HasDerivAt (fun τ => e (g τ)) (e g') t := e.hasFDerivAt.comp_hasDerivAt t hg
  dsimp [matVec, euclideanOf]
  have hd_pi : HasDerivAt (fun τ => M.mulVec (e (g τ))) (M.mulVec (e g')) t := by
    apply hasDerivAt_pi.2
    intro i
    dsimp [Matrix.mulVec, dotProduct]
    have hterm : ∀ j, HasDerivAt (fun τ => M i j * e (g τ) j) (M i j * e g' j) t := fun j =>
      (hasDerivAt_pi.1 h1 j).const_mul (M i j)
    exact HasDerivAt.fun_sum (fun j _ => hterm j)
  exact e.symm.hasFDerivAt.comp_hasDerivAt t hd_pi

/--
Fundamental theorem of calculus for the integrated positive-effective trajectory:
`d/dt ∫₀ᵗ x(v) dv = x(t)`, taken coordinatewise via
`intervalIntegral.integral_hasDerivAt_right`.
-/
private lemma hasDerivAt_posIntegratedTrajectory
    (u : ℝ → EuclideanSpace ℝ ι) (hcont : Continuous (posEffectiveParameter u)) (t : ℝ) :
    HasDerivAt (fun τ => posIntegratedTrajectory u τ) (posEffectiveParameter u t) t := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := euclideanToPiEquiv
  dsimp [posIntegratedTrajectory, euclideanOf]
  have h_pi : HasDerivAt (fun τ => (fun i => ∫ v in (0:ℝ)..τ, posEffectiveParameter u v i))
      (fun i => posEffectiveParameter u t i) t := by
    apply hasDerivAt_pi.2
    intro i
    have hcont_i : Continuous (fun v => posEffectiveParameter u v i) :=
      (continuous_euclidean_apply i).comp hcont
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont_i.intervalIntegrable 0 t)
      (hcont_i.stronglyMeasurableAtFilter _ _)
      hcont_i.continuousAt
  exact e.symm.hasFDerivAt.comp_hasDerivAt t h_pi

/--
The key identity behind Lemma 4.4's optimality condition: the mirror-map gradient increment
along the positive-DLN trajectory with `ℓ¹` penalty `λ` is
`t • r - (t * λ) • 1 - M (integrated trajectory)`.

Informal proof: let
`F(τ) = ∇h(x(τ)) - τ • r + (τ * λ) • 1 + M z(τ)`, where `z(τ) = ∫₀^τ x(v) dv`.
By the mirror-flow equation (`pos_dln_is_entropy_mirror_flow`),
`d∇h(x(τ))/dτ = -∇ℓ_λ(x(τ)) = r - M x(τ) - λ • 1`; by the Fundamental Theorem of Calculus,
`dz(τ)/dτ = x(τ)`, so `d(M z(τ))/dτ = M x(τ)` by linearity of `M`. Hence `F'(τ) = 0`
for every `τ`, so `F` is constant, i.e. `F(t) = F(0)`. Since `z(0) = 0`, this rearranges to the
stated identity.
-/
lemma entropyMirrorGradient_sub_eq (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (β : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε β u)
    (hu_pos : ∀ t i, posEffectiveParameter u t i ≠ 0) (hM : M.IsSymm) (t : ℝ) :
    entropyMirrorGradient (posEffectiveParameter u t) -
      entropyMirrorGradient (posEffectiveParameter u 0) =
      t • r - (t * lambda) • ones - matVec M (posIntegratedTrajectory u t) := by
  set x := posEffectiveParameter u
  set z := posIntegratedTrajectory u
  have hcont : Continuous x := continuous_posEffectiveParameter M r lambda ε β u hu hM
  set F : ℝ → EuclideanSpace ℝ ι := fun τ =>
    entropyMirrorGradient (x τ) - τ • r + (τ * lambda) • ones + matVec M (z τ)
  have hderiv : ∀ τ : ℝ, HasDerivAt F 0 τ := by
    intro τ
    have h1 : HasDerivAt (fun τ => entropyMirrorGradient (x τ))
        (r - matVec M (x τ) - lambda • ones) τ := by
      have hmf_raw := pos_dln_is_entropy_mirror_flow M r lambda ε β u hu hu_pos hM τ
      dsimp [IsEntropyMirrorFlow] at hmf_raw
      rw [gradient_tiltedLoss M r lambda hM (x τ)] at hmf_raw
      convert hmf_raw using 1
      ext i
      simp [matVec, euclideanOf, ones]
      ring
    have h2 : HasDerivAt (fun τ : ℝ => τ • r) r τ := by
      simpa using (hasDerivAt_id τ).smul_const r
    have h2b : HasDerivAt (fun τ : ℝ => (τ * lambda) • (ones : EuclideanSpace ℝ ι))
        (lambda • (ones : EuclideanSpace ℝ ι)) τ := by
      simpa [smul_smul, mul_comm] using
        (hasDerivAt_id τ).smul_const (lambda • (ones : EuclideanSpace ℝ ι))
    have h3 : HasDerivAt (fun τ => matVec M (z τ)) (matVec M (x τ)) τ :=
      matVec_hasDerivAt M z (x τ) τ (hasDerivAt_posIntegratedTrajectory u hcont τ)
    have hsum := ((h1.sub h2).add h2b).add h3
    rw [show (r - matVec M (x τ) - lambda • ones) - r +
      lambda • ones + matVec M (x τ) = 0 by abel] at hsum
    exact hsum
  have hconst : F t - F 0 = ∫ _τ in (0:ℝ)..t, (0 : EuclideanSpace ℝ ι) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hderiv τ)
      intervalIntegrable_const).symm
  simp only [intervalIntegral.integral_zero, sub_eq_zero] at hconst
  have hF0 : F 0 = entropyMirrorGradient (x 0) := by
    dsimp [F]
    rw [show z 0 = 0 by ext i; simp [z, posIntegratedTrajectory, euclideanOf],
      show matVec M (0 : EuclideanSpace ℝ ι) = 0 by ext i; simp [matVec, euclideanOf]]
    simp
  rw [hF0] at hconst
  dsimp [F] at hconst
  rw [← hconst]
  abel

/--
The mirror-map gradient increment along a (λ = 0) positive-DLN trajectory lies in the
column span of `M`. This is the first-order optimality condition of Lemma 4.4 of
`docs/Lasso.md`.
-/
private lemma entropyMirrorGradient_sub_mem_span
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r 0 ε α u)
    (hu_pos : ∀ t i, posEffectiveParameter u t i ≠ 0)
    (hM : M.IsSymm) (hr : InMatrixSpan M r) (t : ℝ) :
    InMatrixSpan M
      (entropyMirrorGradient (posEffectiveParameter u t) -
        entropyMirrorGradient (posEffectiveParameter u 0)) := by
  obtain ⟨y₀, hy₀⟩ := hr
  refine ⟨t • y₀ - posIntegratedTrajectory u t, ?_⟩
  rw [matVec_sub, matVec_smul_eq, hy₀]
  rw [entropyMirrorGradient_sub_eq M r 0 ε α u hu hu_pos hM t]
  simp

/--
Coordinatewise three-point identity for the (unnormalized) entropy Bregman term
`a ↦ a log(a/b) - a + b`: this is the standard Bregman "law of cosines"
`D(z,y) - D(x,y) - D(z,x) = ⟨∇h(x) - ∇h(y), z - x⟩`, written out coordinatewise with
`∇h(a) = (1/4) log a` (the `1/4` is applied later, in `entropyBregman_three_point`).
The `z = 0` case is handled separately since `Real.log (0/y)` does not literally split as
`Real.log 0 - Real.log y` in Lean, but the `0 *` factor makes the term vanish regardless.
The identity holds for every real `z` and all nonzero `x, y`; no sign condition is needed.
-/
private lemma bregmanThreePointTerm
    {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (z * Real.log (z / y) - z + y) - (x * Real.log (x / y) - x + y) -
        (z * Real.log (z / x) - z + x) =
      (Real.log x - Real.log y) * (z - x) := by
  rcases eq_or_ne z 0 with hz0 | hz0
  · simp [hz0, Real.log_div hx hy]
    ring
  · rw [Real.log_div hz0 hy, Real.log_div hx hy, Real.log_div hz0 hx]
    ring

omit [Fintype ι] in
/-- The difference of two entropy-mirror gradients as a single `euclideanOf`. -/
private lemma entropyMirrorGradient_sub_eq_euclideanOf (x y : EuclideanSpace ℝ ι) :
    entropyMirrorGradient x - entropyMirrorGradient y =
      euclideanOf (fun i => (1 / 4 : ℝ) * (Real.log (x i) - Real.log (y i))) := by
  ext i
  dsimp [entropyMirrorGradient, euclideanOf]
  ring

/-- Coordinate expansion of the inner product against a difference of mirror gradients. -/
private lemma inner_entropyMirrorGradient_sub
    (x y h : EuclideanSpace ℝ ι) :
    inner ℝ (entropyMirrorGradient x - entropyMirrorGradient y) h =
      ∑ i, (1 / 4 : ℝ) * (Real.log (x i) - Real.log (y i)) * h i := by
  rw [entropyMirrorGradient_sub_eq_euclideanOf]
  dsimp [euclideanOf]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  dsimp [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

/--
The three-point (Bregman "law of cosines") identity for `entropyBregman`:
`D(z,y) - D(x,y) - D(z,x) = ⟨∇h(x) - ∇h(y), z - x⟩`.

Informal proof: expand both sides coordinatewise using `bregmanThreePointTerm` and
`inner_entropyMirrorGradient_sub`. This is the standard three-point identity for Bregman
divergences (see e.g. Bregman 1967 or Chen–Teboulle 1993, "Convergence Analysis of Proximal-Like
Minimization Algorithms Using Bregman Functions"), specialized to the entropy mirror map.
-/
private lemma entropyBregman_three_point
    (x y z : EuclideanSpace ℝ ι) (hx : Positive x) (hy : Positive y) :
    entropyBregman z y - entropyBregman x y - entropyBregman z x =
      inner ℝ (entropyMirrorGradient x - entropyMirrorGradient y) (z - x) := by
  rw [inner_entropyMirrorGradient_sub]
  dsimp [entropyBregman]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := bregmanThreePointTerm (hx i).ne' (hy i).ne' (z := z i)
  change (1 / 4 : ℝ) * (z i * Real.log (z i / y i) - z i + y i) -
      (1 / 4 : ℝ) * (x i * Real.log (x i / y i) - x i + y i) -
      (1 / 4 : ℝ) * (z i * Real.log (z i / x i) - z i + x i) =
      (1 / 4 : ℝ) * (Real.log (x i) - Real.log (y i)) * (z - x) i
  rw [show (z - x) i = z i - x i from rfl]
  linear_combination (1 / 4 : ℝ) * h

/--
Lemma 4.4 from `docs/Lasso.md`: the positive-DLN trajectory is the Bregman
projection of its initialization onto the affine fiber with the same `M x`.

Informal proof reference: Section 4.3, Lemma 4.4. The first-order optimality
condition for the constrained Bregman projection is
`∇h(x(t)) - ∇h(x(0)) ∈ Span M`; integrating the mirror-flow equation shows this
condition for the DLN trajectory. Strict convexity gives uniqueness.

Note on hypotheses: `docs/Lasso.md` proves this lemma only for `λ = 0` (see the discussion
preceding Lemma 4.3 in Section 4.3, "We now assume that we are in this case"), so this
theorem fixes `lambda = 0` rather than taking a free `lambda` (matching
`pos_trajectory_matVec_uniform_bound`, the Lean statement of Lemma 4.3). Of the standing
assumptions only the symmetry of `M` and `r ∈ Span M` are used; positive semidefiniteness is not
needed. The
uniqueness clause also requires `y` to lie in the feasible set: `IsMinOn f s y` alone only
says `f y ≤ f x` for `x ∈ s` and does not imply `y ∈ s` (e.g. `y = posEffectiveParameter u 0`
trivially satisfies `IsMinOn` since `entropyBregman` is everywhere nonnegative and vanishes
there), so without a membership hypothesis the uniqueness claim would be false.
-/
theorem bregman_projection_characterization
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (ε : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hM : M.IsSymm) (hr : InMatrixSpan M r)
    (hu : posDlnGradientFlow M r 0 ε α u)
    (hε : 0 < ε) (hα : NonzeroCoordinates α)
    (t : ℝ) :
    IsMinOn
        (fun x => entropyBregman x (posEffectiveParameter u 0))
        {x | Nonnegative x ∧ matVec M x = matVec M (posEffectiveParameter u t)}
        (posEffectiveParameter u t) ∧
      ∀ y : EuclideanSpace ℝ ι,
        Nonnegative y → matVec M y = matVec M (posEffectiveParameter u t) →
        IsMinOn
          (fun x => entropyBregman x (posEffectiveParameter u 0))
          {x | Nonnegative x ∧ matVec M x = matVec M (posEffectiveParameter u t)}
          y →
        y = posEffectiveParameter u t := by
  have hu_pos : ∀ t i, posEffectiveParameter u t i ≠ 0 :=
    posEffectiveParameter_ne_zero M r 0 ε α u hu hε hα hM
  have hx_nonneg : Nonnegative (posEffectiveParameter u t) := posEffectiveParameter_nonnegative u t
  have hy0_nonneg : Nonnegative (posEffectiveParameter u 0) := posEffectiveParameter_nonnegative u 0
  have hx_pos : Positive (posEffectiveParameter u t) :=
    fun i => lt_of_le_of_ne (hx_nonneg i) (Ne.symm (hu_pos t i))
  have hy0_pos : Positive (posEffectiveParameter u 0) :=
    fun i => lt_of_le_of_ne (hy0_nonneg i) (Ne.symm (hu_pos 0 i))
  obtain ⟨w, hw⟩ :=
    entropyMirrorGradient_sub_mem_span M r ε α u hu hu_pos hM hr t
  have hcross : ∀ z : EuclideanSpace ℝ ι, matVec M z = matVec M (posEffectiveParameter u t) →
      inner ℝ (entropyMirrorGradient (posEffectiveParameter u t) -
        entropyMirrorGradient (posEffectiveParameter u 0)) (z - posEffectiveParameter u t) = 0 := by
    intro z hz
    rw [← hw, ← inner_matVec_comm_of_isSymm M hM w (z - posEffectiveParameter u t), matVec_sub, hz,
      sub_self]
    exact inner_zero_right w
  have hmin : ∀ z : EuclideanSpace ℝ ι, Nonnegative z →
      matVec M z = matVec M (posEffectiveParameter u t) →
      entropyBregman (posEffectiveParameter u t) (posEffectiveParameter u 0) ≤
        entropyBregman z (posEffectiveParameter u 0) := by
    intro z hz_nonneg hz_eq
    have h3pt := entropyBregman_three_point (posEffectiveParameter u t) (posEffectiveParameter u 0)
      z hx_pos hy0_pos
    rw [hcross z hz_eq] at h3pt
    have hnn : 0 ≤ entropyBregman z (posEffectiveParameter u t) :=
      entropyBregman_nonnegative z (posEffectiveParameter u t) hz_nonneg hx_pos
    linarith [h3pt, hnn]
  refine ⟨isMinOn_iff.mpr fun z hz => hmin z hz.1 hz.2, ?_⟩
  intro y hy_nonneg hy_eq hy_min
  rw [isMinOn_iff] at hy_min
  have hxy : entropyBregman y (posEffectiveParameter u 0) ≤
      entropyBregman (posEffectiveParameter u t) (posEffectiveParameter u 0) :=
    hy_min (posEffectiveParameter u t) ⟨hx_nonneg, rfl⟩
  have hyx : entropyBregman (posEffectiveParameter u t) (posEffectiveParameter u 0) ≤
      entropyBregman y (posEffectiveParameter u 0) := hmin y hy_nonneg hy_eq
  have heq : entropyBregman y (posEffectiveParameter u 0) =
      entropyBregman (posEffectiveParameter u t) (posEffectiveParameter u 0) :=
    le_antisymm hxy hyx
  have h3pt := entropyBregman_three_point (posEffectiveParameter u t) (posEffectiveParameter u 0)
    y hx_pos hy0_pos
  rw [hcross y hy_eq, heq] at h3pt
  have hzero : entropyBregman y (posEffectiveParameter u t) = 0 := by linarith [h3pt]
  exact (entropyBregman_eq_zero_iff y (posEffectiveParameter u t) hy_nonneg hx_pos).1 hzero

-- Splits `x * log(x/y)` even when `x = 0` (both sides vanish, matching the
-- `0 log 0 = 0` convention from `docs/Lasso.md`).
private lemma mul_log_div_eq (x y : ℝ) (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  rcases eq_or_ne x 0 with hx0 | hx0
  · simp [hx0]
  · rw [Real.log_div hx0 hy]; ring

-- Algebraic expansion of `4 * D(x', ε α²)` used to bound the Bregman
-- projection in Lemma 4.5.  Writing `L = -log ε`, this is Eq. (4.8) from
-- `docs/Lasso.md` before the coordinatewise bounds are applied.
private lemma entropyBregman_scaled_four_eq
    (α x' : EuclideanSpace ℝ ι) (hα : NonzeroCoordinates α) (ε : ℝ) (hε : 0 < ε) :
    4 * entropyBregman x' (ε • coordinateSquare α) =
      (∑ i, (x' i * Real.log (x' i) - x' i))
        + (-Real.log ε) * (∑ i, x' i)
        - (∑ i, x' i * Real.log (α i * α i))
        + ε * (∑ i, α i * α i) := by
  have hshape : entropyBregman x' (ε • coordinateSquare α) =
      (1 / 4 : ℝ) * ∑ i, (x' i * Real.log (x' i / (ε * (α i * α i))) - x' i + ε * (α i * α i)) :=
    rfl
  rw [hshape]
  have hpt : ∀ i,
      x' i * Real.log (x' i / (ε * (α i * α i))) - x' i + ε * (α i * α i) =
      (x' i * Real.log (x' i) - x' i) + (-Real.log ε) * x' i - x' i * Real.log (α i * α i) +
        ε * (α i * α i) := by
    intro i
    have hy : ε * (α i * α i) ≠ 0 := mul_ne_zero hε.ne' (mul_ne_zero (hα i) (hα i))
    rw [mul_log_div_eq (x' i) (ε * (α i * α i)) hy,
      Real.log_mul hε.ne' (mul_ne_zero (hα i) (hα i))]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  ring

-- `t - 1 ≤ t * log t` for `t ≥ 0`, reusing Mathlib's KL-generator nonnegativity
-- (`InformationTheory.klFun t = t * log t + 1 - t ≥ 0`) rather than reproving
-- the boundedness of `t ↦ t log t` from scratch.
private lemma mul_log_sub_one_le (t : ℝ) (ht : 0 ≤ t) : t - 1 ≤ t * Real.log t := by
  have h := InformationTheory.klFun_nonneg ht
  dsimp [InformationTheory.klFun] at h
  linarith

-- `t * log t ≤ t ^ 2` for `t ≥ 0`, from the standard bound `log t ≤ t - 1`.
private lemma mul_log_le_sq (t : ℝ) (ht : 0 ≤ t) : t * Real.log t ≤ t ^ 2 := by
  rcases ht.eq_or_lt with h0 | h0
  · simp [← h0]
  · have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos h0
    nlinarith [h0.le]

private lemma sum_eq_inner_ones (x : EuclideanSpace ℝ ι) :
    (∑ i, x i) = inner ℝ (ones : EuclideanSpace ℝ ι) x := by
  dsimp [ones, euclideanOf]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  dsimp [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- The fixed "log-scale" vector `ℓᵢ = log(αᵢ²)` used to compare `D(·, εα²)` to `‖·‖`
via Cauchy–Schwarz. -/
private noncomputable def alphaLogSq (α : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  euclideanOf (fun i => Real.log (α i * α i))

private lemma inner_eq_sum_mul_alphaLogSq (α x' : EuclideanSpace ℝ ι) :
    (∑ i, x' i * Real.log (α i * α i)) = inner ℝ x' (alphaLogSq α) := by
  dsimp [alphaLogSq, euclideanOf]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  dsimp [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

/--
Lower half of Eq. (4.8) from `docs/Lasso.md`, stated with `L = -log ε` in place
of `log(1/ε)` and with the Euclidean norm `‖x'‖` in place of `‖x'‖₁` (valid
since `‖x'‖ ≤ ‖x'‖₁ = ∑ x'ᵢ` for `x' ≥ 0`, `norm_le_sum_of_nonnegative`).  Requires
`log ε ≤ -1` (i.e. `ε ≤ 1/e`) so that the coefficient of `∑ x'ᵢ` is nonnegative.
-/
private lemma entropyBregman_scaled_lower_bound
    (α x' : EuclideanSpace ℝ ι) (hα : NonzeroCoordinates α) (hx' : Nonnegative x')
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : Real.log ε ≤ -1) :
    ((-Real.log ε - ‖alphaLogSq α‖) * ‖x'‖ - Fintype.card ι) ≤
      4 * entropyBregman x' (ε • coordinateSquare α) := by
  rw [entropyBregman_scaled_four_eq α x' hα ε hε0]
  have h1 : (-(Fintype.card ι : ℝ)) ≤ ∑ i, (x' i * Real.log (x' i) - x' i) := by
    calc (-(Fintype.card ι : ℝ)) = ∑ _i : ι, (-1 : ℝ) := by simp
      _ ≤ ∑ i, (x' i * Real.log (x' i) - x' i) :=
        Finset.sum_le_sum (fun i _ => by linarith [mul_log_sub_one_le (x' i) (hx' i)])
  have h2 : - ‖alphaLogSq α‖ * ‖x'‖ ≤ - (∑ i, x' i * Real.log (α i * α i)) := by
    have hCS : (∑ i, x' i * Real.log (α i * α i)) ≤ ‖x'‖ * ‖alphaLogSq α‖ := by
      simpa [inner_eq_sum_mul_alphaLogSq] using real_inner_le_norm x' (alphaLogSq α)
    nlinarith
  have h3 : (-Real.log ε) * ‖x'‖ ≤ (-Real.log ε) * (∑ i, x' i) :=
    mul_le_mul_of_nonneg_left (norm_le_sum_of_nonnegative x' hx') (by linarith)
  have hε2 : (0 : ℝ) ≤ ε * ∑ i, α i * α i :=
    mul_nonneg hε0.le (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
  linarith [h1, h2, h3, hε2]

/--
Upper half of Eq. (4.8) from `docs/Lasso.md`, in the same `L = -log ε` /
Euclidean-norm normalization as `entropyBregman_scaled_lower_bound`.  Requires
only `ε ≤ 1` (so `L ≥ 0`).
-/
private lemma entropyBregman_scaled_upper_bound
    (α x' : EuclideanSpace ℝ ι) (hα : NonzeroCoordinates α) (hx' : Nonnegative x')
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    4 * entropyBregman x' (ε • coordinateSquare α) ≤
      ‖x'‖ ^ 2 + (-Real.log ε) * ‖(ones : EuclideanSpace ℝ ι)‖ * ‖x'‖ +
        ‖x'‖ * ‖alphaLogSq α‖ + ‖α‖ ^ 2 := by
  rw [entropyBregman_scaled_four_eq α x' hα ε hε0]
  have hlogε0 : Real.log ε ≤ 0 := (Real.log_nonpos_iff hε0.le).mpr hε1
  have h1 : ∑ i, (x' i * Real.log (x' i) - x' i) ≤ ‖x'‖ ^ 2 := by
    calc ∑ i, (x' i * Real.log (x' i) - x' i) ≤ ∑ i, x' i ^ 2 :=
        Finset.sum_le_sum (fun i _ => by
          have := mul_log_le_sq (x' i) (hx' i)
          linarith [hx' i])
      _ = ‖x'‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x').symm
  have h2 : (-Real.log ε) * (∑ i, x' i) ≤ (-Real.log ε) * ‖(ones : EuclideanSpace ℝ ι)‖ * ‖x'‖ := by
    have hCS : (∑ i, x' i) ≤ ‖(ones : EuclideanSpace ℝ ι)‖ * ‖x'‖ := by
      rw [sum_eq_inner_ones]; exact real_inner_le_norm ones x'
    have hLnonneg : (0 : ℝ) ≤ -Real.log ε := by linarith
    nlinarith
  have h3 : - (∑ i, x' i * Real.log (α i * α i)) ≤ ‖x'‖ * ‖alphaLogSq α‖ := by
    rw [inner_eq_sum_mul_alphaLogSq]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm x' (alphaLogSq α))
  have h4 : ε * (∑ i, α i * α i) ≤ ‖α‖ ^ 2 := by
    have hSnn : (0 : ℝ) ≤ ∑ i, α i * α i := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have hSeq : (∑ i, α i * α i) = ‖α‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    nlinarith [hSeq, hSnn, hε1]
  linarith [h1, h2, h3, h4]

-- Evaluating a finite sum of `EuclideanSpace` vectors coordinatewise.
private lemma sum_apply_euclidean (f : ι → EuclideanSpace ℝ ι) (j : ι) :
    (∑ i, f i) j = ∑ i, (f i) j := by
  simp

/-- The `j`-th column of `M`, as a Euclidean vector. -/
private noncomputable def matVecColumn (M : Matrix ι ι ℝ) (j : ι) : EuclideanSpace ℝ ι :=
  euclideanOf (fun k => M k j)

omit [Fintype ι] in
private lemma matVecColumn_apply (M : Matrix ι ι ℝ) (j k : ι) :
    matVecColumn M j k = M k j := rfl

-- `matVec M` applied to a vector `u` agrees with the conic combination of the columns
-- of `M` weighted by the coordinates of `u`; the bridge needed to view `InCone (columns
-- of M) y` as `∃ u ≥ 0, matVec M u = y` for `Lemma 4.7` (`nonnegative_solution_norm_bound`).
private lemma sum_smul_matVecColumn (M : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    (∑ j, u j • matVecColumn M j) = matVec M u := by
  ext k
  rw [sum_apply_euclidean]
  have hshape : (matVec M u) k = ∑ j, M k j * u j := rfl
  rw [hshape]
  have hpt : ∀ j, (u j • matVecColumn M j) k = M k j * u j := by
    intro j
    change u j * matVecColumn M j k = M k j * u j
    rw [matVecColumn_apply]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j)]

/--
Lemma 4.7 from `docs/Lasso.md`, specialized to the columns of `M`: every
nonnegative-feasible `y = M u` (`u ≥ 0`) has a nonnegative-feasible witness
`β` whose norm is controlled by `‖y‖`, uniformly in `y`.

This packages `nonnegative_solution_norm_bound` from `LeanMachineLearning.Optimization.Lasso.LCP`
(the conic-Carathéodory-based proof of Lemma 4.7) against the column family
`a j = matVecColumn M j`, using `sum_smul_matVecColumn` to identify conic
combinations of columns with `matVec M`.
-/
private lemma feasible_norm_controlled_solution (M : Matrix ι ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : EuclideanSpace ℝ ι, (∃ u : EuclideanSpace ℝ ι, Nonnegative u ∧ matVec M u = y) →
        ∃ β : EuclideanSpace ℝ ι, Nonnegative β ∧ matVec M β = y ∧ ‖β‖ ≤ C * ‖y‖ := by
  set a : ι → EuclideanSpace ℝ ι := matVecColumn M with ha
  obtain ⟨C, hC0, hCbound⟩ := nonnegative_solution_norm_bound a
  refine ⟨C, hC0, ?_⟩
  rintro y ⟨u, hu_nonneg, hu_eq⟩
  have hy_cone : InCone a y := ⟨u, hu_nonneg, by rw [ha]; exact hu_eq ▸ sum_smul_matVecColumn M u⟩
  obtain ⟨x, hx_nonneg, hx_sum, hx_norm⟩ := hCbound y hy_cone
  refine ⟨euclideanOf x, fun i => hx_nonneg i, ?_, hx_norm⟩
  rw [← hx_sum, ha, ← sum_smul_matVecColumn M (euclideanOf x)]
  rfl

-- For any y in a seminormed group, ‖y‖ ≤ (1 + ‖y‖²) / 2.
-- This follows from (‖y‖ - 1)² ≥ 0 expanded.
lemma norm_le_half_add_half_norm_sq {α : Type*} [SeminormedAddCommGroup α] (y : α) :
    ‖y‖ ≤ (1 + ‖y‖ ^ 2) / 2 := by
  have h := sq_nonneg (‖y‖ - 1)
  nlinarith

/-- The estimate behind the comparison (4.8): with `L = -log ε ≥ 1 + 3ℓ + 2a²`, the
initialization-dependent terms `ℓ` and `a` are absorbed by the common factor `L - ℓ`. -/
private lemma le_of_log_scale_comparison {L l a c n x b : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hb : 0 ≤ b) (hL : 1 + 3 * l + 2 * a ^ 2 ≤ L)
    (h : (L - l) * x - c ≤ b ^ 2 + L * n * b + b * l + a ^ 2) :
    x ≤ c + b ^ 2 + (2 * n + 1) * b + 1 / 2 := by
  have hA : 1 ≤ L - l := by linarith [sq_nonneg a]
  refine le_of_mul_le_mul_left (a := L - l) ?_ (by linarith)
  have h1 : c + b ^ 2 ≤ (L - l) * (c + b ^ 2) := le_mul_of_one_le_left (by positivity) hA
  have h2 : L * (n * b) ≤ 2 * (L - l) * (n * b) :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg a]) (by positivity)
  have h3 : l * b ≤ (L - l) * b := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg a]) hb
  linarith

/-- Faithful quantifier order for Lemma 4.5: `C` depends only on the matrix
(and the ambient finite dimension), while the smallness threshold may depend
on the initialization `α`.

The proof compares the Bregman minimizer with the nonnegative minimum-norm
solution from Lemma 4.7. Uniform entropy estimates absorb the fixed
`log(αᵢ²)` terms by choosing `ε₀(α)` sufficiently small; the remaining
polynomial coefficient depends only on `M` and the dimension. This is the
argument around Eq. (4.8) in <https://arxiv.org/abs/2509.18766>, cross-checked
with the standard convex minimizer framework in Boyd--Vandenberghe
<https://web.stanford.edu/~boyd/cvxbook/>.
-/
theorem bregman_projection_fiber_norm_bound (M : Matrix ι ι ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : EuclideanSpace ℝ ι, NonzeroCoordinates α →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ∀ y : EuclideanSpace ℝ ι,
              (∃ u : EuclideanSpace ℝ ι, Nonnegative u ∧ matVec M u = y) →
              ∀ x : EuclideanSpace ℝ ι, Nonnegative x →
                IsMinOn
                    (fun z => entropyBregman z (ε • coordinateSquare α))
                    {z | Nonnegative z ∧ matVec M z = y} x →
                  ‖x‖ ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := feasible_norm_controlled_solution M
  refine ⟨Fintype.card ι + C₀ ^ 2 + (2 * ‖(ones : EuclideanSpace ℝ ι)‖ + 1) * C₀ + 1,
    by positivity, fun α hα => ⟨Real.exp (-(1 + 3 * ‖alphaLogSq α‖ + 2 * ‖α‖ ^ 2)),
      Real.exp_pos _, fun ε hε0 hεε₀ y hy x hx_nonneg hx_min => ?_⟩⟩
  obtain ⟨β, hβ_nonneg, hβ_eq, hβ_norm⟩ := hC₀ y hy
  have hL : 1 + 3 * ‖alphaLogSq α‖ + 2 * ‖α‖ ^ 2 ≤ -Real.log ε :=
    le_neg.1 ((Real.log_le_iff_le_exp hε0).2 hεε₀)
  have hlogε_le : Real.log ε ≤ -1 := by linarith [norm_nonneg (alphaLogSq α), sq_nonneg ‖α‖]
  have hε1 : ε ≤ 1 := (Real.log_nonpos_iff hε0.le).1 (by linarith)
  have hx_beta : entropyBregman x (ε • coordinateSquare α) ≤
      entropyBregman β (ε • coordinateSquare α) := hx_min ⟨hβ_nonneg, hβ_eq⟩
  have hx := le_of_log_scale_comparison (norm_nonneg _) (Nat.cast_nonneg _) (norm_nonneg _)
    (norm_nonneg β) hL ((entropyBregman_scaled_lower_bound α x hα hx_nonneg ε hε0 hlogε_le).trans
      ((mul_le_mul_of_nonneg_left hx_beta (by norm_num)).trans
        (entropyBregman_scaled_upper_bound α β hα hβ_nonneg ε hε0 hε1)))
  have hβsq : ‖β‖ ^ 2 ≤ C₀ ^ 2 * ‖y‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg β) hβ_norm 2).trans_eq (mul_pow _ _ _)
  have hβlin : (2 * ‖(ones : EuclideanSpace ℝ ι)‖ + 1) * ‖β‖ ≤
      (2 * ‖(ones : EuclideanSpace ℝ ι)‖ + 1) * C₀ * (1 + ‖y‖ ^ 2) := by
    rw [mul_assoc]
    gcongr
    refine hβ_norm.trans (mul_le_mul_of_nonneg_left ?_ hC₀0)
    linarith [norm_le_half_add_half_norm_sq y, sq_nonneg ‖y‖]
  have hrest : 0 ≤ (Fintype.card ι + 1 : ℝ) * ‖y‖ ^ 2 := by positivity
  linarith [sq_nonneg C₀]

/--
Lemma 4.5 from `docs/Lasso.md`: Bregman projections on nonnegative affine
fibers have a norm bound polynomial in the fiber value.

Informal proof reference: Section 4.3, Lemma 4.5.  Compare the entropy
Bregman objective at its minimizer with a minimum-norm feasible nonnegative
solution supplied by Lemma 4.7.  The coordinate expression for the Bregman
divergence is sandwiched between a linear lower bound and a quadratic upper
bound in `‖x‖`, uniformly for small `ε`.

Note on hypotheses: as in `bregman_projection_characterization`, `IsMinOn f s x`
alone does not imply `x ∈ s`, so the minimality hypothesis alone cannot pin down
`Nonnegative x` (e.g. `x = ε • coordinateSquare α` trivially satisfies `IsMinOn`
against any `s` on which `entropyBregman` is nonnegative, since it makes the
divergence itself vanish). We therefore add `Nonnegative x` explicitly; at every
call site (`pos_trajectory_uniform_bound` below) this holds automatically via
`posEffectiveParameter_nonnegative`.
-/
theorem bregman_projection_fiber_norm_bound_fixed_initialization
    (M : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (hα : NonzeroCoordinates α) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ y : EuclideanSpace ℝ ι,
          (∃ u : EuclideanSpace ℝ ι, Nonnegative u ∧ matVec M u = y) →
          ∀ x : EuclideanSpace ℝ ι, Nonnegative x →
            IsMinOn
              (fun z => entropyBregman z (ε • coordinateSquare α))
              {z | Nonnegative z ∧ matVec M z = y}
              x →
            ‖x‖ ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := bregman_projection_fiber_norm_bound M
  obtain ⟨ε₀, hε₀, hbound⟩ := h α hα
  exact ⟨C, ε₀, hC, hε₀, hbound⟩

/-- The coercive case `lambda > 0` of Proposition 4.1. The tilted loss decreases along the
flow, and completing the square bounds the quadratic loss from below; so `lambda * ⟨1, x(t)⟩`,
which dominates `lambda * ‖x(t)‖`, is bounded by the initial energy. -/
private lemma mul_norm_posEffectiveParameter_le {M : Matrix ι ι ℝ} {r y : EuclideanSpace ℝ ι}
    {lambda ε : ℝ} {α : EuclideanSpace ℝ ι} {u : ℝ → EuclideanSpace ℝ ι}
    (hM : IsPositiveSemidefinite M) (hy : matVec M y = r) (hlam : 0 ≤ lambda)
    (hflow : posDlnGradientFlow M r lambda ε α u) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    lambda * ‖posEffectiveParameter u t‖ ≤
      (1 / 2 : ℝ) * inner ℝ (coordinateSquare α) (matVec M (coordinateSquare α)) +
        |inner ℝ r (coordinateSquare α)| + lambda * inner ℝ ones (coordinateSquare α) +
        (1 / 2 : ℝ) * inner ℝ y (matVec M y) := by
  have hone : 0 ≤ inner ℝ (ones : EuclideanSpace ℝ ι) (coordinateSquare α) := by
    rw [← sum_eq_inner_ones]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (α i)
  have hmono := tiltedLoss_antitone_along_pos_flow M r lambda ε α u hflow hM.symm ht
  simp only [posEffectiveParameter_zero_eq_smul_coordinateSquare M r lambda ε α u hflow hε0.le,
    tiltedLoss, real_inner_smul_right] at hmono
  have hinit := quadraticLoss_smul_le_energy_bound M r (coordinateSquare α) hM hε0 hε1
  have hone' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hone hε1) hlam
  have hsquare := quadraticLoss_complete_square M r (posEffectiveParameter u t) y hM.symm hy
  have hnonneg := hM.nonneg (posEffectiveParameter u t - y)
  have hnorm := (norm_le_sum_of_nonnegative _ (posEffectiveParameter_nonnegative u t)).trans_eq
    (sum_eq_inner_ones _)
  linarith [mul_le_mul_of_nonneg_left hnorm hlam]

/--
Proposition 4.1 from `docs/Lasso.md`: the positive effective trajectories are
uniformly bounded in time for all sufficiently small initializations.

Informal proof reference: Section 4.3, Proposition 4.1. Lemma 4.2 bounds
`\widetilde L`; Lemma 4.3 bounds `M x(t)` when coercivity is unavailable; Lemma
4.4 turns the trajectory into a Bregman projection; Lemma 4.5 bounds that
projection by a polynomial in `‖M x(t)‖`.
-/
theorem pos_trajectory_uniform_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (α : EuclideanSpace ℝ ι) (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hα : NonzeroCoordinates α)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε α (u ε)) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ,
        0 ≤ t → ‖posEffectiveParameter (u ε) t‖ ≤ C := by
  rcases hdata.lambda_nonneg.eq_or_lt with hlam0 | hlampos
  · -- `lambda = 0`: the hard case, combining Lemma 4.3 (`pos_trajectory_matVec_uniform_bound`),
    -- Lemma 4.4 (`bregman_projection_characterization`) and Lemma 4.5
    -- (`bregman_projection_fiber_norm_bound`) as in the proof of Prop. 4.1.
    subst hlam0
    obtain ⟨C₃, hC₃0, hC₃⟩ := pos_trajectory_matVec_uniform_bound M r α u hdata hu
    obtain ⟨C₄, hC₄0, hC₄all⟩ := bregman_projection_fiber_norm_bound M
    obtain ⟨ε₀breg, hε₀breg0, hC₄⟩ := hC₄all α hα
    refine ⟨C₄ * (1 + C₃ ^ 2), min ε₀breg 1, by positivity, lt_min hε₀breg0 one_pos, ?_⟩
    intro ε hε0 hεε₀ t ht
    have hε_breg : ε ≤ ε₀breg := hεε₀.trans (min_le_left _ _)
    have hε1 : ε ≤ 1 := hεε₀.trans (min_le_right _ _)
    have hchar := bregman_projection_characterization M r ε α (u ε) hdata.psd.symm hdata.r_mem_span
      (hu ε hε0)
      hε0 hα t
    have hzero_eq : posEffectiveParameter (u ε) 0 = ε • coordinateSquare α :=
      posEffectiveParameter_zero_eq_smul_coordinateSquare M r 0 ε α (u ε) (hu ε hε0) hε0.le
    rw [hzero_eq] at hchar
    have hy_feas : ∃ w : EuclideanSpace ℝ ι, Nonnegative w ∧
        matVec M w = matVec M (posEffectiveParameter (u ε) t) :=
      ⟨posEffectiveParameter (u ε) t, posEffectiveParameter_nonnegative _ _, rfl⟩
    have hbound := hC₄ ε hε0 hε_breg (matVec M (posEffectiveParameter (u ε) t)) hy_feas
      (posEffectiveParameter (u ε) t) (posEffectiveParameter_nonnegative _ _) hchar.1
    have hmatvec_bound := hC₃ ε hε0 hε1 t ht
    calc ‖posEffectiveParameter (u ε) t‖ ≤
        C₄ * (1 + ‖matVec M (posEffectiveParameter (u ε) t)‖ ^ 2) := hbound
      _ ≤ C₄ * (1 + C₃ ^ 2) := by
          have h1 : ‖matVec M (posEffectiveParameter (u ε) t)‖ ^ 2 ≤ C₃ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hmatvec_bound 2
          nlinarith [hC₄0, h1]
  · -- `lambda > 0`: the coercive case, `mul_norm_posEffectiveParameter_le`.
    obtain ⟨y, hy⟩ := hdata.r_mem_span
    set K := (1 / 2 : ℝ) * inner ℝ (coordinateSquare α) (matVec M (coordinateSquare α)) +
      |inner ℝ r (coordinateSquare α)| + lambda * inner ℝ ones (coordinateSquare α) +
      (1 / 2 : ℝ) * inner ℝ y (matVec M y) with hK
    refine ⟨|K / lambda| + 1, 1, by positivity, one_pos, fun ε hε0 hε1 t ht => ?_⟩
    have h := mul_norm_posEffectiveParameter_le hdata.psd hy hlampos.le (hu ε hε0) hε0 hε1 ht
    rw [← hK, ← le_div_iff₀' hlampos] at h
    linarith [le_abs_self (K / lambda)]

end Lasso

end

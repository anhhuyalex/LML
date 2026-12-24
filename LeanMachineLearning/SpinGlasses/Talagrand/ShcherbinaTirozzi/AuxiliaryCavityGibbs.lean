/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityEndpoint
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The auxiliary cavity system of the Shcherbina–Tirozzi model

The auxiliary path `ν_{t,v}` of Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I,
Section 3.2, isolates the last of `M + 1` constraints. Its field is replaced by `S_v`, which
interpolates between the field on the cavity path (`v = 1`) and a Gaussian variable that does not
depend on the spins (`v = 0`). A replica is a spin `σ` with an independent Gaussian variable `ξ`.

## Main declarations

* `SpinGlasses.shcherbinaTirozziAuxField`: the field `S_v`.
* `SpinGlasses.shcherbinaTirozziAuxGibbs`: the Gibbs measure of one replica.

After `open scoped SpinGlasses.DisorderNotation`:

* `cavGibbs[N, M, κ, h, r, rBar, t, u, d]`: the Gibbs measure of the cavity path at time `t`.
* `cavOverlap[N, t, x, y]`: the overlap of two spins whose last term carries the factor `t`.
* `cavError[N, M, κ, h, r, rBar, t, u, q, ρ]`: the error term of Proposition 3.2.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped SpinGlasses.DisorderNotation

namespace SpinGlasses

namespace DisorderNotation

/-- The Gibbs measure of the cavity path at time `t`, for the disorder `d = (y, (g, g₀))`. -/
scoped notation "cavGibbs[" N ", " M ", " κ ", " h ", " r ", " rBar ", " t ", " u ", " d "]" =>
  Measure.tilted (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))) fun σ =>
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t (Prod.fst (d : CavDis[N, M])) (fun _ => u)
      (Prod.fst (Prod.snd (d : CavDis[N, M]))) (Prod.snd (Prod.snd (d : CavDis[N, M]))) σ

/-- The overlap of the spins `x` and `y`, whose last term carries the factor `t`. -/
scoped notation "cavOverlap[" N ", " t ", " x ", " y "]" =>
  ((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, x (Fin.castSucc i) * y (Fin.castSucc i)) +
    t * (x (Fin.last N) * y (Fin.last N)))

/-- The error term of Proposition 3.2.10: the `L²` distances of the overlaps `R_{1,2}` and
`R_{1,1}` to `q` and `ρ` on the cavity path at time `t`, plus `(N + 1)⁻¹`. -/
scoped notation "cavError[" N ", " M ", " κ ", " h ", " r ", " rBar ", " t ", " u ", " q ", "
    ρ "]" =>
  Real.sqrt (∫ d, ∫ p : Fin 2 → EuclideanSpace ℝ (Fin (N + 1)),
      (((N : ℝ) + 1)⁻¹ * inner ℝ (p 0) (p 1) - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]) +
    Real.sqrt (∫ d, ∫ x : EuclideanSpace ℝ (Fin (N + 1)), (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2
      ∂(cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]) + ((N : ℝ) + 1)⁻¹

end DisorderNotation

variable {N M : ℕ}

/-- **The field `S_v` of the isolated constraint** (Talagrand, Section 3.2): `√v S` plus
`√(1 - v) (√q z + √(ρ - q) ξ)`, for the disorder `w = ((y, (g, g₀)), z)` and the replica
`p = (σ, ξ)`. Here `S` is the field of the last row of `g` on the cavity path at time `t`. -/
noncomputable def shcherbinaTirozziAuxField (t v q ρ : ℝ) (w : AuxDis[N, M])
    (p : ℝ^(N + 1) × ℝ) : ℝ :=
  Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
    Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)

/-- The defining formula of `shcherbinaTirozziAuxField`, for rewriting. -/
theorem shcherbinaTirozziAuxField_def (t v q ρ : ℝ) (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :
    shcherbinaTirozziAuxField t v q ρ w p =
      Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
        Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2) := rfl

/-- At `v = 0` the field of the isolated constraint does not depend on the spin. -/
theorem shcherbinaTirozziAuxField_zero (t q ρ : ℝ) (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :
    shcherbinaTirozziAuxField t 0 q ρ w p = Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2 := by
  simp [shcherbinaTirozziAuxField_def]

/-- At `v = 1` the field of the isolated constraint is the field on the cavity path. -/
theorem shcherbinaTirozziAuxField_one (t q ρ : ℝ) (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :
    shcherbinaTirozziAuxField t 1 q ρ w p = cfield[N, t, w.1.2.1, Fin.last M, p.1] := by
  simp [shcherbinaTirozziAuxField_def]

/-- **The Gibbs measure of one replica on the auxiliary path `ν_{t,v}`**, for the disorder
`w = ((y, (g, g₀)), z)`: the cavity Hamiltonian with the first `M` rows of `g`, and the potential
`u (S_v)` of the isolated constraint. The reference measure is Lebesgue measure for the spin and
the standard Gaussian law for `ξ`. -/
noncomputable def shcherbinaTirozziAuxGibbs (κ h r rBar t v q ρ : ℝ) (u : ℝ → ℝ)
    (w : AuxDis[N, M]) : Measure (ℝ^(N + 1) × ℝ) :=
  ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
      (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 + u (shcherbinaTirozziAuxField t v q ρ w p)

/-- The defining formula of `shcherbinaTirozziAuxGibbs`, for rewriting. -/
theorem shcherbinaTirozziAuxGibbs_def (κ h r rBar t v q ρ : ℝ) (u : ℝ → ℝ) (w : AuxDis[N, M]) :
    shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w =
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
            u (shcherbinaTirozziAuxField t v q ρ w p) := rfl

end SpinGlasses

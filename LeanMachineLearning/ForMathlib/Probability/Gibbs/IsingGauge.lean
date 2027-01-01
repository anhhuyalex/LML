/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Gauge transformations of the Ising model

Replacing the spins `x v` by `ε v * x v`, with signs `ε`, turns the Ising model with fields `h` and
couplings `J` into the one with fields `ε v * h v` and couplings `ε u * ε v * J s(u, v)`. On a
bipartite graph this exchanges ferromagnets and antiferromagnets.

## Main results

* `SimpleGraph.isingEnergy_mul_left`.
* `SimpleGraph.integral_tilted_isingEnergy_gauge`.

## References

* G. Toulouse, *Theory of the frustration effect in spin glasses*, Commun. Phys. 2 (1977), 115–119.
* H. Nishimori, *Statistical Physics of Spin Glasses and Information Processing*, Oxford University
  Press, 2001, Section 4.1.
-/

public section

open MeasureTheory Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- Multiplying the spins by signs `ε` is the same as multiplying the fields and couplings. -/
theorem isingEnergy_mul_left (ε x : V → ℤˣ) (h : V → ℝ) (J : Sym2 V → ℝ) :
    G.isingEnergy h J (ε * x) =
      G.isingEnergy (fun v ↦ h v * ((ε v : ℤ) : ℝ))
        (fun e ↦ J e * (e.map fun v ↦ ((ε v : ℤ) : ℝ)).mul) x := by
  simp only [isingEnergy_apply, Pi.mul_apply, Units.val_mul, Int.cast_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun v _ ↦ (mul_assoc _ _ _).symm)
    (sum_congr rfl fun e _ ↦ ?_)
  induction e using Sym2.ind with
  | _ a b => simp only [Sym2.map_mk, Sym2.mul_mk]; ring

/-- **Gauge covariance of the Ising model**: the average of `f` with fields `h` and couplings `J` is
the average of `f (ε * x)` with the fields and couplings transformed by `ε`. -/
theorem integral_tilted_isingEnergy_gauge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ε : V → ℤˣ) (h : V → ℝ) (J : Sym2 V → ℝ)
    (f : (V → ℤˣ) → E) :
    ∫ x, f x ∂Measure.count.tilted (G.isingEnergy h J) =
      ∫ x, f (ε * x) ∂Measure.count.tilted (G.isingEnergy (fun v ↦ h v * ((ε v : ℤ) : ℝ))
        fun e ↦ J e * (e.map fun v ↦ ((ε v : ℤ) : ℝ)).mul) := by
  classical
  simp only [integral_count_tilted_smul, ← isingEnergy_mul_left]
  have hsum (g : (V → ℤˣ) → ℝ) : ∑ x, g (ε * x) = ∑ x, g x :=
    Equiv.sum_comp (Equiv.mulLeft ε) g
  rw [hsum fun x ↦ Real.exp (G.isingEnergy h J x)]
  exact (Equiv.sum_comp (Equiv.mulLeft ε) fun x ↦
    (Real.exp (G.isingEnergy h J x) / ∑ y, Real.exp (G.isingEnergy h J y)) • f x).symm

end SimpleGraph

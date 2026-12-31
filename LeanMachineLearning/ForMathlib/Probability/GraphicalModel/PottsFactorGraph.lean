/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.BetheFreeEntropy

/-!
# The Bethe free entropy of the coloring problem on a factor graph

Krzakala–Zdeborová, Exercise 6.1.  Every factor `a` of the factor graph asks that the variables in
its scope `scope a` do not all take the same color, with the Boltzmann weight `exp (-β)` for a
monochromatic factor, `θ = 1 - exp (-β)`.  Eliminating the factor-to-variable messages
`ψ a i s = 1 - θ ∏_{j ∈ scope a \ {i}} χ j a s` turns the Bethe free entropy
`FactorGraph.betheFreeEntropy` into `∑ᵢ log Z⁽ⁱ⁾ - ∑ₐ (|scope a| - 1) log Z⁽ᵃ⁾`, with
`Z⁽ⁱ⁾ = ∑ₛ ∏_{a ∋ i} (1 - θ ∏_{j ∈ scope a \ {i}} χ j a s)` and
`Z⁽ᵃ⁾ = 1 - θ ∑ₛ ∏_{j ∈ scope a} χ j a s`.  For a graph (all scopes are the two endpoints of an
edge) the coefficient is `1`.

## Main results

* `FactorGraph.sum_exp_neg_mul_ite_const_mul_prod`: the factor partition function `Z⁽ᵃ⁾`;
* `FactorGraph.betheFreeEntropy_coloring`: the reduction of the Bethe free entropy.
-/

@[expose] public section

open Finset Real

namespace FactorGraph

variable {ι F Λ : Type*} [Fintype ι] [Fintype F] [Fintype Λ] [DecidableEq ι] [DecidableEq F]
  [DecidableEq Λ] {scope : F → Finset ι}

omit [Fintype ι] in
/-- **The partition function of one monochromatic factor.**  For normalized messages `χ j` from the
variables of a nonempty scope `S`, the factor `exp (-β [all colors equal])` has
`∑_y exp (-β [y constant]) ∏_{j ∈ S} χ j (y j) = 1 - θ ∑ₛ ∏_{j ∈ S} χ j s`, `θ = 1 - exp (-β)`. -/
theorem sum_exp_neg_mul_ite_const_mul_prod {S : Finset ι} (hS : S.Nonempty) (β : ℝ)
    (χ : ι → Λ → ℝ) (hχ : ∀ j ∈ S, ∑ s, χ j s = 1) :
    ∑ y : S → Λ, exp (-(β * if ∀ j k, y j = y k then 1 else 0)) * ∏ j : S, χ j (y j) =
      1 - (1 - exp (-β)) * ∑ s, ∏ j ∈ S, χ j s := by
  have hexp (y : S → Λ) : exp (-(β * if ∀ j k, y j = y k then 1 else 0)) =
      1 - (1 - exp (-β)) * if ∀ j k, y j = y k then 1 else 0 := by
    split_ifs <;> simp
  simp only [hexp, sub_mul, one_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  have hall : ∑ y : S → Λ, ∏ j : S, χ j (y j) = 1 := by
    rw [← Fintype.prod_sum fun (j : S) (s : Λ) => χ j s]
    exact prod_eq_one fun j _ => hχ j j.property
  have hconst : ∑ y : S → Λ, (if ∀ j k, y j = y k then (1 : ℝ) else 0) * ∏ j : S, χ j (y j) =
      ∑ s, ∏ j ∈ S, χ j s := by
    obtain ⟨j₀, hj₀⟩ := hS
    have hinj : Function.Injective fun s : Λ => fun _ : S => s := fun s t h =>
      congrFun h ⟨j₀, hj₀⟩
    have himg : (univ.filter fun y : S → Λ => ∀ j k, y j = y k) =
        univ.image fun s : Λ => fun _ : S => s := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_image]
      refine ⟨fun h => ⟨y ⟨j₀, hj₀⟩, funext fun j => (h _ _).symm⟩, ?_⟩
      rintro ⟨s, rfl⟩ j k
      rfl
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, himg, sum_image fun s _ t _ h => hinj h]
    exact sum_congr rfl fun s _ => prod_coe_sort S fun j => χ j s
  rw [hall, hconst]

omit [DecidableEq F] in
/-- **Exercise 6.1: the Bethe free entropy of the coloring problem.**  Let every factor `a`, with
nonempty scope, carry the weight `exp (-β)` if all its variables have one color and `1` otherwise.
If the messages `χ j a` are normalized and the factor-to-variable messages are
`ψ a i s = 1 - θ ∏_{j ∈ scope a \ {i}} χ j a s`, `θ = 1 - exp (-β)`, then
`Φ = ∑ᵢ log Z⁽ⁱ⁾ - ∑ₐ (|scope a| - 1) log Z⁽ᵃ⁾`, `Z⁽ⁱ⁾ = ∑ₛ ∏_{a ∋ i} ψ a i s` and
`Z⁽ᵃ⁾ = 1 - θ ∑ₛ ∏_{j ∈ scope a} χ j a s`: the factor term and the `|scope a|` terms
`log Z⁽ⁱᵃ⁾` of its variables are both `log Z⁽ᵃ⁾`. -/
theorem betheFreeEntropy_coloring (β : ℝ) (hscope : ∀ a, (scope a).Nonempty) (χ : ι → F → Λ → ℝ)
    (ψ : F → ι → Λ → ℝ) (hχ : ∀ a, ∀ i ∈ scope a, ∑ s, χ i a s = 1)
    (hψ : ∀ a, ∀ i ∈ scope a, ∀ s,
      ψ a i s = 1 - (1 - exp (-β)) * ∏ j ∈ (scope a).erase i, χ j a s) :
    betheFreeEntropy (fun _ _ => 1)
        (fun a (y : scope a → Λ) => exp (-(β * if ∀ j k, y j = y k then 1 else 0))) χ ψ =
      ∑ i, log (∑ s, ∏ a ∈ univ.filter fun a => i ∈ scope a, ψ a i s) -
        ∑ a, ((scope a).card - 1 : ℝ) *
          log (1 - (1 - exp (-β)) * ∑ s, ∏ j ∈ scope a, χ j a s) := by
  have hZa (a : F) : ∑ y : scope a → Λ, exp (-(β * if ∀ j k, y j = y k then 1 else 0)) *
      ∏ j : scope a, χ j a (y j) = 1 - (1 - exp (-β)) * ∑ s, ∏ j ∈ scope a, χ j a s :=
    sum_exp_neg_mul_ite_const_mul_prod (hscope a) β (fun j => χ j a) (hχ a)
  have hZia (a : F) (i : ι) (hi : i ∈ scope a) :
      ∑ s, χ i a s * ψ a i s = 1 - (1 - exp (-β)) * ∑ s, ∏ j ∈ scope a, χ j a s := by
    have h (s : Λ) : χ i a s * ψ a i s =
        χ i a s - (1 - exp (-β)) * ∏ j ∈ scope a, χ j a s := by
      rw [hψ a i hi, mul_sub, mul_one, ← mul_prod_erase (scope a) (fun j => χ j a s) hi]
      ring
    rw [sum_congr rfl fun s _ => h s, sum_sub_distrib, hχ a i hi, ← mul_sum]
  have hcount : ∑ i, ∑ a ∈ univ.filter (fun a => i ∈ scope a),
      log (1 - (1 - exp (-β)) * ∑ s, ∏ j ∈ scope a, χ j a s) =
      ∑ a, ((scope a).card : ℝ) * log (1 - (1 - exp (-β)) * ∑ s, ∏ j ∈ scope a, χ j a s) := by
    rw [sum_comm' (t' := univ) (s' := fun a => scope a) fun i a => by simp [and_comm]]
    simp [sum_const]
  rw [betheFreeEntropy_def]
  simp only [one_mul, hZa]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun a ha =>
    congrArg log (hZia a i (mem_filter.1 ha).2), hcount]
  simp only [sub_mul, one_mul, sum_sub_distrib]
  ring

end FactorGraph

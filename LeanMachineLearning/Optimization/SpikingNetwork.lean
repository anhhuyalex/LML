/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Probability.Kernel.MetropolisHastings.Density

/-!
# Spiking networks that sample from a Gaussian

A population with rates `r : ι → ℝ` encodes the estimate `z = Γ r` of a signal `θ`. The energy is
`E r = ½ (Γr - θ)ᵀ P (Γr - θ) + α ∑ rᵢ + (l/2) ‖r‖²`: a Gaussian with precision `P` and an elastic
net prior on the rates. The membrane voltage is `V = Γᵀ P (θ - Γ r) - α - l r` and the threshold of
neuron `j` is `T j = ((Γᵀ P Γ) j j + l) / 2`. These are the efficient balanced networks of
Boerlin, Machens and Denève (2013) and Savin and Denève (2014), as presented in Appendices H.2 and
H.3.1 of Zavatone-Veth's thesis.

## Main results

* `SpikingNetwork.energy_add_single_sub`: a spike of neuron `j` changes the energy by
  `T j - V j` ((H.7)-(H.12), (H.29)-(H.32), (H.59)-(H.64)).
  So the greedy rule fires iff `V j > T j`.
* `SpikingNetwork.metropolisHastingsAcceptance_add_single`: for a symmetric proposal the
  Metropolis-Hastings acceptance of a spike is `min 1 (exp (V j - T j))` (H.12).
* `SpikingNetwork.hasDerivAt_voltage`: the membrane dynamics (H.37) and (H.66)-(H.69).
* `SpikingNetwork.tendsto_one_sub_div_pow`: the discrete filtered spike converges to the
  exponential one, the continuum limit (H.34)-(H.35).
* `SpikingNetwork.tendsto_min_one_exp_div_nhdsGT`,
  `SpikingNetwork.tendsto_min_one_exp_div_atTop`: the small and large variance limits (H.2.6).
-/

public section

open Matrix Filter Real
open scoped Topology ENNReal

namespace SpikingNetwork

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **A spike changes the energy by threshold minus voltage** ((H.7)-(H.12), (H.29)-(H.32) and
(H.59)-(H.64) of the thesis, with a general precision matrix `P`). -/
theorem energy_add_single_sub (Γ : Matrix κ ι ℝ) {P : Matrix κ κ ℝ} (hP : P.IsSymm)
    (θ : κ → ℝ) (α l : ℝ) (r : ι → ℝ) (j : ι) :
    ((Γ *ᵥ (r + Pi.single j 1) - θ) ⬝ᵥ P *ᵥ (Γ *ᵥ (r + Pi.single j 1) - θ) / 2
          + α * ∑ i, (r + Pi.single j 1 : ι → ℝ) i
          + l / 2 * ((r + Pi.single j 1) ⬝ᵥ (r + Pi.single j 1)))
        - ((Γ *ᵥ r - θ) ⬝ᵥ P *ᵥ (Γ *ᵥ r - θ) / 2 + α * ∑ i, r i + l / 2 * (r ⬝ᵥ r))
      = ((Γᵀ * P * Γ) j j + l) / 2 - (((Γᵀ * P) *ᵥ (θ - Γ *ᵥ r)) j - α - l * r j) := by
  have hsymm : ∀ u v : κ → ℝ, u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]
  have hcol : ∀ v : κ → ℝ, Γ.col j ⬝ᵥ P *ᵥ v = ((Γᵀ * P) *ᵥ v) j := fun v => by
    rw [← mulVec_mulVec]; rfl
  have hdiag : (Γᵀ * P * Γ) j j = Γ.col j ⬝ᵥ P *ᵥ Γ.col j := by
    rw [hcol, ← mulVec_single_one Γ j, mulVec_mulVec, mulVec_single_one]; rfl
  have hstep : Γ *ᵥ (r + Pi.single j 1) - θ = (Γ *ᵥ r - θ) + Γ.col j := by
    rw [mulVec_add, mulVec_single_one]; abel
  have hneg : θ - Γ *ᵥ r = -(Γ *ᵥ r - θ) := by abel
  have hsum : ∑ i, (r + Pi.single j 1 : ι → ℝ) i = ∑ i, r i + 1 := by
    simp [Finset.sum_add_distrib]
  have hnorm : (r + Pi.single j 1) ⬝ᵥ (r + Pi.single j 1) = r ⬝ᵥ r + 2 * r j + 1 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, single_one_dotProduct,
      single_one_dotProduct, dotProduct_single_one, Pi.single_eq_same]
    ring
  rw [hstep, hsum, hnorm, hneg, hdiag, mulVec_neg, Pi.neg_apply, ← hcol, mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, hsymm (Γ *ᵥ r - θ) (Γ.col j)]
  ring

/-- **Acceptance of a proposed spike** (H.5), (H.12): for the target density `exp (-E r)` and a
proposal density that is symmetric between `r` and `r + eⱼ`, the Metropolis-Hastings acceptance
probability is `min 1 (exp (V j - T j))`. -/
theorem metropolisHastingsAcceptance_add_single (Γ : Matrix κ ι ℝ) {P : Matrix κ κ ℝ}
    (hP : P.IsSymm) (θ : κ → ℝ) (α l : ℝ) (r : ι → ℝ) (j : ι) {q : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞}
    (hq : q (r + Pi.single j 1) r = q r (r + Pi.single j 1))
    (hq₀ : q r (r + Pi.single j 1) ≠ 0) (hq_top : q r (r + Pi.single j 1) ≠ ∞) :
    TauCeti.metropolisHastingsAcceptance
        (fun s => ENNReal.ofReal (exp (-((Γ *ᵥ s - θ) ⬝ᵥ P *ᵥ (Γ *ᵥ s - θ) / 2
          + α * ∑ i, s i + l / 2 * (s ⬝ᵥ s))))) q r (r + Pi.single j 1)
      = min 1 (ENNReal.ofReal (exp ((((Γᵀ * P) *ᵥ (θ - Γ *ᵥ r)) j - α - l * r j)
          - ((Γᵀ * P * Γ) j j + l) / 2))) := by
  rw [TauCeti.metropolisHastingsAcceptance_of_eq hq hq₀ hq_top,
    ← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub]
  congr 3
  linear_combination -(energy_add_single_sub Γ hP θ α l r j)

/-- **Membrane dynamics** ((H.37) and (H.66)-(H.69)): if the rates obey `r' = -r/τ + o`, the voltage
`V = A (θ - Γ r) - α - l r` obeys `V' = -V/τ - α/τ - (A Γ + l) o + A (θ' + θ/τ)`. The thesis takes
`A = Γᵀ P`. -/
theorem hasDerivAt_voltage (A : Matrix ι κ ℝ) (Γ : Matrix κ ι ℝ) (α l τ : ℝ) {θ : ℝ → κ → ℝ}
    {r : ℝ → ι → ℝ} {θ' : κ → ℝ} {o : ι → ℝ} {t : ℝ} (hθ : HasDerivAt θ θ' t)
    (hr : HasDerivAt r (-τ⁻¹ • r t + o) t) :
    HasDerivAt (fun s => A *ᵥ (θ s - Γ *ᵥ r s) - (fun _ => α) - l • r s)
      (-τ⁻¹ • (A *ᵥ (θ t - Γ *ᵥ r t) - (fun _ => α) - l • r t) - τ⁻¹ • (fun _ => α)
        - (A * Γ + l • 1) *ᵥ o + A *ᵥ (θ' + τ⁻¹ • θ t)) t := by
  have hΓr := (Γ.mulVecLin.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hr
  have hA := (A.mulVecLin.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t (hθ.sub hΓr)
  refine ((hA.sub_const (fun _ => α)).sub (hr.const_smul l)).congr_deriv ?_
  simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec_sub, mulVec_add,
    mulVec_smul, add_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]
  module

/-- **The continuum limit of the filtered spike train** (H.34)-(H.35): after `k n` steps of
length `Δ n`, with `k n * Δ n → u`, a spike has decayed to `exp (-u / τ)`. -/
theorem tendsto_one_sub_div_pow {α' : Type*} {f : Filter α'} {Δ : α' → ℝ} {k : α' → ℕ}
    {τ u : ℝ} (hΔ : Tendsto Δ f (𝓝[≠] 0)) (hk : Tendsto (fun n => k n * Δ n) f (𝓝 u)) :
    Tendsto (fun n => (1 - Δ n / τ) ^ k n) f (𝓝 (exp (-u / τ))) := by
  have hd : HasDerivAt (fun x : ℝ => log (1 - x / τ)) (-τ⁻¹) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const τ).const_sub 1).log (by simp)
    simpa [neg_div, one_div] using h
  have hslope : Tendsto (fun n => (Δ n)⁻¹ * log (1 - Δ n / τ)) f (𝓝 (-τ⁻¹)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hΔ
    simpa [Function.comp_def] using h
  have hmul := (continuous_exp.tendsto _).comp (hk.mul hslope)
  rw [show u * -τ⁻¹ = -u / τ by ring] at hmul
  have hpos : ∀ᶠ n in f, 0 < 1 - Δ n / τ := by
    have h0 : Tendsto (fun n => 1 - Δ n / τ) f (𝓝 (1 - 0 / τ)) :=
      ((tendsto_nhdsWithin_iff.mp hΔ).1.div_const τ).const_sub 1
    exact h0.eventually_const_lt (by simp)
  refine hmul.congr' ?_
  filter_upwards [hpos, (tendsto_nhdsWithin_iff.mp hΔ).2] with n hn h0
  have hne : Δ n ≠ 0 := h0
  rw [Function.comp_apply, mul_assoc, mul_inv_cancel_left₀ hne, exp_natCast_mul, exp_log hn]

/-- **Small variance** (H.2.6): as the variance scale `ψ` vanishes the acceptance probability
becomes the greedy rule `Θ(x)`, where `x` is the rescaled voltage minus threshold. -/
theorem tendsto_min_one_exp_div_nhdsGT (x : ℝ) :
    Tendsto (fun ψ : ℝ => min 1 (exp (x / ψ))) (𝓝[>] 0) (𝓝 (if 0 ≤ x then 1 else 0)) := by
  split_ifs with hx
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
    exact (min_eq_left (one_le_exp (div_nonneg hx hψ.le))).symm
  · have h : Tendsto (fun ψ : ℝ => exp (x / ψ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (not_le.mp hx))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h

/-- **Large variance** (H.2.6): every proposed spike is accepted. -/
theorem tendsto_min_one_exp_div_atTop (x : ℝ) :
    Tendsto (fun ψ : ℝ => min 1 (exp (x / ψ))) atTop (𝓝 1) := by
  have h : Tendsto (fun ψ : ℝ => exp (x / ψ)) atTop (𝓝 (exp 0)) :=
    (continuous_exp.tendsto _).comp (tendsto_const_nhds.div_atTop tendsto_id)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h

end SpikingNetwork

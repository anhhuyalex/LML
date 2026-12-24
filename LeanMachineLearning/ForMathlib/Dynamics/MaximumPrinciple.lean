/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A maximum principle for finite families of functions of time

The largest of finitely many differentiable functions of time stays below a barrier, if at a time
where it touches the barrier every function which attains the maximum grows more slowly than the
barrier. This extends the fencing theorem `image_le_of_liminf_slope_right_lt_deriv_boundary'` from
one function to a finite family, where only the functions which attain the maximum matter.

## Main statements

* `forall_le_of_deriv_right_lt_deriv_boundary`: the comparison with a barrier.
* `forall_le_mul_exp_of_deriv_right_le`: Grönwall's inequality for the maximum.
-/

@[expose] public section

open Filter Set
open scoped Topology

variable {P : Type*} [Finite P] {w w' : ℝ → P → ℝ} {a b : ℝ}

/-- **Maximum principle for a finite family.** Suppose that the functions `w · p` lie below the
barrier `B` at time `a`, and that at every later time at which the largest of them equals `B`, every
function which attains the maximum has a right derivative smaller than that of `B`. Then they all
stay below `B`. -/
theorem forall_le_of_deriv_right_lt_deriv_boundary (hc : ∀ p, ContinuousOn (w · p) (Icc a b))
    (hw : ∀ t ∈ Ico a b, ∀ p, HasDerivWithinAt (w · p) (w' t p) (Ici t) t) {B B' : ℝ → ℝ}
    (ha : ∀ p, w a p ≤ B a) (hB : ContinuousOn B (Icc a b))
    (hB' : ∀ t ∈ Ico a b, HasDerivWithinAt B (B' t) (Ici t) t)
    (bound : ∀ t ∈ Ico a b, ∀ p, (∀ q, w t q ≤ w t p) → w t p = B t → w' t p < B' t)
    {t : ℝ} (ht : t ∈ Icc a b) (p : P) : w t p ≤ B t := by
  have := Fintype.ofFinite P
  have hne : (Finset.univ : Finset P).Nonempty := ⟨p, Finset.mem_univ p⟩
  let f (t : ℝ) : ℝ := Finset.univ.sup' hne (w t)
  have hle (t : ℝ) (q : P) : w t q ≤ f t := Finset.le_sup' (w t) (Finset.mem_univ q)
  let A (t : ℝ) : Finset P := {q | w t q = f t}
  have hA (t : ℝ) : (A t).Nonempty := by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' hne (w t)
    exact ⟨q, by simpa [A] using hq.symm⟩
  refine (hle t p).trans (image_le_of_liminf_slope_right_lt_deriv_boundary'
    (f := f) (f' := fun t => (A t).sup' (hA t) (w' t)) (ContinuousOn.finset_sup'_apply hne
      fun q _ => hc q) (fun x hx r hr => ?_) (Finset.sup'_le hne _ fun q _ => ha q) hB hB'
      (fun x hx hfB => ?_) ht)
  · refine Eventually.frequently ?_
    obtain ⟨p₀, hp₀⟩ := hA x
    have h1 : ∀ᶠ z in 𝓝[>] x, ∀ q, q ∉ A x → w z q < w z p₀ := by
      refine eventually_all.2 fun q => ?_
      by_cases hq : q ∈ A x
      · exact .of_forall fun z h => absurd hq h
      have hlt : w x q < w x p₀ := by
        have h0 : w x p₀ = f x := by simpa [A] using hp₀
        exact h0 ▸ (hle x q).lt_of_ne (by simpa [A] using hq)
      have hcont (q : P) : Tendsto (w · q) (𝓝[>] x) (𝓝 (w x q)) :=
        (hw x hx q).continuousWithinAt.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      exact ((hcont q).eventually_lt (hcont p₀) hlt).mono fun z hz _ => hz
    have h2 : ∀ᶠ z in 𝓝[>] x, ∀ q, q ∈ A x → slope (w · q) x z < r := by
      refine eventually_all.2 fun q => ?_
      by_cases hq : q ∈ A x
      · exact ((hw x hx q).Ioi_of_Ici.limsup_slope_le' (lt_irrefl x)
          ((Finset.le_sup' (w' x) hq).trans_lt hr)).mono fun z hz _ => hz
      · exact .of_forall fun z h => absurd h hq
    filter_upwards [h1, h2] with z h1 h2
    obtain ⟨q, hq⟩ := hA z
    have hq' : w z q = f z := by simpa [A] using hq
    have hqx : q ∈ A x := by
      by_contra h
      exact (h1 q h).not_ge (hq' ▸ hle z p₀)
    have hqx' : w x q = f x := by simpa [A] using hqx
    simpa only [slope_def_field, hq', hqx'] using h2 q hqx
  · obtain ⟨q, hq, hqs⟩ := Finset.exists_mem_eq_sup' (hA x) (w' x)
    have hqx : w x q = f x := by simpa [A] using hq
    exact hqs ▸ bound x hx q (fun q' => hqx ▸ hle x q') (hqx.trans hfB)

/-- **Grönwall's inequality for the maximum of a finite family.** If every function which attains
the maximum at time `t` has a right derivative at most `K` times its value, then the maximum at time
`t` is at most `δ exp (K (t - a))`, where `δ` bounds the functions at time `a`. -/
theorem forall_le_mul_exp_of_deriv_right_le {K δ : ℝ} (hc : ∀ p, ContinuousOn (w · p) (Ici a))
    (hw : ∀ t ∈ Ici a, ∀ p, HasDerivWithinAt (w · p) (w' t p) (Ici t) t) (ha : ∀ p, w a p ≤ δ)
    (bound : ∀ t ∈ Ici a, ∀ p, (∀ q, w t q ≤ w t p) → w' t p ≤ K * w t p)
    {t : ℝ} (ht : t ∈ Ici a) (p : P) : w t p ≤ δ * Real.exp (K * (t - a)) := by
  have key (ε : ℝ) (hε : 0 < ε) :
      w t p ≤ δ * Real.exp (K * (t - a)) + ε * Real.exp ((K + 1) * (t - a)) := by
    have hd (s : ℝ) : HasDerivAt
        (fun s => δ * Real.exp (K * (s - a)) + ε * Real.exp ((K + 1) * (s - a)))
        (δ * (Real.exp (K * (s - a)) * (K * 1)) +
          ε * (Real.exp ((K + 1) * (s - a)) * ((K + 1) * 1))) s :=
      ((((hasDerivAt_id s).sub_const a).const_mul K).exp.const_mul δ).add
        ((((hasDerivAt_id s).sub_const a).const_mul (K + 1)).exp.const_mul ε)
    refine forall_le_of_deriv_right_lt_deriv_boundary (b := t)
      (fun q => (hc q).mono Icc_subset_Ici_self) (fun s hs => hw s hs.1)
      (B := fun s => δ * Real.exp (K * (s - a)) + ε * Real.exp ((K + 1) * (s - a)))
      (fun q => ?_) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) (fun s hs q hq hqB => ?_) ⟨ht, le_rfl⟩ p
    · simpa using (ha q).trans (le_add_of_nonneg_right hε.le)
    · refine (bound s hs.1 q hq).trans_lt ?_
      rw [hqB]
      have := mul_pos hε (Real.exp_pos ((K + 1) * (s - a)))
      linarith
  have hlim : Tendsto (fun ε : ℝ => δ * Real.exp (K * (t - a)) +
      ε * Real.exp ((K + 1) * (t - a))) (𝓝[>] 0) (𝓝 (δ * Real.exp (K * (t - a)))) := by
    have : ContinuousAt (fun ε : ℝ => δ * Real.exp (K * (t - a)) +
      ε * Real.exp ((K + 1) * (t - a))) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

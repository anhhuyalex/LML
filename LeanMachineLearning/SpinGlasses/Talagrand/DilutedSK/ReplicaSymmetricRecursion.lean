/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCavityStep
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricInduction
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The recursion (6.97) for the cost of Theorem 6.4.1

For a system of `N ≥ 2 p k²` sites and a set `A` of `k` of them, the cost between the law of the
magnetizations on `A` and `μ_γ^{⊗A}` is at most `k³ A₀ / N + B E D(N - k, r (p - 1))`, with `r` a
Poisson number of mean `k γ` and `D` the cost of the smaller systems (Talagrand (6.97)). The proof
assembles the four estimates of the triangle chain of `ReplicaSymmetricCavityStep` with the rare
event bound (6.79), the number of terms `|J| ≤ (p - 1) r` (a Poisson count: the total of independent
Poisson counts, monotone in the mean) and the elementary arithmetic of the constants.

The estimate of Proposition 6.4.6 enters as a hypothesis `h646` (a statement about the model for
every system and every probability measure on `[-1, 1]`).

## Main declarations

* `SpinGlasses.exists_toReal_transportCost_le`: one cavity step in real form.
* `SpinGlasses.exists_replicaSymmetricCost_recursion`: the recursion hypothesis of
  `cost_le_of_poisson_recursion` for `replicaSymmetricCost`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.97)–(6.103).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

/-- The Poisson integral of a monotone function is monotone in the mean. -/
theorem lintegral_poissonMeasure_mono {F : ℕ → ℝ≥0∞} (hF : Monotone F) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ n, F n ∂poissonMeasure a ≤ ∫⁻ n, F n ∂poissonMeasure b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, (add_tsub_cancel_of_le hab).symm⟩
  have h := lintegral_comp_sum_pi_poissonMeasure (M := Bool) (r := fun x => cond x a c) F
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h
  rw [← h]
  have h2 : ∫⁻ n, F (n true) ∂Measure.pi (fun x : Bool => poissonMeasure (cond x a c)) =
      ∫⁻ n, F n ∂poissonMeasure a := by
    have := (measurePreserving_eval (fun x : Bool => poissonMeasure (cond x a c))
      true).lintegral_comp (measurable_from_nat (f := F))
    simpa using this
  rw [← h2]
  exact lintegral_mono fun n => hF (Nat.le_add_right _ _)

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- A block `I ∖ A` of a clause meeting `A` has at most `q` sites. -/
theorem card_blocks_le (q : ℕ) (A : Finset ι)
    (I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A}) :
    (I.1.1.subtype (· ∉ A)).card ≤ q := by
  have hsub : #(I.1.1.subtype (· ∉ A)) = #(I.1.1.filter (· ∉ A)) := Finset.card_subtype _ _
  have hsum := Finset.card_filter_add_card_filter_not (s := I.1.1) (fun x => x ∈ A)
  have hpos : 0 < #(I.1.1.filter (· ∈ A)) := Finset.card_pos.2 (by
    rw [Finset.filter_mem_eq_inter, Finset.nonempty_iff_ne_empty]
    intro h
    exact I.2 (Finset.disjoint_iff_inter_eq_empty.2 h))
  have hp := I.1.2
  omega

/-- `|J| ≤ q ∑_I r_I`. -/
theorem card_removedSitesBlocks_le (q : ℕ) (A : Finset ι)
    (ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T)) :
    (removedSitesBlocks (q + 1) A ω₁).card ≤ q * ∑ I, (ω₁ I).1 := by
  have hsub : removedSitesBlocks (q + 1) A ω₁ ⊆
      (univ.filter fun I => (ω₁ I).1 ≠ 0).biUnion fun I => I.1.1.subtype (· ∉ A) := by
    intro i hi
    obtain ⟨-, I, hI0, hiI⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_biUnion.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, hI0⟩, hiI⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ I ∈ univ.filter (fun I => (ω₁ I).1 ≠ 0), (I.1.1.subtype (· ∉ A)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ I ∈ univ.filter (fun I => (ω₁ I).1 ≠ 0), q :=
        Finset.sum_le_sum fun I _ => card_blocks_le q A I
    _ ≤ ∑ I, q * (ω₁ I).1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun I _ => ?_
        split_ifs with h
        · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
        · exact Nat.zero_le _
    _ = _ := by rw [Finset.mul_sum]

section Poisson

variable [MeasurableSpace T]

/-- `E F(|J|) ≤ E F(q r)`, `r` the total number of terms. -/
theorem lintegral_removedSitesBlocks_le (q : ℕ) (A : Finset ι) (lam : ℝ≥0) (ν : Measure T)
    [IsProbabilityMeasure ν] {F : ℕ → ℝ≥0∞} (hF : Monotone F) :
    ∫⁻ ω₁, F (removedSitesBlocks (q + 1) A ω₁).card ∂(Measure.pi fun _ :
        {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      ∫⁻ r, F (q * r) ∂poissonMeasure (∑ _I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 A}, lam) := by
  set Mm := {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} with hMm
  have hcnt : Measurable fun ω₁ : Mm → ℕ × (ℕ → T) => ∑ I, (ω₁ I).1 :=
    Finset.measurable_sum _ fun I _ => measurable_fst.comp (measurable_pi_apply I)
  calc _ ≤ ∫⁻ ω₁ : Mm → ℕ × (ℕ → T), F (q * ∑ I, (ω₁ I).1) ∂(Measure.pi fun _ : Mm =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
        lintegral_mono fun ω₁ => hF (card_removedSitesBlocks_le q A ω₁)
    _ = ∫⁻ n : Mm → ℕ, F (q * ∑ I, n I) ∂(Measure.pi fun _ : Mm => poissonMeasure lam) := by
        have hmap := Measure.map_pi_prod_infinitePi_curry_general (I := Mm) (K := ℕ)
          (poissonMeasure lam) ν
        have hG : Measurable fun ω₁ : Mm → ℕ × (ℕ → T) => F (q * ∑ I, (ω₁ I).1) :=
          (measurable_from_nat (f := fun m => F (q * m))).comp hcnt
        rw [← hmap, lintegral_map hG (by
          refine measurable_pi_iff.2 fun I => ?_
          exact ((measurable_pi_apply I).comp measurable_fst).prodMk
            (measurable_pi_iff.2 fun j => (measurable_pi_apply (I, j)).comp measurable_snd))]
        exact (measurePreserving_fst (μ := Measure.pi fun _ : Mm => poissonMeasure lam)
          (ν := Measure.infinitePi fun _ : Mm × ℕ => ν)).lintegral_comp
            (f := fun n : Mm → ℕ => F (q * ∑ I, n I))
            ((measurable_from_nat (f := fun m => F (q * m))).comp
              (Finset.measurable_sum _ fun I _ => measurable_pi_apply I))
    _ = _ := lintegral_comp_sum_pi_poissonMeasure (M := Mm) (r := fun _ => lam) (fun m => F (q * m))

end Poisson


/-- The elementary arithmetic of the constants of (6.97) (6.79), (6.102). -/
theorem cavity_step_arithmetic (k N q γ γ₀ K E P : ℝ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hN : 2 * (q + 1) * k ^ 2 ≤ N)
    (hγ : 0 ≤ γ) (hγγ₀ : γ ≤ γ₀) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hPb : (N - 1) * P ≤ k ^ 2 * q * γ + k * γ ^ 2 + k ^ 2 * q ^ 2 * γ ^ 2) :
    k * (K * (k * γ + (k * γ) ^ 2) / (N - k) * E +
        2 * (k ^ 2 * q * γ + k * γ ^ 2 + k ^ 2 * q ^ 2 * γ ^ 2) / (N - 1)) + 2 * k * P +
      (4 * k ^ 2 * q * γ / N + 2 * k * P) + 2 * k ^ 2 * (q + 1) * γ / N ≤
    k ^ 3 * (2 * K * E * (γ₀ + γ₀ ^ 2) + 12 * (q * γ₀ + γ₀ ^ 2 + q ^ 2 * γ₀ ^ 2) + 4 * q * γ₀ +
      2 * (q + 1) * γ₀) / N := by
  have hk0 : 0 < k := by linarith
  have hγ₀ : 0 ≤ γ₀ := hγ.trans hγγ₀
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
  have hN0 : 0 < N := by nlinarith [sq_nonneg k]
  have hNk : N / 2 ≤ N - k := by nlinarith
  have hN1 : N / 2 ≤ N - 1 := by nlinarith
  have hNk0 : 0 < N - k := by linarith
  have hN10 : 0 < N - 1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  set Q := q * γ₀ + γ₀ ^ 2 + q ^ 2 * γ₀ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the polynomial `k² q γ + k γ² + k² q² γ² ≤ k² Q`
  have hpoly : k ^ 2 * q * γ + k * γ ^ 2 + k ^ 2 * q ^ 2 * γ ^ 2 ≤ k ^ 2 * Q := by
    have h1 : γ ^ 2 ≤ γ₀ ^ 2 := by gcongr
    have h2 : k * γ ^ 2 ≤ k ^ 2 * γ₀ ^ 2 := by nlinarith [sq_nonneg γ]
    have h3 : k ^ 2 * q * γ ≤ k ^ 2 * (q * γ₀) := by
      calc k ^ 2 * q * γ = k ^ 2 * (q * γ) := by ring
        _ ≤ k ^ 2 * (q * γ₀) := by gcongr
    have h4 : k ^ 2 * q ^ 2 * γ ^ 2 ≤ k ^ 2 * (q ^ 2 * γ₀ ^ 2) := by
      calc k ^ 2 * q ^ 2 * γ ^ 2 = k ^ 2 * (q ^ 2 * γ ^ 2) := by ring
        _ ≤ k ^ 2 * (q ^ 2 * γ₀ ^ 2) := by gcongr
    nlinarith
  have hpoly0 : 0 ≤ k ^ 2 * q * γ + k * γ ^ 2 + k ^ 2 * q ^ 2 * γ ^ 2 := by positivity
  have hP' : P ≤ k ^ 2 * Q / (N - 1) := by
    rw [le_div_iff₀ hN10]; nlinarith
  -- (i)
  have hi : k * (K * (k * γ + (k * γ) ^ 2) / (N - k) * E) ≤
      2 * K * E * (γ₀ + γ₀ ^ 2) * k ^ 3 / N := by
    have h1 : k * γ + (k * γ) ^ 2 ≤ k ^ 2 * (γ₀ + γ₀ ^ 2) := by
      have : (k * γ) ^ 2 ≤ (k * γ₀) ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left hγγ₀ hk0.le]
    have h2 : K * (k * γ + (k * γ) ^ 2) ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) := by gcongr
    have h3 : K * (k * γ + (k * γ) ^ 2) / (N - k) ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) * (2 / N) := by
      calc _ ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) / (N - k) := by gcongr
        _ ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) / (N / 2) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity) hNk
        _ = _ := by field_simp
    calc k * (K * (k * γ + (k * γ) ^ 2) / (N - k) * E)
        ≤ k * (K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) * (2 / N) * E) := by gcongr
      _ = _ := by field_simp
  have hinv1 : 1 / (N - 1) ≤ 2 / N := by
    rw [div_le_div_iff₀ hN10 hN0]; linarith
  have hii : k * (2 * (k ^ 2 * q * γ + k * γ ^ 2 + k ^ 2 * q ^ 2 * γ ^ 2) / (N - 1)) ≤
      4 * Q * k ^ 3 / N := by
    calc _ ≤ k * (2 * (k ^ 2 * Q) / (N - 1)) := by gcongr
      _ = 2 * k ^ 3 * Q * (1 / (N - 1)) := by field_simp
      _ ≤ 2 * k ^ 3 * Q * (2 / N) := by gcongr
      _ = _ := by field_simp; ring
  have hiii : 2 * k * P ≤ 4 * Q * k ^ 3 / N := by
    calc 2 * k * P ≤ 2 * k * (k ^ 2 * Q / (N - 1)) := by gcongr
      _ = 2 * k ^ 3 * Q * (1 / (N - 1)) := by field_simp
      _ ≤ 2 * k ^ 3 * Q * (2 / N) := by gcongr
      _ = _ := by field_simp; ring
  have hiv : 4 * k ^ 2 * q * γ / N ≤ 4 * q * γ₀ * k ^ 3 / N := by
    rw [div_le_div_iff_of_pos_right hN0]
    have : q * γ ≤ q * γ₀ := mul_le_mul_of_nonneg_left hγγ₀ hq0
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * k ^ 2), hk3,
      mul_nonneg hq0 hγ₀]
  have hv : 2 * k ^ 2 * (q + 1) * γ / N ≤ 2 * (q + 1) * γ₀ * k ^ 3 / N := by
    rw [div_le_div_iff_of_pos_right hN0]
    have : (q + 1) * γ ≤ (q + 1) * γ₀ := mul_le_mul_of_nonneg_left hγγ₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * k ^ 2), hk3,
      mul_nonneg (by linarith : (0 : ℝ) ≤ q + 1) hγ₀]
  have hrhs : k ^ 3 * (2 * K * E * (γ₀ + γ₀ ^ 2) + 12 * Q + 4 * q * γ₀ + 2 * (q + 1) * γ₀) / N =
      2 * K * E * (γ₀ + γ₀ ^ 2) * k ^ 3 / N + 12 * Q * k ^ 3 / N + 4 * q * γ₀ * k ^ 3 / N +
        2 * (q + 1) * γ₀ * k ^ 3 / N := by
    field_simp
  rw [hQ] at hrhs
  have h12 : 12 * (q * γ₀ + γ₀ ^ 2 + q ^ 2 * γ₀ ^ 2) * k ^ 3 / N =
      3 * (4 * Q * k ^ 3 / N) := by rw [hQ]; ring
  rw [h12] at hrhs
  rw [hrhs]
  linarith [hi, hii, hiii, hiv, hv]

section Assembly

variable [MeasurableSpace T]

/-- The expected cost of the terms: `E D(|J|) ≤ E D(q r)` with `r` a Poisson count. -/
theorem lintegral_ofReal_blocks_le (q : ℕ) (A : Finset ι) (lam m : ℝ≥0) (ν : Measure T)
    [IsProbabilityMeasure ν] {Dm : ℕ → ℝ} (hDm0 : ∀ n, 0 ≤ Dm n) (hDm2 : ∀ n, Dm n ≤ 2 * n)
    (hDmmono : Monotone Dm)
    (hm : (∑ _I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A}, lam) ≤ m) :
    ∫⁻ ω₁, ENNReal.ofReal (Dm (removedSitesBlocks (q + 1) A ω₁).card) ∂(Measure.pi
        fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      ENNReal.ofReal (∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure m) := by
  have hF : Monotone fun n => ENNReal.ofReal (Dm n) := fun n n' h =>
    ENNReal.ofReal_le_ofReal (hDmmono h)
  refine (lintegral_removedSitesBlocks_le q A lam ν hF).trans ?_
  refine (lintegral_poissonMeasure_mono (F := fun r => ENNReal.ofReal (Dm (q * r)))
    (fun r r' h => ENNReal.ofReal_le_ofReal (hDmmono (Nat.mul_le_mul_left _ h))) hm).trans ?_
  have hint : Integrable (fun r : ℕ => Dm (r * (q + 1 - 1))) (poissonMeasure m) := by
    refine Integrable.mono' ((integrable_pow_natCast_poissonMeasure _ 1).const_mul (2 * q))
      (measurable_from_nat.aestronglyMeasurable) (ae_of_all _ fun r => ?_)
    rw [Real.norm_of_nonneg (hDm0 _)]
    have := hDm2 (r * (q + 1 - 1))
    simp only [Nat.add_sub_cancel] at this ⊢
    push_cast at this
    calc Dm (r * q) ≤ 2 * ((r : ℝ) * q) := this
      _ = 2 * q * (r : ℝ) ^ 1 := by ring
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r => hDm0 _)]
  refine le_of_eq (lintegral_congr fun r => ?_)
  simp only [Nat.add_sub_cancel, mul_comm]

end Assembly

/-- **The final assembly of the `ℝ≥0∞` bounds of one cavity step.** -/
theorem cost_le_ofReal_of_chain {cost J2 Pf : ℝ≥0∞} {a d e E' Iint P RHS : ℝ} {k : ℕ}
    (h : cost ≤ ENNReal.ofReal a + (ENNReal.ofReal (2 * E') * J2 + 2 * (k : ℝ≥0∞) * Pf) +
      (ENNReal.ofReal d + 2 * (k : ℝ≥0∞) * Pf) + ENNReal.ofReal e)
    (hJ : J2 ≤ ENNReal.ofReal Iint) (hPf : Pf = ENNReal.ofReal P) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hE : 0 ≤ E') (hI : 0 ≤ Iint) (hP : 0 ≤ P)
    (hreal : a + (2 * E' * Iint + 2 * k * P) + (d + 2 * k * P) + e ≤ RHS) :
    cost ≤ ENNReal.ofReal RHS := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine h.trans ?_
  rw [hPf]
  calc _ ≤ ENNReal.ofReal a + (ENNReal.ofReal (2 * E') * ENNReal.ofReal Iint +
        2 * (k : ℝ≥0∞) * ENNReal.ofReal P) + (ENNReal.ofReal d +
          2 * (k : ℝ≥0∞) * ENNReal.ofReal P) + ENNReal.ofReal e := by gcongr
    _ = ENNReal.ofReal (a + (2 * E' * Iint + 2 * k * P) + (d + 2 * k * P) + e) := by
        have hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
            ENNReal.ofReal (x + y) = ENNReal.ofReal x + ENNReal.ofReal y :=
          fun x y hx hy => ENNReal.ofReal_add hx hy
        have h1 : ENNReal.ofReal (2 * E' * Iint) =
            ENNReal.ofReal (2 * E') * ENNReal.ofReal Iint := ENNReal.ofReal_mul (by positivity)
        have h2 : ENNReal.ofReal (2 * k * P) = 2 * (k : ℝ≥0∞) * ENNReal.ofReal P := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp
        rw [hadd _ e (by positivity) he, hadd _ (d + 2 * k * P) (by positivity) (by positivity),
          hadd a _ ha (by positivity), hadd _ _ (by positivity) (by positivity), h1, h2,
          hadd d _ hd (by positivity), h2]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal


universe w₂


section Rates

variable [MeasurableSpace T]

/-- The mean number of terms meeting the removed sites is at most `k γ`. -/
theorem sum_rate_meeting_clauses_le (q : ℕ) (A : Finset ι) (lam γ : ℝ≥0) {N k : ℕ}
    (hN : Fintype.card ι = N) (hAk : A.card = k) (hlam : (lam : ℝ) * (N - 1).choose q = γ) :
    (∑ _I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A}, lam) ≤ (k : ℝ≥0) * γ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← NNReal.coe_le_coe]
  push_cast
  have h1 := card_filter_not_disjoint_le (p := q + 1) A
  rw [hAk, hN] at h1
  simp only [Nat.add_sub_cancel] at h1
  rw [Fintype.card_subtype]
  have h2 : ((#{I : {I : Finset ι // I.card = q + 1} | ¬ Disjoint I.1 A} : ℕ) : ℝ) ≤
      k * ((N - 1).choose q : ℕ) := by exact_mod_cast h1
  calc ((#{I : {I : Finset ι // I.card = q + 1} | ¬ Disjoint I.1 A} : ℕ) : ℝ) * lam
      ≤ k * ((N - 1).choose q : ℕ) * lam := by gcongr
    _ = k * γ := by rw [← hlam]; ring

/-- The probability of the rare event `Ω`, as a real inequality (6.79). -/
theorem rareEvent_toReal_le (q : ℕ) (hq : 1 ≤ q) (A : Finset ι) (lam γ : ℝ≥0) (ν : Measure T)
    [IsProbabilityMeasure ν] {N k : ℕ} (hN : Fintype.card ι = N) (hAk : A.card = k)
    (hlam : (lam : ℝ) * (N - 1).choose q = γ) (hpN : q + 1 < N) :
    ((N : ℝ) - 1) * (Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A)).toReal ≤
      (k : ℝ) ^ 2 * q * γ + k * (γ : ℝ) ^ 2 + (k : ℝ) ^ 2 * q ^ 2 * (γ : ℝ) ^ 2 := by
  have hbound := measure_removedSites_bad_le (ι := ι) ν (q + 1) A lam (by omega) (hN ▸ hpN)
  have h1 := ENNReal.toReal_mono (by finiteness) hbound
  rw [ENNReal.toReal_mul] at h1
  have hc : (N : ℝ) - 1 = (((Fintype.card ι - 1 : ℕ)) : ℝ) := by
    rw [hN, Nat.cast_sub (by omega)]; simp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.coe_toReal, Nat.add_sub_cancel, hAk, hN] at h1
  simp only [Nat.cast_mul, Nat.cast_pow] at h1
  rw [hc, hN]
  have hlam' : (lam : ℝ) * ((N - 1).choose q : ℕ) = γ := hlam
  rw [hlam'] at h1
  exact h1

end Rates

section Recursion

/-- **One cavity step in real form.** For a system of `N ≥ 2 (q + 1) k²` sites and a set `A` of
`k ≥ 1` sites, the cost is at most `k³ A₀ / N + B E D(N - k, q r)` with `r` a Poisson count of
mean `k γ` (the estimate (6.97)), where `D` bounds the cost of every set of sites of the smaller
systems, given the estimate of Proposition 6.4.6 (`h646`). -/
theorem exists_toReal_transportCost_le (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      (∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι) (lam γ : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → γ ≤ γ₀ →
        A.card < Fintype.card ι → q + 1 < Fintype.card ι → ∀ (d : ℕ × (ℕ → T))
        {μs : Measure ℝ} [IsProbabilityMeasure μs], μs (Set.Icc (-1 : ℝ) 1) = 1 →
        transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
            (removedSitesBad (q + 1) A)) →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ Dm : ℕ → ℝ, (∀ n, 0 ≤ Dm n) → (∀ n, Dm n ≤ 2 * n) → Monotone Dm →
      ∀ N k : ℕ, 2 * (q + 1) * k ^ 2 ≤ N → 1 ≤ k →
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι], Fintype.card ι = N → ∀ lam γ : ℝ≥0,
      (lam : ℝ) * (N - 1).choose q = γ → γ ≤ γ₀ →
      (∀ γ' : ℝ≥0, γ' ≤ γ₀ → ∀ n, replicaSymmetricCost θ ν γ' (N - k) n ≤ Dm n) →
      ∀ A : Finset ι, A.card = k → ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      μ (Set.Icc (-1 : ℝ) 1) = 1 → dilutedFieldOperator θ ν γ μ = μ →
      (transportCost (fun x y : ι → ℝ => ∑ i ∈ A, edist (x i) (y i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) *
        ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) := by
  obtain ⟨K, hK0, hK⟩ := exists_transportCost_magnetizationLaw_le_chain.{w₂} q hq (γ₀ : ℝ)
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hU h610 h646 A₀ hA₀ hA₀' Dm hDm0 hDm2 hDmmono N k hNk hk1 ι _ _
    hN lam γ hlam hγ hDmc A hAk μ _ hμ hfix
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  set E : ℝ := ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν with hE
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk1
  have hkk : k < N := by
    have h1 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have h2 : 4 * k ^ 2 ≤ 2 * (q + 1) * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpN : q + 1 < N := by
    have h2 : 2 * (q + 1) * 1 ≤ 2 * (q + 1) * k ^ 2 := Nat.mul_le_mul_left _ hk2
    omega
  have hkN : k ≤ N := hkk.le
  have hAcard : A.card < Fintype.card ι := by rw [hAk, hN]; exact hkk
  have hpcard : q + 1 < Fintype.card ι := by rw [hN]; exact hpN
  have hcard : Fintype.card {j // j ∉ A} = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hAk, hN]
  -- the smaller system
  set γs : ℝ≥0 := lam * (((N - k - 1).choose q : ℕ) : ℝ≥0) with hγs
  have hγs' : (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose q = γs := by
    rw [hcard, hγs]; push_cast; rfl
  have hγsγ : γs ≤ γ := by
    rw [← NNReal.coe_le_coe, ← hγs', ← hlam, hcard]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (by omega)) lam.2
  have hint2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν := by
    refine hU.mono' (hSm.mul (Real.measurable_exp.comp
      (measurable_const.mul hSm))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 t) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have hE2 : E ≤ ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν :=
    integral_mono hint2 hU fun t => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have h652 : 4 * γs * (q + 1) * E ≤ 1 := by
    have h610' : 16 * (γ₀ : ℝ) * ((q : ℝ) + 1) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 := by
      simpa using h610
    have h1 : (γs : ℝ) ≤ γ₀ := (NNReal.coe_le_coe.2 hγsγ).trans hγ
    have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    have := mul_le_mul h1 hE2 hE0 (by exact_mod_cast γ₀.2 : (0 : ℝ) ≤ γ₀)
    nlinarith [mul_nonneg hq1 (γs.2)]
  obtain ⟨μs, ⟨⟨hμsp, hμs⟩, hfixs⟩, -⟩ :=
    existsUnique_dilutedFieldOperator_fixedPoint hθm hθ hSm ν γs hint2 h652
  have hD : ∀ s : Finset {j // j ∉ A},
      transportCost (fun x y : {j // j ∉ A} → ℝ => ∑ i ∈ s, edist (x i) (y i))
        (magnetizationLaw q (ι := {j // j ∉ A}) θ ν lam) (Measure.pi fun _ => μs) ≤
        ENNReal.ofReal (Dm s.card) := by
    intro s
    have hrate : (lam : ℝ) * ((N - k : ℕ) - 1).choose q = γs := by
      rw [hγs]; push_cast; rfl
    have h1 := toReal_transportCost_le_replicaSymmetricCost (ι := {j // j ∉ A}) hθm hcard hrate
      (le_refl s.card) hμs hfixs
    have h2 : replicaSymmetricCost θ ν γs (N - k) s.card ≤ Dm s.card :=
      hDmc γs (hγsγ.trans hγ) _
    have hfin := ne_top_of_le_ne_top (by finiteness)
      (transportCost_magnetizationLaw_le (ι := {j // j ∉ A}) hθm ν lam s μs hμs)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  let _ : MeasurableSpace (Finset {j // j ∉ A}) := ⊤
  have : MeasurableSingletonClass (Finset {j // j ∉ A}) := ⟨fun _ => trivial⟩
  have hchain := hK hθm hSm hθ ν hU h610 A hAcard hpcard lam γ γs (hN ▸ hlam) hγ hγs'
    (0, fun _ => t₀) hμ hμs hfix hfixs hD (X := ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ /
      Fintype.card ι) + 2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A))
    (h646 A lam γ (hN ▸ hlam) hγ hAcard hpcard (0, fun _ => t₀) hμs)
  -- the Poisson integral
  have hmeanle := sum_rate_meeting_clauses_le q A lam γ hN hAk hlam
  have hIntBound := lintegral_ofReal_blocks_le q A lam ((k : ℝ≥0) * γ) ν hDm0 hDm2 hDmmono hmeanle
  -- the rare event
  set Pf := Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad (q + 1) A)
    with hPf
  have hPfin : Pf ≠ ⊤ := measure_ne_top _ _
  set P : ℝ := Pf.toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hPeq : Pf = ENNReal.ofReal P := (ENNReal.ofReal_toReal hPfin).symm
  have hPb := rareEvent_toReal_le q hq A lam γ ν hN hAk hlam hpN
  -- assembling the bound
  have hcardL : Fintype.card {j // ¬ j ∉ A} = k := by
    rw [← hAk]; simp [Fintype.card_subtype]
  set Ee2 : ℝ := ∫ t, Real.exp (2 * Sθ t) ∂ν with hEe2
  have hEe20 : 0 ≤ Ee2 := integral_nonneg fun t => (Real.exp_pos _).le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNreal : 2 * ((q : ℝ) + 1) * (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hNk
  have hγ0 : (0 : ℝ) ≤ γ := γ.2
  have hArith := cavity_step_arithmetic (k : ℝ) (N : ℝ) (q : ℝ) γ γ₀ K Ee2 P hk1' hq1 hNreal
    hγ0 hγ hK0 hEe20 hPb
  have hI0 : 0 ≤ ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) :=
    integral_nonneg fun r => hDm0 _
  set Iint := ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) with hIint
  rw [hPeq, hN, hAk, hcardL] at hchain
  have hqq : (((q + 1 : ℕ) : ℝ) - 1) = q := by push_cast; ring
  simp only [hqq] at hchain
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNk0 : (0 : ℝ) ≤ (N : ℝ) - k := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  have hN10 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hfinal : transportCost (fun x y : ι → ℝ => ∑ i ∈ A, edist (x i) (y i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≤
      ENNReal.ofReal ((k : ℝ) ^ 3 * A₀ / N + 4 * E * Iint) := by
    refine cost_le_ofReal_of_chain (E' := E) (Iint := Iint) (P := P) hchain hIntBound rfl
      (by positivity) (by positivity) (by positivity) hE0 hI0 hP0 ?_
    have h4 : 2 * E * Iint ≤ 4 * E * Iint := by nlinarith [mul_nonneg hE0 hI0]
    have hA0 : (k : ℝ) ^ 3 * (2 * K * Ee2 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ)) / N ≤ (k : ℝ) ^ 3 * A₀ / N := by
      gcongr
    nlinarith [hArith, h4, hA0]
  have hRHS0 : 0 ≤ (k : ℝ) ^ 3 * A₀ / N + 4 * E * Iint := by
    have : (0 : ℝ) ≤ A₀ := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    positivity
  exact ENNReal.toReal_le_of_le_ofReal hRHS0 hfinal

/-- **The recursion hypothesis (6.97) of `cost_le_of_poisson_recursion`**, for the cost
`replicaSymmetricCost`, conditional on the estimate of Proposition 6.4.6 (`h646`). -/
theorem exists_replicaSymmetricCost_recursion (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      (∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι) (lam γ : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → γ ≤ γ₀ →
        A.card < Fintype.card ι → q + 1 < Fintype.card ι → ∀ (d : ℕ × (ℕ → T))
        {μs : Measure ℝ} [IsProbabilityMeasure μs], μs (Set.Icc (-1 : ℝ) 1) = 1 →
        transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
            (removedSitesBad (q + 1) A)) →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ γ ≤ γ₀, ∀ N k : ℕ, 2 * (q + 1) * k ^ 2 ≤ N → ∃ m : ℝ≥0, (m : ℝ) ≤ 2 * k * γ₀ ∧
        replicaSymmetricCost θ ν γ N k ≤ k ^ 3 * A₀ / N +
          4 * (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * ∫ r : ℕ,
            (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, replicaSymmetricCost θ ν γ' (N - k) (r * (q + 1 - 1)))
              ∂poissonMeasure m := by
  obtain ⟨K, hK0, hK⟩ := exists_toReal_transportCost_le.{w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hU h610 h646 A₀ hA₀ hA₀' γ hγ N k hNk
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  set E : ℝ := ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν with hE
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  set c : ℝ≥0 → ℕ → ℕ → ℝ := replicaSymmetricCost θ ν with hc
  have hc0 : ∀ γ N k, 0 ≤ c γ N k := fun γ N k => replicaSymmetricCost_nonneg γ N k
  have hc2 : ∀ γ N k, c γ N k ≤ 2 * k := fun γ N k => replicaSymmetricCost_le hθm γ N k
  have : Nonempty {γ' : ℝ≥0 // γ' ≤ γ₀} := ⟨⟨0, zero_le⟩⟩
  set Dm : ℕ → ℝ := fun n => ⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) n with hDm
  have hbdd : ∀ n, BddAbove (Set.range fun γ' : {γ' : ℝ≥0 // γ' ≤ γ₀} => c γ' (N - k) n) :=
    fun n => ⟨2 * n, by rintro _ ⟨γ', rfl⟩; exact hc2 _ _ _⟩
  have hDm0 : ∀ n, 0 ≤ Dm n := fun n => Real.iSup_nonneg fun γ' => hc0 _ _ _
  have hDm2 : ∀ n, Dm n ≤ 2 * n := fun n => ciSup_le fun γ' => hc2 _ _ _
  have hDmmono : Monotone Dm := fun n n' h => ciSup_mono (hbdd n') fun γ' =>
    replicaSymmetricCost_mono hθm γ' (N - k) h
  have hDmc : ∀ γ' : ℝ≥0, γ' ≤ γ₀ → ∀ n, replicaSymmetricCost θ ν γ' (N - k) n ≤ Dm n :=
    fun γ' h n => le_ciSup (hbdd n) (⟨γ', h⟩ : {γ' : ℝ≥0 // γ' ≤ γ₀})
  refine ⟨(k : ℝ≥0) * γ, ?_, ?_⟩
  · push_cast
    have h1 : (γ : ℝ) ≤ γ₀ := hγ
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := mul_le_mul_of_nonneg_left h1 hk0
    have h2 : (0 : ℝ) ≤ γ₀ := γ₀.2
    nlinarith [mul_nonneg hk0 h2]
  have hInt0 : 0 ≤ ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) :=
    integral_nonneg fun r => hDm0 _
  have hRHS0 : 0 ≤ (k : ℝ) ^ 3 * A₀ / N + 4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1))
      ∂poissonMeasure ((k : ℝ≥0) * γ) := by
    have : (0 : ℝ) ≤ A₀ := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    positivity
  refine Real.sSup_le ?_ hRHS0
  rintro x ⟨ι, _, _, hN, lam, hlam, A, hA, μ, hμp, hμ, hfix, rfl⟩
  have hkN : k ≤ N := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · calc k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
        _ ≤ 2 * (q + 1) * k ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ N := hNk
  have hmain : ∀ A : Finset ι, A.card = k →
      (transportCost (fun x y : ι → ℝ => ∑ i ∈ A, edist (x i) (y i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1))
        ∂poissonMeasure ((k : ℝ≥0) * γ) := by
    intro A hAk
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · have h := transportCost_magnetizationLaw_le (ι := ι) hθm ν lam A μ hμ
      rw [hAk, hk0] at h
      have h0 : transportCost (fun x y : ι → ℝ => ∑ i ∈ A, edist (x i) (y i))
          (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) = 0 := by
        simpa using h
      rw [h0]
      simpa using hRHS0
    exact hK hθm hSm hθ ν hU h610 h646 A₀ hA₀ hA₀' Dm hDm0 hDm2 hDmmono N k hNk hk1 hN lam γ
      hlam hγ hDmc A hAk hμ hfix
  obtain ⟨A', hAA', hA'k⟩ := Finset.exists_superset_card_eq hA (hN ▸ hkN : k ≤ Fintype.card ι)
  refine le_trans ?_ (hmain A' hA'k)
  have hfin := ne_top_of_le_ne_top (by finiteness)
    (transportCost_magnetizationLaw_le (ι := ι) hθm ν lam A' μ hμ)
  exact ENNReal.toReal_mono hfin (transportCost_mono (fun x y =>
    Finset.sum_le_sum_of_subset hAA') _ _)

end Recursion

end SpinGlasses

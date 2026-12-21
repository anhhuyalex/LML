/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCavityStep
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricInduction
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Monotone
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

open TauCeti

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- A block `I ∖ A` of a clause meeting `A` has at most `q` sites. -/
theorem card_blocks_le (q : ℕ) (A : Finset ι)
    (I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}) :
    (I.val.val.subtype (· ∉ A)).card ≤ q := by
  have hsub : #(I.val.val.subtype (· ∉ A)) = #(I.val.val.filter (· ∉ A)) := Finset.card_subtype _ _
  have hsum := Finset.card_filter_add_card_filter_not (s := I.val.val) (fun x => x ∈ A)
  have hpos : 0 < #(I.val.val.filter (· ∈ A)) := Finset.card_pos.2 (by
    rw [Finset.filter_mem_eq_inter, ← Finset.ne_empty_iff_nonempty]
    intro h
    exact I.property (Finset.disjoint_iff_inter_eq_empty.2 h))
  have hp := I.val.property
  omega

/-- `|J| ≤ q ∑_I r_I`. -/
theorem card_removedSitesBlocks_le (q : ℕ) (A : Finset ι)
    (ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) :
    (removedSitesBlocks (q + 1) A ω₁).card ≤ q * ∑ I, (ω₁ I).1 := by
  have hsub : removedSitesBlocks (q + 1) A ω₁ ⊆
      (univ.filter fun I => (ω₁ I).1 ≠ 0).biUnion fun I => I.val.val.subtype (· ∉ A) := by
    intro i hi
    obtain ⟨-, I, hI0, hiI⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_biUnion.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, hI0⟩, hiI⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ I ∈ univ.filter (fun I => (ω₁ I).1 ≠ 0), (I.val.val.subtype (· ∉ A)).card :=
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
        {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      ∫⁻ r, F (q * r) ∂poissonMeasure (∑ _I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A}, lam) := by
  set Mm := {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} with hMm
  have hcnt : Measurable fun ω₁ : Mm → ℕ × (ℕ → T) => ∑ I, (ω₁ I).1 :=
    Finset.measurable_sum _ fun I _ => measurable_fst.comp (measurable_pi_apply I)
  calc _ ≤ ∫⁻ ω₁ : Mm → ℕ × (ℕ → T), F (q * ∑ I, (ω₁ I).1) ∂(Measure.pi fun _ : Mm =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
        lintegral_mono fun ω₁ => hF (card_removedSitesBlocks_le q A ω₁)
    _ = ∫⁻ n : Mm → ℕ, F (q * ∑ I, n I) ∂(Measure.pi fun _ : Mm => poissonMeasure lam) := by
        exact (measurePreserving_pi (fun _ : Mm => (poissonMeasure lam).prod
          (Measure.infinitePi fun _ : ℕ => ν)) (fun _ => poissonMeasure lam)
            fun _ => measurePreserving_fst).lintegral_comp (f := fun n : Mm → ℕ => F (q * ∑ I, n I))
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
  have hk2 : k ≤ k ^ 2 := le_self_pow₀ hk two_ne_zero
  have hk3 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ hk (by norm_num)
  have hN0 : 0 < N := (mul_pos (by linarith) (by positivity)).trans_le hN
  have hNk : N / 2 ≤ N - k := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ q + 1) (sq_nonneg k)]
  have hNk0 : 0 < N - k := by linarith
  have hN10 : 0 < N - 1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  set Q := q * γ₀ + γ₀ ^ 2 + q ^ 2 * γ₀ ^ 2 with hQ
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
    linarith
  have hP' : P ≤ k ^ 2 * Q / (N - 1) := by
    rw [le_div_iff₀ hN10]; linarith
  -- (i)
  have hi : k * (K * (k * γ + (k * γ) ^ 2) / (N - k) * E) ≤
      2 * K * E * (γ₀ + γ₀ ^ 2) * k ^ 3 / N := by
    have h1 : k * γ + (k * γ) ^ 2 ≤ k ^ 2 * (γ₀ + γ₀ ^ 2) := by
      have : (k * γ) ^ 2 ≤ (k * γ₀) ^ 2 := by gcongr
      linarith [mul_le_mul_of_nonneg_left hγγ₀ hk0.le, mul_le_mul_of_nonneg_right hk2 hγ₀]
    have h2 : K * (k * γ + (k * γ) ^ 2) ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) := by gcongr
    have h3 : K * (k * γ + (k * γ) ^ 2) / (N - k) ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) * (2 / N) := by
      calc _ ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) / (N - k) := by gcongr
        _ ≤ K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) / (N / 2) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity) hNk
        _ = _ := by ring
    calc k * (K * (k * γ + (k * γ) ^ 2) / (N - k) * E)
        ≤ k * (K * (k ^ 2 * (γ₀ + γ₀ ^ 2)) * (2 / N) * E) := by gcongr
      _ = _ := by ring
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
    linarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * k ^ 2),
      mul_le_mul_of_nonneg_right hk3 (mul_nonneg hq0 hγ₀)]
  have hv : 2 * k ^ 2 * (q + 1) * γ / N ≤ 2 * (q + 1) * γ₀ * k ^ 3 / N := by
    rw [div_le_div_iff_of_pos_right hN0]
    have : (q + 1) * γ ≤ (q + 1) * γ₀ := mul_le_mul_of_nonneg_left hγγ₀ (by linarith)
    linarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * k ^ 2),
      mul_le_mul_of_nonneg_right hk3 (mul_nonneg (by linarith : (0 : ℝ) ≤ q + 1) hγ₀)]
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
    (hm : (∑ _I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, lam) ≤ m) :
    ∫⁻ ω₁, ENNReal.ofReal (Dm (removedSitesBlocks (q + 1) A ω₁).card) ∂(Measure.pi
        fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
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
    (∑ _I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, lam) ≤ (k : ℝ≥0) * γ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← NNReal.coe_le_coe]
  push_cast
  have h1 := card_filter_not_disjoint_le (p := q + 1) A
  rw [hAk, hN] at h1
  simp only [Nat.add_sub_cancel] at h1
  rw [Fintype.card_subtype]
  have h2 : ((#{I : {I : Finset ι // I.card = q + 1} | ¬ Disjoint I.val A} : ℕ) : ℝ) ≤
      k * ((N - 1).choose q : ℕ) := by exact_mod_cast h1
  calc ((#{I : {I : Finset ι // I.card = q + 1} | ¬ Disjoint I.val A} : ℕ) : ℝ) * lam
      ≤ k * ((N - 1).choose q : ℕ) * lam := by gcongr
    _ = k * γ := by rw [← hlam]; ring

/-- The probability of the rare event `Ω`, as a real inequality (6.79). -/
theorem rareEvent_toReal_le (q : ℕ) (hq : 1 ≤ q) (A : Finset ι) (lam γ : ℝ≥0) (ν : Measure T)
    [IsProbabilityMeasure ν] {N k : ℕ} (hN : Fintype.card ι = N) (hAk : A.card = k)
    (hlam : (lam : ℝ) * (N - 1).choose q = γ) (hpN : q + 1 < N) :
    ((N : ℝ) - 1) * (dilutedDisorder ι (q + 1) ν lam
          (removedSitesBad (q + 1) A)).toReal ≤
      (k : ℝ) ^ 2 * q * γ + k * (γ : ℝ) ^ 2 + (k : ℝ) ^ 2 * q ^ 2 * (γ : ℝ) ^ 2 := by
  subst hN hAk
  have h := toReal_measure_removedSites_bad_le ν (q + 1) A lam (by omega) hpN
  simp only [Nat.add_sub_cancel, hlam, Nat.cast_succ, add_sub_cancel_right] at h
  exact h

/-- The smaller system that remains after the removal of `k` of the `N` sites: there are sites and
terms left, its rate `γs` is at most `γ`, and it satisfies the condition (6.52). -/
theorem exists_rate_removed_sites {q N k : ℕ} (hNk : 2 * (q + 1) * k ^ 2 ≤ N) (hq : 1 ≤ q)
    (hk : 1 ≤ k) {γ₀ lam γ : ℝ≥0} (hlam : (lam : ℝ) * (N - 1).choose q = γ) (hγ : γ ≤ γ₀)
    {ν : Measure T} {S : T → ℝ} (hS0 : ∀ t, 0 ≤ S t)
    (hS : Integrable (fun t => S t * Real.exp (4 * S t)) ν)
    (hγ₀ : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, S t * Real.exp (4 * S t) ∂ν ≤ 1) :
    k < N ∧ q + 1 < N ∧ ∃ γs : ℝ≥0, γs ≤ γ ∧ (lam : ℝ) * ((N - k : ℕ) - 1).choose q = γs ∧
      4 * γs * (q + 1) * ∫ t, S t * Real.exp (2 * S t) ∂ν ≤ 1 := by
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have hkN : k < N := by
    have h1 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have h2 : 4 * k ^ 2 ≤ 2 * (q + 1) * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hqN : q + 1 < N := by
    have h2 : 2 * (q + 1) * 1 ≤ 2 * (q + 1) * k ^ 2 := Nat.mul_le_mul_left _ hk2
    omega
  have hrate : (lam : ℝ) * ((N - k : ℕ) - 1).choose q =
      (lam * (((N - k - 1).choose q : ℕ) : ℝ≥0) : ℝ≥0) := by push_cast; rfl
  have hle : lam * (((N - k - 1).choose q : ℕ) : ℝ≥0) ≤ γ := by
    rw [← NNReal.coe_le_coe, ← hrate, ← hlam]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (by omega))
        lam.val_nonneg
  refine ⟨hkN, hqN, _, hle, hrate, ?_⟩
  have h1 := NNReal.coe_le_coe.2 (hle.trans hγ)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
  refine mul_integral_mul_exp_mul_le_of_le (c' := 16 * (γ₀ : ℝ) * ((q : ℝ) + 1))
    (ae_of_all _ hS0) (by norm_num) hS (by positivity) ?_ (by simpa using hγ₀)
  nlinarith [mul_le_mul_of_nonneg_right h1 hq1, mul_nonneg γ₀.coe_nonneg hq1]

/-- **The estimate (6.97) of one cavity step from the chain of `ℝ≥0∞` bounds.** The four terms of
the hypothesis `h` are the error of the cavity fields, the cost of the blocks of the smaller system
with the probability of the rare event (6.79), the estimate of Proposition 6.4.6, and the change of
the rate. The spins do not appear, so the statement serves the Ising spins of Section 6.4 and the
continuous spins of Section 6.6. -/
theorem toReal_cost_le_of_cavity_chain {q N k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k)
    (hNk : 2 * (q + 1) * k ^ 2 ≤ N) {A : Finset ι} (hN : Fintype.card ι = N) (hAk : A.card = k)
    {γ₀ lam γ : ℝ≥0} (hlam : (lam : ℝ) * (N - 1).choose q = γ) (hγ : γ ≤ γ₀) (hqN : q + 1 < N)
    (ν : Measure T) [IsProbabilityMeasure ν] {K E E₂ A₀ : ℝ} (hK0 : 0 ≤ K) (hE0 : 0 ≤ E)
    (hE₂ : 0 ≤ E₂) (hA₀ : 4 * (q + 1) ≤ A₀)
    (hA₀' : 2 * K * E₂ * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀)
    {Dm : ℕ → ℝ} (hDm0 : ∀ n, 0 ≤ Dm n) (hDm2 : ∀ n, Dm n ≤ 2 * n) (hDmmono : Monotone Dm)
    {cost : ℝ≥0∞}
    (h : cost ≤ ENNReal.ofReal (A.card * (K * ((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) /
            (Fintype.card ι - A.card) * E₂ +
          2 * ((A.card : ℝ) ^ 2 * (((q + 1 : ℕ) : ℝ) - 1) * γ + A.card * (γ : ℝ) ^ 2 +
            (A.card : ℝ) ^ 2 * (((q + 1 : ℕ) : ℝ) - 1) ^ 2 * (γ : ℝ) ^ 2) /
            (Fintype.card ι - 1))) +
        (ENNReal.ofReal (2 * E) *
          ∫⁻ ω₁, ENNReal.ofReal (Dm (removedSitesBlocks (q + 1) A ω₁).card) ∂(Measure.pi fun _ :
            {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
          2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι (q + 1) ν lam
            (removedSitesBad (q + 1) A)) +
        (ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * dilutedDisorder ι (q + 1) ν lam (removedSitesBad (q + 1) A)) +
        ENNReal.ofReal (2 * (A.card : ℝ) ^ 2 * (q + 1) * γ / Fintype.card ι)) :
    cost.toReal ≤ (k : ℝ) ^ 3 * A₀ / N +
      4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) := by
  have hIntBound := lintegral_ofReal_blocks_le q A lam ((k : ℝ≥0) * γ) ν hDm0 hDm2 hDmmono
    (sum_rate_meeting_clauses_le q A lam γ hN hAk hlam)
  -- the rare event
  set Pf := dilutedDisorder ι (q + 1) ν lam (removedSitesBad (q + 1) A)
  have hPeq : Pf = ENNReal.ofReal Pf.toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hPb := rareEvent_toReal_le q hq A lam γ ν hN hAk hlam hqN
  -- assembling the bound
  have hcardL : Fintype.card {j // ¬ j ∉ A} = k := by
    rw [← hAk]; simp [Fintype.card_subtype]
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNreal : 2 * ((q : ℝ) + 1) * (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hNk
  have hArith := cavity_step_arithmetic (k : ℝ) (N : ℝ) (q : ℝ) γ γ₀ K E₂ Pf.toReal hk1' hq1 hNreal
    γ.val_nonneg hγ hK0 hE₂ hPb
  set Iint := ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ)
  have hI0 : 0 ≤ Iint := integral_nonneg fun r => hDm0 _
  have hqq : (((q + 1 : ℕ) : ℝ) - 1) = q := by push_cast; ring
  rw [hN, hAk, hcardL] at h
  simp only [hqq] at h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNk0 : (0 : ℝ) ≤ (N : ℝ) - k := by nlinarith only [hNreal, hk1', hq1]
  have hN10 : (0 : ℝ) ≤ (N : ℝ) - 1 := by nlinarith only [hNreal, hk1', hq1]
  have hA₀0 : (0 : ℝ) ≤ A₀ := by linarith
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (cost_le_ofReal_of_chain (E' := E) (Iint := Iint) h hIntBound hPeq (by positivity)
      (by positivity) (by positivity) hE0 hI0 ENNReal.toReal_nonneg ?_)
  have hA0 : (k : ℝ) ^ 3 * (2 * K * E₂ * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
      12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
      2 * (q + 1) * (γ₀ : ℝ)) / N ≤ (k : ℝ) ^ 3 * A₀ / N := by
    gcongr
  linarith [hArith, mul_nonneg hE0 hI0, hA0]

omit [MeasurableSpace T] in
/-- **The recursion with the supremum over the rates.** If a cost `c γ N k ≤ 2 k`, increasing in
`k`, satisfies the estimate (6.97) with every bound `D` of the costs of the smaller systems, then it
satisfies the estimate with the supremum of these costs over the rates `γ' ≤ γ₀`. -/
theorem exists_poisson_recursion_of_step {c : ℝ≥0 → ℕ → ℕ → ℝ} (hc0 : ∀ γ N k, 0 ≤ c γ N k)
    (hc2 : ∀ γ N k, c γ N k ≤ 2 * k) (hcmono : ∀ γ N, Monotone (c γ N)) {γ γ₀ : ℝ≥0} (hγ : γ ≤ γ₀)
    {N k s : ℕ} {a b : ℝ}
    (hstep : ∀ D : ℕ → ℝ, (∀ n, 0 ≤ D n) → (∀ n, D n ≤ 2 * n) → Monotone D →
      (∀ γ' ≤ γ₀, ∀ n, c γ' (N - k) n ≤ D n) →
      c γ N k ≤ a + b * ∫ r : ℕ, D (r * s) ∂poissonMeasure ((k : ℝ≥0) * γ)) :
    ∃ m : ℝ≥0, (m : ℝ) ≤ 2 * k * γ₀ ∧ c γ N k ≤ a + b * ∫ r : ℕ,
      (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) (r * s)) ∂poissonMeasure m := by
  have : Nonempty {γ' : ℝ≥0 // γ' ≤ γ₀} := ⟨⟨0, zero_le⟩⟩
  have hbdd (n : ℕ) : BddAbove (Set.range fun γ' : {γ' : ℝ≥0 // γ' ≤ γ₀} => c γ' (N - k) n) :=
    ⟨2 * n, by rintro _ ⟨γ', rfl⟩; exact hc2 _ _ _⟩
  refine ⟨(k : ℝ≥0) * γ, ?_, hstep
    (fun n => ⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) n)
    (fun n => Real.iSup_nonneg fun γ' => hc0 _ _ _) (fun n => ciSup_le fun γ' => hc2 _ _ _)
    (fun n n' h => ciSup_mono (hbdd n') fun γ' => hcmono _ _ h)
    fun γ' h n => le_ciSup (hbdd n) (⟨γ', h⟩ : {γ' : ℝ≥0 // γ' ≤ γ₀})⟩
  push_cast
  have hkγ : (k : ℝ) * γ ≤ k * γ₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast hγ) k.cast_nonneg
  linarith [mul_nonneg k.cast_nonneg (NNReal.coe_nonneg γ₀) (α := ℝ)]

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
        transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
            edist (z.1 ℓ) (z.2 ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * dilutedDisorder ι (q + 1) ν lam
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
      (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) *
        ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) := by
  obtain ⟨K, hK0, hK⟩ := exists_transportCost_magnetizationLaw_le_chain.{w₂} q hq (γ₀ : ℝ)
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hU h610 h646 A₀ hA₀ hA₀' Dm hDm0 hDm2 hDmmono N k hNk hk1 ι _ _
    hN lam γ hlam hγ hDmc A hAk μ _ hμ hfix
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  obtain ⟨hkk, hpN, γs, hγsγ, hrate, h652⟩ :=
    exists_rate_removed_sites hNk hq hk1 hlam hγ hS0 hU h610
  have hAcard : A.card < Fintype.card ι := by rw [hAk, hN]; exact hkk
  have hpcard : q + 1 < Fintype.card ι := by rw [hN]; exact hpN
  have hcard : Fintype.card {j // j ∉ A} = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hAk, hN]
  have hγs' : (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose q = γs := by
    rw [hcard]; exact hrate
  have hint2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  obtain ⟨μs, ⟨⟨hμsp, hμs⟩, hfixs⟩, -⟩ :=
    existsUnique_dilutedFieldOperator_fixedPoint hθm hθ hSm ν γs hint2 h652
  have hD : ∀ s : Finset {j // j ∉ A},
      transportCost (fun z : ({j // j ∉ A} → ℝ) × ({j // j ∉ A} → ℝ) => ∑ i ∈ s,
          edist (z.1 i) (z.2 i))
        (magnetizationLaw q (ι := {j // j ∉ A}) θ ν lam) (Measure.pi fun _ => μs) ≤
        ENNReal.ofReal (Dm s.card) := by
    intro s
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
  exact toReal_cost_le_of_cavity_chain hq hk1 hNk hN hAk hlam hγ hpN ν hK0
    (integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le)
    (integral_nonneg fun t => (Real.exp_pos _).le) hA₀ hA₀' hDm0 hDm2 hDmmono
    (hK hθm hSm hθ ν hU h610 A hAcard hpcard lam γ γs (hN ▸ hlam) hγ hγs'
      (0, fun _ => t₀) hμ hμs hfix hfixs hD (h646 A lam γ (hN ▸ hlam) hγ hAcard hpcard
        (0, fun _ => t₀) hμs))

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
        transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
            edist (z.1 ℓ) (z.2 ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * dilutedDisorder ι (q + 1) ν lam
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
  refine exists_poisson_recursion_of_step (c := replicaSymmetricCost θ ν)
    (fun γ N k => replicaSymmetricCost_nonneg γ N k)
    (fun γ N k => replicaSymmetricCost_le hθm γ N k)
    (fun γ N _ _ h => replicaSymmetricCost_mono hθm γ N h) hγ fun Dm hDm0 hDm2 hDmmono hDmc => ?_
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
      (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1))
        ∂poissonMeasure ((k : ℝ≥0) * γ) := by
    intro A hAk
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · have h := transportCost_magnetizationLaw_le (ι := ι) hθm ν lam A μ hμ
      rw [hAk, hk0] at h
      have h0 : transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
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
  exact ENNReal.toReal_mono hfin (transportCost_mono fun _ =>
    Finset.sum_le_sum_of_subset hAA')

end Recursion

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedShift
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
public import LeanMachineLearning.ForMathlib.Order.Filter.Extr
public import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Concentration

/-!
# The cavity method for the Curie--Weiss model

Krzakala--Zdeborová, Chapter 1, Section 1.4: add one spin to a system of `N` spins and compare.
As elsewhere in this folder, the weight of `σ` is
`exp (β / (2 N) (∑ σ i) ^ 2 + h ∑ σ i)`, so the field `h` here is the product `β h` of the
notes. Every identity is exact at finite `N`, and every limit is proved: the concentration of the
magnetization, which the notes assume at this point, is `tendsto_gibbs_mass_of_lt`.

## Main results

* `SpinGlasses.curieWeiss_energy_snoc`: the splitting (1.18) of the energy of `N + 1` spins;
* `SpinGlasses.integral_last_spin_curieWeiss`: the exact mean of the new spin;
* `SpinGlasses.sum_exp_curieWeiss_succ_div`: the exact ratio `Z_{N+1} / Z_N`, of which (1.21) is
  the large-`N` form;
* `SpinGlasses.tendsto_integral_comp_magnetization`: Gibbs means of functions of the
  magnetization that are constant on the maximizers converge to that constant;
* `SpinGlasses.tendsto_log_sum_exp_curieWeiss_succ_sub`: `log (Z_{N+1} / Z_N)` tends to the free
  entropy, for all real `β` and `h`, also at phase coexistence;
* `SpinGlasses.tendsto_integral_last_spin_curieWeiss`: the mean of the new spin tends to the
  magnetization when the maximizer is unique.
-/

@[expose] public section

open Finset Filter Topology Set MeasureTheory

namespace SpinGlasses

/-- **Adding one spin** (Krzakala--Zdeborová, Chapter 1, (1.18)), for any quadratic coefficient
`c`: the energy of `N + 1` spins is the energy of the first `N` spins, plus the new spin in the
field `2 c ∑ σ i + h`, plus the constant `c`. The notes' choice `β' = β (N + 1) / N` makes
`c = β' / (2 (N + 1))` equal to `β / (2 N)`, and the field becomes `β S̄ + h`. -/
theorem curieWeiss_energy_snoc (c h : ℝ) (N : ℕ) (σ : Fin (N + 1) → ℤˣ) :
    c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ) =
      (c * (∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) ^ 2 +
          h * ∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) +
        ((σ (Fin.last N) : ℤ) : ℝ) *
          (2 * c * (∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) + h) +
        c := by
  rw [Fin.sum_univ_castSucc]
  linear_combination c * Int.units_cast_sq (R := ℝ) (σ (Fin.last N))

/-- The Gibbs measure of `N + 1` spins with the coefficient `β / (2 N)` is that of `N` spins with
one more spin in the field `β S̄ + h`. -/
theorem count_tilted_curieWeiss_snoc (β h : ℝ) (N : ℕ) :
    (Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
        β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) =
      Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
        (β / (2 * N) * (∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) ^ 2 +
            h * ∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) +
          (σ (Fin.last N) : ℝ) *
            (β * ((∑ i : Fin N, ((σ i.castSucc : ℤ) : ℝ)) / N) + h) := by
  have hfield : ∀ M : ℝ, 2 * (β / (2 * N)) * M = β * (M / N) := fun M => by ring
  simp only [curieWeiss_energy_snoc (β / (2 * N)), hfield]
  exact Measure.tilted_add_const _ _ _

/-- **The mean of the new spin** (Krzakala--Zdeborová, Chapter 1, Section 1.4): for every `N`,
`⟨S₀⟩ = ⟨sinh (β S̄ + h)⟩_N / ⟨cosh (β S̄ + h)⟩_N`, where the left side is taken in the system of
`N + 1` spins with the coefficient `β / (2 N)`, and `⟨·⟩_N` is the Gibbs mean of `N` spins. -/
theorem integral_last_spin_curieWeiss (β h : ℝ) (N : ℕ) :
    ∫ σ : Fin (N + 1) → ℤˣ, ((σ (Fin.last N) : ℤ) : ℝ) ∂(Measure.count.tilted fun σ =>
        β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) =
      (∫ ρ : Fin N → ℤˣ, Real.sinh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h)
        ∂(Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) /
      ∫ ρ : Fin N → ℤˣ, Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h)
        ∂(Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)) := by
  rw [count_tilted_curieWeiss_snoc]
  exact integral_last_spin_count_tilted_snoc N
    (fun ρ => β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))
    (fun ρ => β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h)

/-- **The exact ratio of partition functions** (Krzakala--Zdeborová, Chapter 1, (1.20), (1.21)),
both systems being at the same `β`: with `r = N / (N + 1)` and `S̄` the magnetization of `N` spins,
`Z_{N+1} / Z_N = ⟨e^{β (1 - r) / 2} e^{-β r S̄² / 2} 2 cosh (β r S̄ + h)⟩_N`. The formula (1.21)
of the notes is obtained by setting `r = 1`. -/
theorem sum_exp_curieWeiss_succ_div (β h : ℝ) (N : ℕ) :
    (∑ σ : Fin (N + 1) → ℤˣ, Real.exp (β / (2 * (N + 1 : ℕ)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) /
      (∑ ρ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((ρ i : ℤ) : ℝ))) =
      ∫ ρ : Fin N → ℤˣ, Real.exp (β * (1 - N / (N + 1)) / 2) *
          Real.exp (-(β * (N / (N + 1)) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 / 2)) *
          (2 * Real.cosh (β * (N / (N + 1)) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h))
        ∂(Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)) := by
  set M : (Fin N → ℤˣ) → ℝ := fun ρ => ∑ i, ((ρ i : ℤ) : ℝ) with hM
  set E : (Fin N → ℤˣ) → ℝ := fun ρ => β / (2 * N) * M ρ ^ 2 + h * M ρ with hE
  set A : (Fin N → ℤˣ) → ℝ := fun ρ =>
    β / (2 * (N + 1 : ℕ)) * M ρ ^ 2 + h * M ρ + β / (2 * (N + 1 : ℕ)) with hA
  set L : (Fin N → ℤˣ) → ℝ := fun ρ => β / (N + 1 : ℕ) * M ρ + h with hL
  have hsplit : ∀ σ : Fin (N + 1) → ℤˣ,
      β / (2 * (N + 1 : ℕ)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ) =
        A (fun i => σ i.castSucc) +
          (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc) := fun σ => by
    have hfield : ∀ x : ℝ, 2 * (β / (2 * (N + 1 : ℕ))) * x = β / (N + 1 : ℕ) * x := fun x => by
      ring
    rw [curieWeiss_energy_snoc (β / (2 * (N + 1 : ℕ))), hfield]
    simp only [hA, hL, hM]
    ring
  have key : ∀ ρ, Real.exp (A ρ) * (2 * Real.cosh (L ρ)) =
      Real.exp (E ρ) * (Real.exp (β * (1 - N / (N + 1)) / 2) *
        Real.exp (-(β * (N / (N + 1)) * (M ρ / N) ^ 2 / 2)) *
        (2 * Real.cosh (β * (N / (N + 1)) * (M ρ / N) + h))) := fun ρ => by
    have hMN : (N : ℝ) / (N + 1) * (M ρ / N) = M ρ / (N + 1) := by
      rcases eq_or_ne N 0 with h0 | h0
      · subst h0; simp [hM]
      · have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
        field_simp
    have hquad : A ρ = E ρ + β * (1 - N / (N + 1)) / 2 +
        -(β * (N / (N + 1)) * (M ρ / N) ^ 2 / 2) := by
      rcases eq_or_ne N 0 with h0 | h0
      · subst h0; simp [hA, hE, hM]
      · have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
        simp only [hA, hE, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
    have hfield : L ρ = β * (N / (N + 1)) * (M ρ / N) + h := by
      rw [mul_assoc, hMN, hL]
      push_cast
      ring
    rw [hquad, hfield, Real.exp_add, Real.exp_add]
    ring
  simp only [hsplit]
  rw [sum_exp_fin_snoc_cavity N A L, integral_count_tilted_smul]
  simp only [smul_eq_mul]
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun ρ _ => ?_
  have := key ρ
  change 2 * (Real.exp (A ρ) * Real.cosh (L ρ)) / (∑ b, Real.exp (E b)) =
    Real.exp (E ρ) / (∑ b, Real.exp (E b)) * (Real.exp (β * (1 - N / (N + 1)) / 2) *
      Real.exp (-(β * (N / (N + 1)) * (M ρ / N) ^ 2 / 2)) *
      (2 * Real.cosh (β * (N / (N + 1)) * (M ρ / N) + h)))
  rw [mul_left_comm, this]
  ring

/-- **Law of large numbers for functions of the magnetization.** Let `G` be continuous on
`[-1, 1]` and equal to `c` at every maximizer of `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)`,
and let `G N → G` uniformly on `[-1, 1]`. Then the Gibbs mean of `G N (S̄)` over `N` spins tends to
`c`. No uniqueness of the maximizer is assumed. -/
theorem tendsto_integral_comp_magnetization {β h c : ℝ} {G : ℝ → ℝ} {Gn : ℕ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc (-1 : ℝ) 1))
    (hGn : TendstoUniformlyOn Gn G atTop (Icc (-1 : ℝ) 1))
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → G t = c) :
    Tendsto (fun N : ℕ => ∫ ρ : Fin N → ℤˣ, Gn N ((∑ i, ((ρ i : ℤ) : ℝ)) / N)
      ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) atTop (𝓝 c) := by
  classical
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) with hφ
  have hcont : Continuous φ := Real.continuous_sq_add_binEntropy β h
  obtain ⟨t₀, ht₀, hmax⟩ := Real.exists_isMaxOn_sq_add_binEntropy β h
  set μ : ∀ N : ℕ, Measure (Fin N → ℤˣ) := fun N => Measure.count.tilted fun ρ =>
    β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ) with hμ
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N => isProbabilityMeasure_tilted .of_finite
  have hmem : ∀ (N : ℕ) (ρ : Fin N → ℤˣ),
      (∑ i, ((ρ i : ℤ) : ℝ)) / N ∈ Icc (-1 : ℝ) 1 := fun N ρ => by
    simpa only [Fintype.card_fin] using sum_spins_div_card_mem_Icc ρ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  have hunif := Metric.tendstoUniformlyOn_iff.1 hGn
  refine tendsto_integral_of_tendsto_measureReal_norm_sub_ge μ (C := C + 1)
    (fun N => .of_discrete) ?_ fun ε hε => ?_
  · filter_upwards [hunif 1 one_pos] with N hN
    refine ae_of_all _ fun ρ => ?_
    have h1 := hN _ (hmem N ρ)
    have h2 := hC _ (hmem N ρ)
    rw [dist_comm, dist_eq_norm] at h1
    have := norm_le_norm_add_norm_sub' (Gn N ((∑ i, ((ρ i : ℤ) : ℝ)) / N))
      (G ((∑ i, ((ρ i : ℤ) : ℝ)) / N))
    linarith
  -- the bad set of magnetizations, where `G` is far from `c`
  set S : Set ℝ := {t | t ∈ Icc (-1 : ℝ) 1 ∧ ε / 2 ≤ |G t - c|} with hS
  have hScl : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      ((hG.sub continuousOn_const).abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      fun t ht => ht.1
  have hmass : Tendsto (fun N : ℕ => (μ N).real {ρ | (∑ i, ((ρ i : ℤ) : ℝ)) / N ∈ S})
      atTop (𝓝 0) := by
    obtain ⟨b, hb, hbS⟩ : ∃ b < φ t₀, ∀ t ∈ S ∩ Icc (-1 : ℝ) 1, φ t ≤ b := by
      rcases S.eq_empty_or_nonempty with hne | hne
      · exact ⟨φ t₀ - 1, by linarith, fun t ht => by simp [hne] at ht⟩
      obtain ⟨t₁, ht₁, hmax₁⟩ := hScl.exists_isMaxOn hne hcont.continuousOn
      refine ⟨φ t₁, lt_of_le_of_ne (hmax ht₁.1) fun heq => ?_, fun t ht => hmax₁ ht.1⟩
      have h1 : IsMaxOn φ (Icc (-1 : ℝ) 1) t₁ := isMaxOn_iff.2 fun t ht =>
        (isMaxOn_iff.1 hmax t ht).trans_eq heq.symm
      have h2 := ht₁.2
      rw [hc t₁ ht₁.1 h1, sub_self, abs_zero] at h2
      linarith
    refine (tendsto_gibbs_mass_of_lt ht₀ hbS hb).congr fun N => ?_
    have hset : {ρ : Fin N → ℤˣ | (∑ i, ((ρ i : ℤ) : ℝ)) / N ∈ S} =
        ((univ.filter fun ρ : Fin N → ℤˣ => (∑ i, ((ρ i : ℤ) : ℝ)) / N ∈ S : Finset _) :
          Set (Fin N → ℤˣ)) := by
      rw [coe_filter_univ]
    rw [hset, real_count_tilted_finset, sum_filter]
  refine squeeze_zero' (.of_forall fun N => measureReal_nonneg) ?_ hmass
  filter_upwards [hunif (ε / 2) (half_pos hε)] with N hN
  refine measureReal_mono fun ρ hρ => ?_
  refine ⟨hmem N ρ, ?_⟩
  have h1 := hN _ (hmem N ρ)
  rw [dist_comm, Real.dist_eq] at h1
  have h2 := abs_sub_le (Gn N ((∑ i, ((ρ i : ℤ) : ℝ)) / N))
    (G ((∑ i, ((ρ i : ℤ) : ℝ)) / N)) c
  change ε ≤ |Gn N ((∑ i, ((ρ i : ℤ) : ℝ)) / N) - c| at hρ
  linarith

/-- **The cavity computation of the free entropy** (Krzakala--Zdeborová, Chapter 1, (1.22),
(1.23)): for all real `β` and `h`, `log Z_{N+1} - log Z_N` tends to the maximum of
`φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` over `[-1, 1]`. The maximizer need not be
unique, so phase coexistence is included. -/
theorem tendsto_log_sum_exp_curieWeiss_succ_sub (β h : ℝ) :
    Tendsto (fun N : ℕ =>
        Real.log (∑ σ : Fin (N + 1) → ℤˣ,
            Real.exp (β / (2 * (N + 1 : ℕ)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
              h * ∑ i, ((σ i : ℤ) : ℝ))) -
          Real.log (∑ ρ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 +
            h * ∑ i, ((ρ i : ℤ) : ℝ)))) atTop
      (𝓝 (sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1))) := by
  set Φ := sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
    Icc (-1 : ℝ) 1) with hΦ
  -- the integrand of the exact ratio, as a function of `r = N / (N + 1)` and of `S̄`
  set F : ℝ → ℝ → ℝ := fun r t => Real.exp (β * (1 - r) / 2) *
    Real.exp (-(β * r * t ^ 2 / 2)) * (2 * Real.cosh (β * r * t + h)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    fun_prop
  have hunif : TendstoUniformlyOn (fun N : ℕ => F (N / (N + 1))) (F 1) atTop
      (Icc (-1 : ℝ) 1) := by
    rw [tendstoUniformlyOn_iff_restrict]
    have := Continuous.tendstoUniformly (fun (r : ℝ) (t : Icc (-1 : ℝ) 1) => F r t)
      (hFc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))) 1
    exact fun u hu => (tendsto_natCast_div_add_atTop (1 : ℝ)).eventually (this u hu)
  have hlim := tendsto_integral_comp_magnetization (β := β) (h := h) (c := Real.exp Φ)
    (hFc.comp (continuous_const.prodMk continuous_id)).continuousOn hunif fun t ht hmax => by
      have htanh := Real.eq_tanh_of_isMaxOn_sq_add_binEntropy ht hmax
      have hval := Real.sq_add_mul_add_binEntropy_tanh β h t
      rw [← htanh, sub_self] at hval
      have hΦt : Φ = β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) :=
        (hmax.isGreatest_image ht).csSup_eq
      change F 1 t = Real.exp Φ
      rw [hΦt, hval, show Real.log 2 + (Real.log (Real.cosh (β * t + h)) - β * t ^ 2 / 2) +
          β * 0 ^ 2 / 2 = Real.log 2 + Real.log (Real.cosh (β * t + h)) +
          -(β * t ^ 2 / 2) by ring, Real.exp_add, Real.exp_add, Real.exp_log two_pos,
        Real.exp_log (Real.cosh_pos _)]
      simp only [hF, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul, mul_one]
      ring
  have hlog := hlim.log (Real.exp_pos Φ).ne'
  rw [Real.log_exp] at hlog
  refine hlog.congr fun N => ?_
  rw [← Real.log_div (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
    (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne', sum_exp_curieWeiss_succ_div]

/-- **The mean of the new spin tends to the magnetization** (Krzakala--Zdeborová, Chapter 1,
Section 1.4): if `m` is the unique maximizer of `φ` on `[-1, 1]`, then `⟨S₀⟩ → m` in the system of
`N + 1` spins with the coefficient `β / (2 N)`; here `m = tanh (β m + h)` by
`Real.eq_tanh_of_isMaxOn_sq_add_binEntropy`. Uniqueness cannot be dropped: at `h = 0` the mean is
zero for every `N`, also when `β > 1`. -/
theorem tendsto_integral_last_spin_curieWeiss {β h m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) m)
    (huniq : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → t = m) :
    Tendsto (fun N : ℕ => ∫ σ : Fin (N + 1) → ℤˣ, ((σ (Fin.last N) : ℤ) : ℝ)
      ∂(Measure.count.tilted fun σ =>
        β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 m) := by
  have htanh := Real.eq_tanh_of_isMaxOn_sq_add_binEntropy hm hmax
  have hlim : ∀ G : ℝ → ℝ, Continuous G → Tendsto (fun N : ℕ => ∫ ρ : Fin N → ℤˣ,
      G (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h) ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) atTop
      (𝓝 (G (β * m + h))) := fun G hGc =>
    tendsto_integral_comp_magnetization (β := β) (h := h) (G := fun t => G (β * t + h))
      (Gn := fun _ t => G (β * t + h)) (by fun_prop)
      (fun u hu => .of_forall fun _ _ _ => refl_mem_uniformity hu)
      fun t ht hmax => by rw [huniq t ht hmax]
  have h := (hlim _ Real.continuous_sinh).div (hlim _ Real.continuous_cosh) (Real.cosh_pos _).ne'
  rw [← Real.tanh_eq_sinh_div_cosh, ← htanh] at h
  exact h.congr fun N => (integral_last_spin_curieWeiss β _ N).symm

end SpinGlasses

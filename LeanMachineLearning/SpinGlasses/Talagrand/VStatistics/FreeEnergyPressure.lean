/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyEndpoints
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFieldPartition
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment

/-!
# The auxiliary V-statistics pressure against its limit (Talagrand (5.91) and (5.100))

Talagrand, *Spin Glasses* Vol. I, Section 5.5. The repository's `N + 1` is the book's `N`,
`c = 1 / (N + 1)` and `α = M / (N + 1)`.

* `SpinGlasses.abs_pStar_increment_sub_Epress_le`: (5.100) with explicit constant,
  `|(N+1)(p*_{N,M+1} - p*_{N,M}) - E log E_ξ exp γ_{α,q}(θ)| ≤ e² (8 D / (N+1))^{1/2}`
  for `4 e⁴ α D ≤ 1` and every real `q`;
* `SpinGlasses.exists_abs_pStar_increment_sub_le`: (5.100) with an existential constant
  `K / √(N+1)`;
* `SpinGlasses.abs_pStar_sub_Wfun_le_of_increment`: the telescoping of (5.100) into (5.91), for any
  bound on the increments;
* `SpinGlasses.exists_abs_pStar_sub_Wfun_le`: (5.91), `|p*_{N,M} - W(α, q)| ≤ K / √(N+1)` for
  `4 e⁴ α D ≤ 1` and `D ≥ 1`. The rate `K/(N+1)` is in `FreeEnergyPressureSharp.lean`.

The proof of (5.100) compares the interaction of the new constraint with the old Gibbs law to the
selected field `γ_{α,q}` (`abs_integral_integral_log_sub_le`) and bounds the Gibbs first moment of
their difference by the second moment of (5.98). The book's (5.100) and (5.91) have the rate
`K / √N`, which is what is proved.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

/-- **Talagrand (5.100), explicit form.** Adding the `(M+1)`-st constraint changes `(N+1) p*` by
`E log E_ξ exp γ_{α,q}(θ)` up to `e² (8 D / (N+1))^{1/2}`, where `γ_{α,q}` is the selected fixed
point at density `α = M / (N+1)`. The condition `4 e⁴ α D ≤ 1` is that of Lemma 5.4.2; no
restriction on `q`. The proof applies `abs_integral_integral_log_sub_le` to the new constraint's
interaction `c ∑ᵢ u(θᵢ, y)` against `γ_{α,q}(y)`; (5.98) bounds the Gibbs second moment of their
difference. -/
theorem abs_pStar_increment_sub_Epress_le {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * ((M : ℝ) / ((N : ℝ) + 1)) * D ≤ 1) :
    |((N : ℝ) + 1) * (pStar[N, M + 1, u, q] - pStar[N, M, u, q]) -
      Epress[u, (M : ℝ) / ((N : ℝ) + 1), q]| ≤
        Real.exp 2 * √(8 * (1 / ((N : ℝ) + 1) * D)) := by
  let P := Measure.pi fun _ : Fin M => γ
  let c := 1 / ((N : ℝ) + 1)
  let θ (z ξ : Fin M → ℝ) (i : Fin M) := √q * z i + √(1 - q) * ξ i
  have key := mul_sub_pStar_succ_eq_integral_log (N := N) (M := M) (q := q) hu hum hsymm
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hmass : (M : ℝ) / ((N : ℝ) + 1) = c * M := by simp [c, div_eq_mul_inv, mul_comm]
  have hsmall' : 4 * Real.exp 4 * (c * M) * D ≤ 1 := by rwa [← hmass]
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hψm, hψb, -⟩ := fieldFixedPoint_spec hu hum' huc (by positivity) hsmall' q
  have hαD : c * M * D ≤ 1 := by
    have h4 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      linarith
    nlinarith [mul_nonneg (mul_nonneg hc (Nat.cast_nonneg M)) hD]
  dsimp only at key
  rw [key]
  have hE : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => pairFieldEnergy c u (θ p.1 p.2) :=
    (measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun i => by dsimp [θ]; fun_prop)
  have hVb (S : Fin M → ℝ) : pairFieldEnergy c u S ≤ |c| / 2 * (M : ℝ) ^ 2 * D := by
    refine (le_abs_self _).trans ?_
    simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
      abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin M)) S
  have hprob (z : Fin M → ℝ) :
      IsProbabilityMeasure (P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (hE.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun ξ => hVb (θ z ξ))
  have hsum {n : ℕ} (s : Fin n → ℝ) (x : ℝ) : |c * ∑ k, u (s k) x| ≤ c * n * D := by
    simpa using abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun k _ => hu (s k) x
  let T (z' ξ' : ℝ) := √q * z' + √(1 - q) * ξ'
  have hT : Measurable fun p : ℝ × ℝ => T p.1 p.2 := by dsimp [T]; fun_prop
  have hF : Measurable fun p : (((Fin M → ℝ) × (Fin M → ℝ)) × ℝ) × ℝ =>
      c * ∑ i, u (θ p.1.1.1 p.1.1.2 i) (T p.1.2 p.2) := by
    refine (Finset.measurable_sum univ fun i _ => ?_).const_mul c
    refine hum.comp (Measurable.prodMk ?_ ?_)
    · fun_prop
    · fun_prop
  have hG : Measurable fun p : ℝ × ℝ => fieldFixedPoint u (c * M) q (T p.1 p.2) := hψm.comp hT
  have hFb (z a : Fin M → ℝ) (z' ξ' : ℝ) : |c * ∑ i, u (θ z a i) (T z' ξ')| ≤ 1 :=
    (hsum (θ z a) (T z' ξ')).trans hαD
  have hS (z' ξ' : ℝ) : ∫ z, ∫ a, |c * ∑ i, u (θ z a i) (T z' ξ') -
      fieldFixedPoint u (c * M) q (T z' ξ')| ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P ≤
        √(8 * (c * D)) := by
    have h98 := integral_integral_sq_empiricalField_sub_fieldFixedPoint_le hum hu huc hsymm q
      hsmall (T z' ξ')
    dsimp only at h98
    refine (integral_integral_tilted_abs_le_sqrt (μ := P)
      (E := fun z ξ => pairFieldEnergy c u (θ z ξ)) hE (P := P)
      (G := fun z a => c * ∑ i, u (θ z a i) (T z' ξ') - fieldFixedPoint u (c * M) q (T z' ξ'))
      ?_ (C := 2) fun z a => ?_).trans
      (Real.sqrt_le_sqrt h98)
    · refine ((Finset.measurable_sum univ fun i _ => ?_).const_mul c).sub_const _
      exact hum.comp (Measurable.prodMk (by fun_prop) measurable_const)
    · exact (abs_sub _ _).trans ((add_le_add ((hsum _ _).trans hαD) (hψb _)).trans_eq (by norm_num))
  have hmain := abs_integral_integral_log_sub_le (μ := P)
    (E := fun z ξ => pairFieldEnergy c u (θ z ξ)) hE hprob (P := P) (ρ := γ) (ν := γ)
    (F := fun z a z' ξ' => c * ∑ i, u (θ z a i) (T z' ξ'))
    (G := fun z' ξ' => fieldFixedPoint u (c * M) q (T z' ξ')) (B := 1) (S := √(8 * (c * D)))
    hF hG hFb (fun z' ξ' => hψb _) hS
  rw [hmass]
  simpa only [mul_one] using hmain

/-- **Talagrand (5.100).** There is a universal `c₀` such that for a bounded symmetric
measurable two-body potential `u`, continuous in its second argument, there is `Kc` with
`|(N+1)(p*_{N,M+1} - p*_{N,M}) - E log E_ξ exp γ_{α,q}(θ)| ≤ Kc / √(N+1)` whenever
`α = M/(N+1)` and `c₀ α D ≤ 1`, for all real `q`. The rate `K/√N` is the printed one. -/
theorem exists_abs_pStar_increment_sub_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u : ℝ → ℝ → ℝ} {D : ℝ}, Measurable (Function.uncurry u) →
      (∀ x y, |u x y| ≤ D) → (∀ x, Continuous (u x)) → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α : ℝ}, α = M / ((N : ℝ) + 1) → c₀ * (α * D) ≤ 1 →
        ∀ q : ℝ, |((N : ℝ) + 1) * (pStar[N, M + 1, u, q] - pStar[N, M, u, q]) -
          Epress[u, α, q]| ≤ Kc / √((N : ℝ) + 1) := by
  refine ⟨4 * Real.exp 4, by positivity, fun {u D} hum hu huc hsymm => ?_⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  refine ⟨Real.exp 2 * √(8 * D), by positivity, fun {N M α} hα hc q => ?_⟩
  subst hα
  refine (abs_pStar_increment_sub_Epress_le hum hu huc hsymm q
    (by rwa [mul_assoc])).trans_eq ?_
  rw [show 8 * (1 / ((N : ℝ) + 1) * D) = 8 * D / ((N : ℝ) + 1) by ring,
    Real.sqrt_div (by positivity), mul_div_assoc]

/-- **Telescoping (5.91) from (5.100).** If `4 e⁴ α D ≤ 1` with `α = M/(N+1)` and every increment
`(N+1)(p*_{N,m+1} - p*_{N,m})`, `m < M`, is within `R` of `E log E_ξ exp γ_{m/(N+1), q}(θ)`, then
`|p*_{N,M} - W(α, q)| ≤ M (R/(N+1) + 2 D/(N+1)²)`. The proof telescopes `p*_{N,m+1} - p*_{N,m}` from
`p*_{N,0} = 0` against the left-endpoint increments of `W` from `W(0, q) = 0`
(`abs_sub_Wfun_sub_mul_le`). -/
theorem abs_pStar_sub_Wfun_le_of_increment {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (huc : ∀ x, Continuous (u x)) (hAD : 4 * Real.exp 4 * ((M : ℝ) / ((N : ℝ) + 1)) * D ≤ 1)
    (q : ℝ) {R : ℝ} (hinc : ∀ m < M, |((N : ℝ) + 1) * (pStar[N, m + 1, u, q] - pStar[N, m, u, q]) -
      Epress[u, (m : ℝ) / ((N : ℝ) + 1), q]| ≤ R) :
    |pStar[N, M, u, q] - Wfun[u, (M : ℝ) / ((N : ℝ) + 1), q]| ≤
      M * (1 / ((N : ℝ) + 1) * R + 2 * D * (1 / ((N : ℝ) + 1)) ^ 2) := by
  let c := 1 / ((N : ℝ) + 1)
  obtain ⟨Pm, hP⟩ : ∃ Pm : ℕ → ℝ, ∀ m, Pm m = pStar[N, m, u, q] := ⟨_, fun _ => rfl⟩
  obtain ⟨Wm, hW⟩ : ∃ Wm : ℕ → ℝ, ∀ m, Wm m = Wfun[u, (m : ℝ) / ((N : ℝ) + 1), q] :=
    ⟨_, fun _ => rfl⟩
  have hP0 : Pm 0 = 0 := by rw [hP]; exact pStar_zero N u q
  have hW0 : Wm 0 = 0 := by rw [hW]; simp
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hterm : ∀ m ∈ Finset.range M, |(Pm (m + 1) - Wm (m + 1)) - (Pm m - Wm m)| ≤
      c * R + 2 * D * c ^ 2 := by
    intro m hm
    have hm1 : m + 1 ≤ M := Finset.mem_range.1 hm
    have hWs := abs_sub_Wfun_sub_mul_le hu hum' huc hAD (α := (m : ℝ) / ((N : ℝ) + 1))
      (β := ((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) (by positivity)
      (by gcongr; exact_mod_cast Nat.le_succ m) (by gcongr) q
    have hstep : ((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) - (m : ℝ) / ((N : ℝ) + 1) = c := by
      push_cast; dsimp only [c]; ring
    rw [hstep] at hWs
    have hcN : c * ((N : ℝ) + 1) = 1 := by dsimp only [c]; field_simp
    obtain ⟨dP, hdP⟩ : ∃ d, d = pStar[N, m + 1, u, q] - pStar[N, m, u, q] := ⟨_, rfl⟩
    obtain ⟨dW, hdW⟩ : ∃ d, d = Wfun[u, ((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1), q] -
      Wfun[u, (m : ℝ) / ((N : ℝ) + 1), q] := ⟨_, rfl⟩
    obtain ⟨Ev, hEv⟩ : ∃ e, e = Epress[u, (m : ℝ) / ((N : ℝ) + 1), q] := ⟨_, rfl⟩
    have hinc' := hinc m (Nat.lt_of_succ_le hm1)
    rw [← hdP, ← hEv] at hinc'
    have hWs' : |dW - c * Ev| ≤ 2 * D * c ^ 2 := by
      rw [hdW, hEv]
      exact hWs
    have hPs : |dP - c * Ev| ≤ c * R := by
      have : dP - c * Ev = c * (((N : ℝ) + 1) * dP - Ev) := by
        linear_combination (-dP) * hcN
      rw [this, abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left hinc' hc0
    have e : Pm (m + 1) - Wm (m + 1) - (Pm m - Wm m) = (dP - c * Ev) - (dW - c * Ev) := by
      rw [hP, hP, hW, hW, hdP, hdW]
      ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add hPs hWs')
  have hPW : pStar[N, M, u, q] - Wfun[u, (M : ℝ) / ((N : ℝ) + 1), q] = Pm M - Wm M := by
    rw [hP, hW]
  calc |pStar[N, M, u, q] - Wfun[u, (M : ℝ) / ((N : ℝ) + 1), q]|
      = |∑ i ∈ Finset.range M, ((Pm (i + 1) - Wm (i + 1)) - (Pm i - Wm i))| := by
        rw [hPW, Finset.sum_range_sub (fun m => Pm m - Wm m) M]
        simp [hP0, hW0]
    _ ≤ ∑ i ∈ Finset.range M, |(Pm (i + 1) - Wm (i + 1)) - (Pm i - Wm i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range M, (c * R + 2 * D * c ^ 2) := Finset.sum_le_sum hterm
    _ = M * (c * R + 2 * D * c ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Talagrand (5.91).** There is a universal `c₀` such that for a bounded symmetric measurable
two-body potential `u`, continuous in its second argument, there is `Kc` with
`|p*_{N,M} - W(α, q)| ≤ Kc / √(N+1)` whenever `α = M/(N+1)` and `c₀ α D ≤ 1`, for all real
`q`, under the book's standing hypothesis `D ≥ 1` (which with `c₀ α D ≤ 1` gives `α ≤ 1`, in
particular `M ≤ 2 (N+1)`). The proof telescopes (5.100) (`abs_pStar_sub_Wfun_le_of_increment`):
each step costs `e² (8 D)^{1/2} (N+1)^{-3/2} + 2 D (N+1)^{-2}`, and there are `M ≤ 2 (N+1)`
steps. -/
theorem exists_abs_pStar_sub_Wfun_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u : ℝ → ℝ → ℝ} {D : ℝ}, Measurable (Function.uncurry u) →
      (∀ x y, |u x y| ≤ D) → (∀ x, Continuous (u x)) → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ}, c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ q : ℝ,
        |pStar[N, M, u, q] - Wfun[u, (M : ℝ) / ((N : ℝ) + 1), q]| ≤ Kc / √((N : ℝ) + 1) := by
  refine ⟨4 * Real.exp 4, by positivity, fun {u D} hum hu huc hsymm hD1 => ?_⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  refine ⟨2 * Real.exp 2 * √(8 * D) + 4 * D, by positivity, fun {N M} hc q => ?_⟩
  have hℓ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq : (1 : ℝ) ≤ √((N : ℝ) + 1) :=
    Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hsq0 : (0 : ℝ) < √((N : ℝ) + 1) := by linarith
  let c := 1 / ((N : ℝ) + 1)
  let R := Real.exp 2 * √(8 * D) / √((N : ℝ) + 1)
  have hAD : 4 * Real.exp 4 * ((M : ℝ) / ((N : ℝ) + 1)) * D ≤ 1 := by
    rw [mul_assoc]
    exact hc
  have hRe : Real.exp 2 * √(8 * (1 / ((N : ℝ) + 1) * D)) = R := by
    dsimp only [R]
    rw [show 8 * (1 / ((N : ℝ) + 1) * D) = 8 * D / ((N : ℝ) + 1) by ring,
      Real.sqrt_div (by positivity), mul_div_assoc]
  have hf := abs_pStar_sub_Wfun_le_of_increment hum hu huc hAD q (R := R) fun m hm => by
    rw [← hRe]
    exact abs_pStar_increment_sub_Epress_le (N := N) (M := m) hum hu huc hsymm q
      (le_trans (by gcongr) hAD)
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hMc : (M : ℝ) * c ≤ 2 := by
    have : (M : ℝ) * c = (M : ℝ) / ((N : ℝ) + 1) := by simp [c, div_eq_mul_inv]
    rw [this]
    exact le_two_of_mul_mul_le_one two_le_four_mul_exp_four (by positivity) hD1 hc
  have hcle : c ≤ 1 / √((N : ℝ) + 1) := by
    dsimp only [c]
    rw [one_div_le_one_div hℓ hsq0]
    nlinarith [Real.mul_self_sqrt hℓ.le]
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hfin : (M : ℝ) * (c * R + 2 * D * c ^ 2) ≤ 2 * R + 4 * (D * c) := by
    have h1 : (M : ℝ) * (c * R + 2 * D * c ^ 2) =
        ((M : ℝ) * c) * R + 2 * ((M : ℝ) * c) * (D * c) := by
      ring
    rw [h1]
    nlinarith [mul_nonneg hD hc0, mul_le_mul_of_nonneg_right hMc hR0,
      mul_le_mul_of_nonneg_right hMc (mul_nonneg hD hc0)]
  have hDc : D * c ≤ D / √((N : ℝ) + 1) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hcle hD
  refine hf.trans (hfin.trans ?_)
  dsimp only [R]
  rw [add_div, show 2 * Real.exp 2 * √(8 * D) / √((N : ℝ) + 1) =
    2 * (Real.exp 2 * √(8 * D) / √((N : ℝ) + 1)) by ring, show 4 * D / √((N : ℝ) + 1) =
    4 * (D / √((N : ℝ) + 1)) by ring]
  have := mul_le_mul_of_nonneg_left hDc (by norm_num : (0 : ℝ) ≤ 4)
  linarith

end SpinGlasses

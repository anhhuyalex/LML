/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Binomial
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.EmpiricalVarianceHighMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.LogPartitionPowerMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapHighMoments

/-!
# The derivative of the centered moments of the free energy along `s`

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, proof of Theorem
2.5.3, Eqs. (2.107)--(2.109).

For `N + 1` spins and `M` constraints with load `α = M / (N + 1)`, let
$$A(s, \omega) = \frac{1}{N + 1}\,\log \int_{\Sigma_{N+1} \times \mathbb{R}^M}
  \exp\bigl(E_s(s, \omega, x)\bigr)\,\mathrm{d}\mu_s(x),$$
$$\mathrm{RS}(s) = \mathrm{perceptronRSFunctional}(u, \alpha, r, q) +
  \frac{1 - s}{2}\,r(1 - q), \qquad V(s, \omega) = A(s, \omega) - \mathrm{RS}(s).$$

## Main declarations

* `SpinGlasses.hasDerivAt_interpolating_centered_moment_pow`: Eqs. (2.107)--(2.108), differentiating
  `s' ↦ 𝔼[(A(s', ω) - RS(s'))^k]` on `s ∈ (0, 1)` into `VII + VIII + IX` under free `(q, r)`
  (`q ∈ [0, 1]`, `r ≥ 0`, `SmartPathPotential₂`).
* `SpinGlasses.abs_interpolating_overlap_product_mul_pow_sub_one_le` and
  `SpinGlasses.abs_interpolating_overlap_product_mul_pow_sub_two_le`:
  Eq. (2.109), bounding `|VII|` and `|VIII|` uniformly in `s ∈ [0, 1]` via Hölder and
  Theorems 2.5.1--2.5.2.

The integration by parts is the case of a power of `integral_interpEnergyDeriv_mul_comp_log_ibp`
(`FieldInterpolation/InterpolatingPressureOfField.lean`); its parts for one constraint and for the
external field are stated in `ConstraintFieldPowerIBP.lean` and `ExternalFieldPowerIBP.lean`. The
moments of the free energy are in `LogPartitionPowerMoments.lean`.

The differential inequality Eq. (2.110) and the a priori Grönwall bound
`integral_interpolating_centered_abs_pow_le` are in
`FreeEnergyGronwall.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### The regrouped derivative, Eqs. (2.107) and (2.108) -/

/-- The integral of `K (c X - Y)`, split into its two terms. -/
private lemma integral_mul_const_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K X Y : Ω → ℝ} (c : ℝ) (hX : Integrable (fun ω => K ω * X ω) P)
    (hY : Integrable (fun ω => K ω * Y ω) P) :
    ∫ ω, K ω * (c * X ω - Y ω) ∂P = c * ∫ ω, K ω * X ω ∂P - ∫ ω, K ω * Y ω ∂P := by
  rw [← integral_const_mul, ← integral_sub (hX.const_mul c) hY]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- The coefficients of Eqs. (2.107) and (2.108), from the integration by parts with the power
`g(t) = ((N + 1)⁻¹ t - a)^m`. -/
private lemma regroup_pow_coefficients {N m : ℕ} {q r I K₀ K₁ G₀ G₁ : ℝ}
    (h : ((N : ℝ) + 1)⁻¹ * I = 2⁻¹ * (m * ((N : ℝ) + 1)⁻¹ * K₁ - K₀) -
      2⁻¹ * (r * q) * (m * ((N : ℝ) + 1)⁻¹ * G₁) - 2⁻¹ * (r * (1 - q)) * G₀) :
    ((m + 1 : ℕ) : ℝ) * ((N : ℝ) + 1)⁻¹ * I = -(((m + 1 : ℕ) : ℝ) / 2) * K₀ +
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / (2 * ((N : ℝ) + 1)) * K₁ -
      ((m + 1 : ℕ) : ℝ) * r * (1 - q) / 2 * G₀ -
      r * q / (2 * ((N : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * G₁ := by
  rw [mul_assoc, h]
  push_cast
  field_simp
  ring

/-- The derivative of the `m`-th moment about a fixed center `a`, after integration by parts: the
case `g(t) = ((N + 1)⁻¹ t - a)^(m-1)` of `integral_interpEnergyDeriv_mul_comp_log_ibp`. -/
private theorem hasDerivAt_interpolating_fixed_center_pow_regrouped
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (a : ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ j : Fin M, u (S_fn s' ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    let A (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s)
    HasDerivAt (fun s' => ∫ ω, (A s' ω - a) ^ m ∂P)
      (-((m : ℝ) / 2) * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          (A s ω - a) ^ (m - 1) ∂P +
        ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N : ℝ) + 1))) * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          (A s ω - a) ^ (m - 2) ∂P -
        ((m : ℝ) * r * (1 - q) / 2) * ∫ ω, (A s ω - a) ^ (m - 1) ∂P -
        (r * q / (2 * ((N : ℝ) + 1)) * (m : ℝ) * ((m : ℝ) - 1)) *
          ∫ ω, (A s ω - a) ^ (m - 2) ∂P) s := by
  intro P_g P_z P_z' P μ_s S_fn E_s A
  have hd_raw := hasDerivAt_interpolating_fixed_center_pow_raw (N := N) (M := M)
    hu.differentiable hu.abs_le hu.abs_deriv_le q r a hs m
  rcases m with _ | m
  · refine hd_raw.congr_deriv ?_
    simp
  refine hd_raw.congr_deriv ?_
  have hd := hasDerivAt_inv_mul_sub_pow ((N : ℝ) + 1) a m
  have hint {X : InterpDisorder N M → ℝ} (hX : MemLp X 2 (interpDisorderLaw N M)) (p : ℕ) :=
    integrable_mul_interp_log_partition_pow hu.measurable hu.abs_le q r a hs.1.le hX p
  have hpow (p : ℕ) := hint (memLp_const 1) p
  have h := integral_interpEnergyDeriv_mul_comp_log_ibp (N := N) (hu.toField (M := M)) hq hr0 hs
    (g := fun t => (((N : ℝ) + 1)⁻¹ * t - a) ^ m) (fun t => (hd t).differentiableAt)
    (fun j i => hint (memLp_interpQuenchedCoord N M j i 2) m)
    (fun i => hint ((memLp_coord_pi_gaussianReal i 2).comp_snd _) m)
    (by simpa only [one_mul] using hpow m)
    (by simpa only [(hd _).deriv] using
      hint (memLp_const ((m : ℝ) * ((N : ℝ) + 1)⁻¹)) (m - 1))
  have hK (p : ℕ) := integrable_integral_interp_regrouped_pair_mul (N := N) (hu.toField (M := M))
    q r s (hpow p)
  have he (ω : InterpDisorder N M) (x : InterpState N M) :
      interpEnergyDeriv N M (fun k S => deriv u (S k)) q r s ω x =
        (∑ k, interpFieldDeriv N M q s ω x k * deriv u (interpField N M q s ω x k)) -
          (2 * √(1 - s))⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r :=
    congrArg (· - _) (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  simp only [one_mul] at hK
  simp only [(hd _).deriv] at h
  rw [integral_mul_const_mul_sub _ (hK (m - 1)) (hK m)] at h
  simp only [he, interpFieldDeriv_def, integral_const_mul, div_eq_inv_mul, mul_one] at h
  simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega, one_div]
  exact regroup_pow_coefficients h

/-- **Talagrand Section 2.5, Eqs. (2.107)--(2.108): centered-moment ODE along `s`.**
Let `A(s', ω) = (N + 1)⁻¹ log ∫ exp(E_s(s', ω, x)) dμ_s` and
`RS(s') = perceptronRSFunctional u (M / (N + 1)) r q + ((1 - s') / 2) * r * (1 - q)`, with
`V(s', ω) = A(s', ω) - RS(s')`. Under `SmartPathPotential₂`, `q ∈ [0, 1]`, and `r ≥ 0` (with no
fixed-point or small-load hypotheses), for every `s ∈ (0, 1)` and `k : ℕ`,
`d/ds 𝔼[V(s)^k] = VII + VIII + IX`, where
- `VII = -(k / 2) 𝔼[⟨(R_{1,2} - q)((N + 1)⁻¹ ∑_j u'(S^1_{j,s}) u'(S^2_{j,s}) - r)⟩_s V(s)^{k-1}]`,
- `VIII = (k(k - 1) / (2(N + 1)))` times
  `𝔼[⟨(R_{1,2} - q)((N + 1)⁻¹ ∑_j u'(S^1_{j,s}) u'(S^2_{j,s}) - r)⟩_s V(s)^{k-2}]`,
- `IX = -(r q / (2(N + 1))) k(k - 1) 𝔼[V(s)^{k-2}]`. -/
theorem hasDerivAt_interpolating_centered_moment_pow
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ j : Fin M, u (S_fn s' ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    let A (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s)
    let RS (s' : ℝ) : ℝ :=
      perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s') / 2) * r * (1 - q)
    let V (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      A s' ω - RS s'
    HasDerivAt (fun s' => ∫ ω, V s' ω ^ k ∂P)
      ((-(k : ℝ) / 2 * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          V s ω ^ (k - 1) ∂P) +
        ((k : ℝ) * ((k : ℝ) - 1) / (2 * ((N : ℝ) + 1)) * ∫ ω,
          (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
              ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
          V s ω ^ (k - 2) ∂P) +
        (-(r * q / (2 * ((N : ℝ) + 1))) * (k : ℝ) * ((k : ℝ) - 1) *
          ∫ ω, V s ω ^ (k - 2) ∂P)) s := by
  intro P_g P_z P_z' P μ_s S_fn E_s A RS V
  let a0 := RS s
  let φ (m : ℕ) (s' : ℝ) : ℝ := ∫ ω, (A s' ω - a0) ^ m ∂P
  let z (s' : ℝ) : ℝ := a0 - RS s'
  let D_m (m : ℕ) : ℝ :=
    -((m : ℝ) / 2) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
              deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
        (A s ω - a0) ^ (m - 1) ∂P +
      ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N : ℝ) + 1))) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
              deriv u (S_fn s ω (σ 0) j) * deriv u (S_fn s ω (σ 1) j)) - r)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s s ω))) *
        (A s ω - a0) ^ (m - 2) ∂P -
      ((m : ℝ) * r * (1 - q) / 2) * ∫ ω, (A s ω - a0) ^ (m - 1) ∂P -
      (r * q / (2 * ((N : ℝ) + 1)) * (m : ℝ) * ((m : ℝ) - 1)) *
        ∫ ω, (A s ω - a0) ^ (m - 2) ∂P
  have hD (m : ℕ) : HasDerivAt (φ m) (D_m m) s :=
    hasDerivAt_interpolating_fixed_center_pow_regrouped (N := N) (M := M) hu hq hr0 a0 hs m
  have hz' : HasDerivAt z (r * (1 - q) / 2) s := by
    have hRS : HasDerivAt RS (-(r * (1 - q) / 2)) s := by
      have h1 : HasDerivAt (fun s' : ℝ => 1 - s') (-1) s := (hasDerivAt_id s).const_sub 1
      exact ((((h1.div_const 2).mul_const r).mul_const (1 - q)).const_add _).congr_deriv (by ring)
    exact (hRS.const_sub a0).congr_deriv (by ring)
  have hzs : z s = 0 := sub_self _
  have hint {s' : ℝ} (hs'0 : 0 ≤ s') (m : ℕ) : Integrable (fun ω => (A s' ω - a0) ^ m) P :=
    MemLp.integrable_pow (m := m)
      (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu.measurable hu.abs_le (D₁ := D₁)
        q r a0 1 hs'0 ((m : ℕ) : ℝ≥0)).2.2
  have hsum_eq :
      (fun s' => ∫ ω, V s' ω ^ k ∂P) =ᶠ[𝓝 s]
      (fun s' => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (z s' ^ i * φ (k - i) s')) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    have e (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
        V s' ω ^ k =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (z s' ^ i * (A s' ω - a0) ^ (k - i)) := by
      have hV : V s' ω = z s' + (A s' ω - a0) := by dsimp only [V, z]; ring
      rw [hV, add_pow]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ =>
      ((hint hs'.1.le (k - i)).const_mul (z s' ^ i)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
  have hder : HasDerivAt
      (fun s' => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (z s' ^ i * φ (k - i) s'))
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (((i : ℝ) * z s ^ (i - 1) * (r * (1 - q) / 2)) * φ (k - i) s + z s ^ i * D_m (k - i))) s :=
    HasDerivAt.fun_sum fun i _ => ((hz'.pow i).mul (hD (k - i))).const_mul _
  refine (hder.congr_of_eventuallyEq hsum_eq).congr_deriv ?_
  simp only [hzs]
  rw [Finset.sum_choose_mul_deriv_pow_zero k (r * (1 - q) / 2) (fun m => φ m s) D_m]
  dsimp only [D_m, φ, a0, V]
  ring

/-! ### Bounds of the two overlap terms, Eq. (2.109) -/

private lemma rpow_inv_two_mul_product_le
    {I_ov I_emp α L_emp L : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hL : 0 < L) (hL_emp : 0 ≤ L_emp) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hI_ov0 : 0 ≤ I_ov) (hI_emp0 : 0 ≤ I_emp)
    (h_ov : I_ov ≤ (64 * (k : ℝ) / L) ^ k)
    (h_emp : I_emp ≤ (α * (k : ℝ) * L_emp / L) ^ k) :
    I_ov ^ (1 / (2 * (k : ℝ))) * I_emp ^ (1 / (2 * (k : ℝ))) ≤
      Real.sqrt (64 * (k : ℝ) * ((k : ℝ) * L_emp)) / L := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : I_ov ^ (1 / (2 * (k : ℝ))) ≤ Real.sqrt (64 * (k : ℝ) / L) := by
    have hb0 : 0 ≤ 64 * (k : ℝ) / L := by positivity
    calc I_ov ^ (1 / (2 * (k : ℝ)))
        ≤ ((64 * (k : ℝ) / L) ^ k) ^ (1 / (2 * (k : ℝ))) :=
          Real.rpow_le_rpow hI_ov0 h_ov (by positivity)
      _ = (64 * (k : ℝ) / L) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hb0]
          congr 1; field_simp
      _ = Real.sqrt (64 * (k : ℝ) / L) := (Real.sqrt_eq_rpow _).symm
  have h2 : I_emp ^ (1 / (2 * (k : ℝ))) ≤ Real.sqrt ((k : ℝ) * L_emp / L) := by
    have hα_le : α * (k : ℝ) * L_emp / L ≤ (k : ℝ) * L_emp / L := by
      refine div_le_div_of_nonneg_right ?_ hL.le
      calc α * (k : ℝ) * L_emp ≤ 1 * (k : ℝ) * L_emp :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα1 hk_pos.le) hL_emp
        _ = (k : ℝ) * L_emp := by ring
    have hb0 : 0 ≤ (k : ℝ) * L_emp / L := by positivity
    calc I_emp ^ (1 / (2 * (k : ℝ)))
        ≤ (((k : ℝ) * L_emp / L) ^ k) ^ (1 / (2 * (k : ℝ))) :=
          Real.rpow_le_rpow hI_emp0
            (h_emp.trans (pow_le_pow_left₀ (by positivity) hα_le k)) (by positivity)
      _ = ((k : ℝ) * L_emp / L) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hb0]
          congr 1; field_simp
      _ = Real.sqrt ((k : ℝ) * L_emp / L) := (Real.sqrt_eq_rpow _).symm
  calc I_ov ^ (1 / (2 * (k : ℝ))) * I_emp ^ (1 / (2 * (k : ℝ)))
      ≤ Real.sqrt (64 * (k : ℝ) / L) * Real.sqrt ((k : ℝ) * L_emp / L) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hI_emp0 _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((64 * (k : ℝ) * ((k : ℝ) * L_emp)) / L ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ = Real.sqrt (64 * (k : ℝ) * ((k : ℝ) * L_emp)) / L := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hL.le]

private lemma measurable_and_integrable_interp_pair_pow_moments
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r s : ℝ) (k : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ j : Fin M, u (S_fn ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A_obs (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q
    let B_obs (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
        deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r
    (Measurable A_obs) ∧
    (∀ ω, Measurable (B_obs ω)) ∧
    (Measurable fun ω =>
      ∫ σ, A_obs σ * B_obs ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) ∧
    Integrable (fun ω =>
      ∫ σ, A_obs σ ^ (2 * k) ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P ∧
    Integrable (fun ω =>
      ∫ σ, B_obs ω σ ^ (2 * k) ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P := by
  intro P_g P_z P_z' P μ_s S_fn E_s A_obs B_obs
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
  have hAm : Measurable A_obs := by
    refine ((Finset.measurable_sum _ fun i _ => ?_).const_mul _).sub_const q
    exact (measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_pi_apply 0)))).mul
      (measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_pi_apply 1))))
  have hBm_joint : Measurable fun p :
      (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => B_obs p.1 p.2 := by
    refine ((Finset.measurable_sum _ fun j _ => ?_).const_mul _).sub_const r
    exact ((measurable_deriv u).comp
      (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 0)).mul
      ((measurable_deriv u).comp
        (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 1))
  have hBm_slice (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      Measurable (B_obs ω) := Measurable.of_uncurry_left hBm_joint
  let G_AB (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ := A_obs σ * B_obs ω σ
  have hQ_m : Measurable fun ω =>
      ∫ σ, G_AB ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) :=
    measurable_integral_pi_tilted (μ := μ_s) (E := E_s) (G := G_AB) hEm_joint
      ((hAm.comp measurable_snd).mul hBm_joint)
  let G_A2k (_ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ := A_obs σ ^ (2 * k)
  have hA2k_int : Integrable (fun ω =>
      ∫ σ, G_A2k ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P :=
    integrable_integral_pi_tilted (μ := μ_s) hEm_joint (G := G_A2k)
      ((hAm.comp measurable_snd).pow_const (2 * k)) (M := 2 ^ (2 * k))
      (fun _ σ => by
        dsimp only [G_A2k]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_spin_overlap_sub_le_two hq (σ 0).1 (σ 1).1) _)
  let G_B2k (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ := B_obs ω σ ^ (2 * k)
  let MB : ℝ := ((M : ℝ) / ((N : ℝ) + 1)) * |D₁| ^ 2 + |r|
  have hB2k_int : Integrable (fun ω =>
      ∫ σ, G_B2k ω σ ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) P :=
    integrable_integral_pi_tilted (μ := μ_s) hEm_joint (G := G_B2k)
      (hBm_joint.pow_const (2 * k)) (M := MB ^ (2 * k))
      (fun ω σ => by
        dsimp only [G_B2k]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_empVar_obs_le (N := N) hu.abs_deriv_le r (S_fn ω (σ 0)) (S_fn ω (σ 1))) _)
  exact ⟨hAm, hBm_slice, hQ_m, hA2k_int, hB2k_int⟩

/-- The common weighted overlap product in the moment ODE. The weight can be any lower
power of the centered free energy. -/
private theorem abs_integral_interpolating_overlap_product_mul_pow_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ {m : ℕ}, m < k →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
          ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
        let RS : ℝ :=
          perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s) / 2) * r * (1 - q)
        |∫ ω,
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
                ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                  deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - RS) ^ m ∂P| ≤
          C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ ((m : ℝ) / (k : ℝ)) := by
  obtain ⟨K_ov, hKov0, h_ov⟩ := integral_interpolating_overlap_pow_le D
  obtain ⟨K_emp, L_emp, hKemp0, hLemp0, h_emp⟩ := integral_interpolating_empirical_variance_pow_le D
  let K : ℝ := max (max K_ov K_emp) 1
  refine ⟨K, le_max_right _ _, ?_⟩
  intro k
  let C : ℝ := Real.sqrt (64 * (k : ℝ) * ((k : ℝ) * L_emp))
  refine ⟨C, by positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr m hm P_g P_z P_z' P μ_s S_fn E_s A RS
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P, P_g, P_z, P_z']; infer_instance
  let α : ℝ := (M : ℝ) / ((N : ℝ) + 1)
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    have h1 : α * 1 ≤ α * K := mul_le_mul_of_nonneg_left (le_max_right _ 1) hα0
    linarith [hα]
  have hα_ov : α * K_ov ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hα0).trans hα
  have hα_emp : α * K_emp ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hα0).trans hα
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hprob_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) := by
    have := isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable
      (fun x => hu.le x) s q r ω
    infer_instance
  obtain ⟨hAm_obs, hBm_obs, hQ_m, hA2k_P, hB2k_P⟩ :=
    measurable_and_integrable_interp_pair_pow_moments (N := N) (M := M) hu hq_mem r s k
  obtain ⟨hm_log, -⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
    hu.measurable hu.abs_le q r hs.1
  have hVm : Measurable fun ω => A ω - RS := (hm_log.const_mul _).sub_const RS
  have hVk_int : Integrable (fun ω => |A ω - RS| ^ k) P := by
    simpa only [Real.norm_eq_abs] using MemLp.integrable_norm_pow' (p := k)
      (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu.measurable hu.abs_le (D₁ := D)
        q r RS 1 hs.1 ((k : ℕ) : ℝ≥0)).2.2
  let MA : ℝ := 2
  let MB : ℝ := α * |D| ^ 2 + |r|
  have hQ_bd (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      |∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
            deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))| ≤ MA * MB :=
    abs_integral_le_of_forall_abs_le _ fun σ =>
      abs_mul_le_mul_of_abs_le (abs_spin_overlap_sub_le_two hq_mem (σ 0).1 (σ 1).1)
        (abs_empVar_obs_le (N := N) hu.abs_deriv_le r (S_fn ω (σ 0)) (S_fn ω (σ 1)))
  have hstep2 := abs_integral_mul_pow_le_rpow_inv_mul_rpow_div hQ_m.aestronglyMeasurable
    hVm.aestronglyMeasurable hm
    (Integrable.of_bound (hQ_m.aestronglyMeasurable.norm.pow k) ((MA * MB) ^ k)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hQ_bd ω) k)) hVk_int
  have hstep1 := rpow_inv_integral_abs_integral_mul_pow_le (P := P)
    (ν := fun ω => Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))
    (A := fun _ σ => (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q)
    (B := fun ω σ => (((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
      deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r) hk_pos
    (fun _ => MemLp.of_bound hAm_obs.aestronglyMeasurable _ (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]; exact abs_spin_overlap_sub_le_two hq_mem (σ 0).1 (σ 1).1))
    (fun ω => MemLp.of_bound (hBm_obs ω).aestronglyMeasurable _ (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact abs_empVar_obs_le (N := N) hu.abs_deriv_le_abs r (S_fn ω (σ 0)) (S_fn ω (σ 1))))
    hQ_m.aestronglyMeasurable hA2k_P hB2k_P
  have h_ov_k := h_ov N M hs hd hb hα_ov hq hr k
  have h_emp_k := h_emp N M hs hd hb hα_emp hq hr k
  dsimp only at h_ov_k h_emp_k
  have hprod := rpow_inv_two_mul_product_le hk_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    hLemp0 hα0 hα1
    (integral_nonneg fun _ => integral_nonneg fun _ => Even.pow_nonneg ⟨k, by ring⟩ _)
    (integral_nonneg fun _ => integral_nonneg fun _ => Even.pow_nonneg ⟨k, by ring⟩ _)
    h_ov_k h_emp_k
  exact hstep2.trans (mul_le_mul_of_nonneg_right (hstep1.trans hprod)
    (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))

/-- **Talagrand Section 2.5, Eq. (2.109), first inequality (`|VII|` bound):**
Given `D`, choose `K ≥ 1` before the order `k` and the bound constant `C`. Under (2.7),
`α K ≤ 1`, `(q, r)` solving (2.68), and `s ∈ [0, 1]`,
`|VII| ≤ (C / (N + 1)) * (𝔼|V(s)|^k)^{((k - 1 : ℕ) : ℝ) / k}`. -/
theorem abs_interpolating_overlap_product_mul_pow_sub_one_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
          ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
        let RS : ℝ :=
          perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s) / 2) * r * (1 - q)
        |-(k : ℝ) / 2 * ∫ ω,
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
                ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                  deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - RS) ^ (k - 1) ∂P| ≤
          C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
  obtain ⟨K, hK, h⟩ := abs_integral_interpolating_overlap_product_mul_pow_le D
  refine ⟨K, hK, ?_⟩
  intro k
  obtain ⟨C, hC, hbound⟩ := h k
  let C' : ℝ := ((k : ℝ) / 2) * C
  refine ⟨C', by dsimp only [C']; positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr P_g P_z P_z' P μ_s S_fn E_s A RS
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [C']
  have hbnd := hbound N M hs hd hb hα hq hr (m := k - 1) (by omega)
  dsimp only at hbnd
  rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos zero_lt_two]
  calc ((k : ℝ) / 2) * _ ≤ ((k : ℝ) / 2) *
      (C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 1 : ℕ) : ℝ) / k)) :=
        mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = _ := by dsimp only [C']; ring

/-- **Talagrand Section 2.5, Eq. (2.109), second inequality (`|VIII|` bound):**
Given `D`, choose `K ≥ 1` before the order `k` and the bound constant `C`. Under (2.7),
`α K ≤ 1`, `(q, r)` solving (2.68), and `s ∈ [0, 1]`,
`|VIII| ≤ (C / (N + 1)²) * (𝔼|V(s)|^k)^{((k - 2 : ℕ) : ℝ) / k}`. -/
theorem abs_interpolating_overlap_product_mul_pow_sub_two_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (j : Fin M) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
          ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
        let RS : ℝ :=
          perceptronRSFunctional u ((M : ℝ) / ((N : ℝ) + 1)) r q + ((1 - s) / 2) * r * (1 - q)
        |(k : ℝ) * ((k : ℝ) - 1) / (2 * ((N : ℝ) + 1)) * ∫ ω,
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
                ((((N : ℝ) + 1)⁻¹ * ∑ j : Fin M,
                  deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j)) - r)
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - RS) ^ (k - 2) ∂P| ≤
          C / ((N : ℝ) + 1) ^ 2 * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) := by
  obtain ⟨K, hK, h⟩ := abs_integral_interpolating_overlap_product_mul_pow_le D
  refine ⟨K, hK, ?_⟩
  intro k
  obtain ⟨C, hC, hbound⟩ := h k
  let C' : ℝ := ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) * C
  refine ⟨C', by dsimp only [C']; positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr P_g P_z P_z' P μ_s S_fn E_s A RS
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hcoeff : (k : ℝ) * ((k : ℝ) - 1) = 0 := by interval_cases k <;> norm_num
    rw [hcoeff, zero_div, zero_mul, abs_zero]
    dsimp only [C']
    positivity
  have hsub1 : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbnd := hbound N M hs hd hb hα hq hr (m := k - 2) (by omega)
  dsimp only at hbnd
  rw [hsub1, abs_mul, abs_div,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg (k - 1))),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 1))]
  calc ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * ((N : ℝ) + 1))) * _
      ≤ ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * ((N : ℝ) + 1))) *
        (C / ((N : ℝ) + 1) * (∫ ω, |A ω - RS| ^ k ∂P) ^ (((k - 2 : ℕ) : ℝ) / k)) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = _ := by dsimp only [C']; field_simp

end SpinGlasses

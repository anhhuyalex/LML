/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzAffine
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.BoundaryApproximation
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.SiteFieldReplicaSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFreeEnergyParameters

/-!
# The replica symmetric formula for random fields up to the de Almeida–Thouless line

Let the external fields at the sites of the SK model be independent with a law `ν` that has a finite
first moment. Let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)` with
`β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`, where the expectations are over the field `h` and an
independent standard Gaussian variable `Z`. Then the mean free energy converges to the replica
symmetric value `log 2 + 𝔼 log cosh (β √q Z + h) + β² (1 - q)² / 4`.

The proof has three steps.

* For fixed fields the theorem of `SiteFieldReplicaSymmetry.lean` applies to the empirical law of
  the fields. The Gaussian field `w = β √q` is kept fixed, and the overlap `q` and the inverse
  temperature `w / √q` are those of the empirical law. So the fixed-point equation holds exactly.
* If the inequality is strict and `ν` is not the point mass at `0`, then the averages over the sites
  are close to their means in `L¹` by the law of large numbers. This is the only place where the
  fields are random.
* On the boundary, the absolute value of every field is increased by `ε`, again with `w` fixed. Then
  the inequality becomes strict. If `ν` is the point mass at `0` and `q = 0`, the field `ε` and the
  inverse temperature `β / (1 + ε)` are used.

W.-K. Chen (arXiv:2103.04802) proved the formula for centered Gaussian fields.

## Main declarations

* `SpinGlasses.tendsto_sk_free_energy_random_field_of_almeidaThouless_le_one`: the limit.

## References

* W.-K. Chen, *On the Almeida-Thouless transition line in the Sherrington-Kirkpatrick model with
  centered Gaussian external field*, arXiv:2103.04802.
* P. Lopatto, arXiv:2604.11921.
* S. Kusuoka and S. Nakajima, arXiv:2608.23413.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- The mean free energy per spin for deterministic fields `η`. -/
local notation "F[" N "; " β "; " η "]" =>
  (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
    ∑ p : FinPairs N, g p * ((σ (Prod.fst (Subtype.val p)) : ℤ) : ℝ) *
        ((σ (Prod.snd (Subtype.val p)) : ℤ) : ℝ) +
      ∑ i, η i * ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)

/-- The mean free energy per spin for independent fields with the law `ν`. -/
local notation "F̄[" N "; " β "; " ν "]" =>
  (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ,
    Real.exp ((√N)⁻¹ * β *
      ∑ p : FinPairs N, Prod.snd ω p * ((σ (Prod.fst (Subtype.val p)) : ℤ) : ℝ) *
        ((σ (Prod.snd (Subtype.val p)) : ℤ) : ℝ) +
        ∑ i, Prod.fst ω i * ((σ i : ℤ) : ℝ)))
    ∂(Measure.prod (Measure.pi fun _ : Fin N => ν)
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))

/-- The average over the sites of the overlap of independent spins. -/
local notation "Q[" N "; " w "; " η "]" =>
  (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (w * z + η i) ^ 2 ∂gaussianReal 0 1

/-- The average over the sites of `𝔼 (1 - tanh²)²`. -/
local notation "A[" N "; " w "; " η "]" =>
  (N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (w * z + η i) ^ 2) ^ 2 ∂gaussianReal 0 1

/-- The average over the sites of the square of the magnetization. -/
local notation "M[" N "; " w "; " η "]" =>
  (N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (w * z + η i) ∂gaussianReal 0 1) ^ 2

/-- The free energy per spin of independent spins. -/
local notation "R[" N "; " w "; " η "]" =>
  (N : ℝ)⁻¹ * ∑ i, (Real.log 2 + ∫ z, Real.log (Real.cosh (w * z + η i)) ∂gaussianReal 0 1)

/-! ### Deterministic fields -/

section Deterministic

variable {N : ℕ} {w q : ℝ}

/-- The replica symmetric formula for the SK model with deterministic fields, with the Gaussian
field `w` in place of the inverse temperature `w / √q`. -/
private theorem eventually_site_field_sub_le {K δ q₀ μ₀ D : ℝ} (hδ : 0 < δ) (hq₀ : 0 < q₀)
    (hμ₀ : 0 < μ₀) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ {w : ℝ} {η : Fin N → ℝ}, w ^ 2 ≤ K * Q[N; w; η] → q₀ ≤ Q[N; w; η] →
      w ^ 2 * A[N; w; η] ≤ (1 - δ) * Q[N; w; η] → μ₀ ≤ M[N; w; η] →
      R[N; w; η] + w ^ 2 / Q[N; w; η] / 4 * (1 - Q[N; w; η]) ^ 2 -
        F[N; w / √(Q[N; w; η]); η] ≤ D := by
  obtain ⟨_, -, hgap⟩ := exists_pos_eventually_site_field_smart_path_gap_le (K := K) hδ hq₀ hμ₀
  filter_upwards [hgap D hD, eventually_gt_atTop 0] with N hN hN0 w η hK hq hAT hμ
  obtain ⟨q, hqdef⟩ : ∃ q, q = Q[N; w; η] := ⟨_, rfl⟩
  rw [← hqdef] at hK hq hAT ⊢
  have hq0 : 0 < q := hq₀.trans_le hq
  have e : w / √q * √q = w := div_mul_cancel₀ _ (Real.sqrt_pos.2 hq0).ne'
  have e2 : (w / √q) ^ 2 = w ^ 2 / q := by rw [div_pow, Real.sq_sqrt hq0.le]
  have key := (hN (β := w / √q) (q := q) (η := η) (by rwa [e2, div_le_iff₀ hq0]) hq
    (by rw [e, hqdef]) (by rwa [e, e2, div_mul_eq_mul_div, div_le_iff₀ hq0]) (by rwa [e]) 0
      (Set.left_mem_Icc.2 (by positivity)) _ fun _ _ => rfl).1
  obtain ⟨φ, -, h0, -, -, -, -, hφ⟩ := exists_sk_smart_path_profile_site_field hN0 (w / √q) q
    hq0.le η
  rw [← hφ 0, h0, e, e2, Real.cos_zero, one_pow, mul_one] at key
  exact key

/-- The mean of `log cosh (w Z + a)` is Lipschitz in `w` and in `a`. -/
private theorem abs_integral_log_cosh_sub_le (w w' a b : ℝ) :
    |∫ z, Real.log (Real.cosh (w * z + a)) ∂gaussianReal 0 1 -
      ∫ z, Real.log (Real.cosh (w' * z + b)) ∂gaussianReal 0 1| ≤ |w - w'| + |a - b| := by
  have h1 := norm_integral_gaussianReal_comp_sub_le (fun x => Real.log (Real.cosh x)) 1
    (fun u v => by simpa using Real.abs_log_cosh_sub_log_cosh_le u v) w w' a
  have h2 : |∫ z, Real.log (Real.cosh (w' * z + a)) ∂gaussianReal 0 1 -
      ∫ z, Real.log (Real.cosh (w' * z + b)) ∂gaussianReal 0 1| ≤ |a - b| := by
    rw [← integral_sub (integrable_log_cosh_affine_gaussianReal w' a)
      (integrable_log_cosh_affine_gaussianReal w' b), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := |a - b|) (.of_forall fun z => ?_)).trans_eq
      (by simp)
    simpa using Real.abs_log_cosh_sub_log_cosh_le (w' * z + a) (w' * z + b)
  rw [one_mul, Real.norm_eq_abs] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- A bound for the replica symmetric gap for all fields: compare with `β = 0` and `w = 0`. -/
private theorem site_field_sub_le (hN : 0 < N) (β w : ℝ) (η : Fin N → ℝ) :
    R[N; w; η] - F[N; β; η] ≤ |w| + β ^ 2 / 2 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := (abs_le.1 (abs_sk_free_energy_site_field_sub_le hN β 0 η η)).1
  have h2 : F[N; (0 : ℝ); η] = R[N; (0 : ℝ); η] := by
    have := integral_log_sum_exp_site_field 0 η
    simp only [zero_mul, zero_add, integral_const, probReal_univ, one_smul, mul_zero] at this ⊢
    rw [this]
  have h3 : R[N; w; η] - R[N; (0 : ℝ); η] ≤ |w| := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, inv_mul_le_iff₀ hNR]
    refine (Finset.sum_le_card_nsmul _ _ |w| fun i _ => ?_).trans_eq (by simp)
    have := (abs_le.1 (abs_integral_log_cosh_sub_le w 0 (η i) (η i))).2
    rw [sub_zero, sub_self, abs_zero, add_zero] at this
    linarith
  rw [h2] at h1
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, abs_of_nonneg (sq_nonneg β)] at h1
  linarith

/-- The change of the replica symmetric gap if the overlap `x` of the empirical law is replaced by
`q`, with `w` fixed. -/
private theorem site_field_sub_le_add_mul (hN : 0 < N) (hq : 0 < q) {x : ℝ} (hx : q / 2 ≤ x)
    (w r : ℝ) (η : Fin N → ℝ) :
    r + w ^ 2 / q / 4 * (1 - q) ^ 2 - F[N; w / √q; η] ≤
      r + w ^ 2 / x / 4 * (1 - x) ^ 2 - F[N; w / √x; η] +
        w ^ 2 * (2 / q ^ 2 + 1) * |x - q| := by
  have hx0 : 0 < x := (half_pos hq).trans_le hx
  have h1 := (abs_le.1 (abs_sk_free_energy_site_field_sub_le hN (w / √q) (w / √x) η η)).1
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero, div_pow,
    Real.sq_sqrt hq.le, Real.sq_sqrt hx0.le] at h1
  have h2 : |w ^ 2 / q - w ^ 2 / x| ≤ w ^ 2 * (2 / q ^ 2 * |x - q|) := by
    have e : w ^ 2 / q - w ^ 2 / x = w ^ 2 * ((x - q) / (q * x)) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg w), abs_div, abs_of_pos (mul_pos hq hx0)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * |x - q| * q)
    linarith
  have h3 : w ^ 2 / q / 4 * (1 - q) ^ 2 - w ^ 2 / x / 4 * (1 - x) ^ 2 =
      (w ^ 2 / q - w ^ 2 / x) / 4 + w ^ 2 * (q - x) / 4 := by field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left ((le_abs_self (q - x)).trans_eq (abs_sub_comm q x))
    (sq_nonneg w)
  have h5 := le_abs_self (w ^ 2 / q - w ^ 2 / x)
  have h6 : 0 ≤ w ^ 2 * |x - q| := by positivity
  have h7 : w ^ 2 * (2 / q ^ 2 + 1) * |x - q| =
    w ^ 2 * (2 / q ^ 2 * |x - q|) + w ^ 2 * |x - q| := by ring
  linarith [abs_nonneg (w ^ 2 / q - w ^ 2 / x)]

/-- **The replica symmetric gap for all deterministic fields.** Let `w² a < q` and `m > 0`. For all
fields the gap is at most `D` plus a constant times the distance of the three averages over the
sites to `q`, `a` and `m`. -/
private theorem exists_forall_eventually_site_field_sub_le (hq : 0 < q) {a m : ℝ}
    (ha : w ^ 2 * a < q) (hm : 0 < m) :
    ∃ C, ∀ D > 0, ∀ᶠ N : ℕ in atTop, ∀ η : Fin N → ℝ,
      R[N; w; η] + w ^ 2 / q / 4 * (1 - q) ^ 2 - F[N; w / √q; η] ≤
        D + C * (|Q[N; w; η] - q| + |A[N; w; η] - a| + |M[N; w; η] - m|) := by
  obtain ⟨r, hr, h1, h2, h3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ q / 2 ∧ r ≤ m / 2 ∧
      (w ^ 2 + 1) * r ≤ (q - w ^ 2 * a) / 2 :=
    ⟨min (min (q / 2) (m / 2)) ((q - w ^ 2 * a) / 2 / (w ^ 2 + 1)),
      lt_min (by positivity) (div_pos (by linarith) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  set C₀ := |w| + w ^ 2 / q / 2 + w ^ 2 / q / 4 * (1 - q) ^ 2 with hC₀
  set C₁ := w ^ 2 * (2 / q ^ 2 + 1) with hC₁
  refine ⟨C₁ + C₀ / r, fun D hD => ?_⟩
  have hδ : 0 < (q - w ^ 2 * a) / (4 * q) := div_pos (by linarith) (by positivity)
  filter_upwards [eventually_site_field_sub_le (K := 2 * w ^ 2 / q) hδ (half_pos hq) (half_pos hm)
    hD, eventually_gt_atTop 0] with N hN hN0 η
  have hC0 : 0 ≤ C₀ := by positivity
  have hC1 : 0 ≤ C₁ := by positivity
  rw [add_mul]
  set x := Q[N; w; η]
  set y := A[N; w; η]
  set v := M[N; w; η]
  have hx0 := abs_nonneg (x - q)
  have hy0 := abs_nonneg (y - a)
  have hv0 := abs_nonneg (v - m)
  by_cases hdev : |x - q| + |y - a| + |v - m| ≤ r
  · obtain ⟨hx1, hx2⟩ := abs_le.1 (by linarith : |x - q| ≤ r)
    obtain ⟨-, hy2⟩ := abs_le.1 (by linarith : |y - a| ≤ r)
    obtain ⟨hv1, -⟩ := abs_le.1 (by linarith : |v - m| ≤ r)
    have hxq : q / 2 ≤ x := by linarith
    have hδx : (q - w ^ 2 * a) / (4 * q) * x ≤ (q - w ^ 2 * a) / 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 2 * q) hδ.le
      refine this.trans_eq ?_
      field_simp
      ring
    have h4 := hN (w := w) (η := η)
      (by have := mul_le_mul_of_nonneg_left hxq (by positivity : 0 ≤ 2 * w ^ 2 / q)
          refine le_of_eq_of_le ?_ this
          field_simp) hxq
      (by have := mul_le_mul_of_nonneg_left (by linarith : y ≤ a + r) (sq_nonneg w)
          linarith) (by linarith)
    have h5 := site_field_sub_le_add_mul hN0 hq hxq w (R[N; w; η]) η
    have h6 := mul_nonneg hC1 (add_nonneg hy0 hv0)
    have h7 : 0 ≤ C₀ / r * (|x - q| + |y - a| + |v - m|) := by positivity
    linarith
  · have h4 := site_field_sub_le hN0 (w / √q) w η
    rw [div_pow, Real.sq_sqrt hq.le] at h4
    have h5 := mul_le_mul_of_nonneg_left (not_le.1 hdev).le (div_nonneg hC0 hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at h5
    have h6 : 0 ≤ C₁ * (|x - q| + |y - a| + |v - m|) := by positivity
    linarith

end Deterministic

/-! ### Random fields -/

section Random

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The mean over the law of the field, as an iterated integral. -/
private theorem integral_prod_comp_eq {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ∀ x, |f x| ≤ 1)
    (w : ℝ) :
    ∫ p : ℝ × ℝ, f (w * p.2 + p.1) ∂(ν.prod (gaussianReal 0 1)) =
      ∫ y, ∫ z, f (w * z + y) ∂gaussianReal 0 1 ∂ν :=
  integral_prod (fun p : ℝ × ℝ => f (w * p.2 + p.1))
    (.of_bound (by fun_prop) 1 (.of_forall fun _ => hf1 _))

/-- The mean over the Gaussian variable is a bounded measurable function of the field. -/
private theorem integrable_integral_comp {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ∀ x, |f x| ≤ 1)
    (w : ℝ) : Integrable (fun y => ∫ z, f (w * z + y) ∂gaussianReal 0 1) ν :=
  (Integrable.of_bound (μ := ν.prod (gaussianReal 0 1)) (f := fun p : ℝ × ℝ => f (w * p.2 + p.1))
    (by fun_prop) 1 (.of_forall fun _ => hf1 _)).integral_prod_left

private theorem abs_one_sub_tanh_sq_sq_le_one (x : ℝ) : |(1 - Real.tanh x ^ 2) ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_one_sub_tanh_sq_le _)

/-- An average over independent sites is integrable. -/
private theorem integrable_site_average {f : ℝ → ℝ} (hf : Integrable f ν) (N : ℕ) :
    Integrable (fun η : Fin N → ℝ => (N : ℝ)⁻¹ * ∑ i, f (η i)) (Measure.pi fun _ => ν) :=
  (integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval (fun _ : Fin N => ν) i).integrable_comp_of_integrable hf).const_mul _

/-- The mean free energy for random fields is the mean of the free energy for fixed fields. -/
private theorem integrable_and_integral_free_energy (hν : Integrable (fun y => y) ν) (N : ℕ)
    (β : ℝ) : Integrable (fun η : Fin N → ℝ => F[N; β; η]) (Measure.pi fun _ => ν) ∧
      ∫ η : Fin N → ℝ, F[N; β; η] ∂(Measure.pi fun _ => ν) = F̄[N; β; ν] := by
  have hi := integrable_log_sk_partition_random_field ν hν N ((√N)⁻¹ * β)
  exact ⟨hi.integral_prod_left.const_mul _, by rw [integral_const_mul, integral_prod _ hi]⟩

/-- The integral of an upper bound that contains three error terms. -/
private theorem integral_add_const_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g d₁ d₂ d₃ : Ω → ℝ} {c b C : ℝ} (hf : Integrable f P)
    (hg : Integrable g P) (h₁ : Integrable d₁ P) (h₂ : Integrable d₂ P) (h₃ : Integrable d₃ P)
    (h : ∀ ω, f ω + c - g ω ≤ b + C * (d₁ ω + d₂ ω + d₃ ω)) :
    ∫ ω, f ω ∂P + c - ∫ ω, g ω ∂P ≤
      b + C * (∫ ω, d₁ ω ∂P + ∫ ω, d₂ ω ∂P + ∫ ω, d₃ ω ∂P) := by
  have key := integral_mono ((hf.add (integrable_const c)).sub hg)
    ((integrable_const b).add (((h₁.add h₂).add h₃).const_mul C)) h
  rwa [integral_sub' (hf.add (integrable_const _)) hg, integral_add' hf (integrable_const _),
    integral_add' (integrable_const _) (((h₁.add h₂).add h₃).const_mul C), integral_const_mul,
    integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂, integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at key

/-- **The replica symmetric lower bound below the de Almeida–Thouless line,** for a law of the field
that is not the point mass at `0`. -/
private theorem eventually_random_field_sub_le_of_lt_one {β q D : ℝ}
    (hν : Integrable (fun y => y) ν) (hν0 : ¬ ∀ᵐ y ∂ν, y = 0) (hq : 0 < q)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) < 1) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2 - F̄[N; β; ν] ≤ D := by
  set w := β * √q with hw
  have hs := Real.sqrt_pos.2 hq
  have hw2 : w ^ 2 = β ^ 2 * q := by rw [hw, mul_pow, Real.sq_sqrt hq.le]
  have hβ : w / √q = β := mul_div_cancel_right₀ _ hs.ne'
  have hβ2 : w ^ 2 / q = β ^ 2 := by rw [hw2, mul_div_cancel_right₀ _ hq.ne']
  rw [integral_prod_comp_eq (f := fun x => Real.tanh x ^ 2) (by fun_prop)
    Real.abs_tanh_sq_le_one] at hfix
  rw [integral_prod_comp_eq (f := fun x => (1 - Real.tanh x ^ 2) ^ 2) (by fun_prop)
    abs_one_sub_tanh_sq_sq_le_one] at hAT
  have i1 := integrable_integral_comp (ν := ν) (f := fun x => Real.tanh x ^ 2) (by fun_prop)
    Real.abs_tanh_sq_le_one w
  have i2 := integrable_integral_comp (ν := ν) (f := fun x => (1 - Real.tanh x ^ 2) ^ 2)
    (by fun_prop) abs_one_sub_tanh_sq_sq_le_one w
  have i3 : Integrable (fun y => (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ^ 2) ν := by
    refine .of_bound ((integrable_integral_comp (ν := ν) (f := Real.tanh) (by fun_prop)
      (fun x => (Real.abs_tanh_lt_one x).le) w).aestronglyMeasurable.pow 2) 1
        (.of_forall fun y => ?_)
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ((norm_integral_le_of_norm_le_const (C := 1)
      (.of_forall fun z => (Real.abs_tanh_lt_one _).le)).trans_eq (by simp))
  have hm : 0 < ∫ y, (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ^ 2 ∂ν := by
    refine (integral_nonneg fun y => sq_nonneg _).lt_of_ne' fun h => hν0 ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) i3).1 h] with y hy
    by_contra hy0
    exact integral_tanh_ne_zero hy0 w (pow_eq_zero_iff two_ne_zero |>.1 hy)
  obtain ⟨C, hC⟩ := exists_forall_eventually_site_field_sub_le (w := w) hq
    (a := ∫ y, ∫ z, (1 - Real.tanh (w * z + y) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν)
    (by rw [hw2, mul_right_comm]; exact mul_lt_of_lt_one_left hq hAT) hm
  have hlim := (((tendsto_integral_abs_inv_mul_sum_sub i1).add
    (tendsto_integral_abs_inv_mul_sum_sub i2)).add
      (tendsto_integral_abs_inv_mul_sum_sub i3)).const_mul C
  simp only [hfix, add_zero, mul_zero] at hlim
  filter_upwards [hC (D / 2) (half_pos hD), hlim.eventually_le_const (half_pos hD),
    eventually_gt_atTop 0] with N hN hN1 hN0
  obtain ⟨iF, eF⟩ := integrable_and_integral_free_energy hν N β
  have i4 : Integrable (fun y => Real.log 2 +
      ∫ z, Real.log (Real.cosh (w * z + y)) ∂gaussianReal 0 1) ν :=
    (integrable_const _).add (integrable_log_cosh_affine_prod hν w).integral_prod_left
  simp only [hβ, hβ2] at hN
  have key := integral_add_const_sub_le (integrable_site_average i4 N) iF
    ((integrable_site_average i1 N).sub (integrable_const q)).abs
    ((integrable_site_average i2 N).sub (integrable_const _)).abs
    ((integrable_site_average i3 N).sub (integrable_const _)).abs hN
  rw [eF, integral_inv_mul_sum_log_cosh_site_field ν hν hN0 w] at key
  simp only [Pi.sub_apply] at key
  linarith

/-- Two integrals over a measure and over its image are close if the functions are. -/
private theorem abs_integral_sub_integral_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ P P') {f : Ω' → ℝ} {g b : Ω → ℝ} (hf : Integrable f P')
    (hg : Integrable g P) (hb : Integrable b P) (h : ∀ ω, |f (φ ω) - g ω| ≤ b ω) :
    |∫ ω, f ω ∂P' - ∫ ω, g ω ∂P| ≤ ∫ ω, b ω ∂P := by
  rw [← hφ.integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable,
    ← integral_sub (f := fun ω => f (φ ω)) (hφ.integrable_comp_of_integrable hf) hg]
  exact norm_integral_le_of_norm_le (f := fun ω => f (φ ω) - g ω) hb (.of_forall h)

/-- The mean free energy is Lipschitz in `β²` and in the field, with the `L¹` distance. -/
private theorem abs_random_field_free_energy_sub_le (hν : Integrable (fun y => y) ν) {h' : ℝ → ℝ}
    (hm : Measurable h') (hi : Integrable (fun y => h' y - y) ν) {N : ℕ} (hN : 0 < N) (β β' : ℝ) :
    |F̄[N; β'; ν.map h'] - F̄[N; β; ν]| ≤ |β' ^ 2 - β ^ 2| / 2 + ∫ y, |h' y - y| ∂ν := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hi' : Integrable h' ν := by simpa only [Pi.add_def, sub_add_cancel] using hi.add hν
  have hν' : Integrable (fun y => y) (ν.map h') :=
    (integrable_map_measure (by fun_prop) hm.aemeasurable).2 hi'
  have hmp : MeasurePreserving (fun (η : Fin N → ℝ) i => h' (η i)) (Measure.pi fun _ => ν)
      (Measure.pi fun _ => ν.map h') :=
    measurePreserving_pi _ _ fun _ => hm.measurePreserving ν
  obtain ⟨i1, e1⟩ := integrable_and_integral_free_energy hν N β
  obtain ⟨i2, e2⟩ := integrable_and_integral_free_energy hν' N β'
  rw [← e1, ← e2]
  have e3 := integral_inv_card_smul_sum_comp_eval (ι := Fin N) hi.abs
  simp only [smul_eq_mul, Fintype.card_fin] at e3
  refine (abs_integral_sub_integral_le hmp i2 i1 ((integrable_const (|β' ^ 2 - β ^ 2| / 2)).add
    (integrable_site_average hi.abs N)) fun η =>
      abs_sk_free_energy_site_field_sub_le hN β' β (fun i => h' (η i)) η).trans_eq ?_
  rw [integral_add' (integrable_const _) (integrable_site_average hi.abs N), e3, integral_const,
    probReal_univ, one_smul]

/-- The free energy of independent spins is Lipschitz in `w` and in the field, with the `L¹`
distance. -/
private theorem abs_integral_log_cosh_map_sub_le (hν : Integrable (fun y => y) ν) {h' : ℝ → ℝ}
    (hm : Measurable h') (hi : Integrable (fun y => h' y - y) ν) (w w' : ℝ) :
    |∫ p : ℝ × ℝ, Real.log (Real.cosh (w' * p.2 + p.1)) ∂((ν.map h').prod (gaussianReal 0 1)) -
      ∫ p : ℝ × ℝ, Real.log (Real.cosh (w * p.2 + p.1)) ∂(ν.prod (gaussianReal 0 1))| ≤
        |w' - w| + ∫ y, |h' y - y| ∂ν := by
  have hi' : Integrable h' ν := by simpa only [Pi.add_def, sub_add_cancel] using hi.add hν
  have hν' : Integrable (fun y => y) (ν.map h') :=
    (integrable_map_measure (by fun_prop) hm.aemeasurable).2 hi'
  have i1 := integrable_log_cosh_affine_prod (m := 0) (v := 1) hν w
  have i2 := integrable_log_cosh_affine_prod (m := 0) (v := 1) hν' w'
  rw [integral_prod _ i1, integral_prod _ i2]
  refine (abs_integral_sub_integral_le (hm.measurePreserving ν) i2.integral_prod_left
    i1.integral_prod_left ((integrable_const |w' - w|).add hi.abs)
      fun y => abs_integral_log_cosh_sub_le w' w (h' y) y).trans_eq ?_
  rw [integral_add' (integrable_const _) hi.abs, integral_const, probReal_univ, one_smul]

/-- **The set of the parameters with the replica symmetric lower bound is closed.** Here `h' ε` is a
change of the field that tends to the identity in `L¹(ν)`. -/
private theorem eventually_random_field_sub_le_of_tendsto (hν : Integrable (fun y => y) ν)
    {β q : ℝ} {β' q' : ℝ → ℝ} {h' : ℝ → ℝ → ℝ} (hm : ∀ ε, Measurable (h' ε))
    (hi : ∀ ε, Integrable (fun y => h' ε y - y) ν) (hβ : Tendsto β' (𝓝[>] 0) (𝓝 β))
    (hq : Tendsto q' (𝓝[>] 0) (𝓝 q))
    (hh : Tendsto (fun ε => ∫ y, |h' ε y - y| ∂ν) (𝓝[>] 0) (𝓝 0))
    (hle : ∀ ε > 0, ∀ D > 0, ∀ᶠ N : ℕ in atTop, Real.log 2 +
      ∫ p : ℝ × ℝ, Real.log (Real.cosh (β' ε * √(q' ε) * p.2 + p.1))
        ∂((ν.map (h' ε)).prod (gaussianReal 0 1)) + β' ε ^ 2 / 4 * (1 - q' ε) ^ 2 -
          F̄[N; β' ε; ν.map (h' ε)] ≤ D) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2 - F̄[N; β; ν] ≤ D := by
  have hlim : Tendsto (fun ε => |β' ε ^ 2 - β ^ 2| / 2 + ∫ y, |h' ε y - y| ∂ν +
      (|β' ε * √(q' ε) - β * √q| + ∫ y, |h' ε y - y| ∂ν) +
        |β ^ 2 / 4 * (1 - q) ^ 2 - β' ε ^ 2 / 4 * (1 - q' ε) ^ 2|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((((hβ.pow 2).sub_const (β ^ 2)).abs.div_const 2).add hh).add
      ((((hβ.mul hq.sqrt).sub_const (β * √q)).abs).add hh)
    have h2 := ((((hβ.pow 2).div_const 4).mul ((hq.const_sub 1).pow 2)).const_sub
      (β ^ 2 / 4 * (1 - q) ^ 2)).abs
    simpa using h1.add h2
  obtain ⟨ε, hε, hε0⟩ := ((hlim.eventually_le_const (half_pos hD)).and
    self_mem_nhdsWithin).exists
  filter_upwards [hle ε hε0 (D / 2) (half_pos hD), eventually_gt_atTop 0] with N hN hN0
  have h1 := (abs_le.1 (abs_random_field_free_energy_sub_le hν (hm ε) (hi ε) hN0 β (β' ε))).2
  have h2 := (abs_le.1 (abs_integral_log_cosh_map_sub_le hν (hm ε) (hi ε) (β * √q)
    (β' ε * √(q' ε)))).1
  have h3 := le_abs_self (β ^ 2 / 4 * (1 - q) ^ 2 - β' ε ^ 2 / 4 * (1 - q' ε) ^ 2)
  linarith

/-- The mean of a function of the field and of the Gaussian variable over the image of the law. -/
private theorem integral_map_prod_comp_eq {h' : ℝ → ℝ} (hm : Measurable h') {f : ℝ → ℝ}
    (hf : Continuous f) (w : ℝ) :
    ∫ p : ℝ × ℝ, f (w * p.2 + p.1) ∂((ν.map h').prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, f (w * p.2 + h' p.1) ∂(ν.prod (gaussianReal 0 1)) :=
  (((hm.measurePreserving ν).prod (.id _)).integral_comp_of_aestronglyMeasurable
    (g := fun p : ℝ × ℝ => f (w * p.2 + p.1)) (by fun_prop)).symm

/-- The overlap is positive if the field is not zero. -/
private theorem pos_of_fixedPoint {β q : ℝ} (hν0 : ¬ ∀ᵐ y ∂ν, y = 0)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q) :
    0 < q := by
  refine (hfix ▸ integral_nonneg fun _ => sq_nonneg _ : 0 ≤ q).lt_of_ne' fun h => hν0 ?_
  subst h
  simp only [Real.sqrt_zero, mul_zero, zero_mul, zero_add] at hfix
  rw [integral_fun_fst (fun y => Real.tanh y ^ 2), probReal_univ, one_smul] at hfix
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _)
    (integrable_tanh_sq _ (by fun_prop))).1 hfix] with y hy
  exact Real.tanh_strictMono.injective ((pow_eq_zero_iff two_ne_zero |>.1 hy).trans
    Real.tanh_zero.symm)

private theorem tendsto_abs_nhdsGT_zero : Tendsto (fun ε : ℝ => |ε|) (𝓝[>] 0) (𝓝 0) := by
  simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

/-- The lower bound for the point mass at `0` and `q = 0`: use the field `ε` and the inverse
temperature `β / (1 + ε)`. -/
private theorem eventually_random_field_sub_le_of_ae_eq_zero {β D : ℝ}
    (hν : Integrable (fun y => y) ν) (hν0 : ∀ᵐ y ∂ν, y = 0) (hβ : β ^ 2 ≤ 1) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √0 * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - 0) ^ 2 - F̄[N; β; ν] ≤ D := by
  obtain ⟨β', q', hβ', hq', hopen⟩ := exists_tendsto_almeidaThouless_zero_field hβ
  have hz : ν = Measure.dirac 0 := by
    have h1 : ν.map id = ν.map fun _ => (0 : ℝ) := Measure.map_congr hν0
    simpa using h1
  subst hz
  refine eventually_random_field_sub_le_of_tendsto hν (h' := fun ε _ => ε)
    (fun _ => measurable_const) (fun _ => (integrable_const _).sub hν) hβ' hq' ?_
    (fun ε hε D hD => ?_) hD
  · simp only [integral_dirac, sub_zero]
    exact tendsto_abs_nhdsGT_zero
  · have h0 : ¬ ∀ᵐ y ∂(Measure.dirac 0).map fun _ : ℝ => ε, y = 0 := by
      simp [ae_dirac_eq, hε.ne']
    obtain ⟨h1, h2⟩ := hopen ε hε
    simp only [Measure.map_const, measure_univ, one_smul] at h0 ⊢
    refine eventually_random_field_sub_le_of_lt_one (integrable_dirac (by simp)) h0
      (pos_of_fixedPoint (β := β' ε) h0 ?_) ?_ ?_ hD <;> rw [integral_dirac_prod] <;> assumption

/-- The absolute value of every field is increased by `ε`. -/
private theorem abs_add_mul_sign (ε y : ℝ) (hε : 0 ≤ ε) :
    |y + ε * (if 0 ≤ y then 1 else -1)| = |y| + ε := by
  split_ifs with hy
  · rw [mul_one, abs_of_nonneg hy, abs_of_nonneg (by linarith)]
  · rw [mul_neg_one, abs_of_neg (not_le.1 hy), abs_of_neg (by linarith)]
    ring

/-- If the absolute value of every field is increased and `β √q` is fixed, then the overlap does not
decrease, and the de Almeida–Thouless inequality becomes strict. -/
private theorem le_and_mul_lt_of_abs_lt {β q : ℝ} (hq : 0 < q)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) ≤ 1) {h' : ℝ → ℝ} (hm : Measurable h')
    (hh : ∀ y, |y| < |h' y|) :
    q ≤ ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + h' p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) ∧
      β ^ 2 * q * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + h' p.1) ^ 2) ^ 2
        ∂(ν.prod (gaussianReal 0 1)) <
      ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + h' p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) := by
  have hT {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ∀ x, |f x| ≤ 1) {k : ℝ → ℝ} (hk : Measurable k) :
      Integrable (fun p : ℝ × ℝ => f (β * √q * p.2 + k p.1)) (ν.prod (gaussianReal 0 1)) :=
    .of_bound (hf.measurable.comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun _ => hf1 _)
  have i1 := hT (f := fun x => Real.tanh x ^ 2) (by fun_prop) Real.abs_tanh_sq_le_one measurable_id
  have i2 := hT (f := fun x => Real.tanh x ^ 2) (by fun_prop) Real.abs_tanh_sq_le_one hm
  have i3 := hT (f := fun x => (1 - Real.tanh x ^ 2) ^ 2) (by fun_prop)
    abs_one_sub_tanh_sq_sq_le_one measurable_id
  have i4 := hT (f := fun x => (1 - Real.tanh x ^ 2) ^ 2) (by fun_prop)
    abs_one_sub_tanh_sq_sq_le_one hm
  simp only [id] at i1 i3
  rcases eq_or_ne β 0 with rfl | hβ
  · simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      at hfix i1 i2 ⊢
    have h1 := integral_mono i1 i2 fun p =>
      (sq_lt_sq.2 (Real.abs_tanh_lt_abs_tanh.2 (hh p.1))).le
    rw [hfix] at h1
    exact ⟨h1, hq.trans_le h1⟩
  have hw := mul_ne_zero hβ (Real.sqrt_pos.2 hq).ne'
  have h1 : q < ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + h' p.1) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) := by
    refine hfix.symm.trans_lt ?_
    rw [integral_prod _ i1, integral_prod _ i2]
    have j1 : Integrable (fun y => ∫ z, Real.tanh (β * √q * z + y) ^ 2 ∂gaussianReal 0 1) ν :=
      i1.integral_prod_left
    have j2 : Integrable (fun y => ∫ z, Real.tanh (β * √q * z + h' y) ^ 2 ∂gaussianReal 0 1) ν :=
      i2.integral_prod_left
    have hlt (y : ℝ) := integral_tanh_sq_lt_of_abs_lt (h := y) (h' := h' y) hw (hh y)
    exact integral_lt_integral_of_ae_lt j1 j2 (.of_forall hlt)
  refine ⟨h1.le, lt_of_le_of_lt ?_ h1⟩
  have h2 : ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + h' p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) ≤ ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
        ∂(ν.prod (gaussianReal 0 1)) := by
    rw [integral_prod _ i3, integral_prod _ i4]
    have j3 : Integrable (fun y => ∫ z, (1 - Real.tanh (β * √q * z + y) ^ 2) ^ 2
      ∂gaussianReal 0 1) ν := i3.integral_prod_left
    have j4 : Integrable (fun y => ∫ z, (1 - Real.tanh (β * √q * z + h' y) ^ 2) ^ 2
      ∂gaussianReal 0 1) ν := i4.integral_prod_left
    have hlt (y : ℝ) := integral_one_sub_tanh_sq_sq_lt_of_abs_lt (h := y) (h' := h' y) hw (hh y)
    exact integral_mono j4 j3 fun y => (hlt y).le
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_of_le_one_left hq.le hAT

/-- The lower bound on the closed de Almeida–Thouless region for `q > 0`: the absolute value of
every field is increased by `ε`, and `β √q` is fixed. -/
private theorem eventually_random_field_sub_le_of_pos {β q D : ℝ}
    (hν : Integrable (fun y => y) ν) (hq : 0 < q)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) ≤ 1) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2 - F̄[N; β; ν] ≤ D := by
  set w := β * √q with hw
  have hs := Real.sqrt_pos.2 hq
  have hw2 : w ^ 2 = β ^ 2 * q := by rw [hw, mul_pow, Real.sq_sqrt hq.le]
  let h' : ℝ → ℝ → ℝ := fun ε y => y + ε * (if 0 ≤ y then 1 else -1)
  have hm (ε : ℝ) : Measurable (h' ε) :=
    measurable_id.add ((Measurable.ite measurableSet_Ici measurable_const
      measurable_const).const_mul ε)
  have hsign (y : ℝ) : |(if 0 ≤ y then 1 else -1 : ℝ)| = 1 := by split_ifs <;> simp
  let Q : ℝ → ℝ := fun ε => ∫ p : ℝ × ℝ, Real.tanh (w * p.2 + h' ε p.1) ^ 2
    ∂(ν.prod (gaussianReal 0 1))
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous Q := continuous_of_dominated (bound := fun _ => 1)
      (fun ε => Measurable.aestronglyMeasurable (by fun_prop))
      (fun ε => .of_forall fun p => Real.abs_tanh_sq_le_one _) (integrable_const 1)
      (.of_forall fun p => by fun_prop)
    have h0 : Q 0 = q := by simpa only [Q, h', zero_mul, add_zero] using hfix
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hQpos (ε : ℝ) (hε : 0 < ε) : q ≤ Q ε ∧ β ^ 2 * q * ∫ p : ℝ × ℝ,
      (1 - Real.tanh (w * p.2 + h' ε p.1) ^ 2) ^ 2 ∂(ν.prod (gaussianReal 0 1)) < Q ε := by
    exact le_and_mul_lt_of_abs_lt hq hfix hAT (hm ε) fun y => by
      rw [abs_add_mul_sign ε y hε.le]; linarith
  have hβ' : Tendsto (fun ε => w / √(Q ε)) (𝓝[>] 0) (𝓝 β) := by
    have := (tendsto_const_nhds (x := w)).div hQ.sqrt hs.ne'
    rwa [hw, mul_div_cancel_right₀ _ hs.ne'] at this
  refine eventually_random_field_sub_le_of_tendsto hν hm (fun ε => ?_) hβ' hQ ?_
    (fun ε hε D hD => ?_) hD
  · simp only [h', add_sub_cancel_left]
    exact .of_bound (((hm ε).sub measurable_id).aestronglyMeasurable.congr
      (.of_forall fun y => add_sub_cancel_left _ _)) |ε| (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, hsign, mul_one])
  · simp only [h', add_sub_cancel_left, abs_mul, hsign, mul_one, integral_const, probReal_univ,
      one_smul]
    exact tendsto_abs_nhdsGT_zero
  · obtain ⟨h1, h2⟩ := hQpos ε hε
    have hQ0 : 0 < Q ε := hq.trans_le h1
    have e : w / √(Q ε) * √(Q ε) = w := div_mul_cancel₀ _ (Real.sqrt_pos.2 hQ0).ne'
    have hi : Integrable (fun y => y) (ν.map (h' ε)) := by
      exact (integrable_map_measure (by fun_prop) (hm ε).aemeasurable).2
        ((hν.abs.add (integrable_const ε)).mono' (hm ε).aestronglyMeasurable
          (.of_forall fun y => (abs_add_mul_sign ε y (le_of_lt hε)).le))
    refine eventually_random_field_sub_le_of_lt_one hi (fun h => ?_) hQ0 ?_ ?_ hD
    · obtain ⟨y, hy⟩ := (ae_of_ae_map (hm ε).aemeasurable h).exists
      have := abs_add_mul_sign ε y hε.le
      rw [show y + ε * (if 0 ≤ y then 1 else -1) = 0 from hy, abs_zero] at this
      linarith [abs_nonneg y, (hε : 0 < ε)]
    · rw [e, integral_map_prod_comp_eq (hm ε) (f := fun x => Real.tanh x ^ 2) (by fun_prop)]
    · rw [e, integral_map_prod_comp_eq (hm ε) (f := fun x => (1 - Real.tanh x ^ 2) ^ 2)
        (by fun_prop), div_pow, Real.sq_sqrt hQ0.le, div_mul_eq_mul_div, div_lt_one hQ0, hw2]
      exact h2

/-- **The replica symmetric formula of the SK model with a random field up to the de
Almeida–Thouless line.** Let the fields at the sites be independent with a law `ν` that has a finite
first moment. Let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`, and assume the condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. Then the mean free energy of the SK model converges to the
replica symmetric value `log 2 + 𝔼 log cosh (β √q Z + h) + β² (1 - q)² / 4`. Every law `ν` is
allowed, also the point mass at `0`. A constant field is a point mass. -/
theorem tendsto_sk_free_energy_random_field_of_almeidaThouless_le_one {β q : ℝ}
    (hν : Integrable (fun y => y) ν)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => ν).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) atTop
      (𝓝 (Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2)) := by
  have hq : 0 ≤ q := hfix ▸ integral_nonneg fun _ => sq_nonneg _
  have hlow (D : ℝ) (hD : 0 < D) : ∀ᶠ N : ℕ in atTop, Real.log 2 +
      ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1)) ∂(ν.prod (gaussianReal 0 1)) +
        β ^ 2 / 4 * (1 - q) ^ 2 - F̄[N; β; ν] ≤ D := by
    rcases hq.eq_or_lt with rfl | hq
    · have h0 : ∀ᵐ y ∂ν, y = 0 := not_not.1 fun h => (pos_of_fixedPoint h hfix).ne rfl
      refine eventually_random_field_sub_le_of_ae_eq_zero hν h0 ?_ hD
      refine le_of_eq_of_le ?_ hAT
      simp only [Real.sqrt_zero, mul_zero, zero_mul, zero_add]
      rw [integral_fun_fst (fun y => (1 - Real.tanh y ^ 2) ^ 2),
        integral_congr_ae (g := fun _ => (1 : ℝ)) (h0.mono fun y hy => by simp [hy])]
      simp
    · exact eventually_random_field_sub_le_of_pos hν hq hfix hAT hD
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hlow (ε / 2) (half_pos hε), eventually_gt_atTop 0] with N hN hN0
  have h1 := integral_log_sk_partition_random_field_le ν hν hN0 β hq
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Random

end SpinGlasses

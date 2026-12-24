/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaRatioHessian
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBound

/-!
# Extra replicas for the kernel sums of the cavity derivative

For a finite spin set, an observable `f` of `n` replicas and a kernel `K`, the average of
`f ∑_k G_k K(σ_r, k)` over `n` replicas is the average of `f K(σ_r, σ_*)` over `n + 1` replicas,
and the average of `f ∑_{l,k} G_l G_k K(l, k)` is the average of `f K(σ_*, σ_{**})` over `n + 2`
replicas. These identify the terms of `Θ` (Talagrand's (2.55)--(2.58)) with replica sums.

* `MeasureTheory.integral_pi_option_kernel`, `MeasureTheory.integral_pi_option_option_kernel`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

universe v

variable {κ : Type*} {R : Type v} [Fintype κ] [Fintype R] [DecidableEq κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ]

omit [Fintype κ] [DecidableEq κ] in
/-- **One extra replica.** For a finite measure `ν` on a finite spin set,
`⟨f K(σ_r, σ_*)⟩_{n+1} = ⟨f ∫ K(σ_r, b) dν(b)⟩_n`. -/
theorem integral_pi_option_kernel [Finite κ] (ν : Measure κ) [IsFiniteMeasure ν]
    (f : (R → κ) → ℝ) (r : R) (K : κ → κ → ℝ) :
    ∫ σ : Option R → κ, f (fun i => σ (some i)) * K (σ (some r)) (σ none)
        ∂(Measure.pi fun _ : Option R => ν) =
      ∫ σ : R → κ, f σ * ∫ b, K (σ r) b ∂ν ∂(Measure.pi fun _ : R => ν) :=
  (integral_pi_option ν fun σ a => f σ * K (σ r) a).trans
    (integral_congr_ae (ae_of_all _ fun _ => integral_const_mul _ _))

omit [Fintype κ] [DecidableEq κ] in
/-- **Two extra replicas.** `⟨f K(σ_*, σ_{**})⟩_{n+2} = ⟨f⟩_n ∬ K dν dν`. -/
theorem integral_pi_option_option_kernel [Finite κ] (ν : Measure κ) [IsFiniteMeasure ν]
    (f : (R → κ) → ℝ) (K : κ → κ → ℝ) :
    ∫ σ : Option (Option R) → κ, f (fun i => σ (some (some i))) * K (σ (some none)) (σ none)
        ∂(Measure.pi fun _ : Option (Option R) => ν) =
      (∫ σ : R → κ, f σ ∂(Measure.pi fun _ : R => ν)) * ∫ a, ∫ b, K a b ∂ν ∂ν := by
  rw [integral_pi_option_kernel (R := Option R) ν (fun τ => f (fun i => τ (some i))) none K,
    integral_pi_option ν fun σ a => f σ * ∫ b, K a b ∂ν, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun _ => integral_const_mul _ _)

section Pointwise

variable [DecidableEq R] (c : κ → κ → ℝ) (G : κ → ℝ) (σ : R → κ)

omit [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- **`Θ` as a sum over distinct replica pairs, pointwise.** With `N_l = ∑_r 1[σ_r = l]`,
`X_l = N_l - n G_l` and `n = |R|`,
`∑_{l,k} c l k [X_l X_k - n G_l (1[l=k] - G_k)] - ∑_l c l l X_l`
`= ∑_{r ≠ r'} c(σ_r, σ_{r'}) - n ∑_r ∑_k G_k (c(σ_r, k) + c(k, σ_r))`
`  + n (n + 1) ∑_{l,k} G_l G_k c l k`. -/
theorem theta_eq_pair_sum :
    (∑ l, ∑ k, c l k * (((∑ r, if σ r = l then (1 : ℝ) else 0) - Fintype.card R * G l) *
        ((∑ r, if σ r = k then (1 : ℝ) else 0) - Fintype.card R * G k) -
        Fintype.card R * G l * ((if l = k then 1 else 0) - G k)) -
      ∑ l, c l l * ((∑ r, if σ r = l then (1 : ℝ) else 0) - Fintype.card R * G l)) =
    ∑ r, ∑ r', (if r = r' then 0 else c (σ r) (σ r')) -
      Fintype.card R * ∑ r, ∑ k, G k * (c (σ r) k + c k (σ r)) +
      Fintype.card R * (Fintype.card R + 1) * ∑ l, ∑ k, G l * G k * c l k := by
  set N : κ → ℝ := fun l => ∑ r, if σ r = l then (1 : ℝ) else 0
  set n : ℝ := (Fintype.card R : ℝ)
  have hN (g : κ → ℝ) : ∑ l, g l * N l = ∑ r, g (σ r) := by
    simp only [N, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp
  have hinner (l : κ) : ∑ k, c l k * ((N l - n * G l) * (N k - n * G k) -
        n * G l * ((if l = k then 1 else 0) - G k)) - c l l * (N l - n * G l) =
      (∑ r, c l (σ r) - n * ∑ k, G k * c l k - c l l) * N l - n * (G l * ∑ r, c l (σ r)) +
        n * (n + 1) * ∑ k, G l * G k * c l k := by
    have hk (k : κ) : c l k * ((N l - n * G l) * (N k - n * G k) -
        n * G l * ((if l = k then 1 else 0) - G k)) =
        (N l - n * G l) * (c l k * N k) - n * N l * (G k * c l k) -
          n * G l * (if l = k then c l k else 0) + n * (n + 1) * (G l * G k * c l k) := by
      split_ifs <;> ring
    simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hN,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hpairs (r : R) : ∑ r', (if r = r' then 0 else c (σ r) (σ r')) =
      ∑ r', c (σ r) (σ r') - c (σ r) (σ r) := by
    rw [← Finset.add_sum_erase _ (fun r' => c (σ r) (σ r')) (Finset.mem_univ r),
      add_sub_cancel_left, ← Finset.filter_ne, Finset.sum_filter]
    simp only [ite_not]
  have hswap : ∑ l, G l * ∑ r, c l (σ r) = ∑ r, ∑ k, G k * c k (σ r) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  change ∑ l, ∑ k, c l k * ((N l - n * G l) * (N k - n * G k) -
    n * G l * ((if l = k then 1 else 0) - G k)) - ∑ l, c l l * (N l - n * G l) = _
  rw [← Finset.sum_sub_distrib]
  simp only [hinner, hpairs, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hN, hswap]
  ring

end Pointwise

section Integrated

variable [DecidableEq R]

/-- **`⟨f Θ⟩` as a sum of replica averages.** For the Gibbs law `ν = count.tilted E` of a finite
spin set, with `G l = ν {l}`, the average of `f Θ` over `n` replicas is
`∑_{r ≠ r'} ⟨f c(σ_r, σ_{r'})⟩_n - n ∑_r (⟨f c(σ_r, σ_*)⟩_{n+1} + ⟨f c(σ_*, σ_r)⟩_{n+1})`
`+ n (n + 1) ⟨f c(σ_*, σ_{**})⟩_{n+2}`: the replica sum over `ℓ ≠ ℓ'` with the extra replicas
`n + 1, n + 2` of Talagrand's (2.55)--(2.58). -/
theorem integral_theta_eq_replicas (E : κ → ℝ) (c : κ → κ → ℝ) (f : (R → κ) → ℝ) :
    ∫ σ : R → κ, (∑ l, ∑ k, c l k * (((∑ r, if σ r = l then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted E).real {l}) *
        ((∑ r, if σ r = k then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted E).real {k}) -
        Fintype.card R * (Measure.count.tilted E).real {l} *
          ((if l = k then 1 else 0) - (Measure.count.tilted E).real {k})) -
      ∑ l, c l l * ((∑ r, if σ r = l then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted E).real {l})) * f σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted E) =
    ∑ r, ∑ r', (if r = r' then 0 else ∫ σ : R → κ, c (σ r) (σ r') * f σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted E)) -
      Fintype.card R * ∑ r, (∫ σ : Option R → κ, f (fun i => σ (some i)) *
          c (σ (some r)) (σ none) ∂(Measure.pi fun _ : Option R => Measure.count.tilted E) +
        ∫ σ : Option R → κ, f (fun i => σ (some i)) * c (σ none) (σ (some r))
          ∂(Measure.pi fun _ : Option R => Measure.count.tilted E)) +
      Fintype.card R * (Fintype.card R + 1) *
        ∫ σ : Option (Option R) → κ, f (fun i => σ (some (some i))) * c (σ (some none)) (σ none)
          ∂(Measure.pi fun _ : Option (Option R) => Measure.count.tilted E) := by
  have hmean : ∀ g : κ → ℝ, ∫ b, g b ∂(Measure.count.tilted E) =
      ∑ k, (Measure.count.tilted E).real {k} * g k := fun g => by
    simp only [integral_count_tilted_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [real_count_tilted_singleton]
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Measure.count.tilted E := ⟨_, rfl⟩
  have : IsFiniteMeasure ν := hν ▸ inferInstance
  rw [← hν] at hmean ⊢
  have hθ (σ : R → κ) := theta_eq_pair_sum c (fun l => ν.real {l}) σ
  have hKK : ∑ l, ∑ k, ν.real {l} * ν.real {k} * c l k = ∫ a, ∫ b, c a b ∂ν ∂ν := by
    simp only [hmean, Finset.mul_sum, mul_assoc]
  have hexp (σ : R → κ) : (∑ r, ∑ r', (if r = r' then 0 else c (σ r) (σ r')) -
        Fintype.card R * ∑ r, ∑ k, ν.real {k} * (c (σ r) k + c k (σ r)) +
        Fintype.card R * (Fintype.card R + 1) * ∫ a, ∫ b, c a b ∂ν ∂ν) * f σ =
      ∑ r, ∑ r', (if r = r' then 0 else c (σ r) (σ r') * f σ) -
        Fintype.card R * ∑ r, (f σ * ∫ b, c (σ r) b ∂ν + f σ * ∫ b, c b (σ r) ∂ν) +
        Fintype.card R * (Fintype.card R + 1) * (f σ * ∫ a, ∫ b, c a b ∂ν ∂ν) := by
    have hz (r r' : R) : (if r = r' then 0 else c (σ r) (σ r') * f σ) =
        (if r = r' then 0 else c (σ r) (σ r')) * f σ := by split_ifs <;> simp
    simp only [hz, mul_add, Finset.sum_add_distrib, ← hmean, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp only [hθ, hKK, hexp]
  simp only [integral_pi_option_kernel ν f _ c, integral_pi_option_kernel ν f _ fun a b => c b a,
    integral_pi_option_option_kernel ν f c]
  have hite (r r' : R) : ∫ σ : R → κ, (if r = r' then 0 else c (σ r) (σ r') * f σ)
      ∂(Measure.pi fun _ : R => ν) = if r = r' then 0 else ∫ σ : R → κ, c (σ r) (σ r') * f σ
        ∂(Measure.pi fun _ : R => ν) := by
    split_ifs <;> simp
  simp (disch := first | exact Integrable.of_finite | (intro _ _; exact Integrable.of_finite)) only
    [integral_add, integral_sub, integral_const_mul, integral_finsetSum, integral_mul_const, hite]

/-- **Absolute bound for `⟨fΘ⟩` by pair averages.** If `|c| ≤ m` pointwise then
`|⟨fΘ⟩_n| ≤ ∑_{r ≠ r'} ⟨|f| m(σ_r, σ_{r'})⟩_n
  + n ∑_r (⟨|f| m(σ_r, σ_*)⟩_{n+1} + ⟨|f| m(σ_*, σ_r)⟩_{n+1})
  + n (n + 1) ⟨|f| m(σ_*, σ_{**})⟩_{n+2}`. -/
theorem abs_integral_theta_le (E : κ → ℝ) (c m : κ → κ → ℝ) (hcm : ∀ a b, |c a b| ≤ m a b)
    (f : (R → κ) → ℝ) :
    |∫ σ : R → κ, (∑ l, ∑ k, c l k * (((∑ r, if σ r = l then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted E).real {l}) *
        ((∑ r, if σ r = k then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted E).real {k}) -
        Fintype.card R * (Measure.count.tilted E).real {l} *
          ((if l = k then 1 else 0) - (Measure.count.tilted E).real {k})) -
      ∑ l, c l l * ((∑ r, if σ r = l then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted E).real {l})) * f σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted E)| ≤
    ∑ r, ∑ r', (if r = r' then 0 else ∫ σ : R → κ, |f σ| * m (σ r) (σ r')
        ∂(Measure.pi fun _ : R => Measure.count.tilted E)) +
      Fintype.card R * ∑ r, (∫ σ : Option R → κ, |f (fun i => σ (some i))| *
          m (σ (some r)) (σ none) ∂(Measure.pi fun _ : Option R => Measure.count.tilted E) +
        ∫ σ : Option R → κ, |f (fun i => σ (some i))| * m (σ none) (σ (some r))
          ∂(Measure.pi fun _ : Option R => Measure.count.tilted E)) +
      Fintype.card R * (Fintype.card R + 1) *
        ∫ σ : Option (Option R) → κ, |f (fun i => σ (some (some i)))| *
          m (σ (some none)) (σ none)
          ∂(Measure.pi fun _ : Option (Option R) => Measure.count.tilted E) := by
  rw [integral_theta_eq_replicas]
  have hbd : ∀ {ι : Type _} [Fintype ι] (μ : Measure (ι → κ)) [IsFiniteMeasure μ]
      (g h : (ι → κ) → ℝ), (∀ σ, |g σ| ≤ h σ) → |∫ σ, g σ ∂μ| ≤ ∫ σ, h σ ∂μ :=
    fun μ _ g h hgh => (abs_integral_le_integral_abs (μ := μ) (f := g)).trans
      (integral_mono (Integrable.of_finite (f := fun σ => |g σ|)) (Integrable.of_finite (f := h))
        (fun σ => hgh σ))
  have hn0 : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have b1 : ∀ r r' : R, |∫ σ : R → κ, c (σ r) (σ r') * f σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted E)| ≤
      ∫ σ : R → κ, |f σ| * m (σ r) (σ r') ∂(Measure.pi fun _ : R => Measure.count.tilted E) :=
    fun r r' => hbd _ _ _ fun σ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hcm _ _) (abs_nonneg _)
  have b2 : ∀ r : R, |∫ σ : Option R → κ, f (fun i => σ (some i)) * c (σ (some r)) (σ none)
        ∂(Measure.pi fun _ : Option R => Measure.count.tilted E)| ≤
      ∫ σ : Option R → κ, |f (fun i => σ (some i))| * m (σ (some r)) (σ none)
        ∂(Measure.pi fun _ : Option R => Measure.count.tilted E) := fun r =>
    hbd _ _ _ fun σ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcm _ _) (abs_nonneg _)
  have b3 : ∀ r : R, |∫ σ : Option R → κ, f (fun i => σ (some i)) * c (σ none) (σ (some r))
        ∂(Measure.pi fun _ : Option R => Measure.count.tilted E)| ≤
      ∫ σ : Option R → κ, |f (fun i => σ (some i))| * m (σ none) (σ (some r))
        ∂(Measure.pi fun _ : Option R => Measure.count.tilted E) := fun r =>
    hbd _ _ _ fun σ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcm _ _) (abs_nonneg _)
  have b4 : |∫ σ : Option (Option R) → κ, f (fun i => σ (some (some i))) *
        c (σ (some none)) (σ none)
        ∂(Measure.pi fun _ : Option (Option R) => Measure.count.tilted E)| ≤
      ∫ σ : Option (Option R) → κ, |f (fun i => σ (some (some i)))| *
        m (σ (some none)) (σ none)
        ∂(Measure.pi fun _ : Option (Option R) => Measure.count.tilted E) :=
    hbd _ _ _ fun σ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcm _ _) (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine Finset.abs_sum_le_sum_of_abs_le _ fun r _ => ?_
    refine Finset.abs_sum_le_sum_of_abs_le _ fun r' _ => ?_
    by_cases h : r = r'
    · simp [h]
    · simpa [h] using b1 r r'
  · rw [abs_mul, abs_of_nonneg hn0]
    refine mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_of_abs_le _ fun r _ =>
      (abs_add_le _ _).trans (add_le_add (b2 r) (b3 r))) hn0
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left b4 (by positivity)

omit [DecidableEq R] [DecidableEq κ] [Fintype R] in
/-- **Constants under the replica average.** The kernel sums with coefficients outside the replica
integral are the replica average of the kernel sum: for any finite measure `μ` on the replicas,
`∑_{l,k} c_{lk} ⟨T_{lk} f⟩ - ∑_l c_{ll} ⟨X_l f⟩ = ⟨(∑_{l,k} c_{lk} T_{lk} - ∑_l c_{ll} X_l) f⟩`. -/
theorem sum_mul_integral_eq_integral_sum [Finite R] (μ : Measure (R → κ)) [IsFiniteMeasure μ]
    (c : κ → κ → ℝ) (T : κ → κ → (R → κ) → ℝ) (X : κ → (R → κ) → ℝ) (f : (R → κ) → ℝ) :
    ∑ l, ∑ k, c l k * ∫ σ, T l k σ * f σ ∂μ - ∑ l, c l l * ∫ σ, X l σ * f σ ∂μ =
      ∫ σ, (∑ l, ∑ k, c l k * T l k σ - ∑ l, c l l * X l σ) * f σ ∂μ := by
  symm
  simp only [sub_mul, Finset.sum_mul, mul_assoc]
  simp (disch := first | exact Integrable.of_finite |
      (intro _ _; exact Integrable.of_finite)) only [integral_sub, integral_finsetSum,
    integral_const_mul]

end Integrated

section Holder

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty κ]

omit [DecidableEq κ] [Fintype κ] in
/-- **Hölder for a pair average against `α d + β`.** For `α ≥ 0` and a nonnegative kernel `d`,
`𝔼⟨|F| (α d(σ_i,σ_j) + β)⟩ ≤ α (𝔼⟨|F|^p⟩)^{1/p} (𝔼⟨d^r⟩)^{1/r} + β 𝔼⟨|F|⟩`. -/
theorem integral_integral_pair_holder_affine [Finite κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → κ → ℝ) (hE : ∀ a, Measurable fun ω => E ω a) {e : R → ι} (he : Function.Injective e)
    {i j : ι} (hij : i ≠ j) (F : (R → κ) → ℝ) (d : κ → κ → ℝ) (hd : ∀ a b, 0 ≤ d a b)
    {α β : ℝ} (hα : 0 ≤ α) {p r : ℝ} (hpr : p.HolderConjugate r) :
    ∫ ω, ∫ σ : ι → κ, |F (fun s => σ (e s))| * (α * d (σ i) (σ j) + β)
        ∂(Measure.pi fun _ : ι => Measure.count.tilted (E ω)) ∂μ ≤
      α * ((∫ ω, ∫ σ : R → κ, |F σ| ^ p ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω))
          ∂μ) ^ (1 / p) *
        (∫ ω, ∫ τ : Fin 2 → κ, d (τ 0) (τ 1) ^ r
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E ω)) ∂μ) ^ (1 / r)) +
      β * ∫ ω, ∫ σ : R → κ, |F σ| ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) ∂μ := by
  have hsplit : ∀ ω, ∫ σ : ι → κ, |F (fun s => σ (e s))| * (α * d (σ i) (σ j) + β)
        ∂(Measure.pi fun _ : ι => Measure.count.tilted (E ω)) =
      α * ∫ σ : ι → κ, |F (fun s => σ (e s))| * d (σ i) (σ j)
        ∂(Measure.pi fun _ : ι => Measure.count.tilted (E ω)) +
      β * ∫ σ : R → κ, |F σ| ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) := fun ω => by
    have h1 : ∫ σ : ι → κ, |F (fun s => σ (e s))|
        ∂(Measure.pi fun _ : ι => Measure.count.tilted (E ω)) =
        ∫ σ : R → κ, |F σ| ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) :=
      integral_pi_comp_injective (Measure.count.tilted (E ω)) he (fun σ => |F σ|)
        (measurable_of_finite _).aestronglyMeasurable
    rw [← h1, ← integral_const_mul, ← integral_const_mul, ← integral_add Integrable.of_finite
      Integrable.of_finite]
    exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  simp_rw [hsplit]
  have i1 : Integrable (fun ω => ∫ σ : ι → κ, |F (fun s => σ (e s))| * d (σ i) (σ j)
      ∂(Measure.pi fun _ : ι => Measure.count.tilted (E ω))) μ :=
    integrable_integral_pi_count_tilted_det (fun a => (hE a).aemeasurable) _
  have i2 : Integrable (fun ω => ∫ σ : R → κ, |F σ|
      ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω))) μ :=
    integrable_integral_pi_count_tilted_det (fun a => (hE a).aemeasurable) _
  rw [integral_add (i1.const_mul α) (i2.const_mul β), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (integral_integral_pair_holder_prob μ
    (fun ω => Measure.count.tilted (E ω)) he hij (f := fun _ => F) hd hpr
    (ae_of_all _ fun _ => .of_discrete)
    (integrable_integral_pi_count_tilted_det (fun a => (hE a).aemeasurable) _)
    (ae_of_all _ fun _ => .of_discrete)
    (integrable_integral_pi_count_tilted_det (fun a => (hE a).aemeasurable) _)) hα) le_rfl

omit [DecidableEq κ] in
/-- **The disorder-averaged bound for `𝔼⟨fΘ⟩`.** If the kernels satisfy `|c ω a b| ≤ α d a b + β`
(`d ≥ 0`, `α, β ≥ 0`), then
`|𝔼⟨fΘ_{c ω}⟩| ≤ (4 n² + n) (α (𝔼⟨|f|^p⟩)^{1/p} (𝔼⟨d(σ_1,σ_2)^r⟩)^{1/r} + β 𝔼⟨|f|⟩)`,
the replica estimate behind Talagrand's (2.40). -/
theorem abs_integral_integral_theta_le [DecidableEq κ] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Ω → κ → ℝ) (hE : ∀ a, Measurable fun ω => E ω a)
    (c : Ω → κ → κ → ℝ) (d : κ → κ → ℝ) (hd : ∀ a b, 0 ≤ d a b) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hcm : ∀ ω a b, |c ω a b| ≤ α * d a b + β) (f : (R → κ) → ℝ) {p r : ℝ}
    (hpr : p.HolderConjugate r) :
    |∫ ω, ∫ σ : R → κ, (∑ l, ∑ k, c ω l k * (((∑ r, if σ r = l then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted (E ω)).real {l}) *
        ((∑ r, if σ r = k then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted (E ω)).real {k}) -
        Fintype.card R * (Measure.count.tilted (E ω)).real {l} *
          ((if l = k then 1 else 0) - (Measure.count.tilted (E ω)).real {k})) -
      ∑ l, c ω l l * ((∑ r, if σ r = l then (1 : ℝ) else 0) -
          Fintype.card R * (Measure.count.tilted (E ω)).real {l})) * f σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) ∂μ| ≤
    (4 * (Fintype.card R : ℝ) ^ 2 + Fintype.card R) *
      (α * ((∫ ω, ∫ σ : R → κ, |f σ| ^ p ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω))
          ∂μ) ^ (1 / p) *
        (∫ ω, ∫ τ : Fin 2 → κ, d (τ 0) (τ 1) ^ r
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E ω)) ∂μ) ^ (1 / r)) +
      β * ∫ ω, ∫ σ : R → κ, |f σ| ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) ∂μ) := by
  classical
  set U : ℝ := α * ((∫ ω, ∫ σ : R → κ, |f σ| ^ p
      ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) ∂μ) ^ (1 / p) *
    (∫ ω, ∫ τ : Fin 2 → κ, d (τ 0) (τ 1) ^ r
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E ω)) ∂μ) ^ (1 / r)) +
    β * ∫ ω, ∫ σ : R → κ, |f σ| ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) ∂μ
  -- one pair of distinct replicas among any family that contains the replicas of `f`
  have hpair {ι : Type v} [Fintype ι] {e : R → ι} (he : Function.Injective e) {i j : ι}
      (hij : i ≠ j) :
      Integrable (fun ω => ∫ σ : ι → κ, |f (fun s => σ (e s))| * (α * d (σ i) (σ j) + β)
        ∂(Measure.pi fun _ : ι => Measure.count.tilted (E ω))) μ ∧
      ∫ ω, ∫ σ : ι → κ, |f (fun s => σ (e s))| * (α * d (σ i) (σ j) + β)
        ∂(Measure.pi fun _ : ι => Measure.count.tilted (E ω)) ∂μ ≤ U :=
    ⟨integrable_integral_pi_count_tilted_det (fun a => (hE a).aemeasurable) _,
      integral_integral_pair_holder_affine μ E hE he hij f d hd hα hpr⟩
  have hs := Option.some_injective R
  have hD := hpair ((Option.some_injective _).comp hs) (Option.some_ne_none (none : Option R))
  have hU : 0 ≤ U := (integral_nonneg fun ω => integral_nonneg fun σ =>
    mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hα (hd _ _)) hβ)).trans hD.2
  have hA (r r' : R) :
      Integrable (fun ω => if r = r' then 0 else ∫ σ : R → κ, |f σ| * (α * d (σ r) (σ r') + β)
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω))) μ ∧
      ∫ ω, (if r = r' then 0 else ∫ σ : R → κ, |f σ| * (α * d (σ r) (σ r') + β)
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω))) ∂μ ≤ U := by
    by_cases h : r = r'
    · simpa [h] using hU
    · simpa only [h, ite_false, id] using hpair Function.injective_id h
  have hB (r : R) := hpair hs (Option.some_ne_none r)
  have hC (r : R) := hpair hs (Option.some_ne_none r).symm
  have hAi := integrable_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun r' _ => (hA r r').1
  have hBi := (integrable_finsetSum Finset.univ fun r _ => (hB r).1.add (hC r).1).const_mul
    (Fintype.card R : ℝ)
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun ω =>
    abs_nonneg _) ((hAi.add hBi).add (hD.1.const_mul _))
    (ae_of_all _ fun ω => abs_integral_theta_le (E ω) (c ω) _ (hcm ω) f))).trans ?_
  rw [integral_add' (hAi.add hBi) (hD.1.const_mul _), integral_add' hAi hBi, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun r _ => (hB r).1.add (hC r).1,
    integral_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => (hA r r').1]
  simp_rw [fun r => integral_finsetSum Finset.univ fun r' _ => (hA r r').1]
  have h₁ := Finset.sum_le_card_nsmul Finset.univ _ _ fun r _ =>
    Finset.sum_le_card_nsmul Finset.univ _ _ fun r' _ => (hA r r').2
  have h₂ := Finset.sum_le_card_nsmul Finset.univ _ _ fun r _ =>
    (integral_add (hB r).1 (hC r).1).trans_le (add_le_add (hB r).2 (hC r).2)
  simp only [Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
  have h₄ := mul_le_mul_of_nonneg_left hD.2
    (by positivity : (0 : ℝ) ≤ Fintype.card R * (Fintype.card R + 1))
  exact (add_le_add (add_le_add h₁ h₃) h₄).trans_eq (by ring)

omit [DecidableEq κ] [Fintype κ] in
/-- **Comparison of finite Gibbs averages for site energies at bounded distance.** If
`|E₁ ω a - E₀ ω a| ≤ C`, the disorder average of an `R`-replica Gibbs average of `g ≥ 0` under
`E₁` is at most `exp (2 |R| C)` times that under `E₀`. -/
theorem integral_integral_count_tilted_le_exp_mul [Finite κ] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E₀ E₁ : Ω → κ → ℝ) (hE₀ : ∀ a, Measurable fun ω => E₀ ω a)
    (hE₁ : ∀ a, Measurable fun ω => E₁ ω a) {C : ℝ} (hC : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ C)
    (g : (R → κ) → ℝ) (hg : ∀ σ, 0 ≤ g σ) :
    ∫ ω, ∫ σ : R → κ, g σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E₁ ω)) ∂μ ≤
      Real.exp (2 * Fintype.card R * C) *
        ∫ ω, ∫ σ : R → κ, g σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E₀ ω)) ∂μ := by
  classical
  have := Fintype.ofFinite κ
  have hm : ∀ E : Ω → κ → ℝ, (∀ a, Measurable fun ω => E ω a) →
      Measurable fun p : Ω × κ => E p.1 p.2 := fun E hE =>
    measurable_from_prod_countable_left (fun a => hE a)
  refine integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le (μ := Measure.count) (ι := R)
    (P := μ) (E₀ := E₀) (E₁ := E₁) (hm E₀ hE₀) (hm E₁ hE₁)
    (B := fun ω => ∑ a, |E₀ ω a| + ∑ a, |E₁ ω a|) (fun ω a => ?_) hC
    (G := fun _ σ => g σ) ((measurable_of_finite g).comp measurable_snd) (M := ∑ σ, |g σ|)
    (fun _ σ => hg σ)
    (fun _ σ => ?_)
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun a => |E₀ ω a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun σ => |g σ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ σ))

omit [DecidableEq κ] [Fintype κ] in
/-- A bounded random replica observable `g ω` has an integrable Gibbs average over a measurable
random Gibbs state that depends on two independent environments, and the average over the second
environment is integrable in the first. -/
theorem integrable_integral_integral_count_tilted [Finite κ] {Ω₀ Ξ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ξ] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (P : Measure Ξ) [IsFiniteMeasure P]
    (E : Ω₀ → Ξ → κ → ℝ) (hE : ∀ a, Measurable fun z : Ω₀ × Ξ => E z.1 z.2 a) {ι' : Type*}
    [Fintype ι'] (g : Ω₀ → (ι' → κ) → ℝ) (hg : ∀ σ, Measurable fun ω => g ω σ)
    {C : ℝ} (hgb : ∀ ω σ, |g ω σ| ≤ C) :
    Integrable (fun ω => ∫ ξ, ∫ σ, g ω σ ∂(Measure.pi fun _ : ι' =>
      Measure.count.tilted (E ω ξ)) ∂P) P₀ := by
  have hm : Measurable fun z : Ω₀ × Ξ => ∫ σ, g z.1 σ ∂(Measure.pi fun _ : ι' =>
      Measure.count.tilted (E z.1 z.2)) :=
    measurable_integral_pi_count_tilted (R := ι') (g := fun (z : Ω₀ × Ξ) (a : κ) => E z.1 z.2 a)
      (Θ := fun (z : Ω₀ × Ξ) (σ : ι' → κ) => g z.1 σ) hE
      (fun σ => (hg σ).comp measurable_fst)
  have hI : Integrable (fun z : Ω₀ × Ξ => ∫ σ, g z.1 σ ∂(Measure.pi fun _ : ι' =>
      Measure.count.tilted (E z.1 z.2))) (P₀.prod P) :=
    Integrable.of_bound (C := C) hm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact abs_integral_pi_count_tilted_le _ fun σ => hgb _ σ)
  exact hI.integral_prod_left

omit [DecidableEq κ] [Fintype κ] in
/-- **Comparison of nested disorder-averaged Gibbs averages.** If the site energies of two random
Gibbs states, depending on two independent environments `ω, ξ`, differ by at most `C`, then for a
bounded nonnegative observable `g ω` of `|R|` replicas the average over `(ω, ξ)` under the second
is at most `exp (2 |R| C)` times that under the first. -/
theorem integral_integral_integral_count_tilted_le_exp_mul [Finite κ] {Ω₀ Ξ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (P : Measure Ξ) [IsProbabilityMeasure P] (E₀ E₁ : Ω₀ → Ξ → κ → ℝ)
    (hE₀ : ∀ a, Measurable fun z : Ω₀ × Ξ => E₀ z.1 z.2 a)
    (hE₁ : ∀ a, Measurable fun z : Ω₀ × Ξ => E₁ z.1 z.2 a) {C : ℝ}
    (hC : ∀ ω ξ a, |E₁ ω ξ a - E₀ ω ξ a| ≤ C) (g : Ω₀ → (R → κ) → ℝ)
    (hg : ∀ σ, Measurable fun ω => g ω σ) (hg0 : ∀ ω σ, 0 ≤ g ω σ) {M : ℝ}
    (hgM : ∀ ω σ, g ω σ ≤ M) :
    ∫ ω, ∫ ξ, ∫ σ, g ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E₁ ω ξ)) ∂P ∂P₀ ≤
      Real.exp (2 * Fintype.card R * C) *
        ∫ ω, ∫ ξ, ∫ σ, g ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E₀ ω ξ)) ∂P ∂P₀ := by
  have hgb : ∀ ω σ, |g ω σ| ≤ M := fun ω σ => by
    rw [abs_of_nonneg (hg0 ω σ)]
    exact hgM ω σ
  rw [← integral_const_mul]
  refine integral_mono (integrable_integral_integral_count_tilted P₀ P E₁ hE₁ g hg hgb)
    ((integrable_integral_integral_count_tilted P₀ P E₀ hE₀ g hg hgb).const_mul _) fun ω => ?_
  exact integral_integral_count_tilted_le_exp_mul P (E₀ ω) (E₁ ω)
    (fun a => (hE₀ a).comp (measurable_const.prodMk measurable_id))
    (fun a => (hE₁ a).comp (measurable_const.prodMk measurable_id)) (hC ω) (g ω) (hg0 ω)

omit [DecidableEq κ] [Fintype κ] in
/-- **Moments of a bounded observable.** For `0 ≤ h ≤ M` and `p ≥ 0`, the average of `h ^ p`
over a random Gibbs state is at most `M ^ p`. -/
theorem integral_integral_rpow_count_tilted_le [Finite κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → κ → ℝ) {ι' : Type*} [Fintype ι'] (h : (ι' → κ) → ℝ) {M p : ℝ} (hp : 0 ≤ p)
    (h0 : ∀ σ, 0 ≤ h σ) (hM : ∀ σ, h σ ≤ M) :
    ∫ ω, ∫ σ, h σ ^ p ∂(Measure.pi fun _ : ι' => Measure.count.tilted (E ω)) ∂μ ≤ M ^ p := by
  have hb : ∀ σ, |h σ ^ p| ≤ M ^ p := fun σ => by
    rw [abs_of_nonneg (Real.rpow_nonneg (h0 σ) p)]
    exact Real.rpow_le_rpow (h0 σ) (hM σ) hp
  have hin : ∀ ω, ∫ σ, h σ ^ p ∂(Measure.pi fun _ : ι' => Measure.count.tilted (E ω)) ≤ M ^ p :=
    fun ω => (le_abs_self _).trans (abs_integral_pi_count_tilted_le _ hb)
  calc _ ≤ ∫ _ω, M ^ p ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun σ =>
          Real.rpow_nonneg (h0 σ) p) (integrable_const _) (ae_of_all _ hin)
    _ = M ^ p := by simp

end Holder

end MeasureTheory

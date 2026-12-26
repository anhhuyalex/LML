/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polynomial growth on finite products of seminormed groups

For configurations `σ : R → E` of finitely many points of a seminormed group, these are pointwise
bounds by the product weight `∏ i, (1 + ‖σ i‖) ^ n`. They let a function of polynomial growth in
one coordinate, a sum or product of such functions, or a function of a sub-configuration be
dominated by one product weight. The `exp` forms bound `exp (∑ i, e (σ i))` replica by replica
when `e x ≤ A + B ‖x‖ - κ ‖x‖²` (a *confining* energy).

Norm versions are stated for seminormed groups (and rings for products); the `abs_*` versions are
their real corollaries. They are used for integrability of replica observables against Gibbs
measures with Gaussian tails (`ForMathlib/Probability/Gibbs/ReplicaConfined.lean`).
-/

@[expose] public section

variable {E : Type*} [SeminormedAddCommGroup E] {R : Type*} [Fintype R]
  {G : Type*} [SeminormedAddCommGroup G]

/-- The product weight of confined energies is bounded replica by replica. -/
theorem exp_sum_le_prod_of_confining {κ A B : ℝ} {e : E → ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) (σ : R → E) :
    Real.exp (∑ i, e (σ i)) ≤ ∏ i, Real.exp A * Real.exp (B * ‖σ i‖ - κ * ‖σ i‖ ^ 2) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← add_sub_assoc]
  exact hconf _

/-- The polynomial weight of one replica is at most the product of the weights of all replicas. -/
theorem one_add_norm_pow_le_prod (σ : R → E) (n : ℕ) (i : R) :
    (1 + ‖σ i‖) ^ n ≤ ∏ j, (1 + ‖σ j‖) ^ n := by
  have h1le : ∀ j, (1 : ℝ) ≤ (1 + ‖σ j‖) ^ n := fun j =>
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (zero_le_one.trans (h1le i))
    (Finset.one_le_prod₀ (s := Finset.univ.erase i) fun j _ => h1le j)

/-- A sum over replicas of terms of polynomial growth, valued in any seminormed group, grows at
most polynomially in each replica. -/
theorem norm_sum_le_mul_prod_one_add_norm_pow {f : E → G} {L : ℝ} {n : ℕ}
    (hf : ∀ x, ‖f x‖ ≤ L * (1 + ‖x‖) ^ n) (σ : R → E) :
    ‖∑ i, f (σ i)‖ ≤ L * Fintype.card R * ∏ i, (1 + ‖σ i‖) ^ n := by
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hf 0)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (hf (σ i)).trans
    (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n i) hL)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- A sum over replicas of terms of polynomial growth grows at most polynomially in each
replica. -/
theorem abs_sum_le_mul_prod_one_add_norm_pow {f : E → ℝ} {L : ℝ} {n : ℕ}
    (hf : ∀ x, |f x| ≤ L * (1 + ‖x‖) ^ n) (σ : R → E) :
    |∑ i, f (σ i)| ≤ L * Fintype.card R * ∏ i, (1 + ‖σ i‖) ^ n :=
  by simpa only [Real.norm_eq_abs] using
    norm_sum_le_mul_prod_one_add_norm_pow (f := f) (by simpa only [Real.norm_eq_abs] using hf) σ

/-- A one-replica observable of polynomial growth, valued in any seminormed group, evaluated at
one replica, grows polynomially in the replicas. -/
theorem norm_comp_eval_le_prod {f : E → G} {L : ℝ} {n : ℕ}
    (hf : ∀ x, ‖f x‖ ≤ L * (1 + ‖x‖) ^ n) (σ : R → E) (i : R) :
    ‖f (σ i)‖ ≤ L * ∏ j, (1 + ‖σ j‖) ^ n := by
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hf 0)
  exact (hf (σ i)).trans (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n i) hL)

/-- A one-replica observable of polynomial growth, evaluated at one replica, grows polynomially
in the replicas. -/
theorem abs_comp_eval_le_prod {f : E → ℝ} {L : ℝ} {n : ℕ}
    (hf : ∀ x, |f x| ≤ L * (1 + ‖x‖) ^ n) (σ : R → E) (i : R) :
    |f (σ i)| ≤ L * ∏ j, (1 + ‖σ j‖) ^ n :=
  by simpa only [Real.norm_eq_abs] using
    norm_comp_eval_le_prod (f := f) (by simpa only [Real.norm_eq_abs] using hf) σ i

/-- A function of polynomial growth is bounded on the unit ball. -/
theorem norm_le_mul_two_pow_of_norm_le_one {f : E → G} {L : ℝ} {n : ℕ}
    (hf : ∀ x, ‖f x‖ ≤ L * (1 + ‖x‖) ^ n) {x : E} (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ L * 2 ^ n := by
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hf 0)
  exact (hf x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) n) hL)

/-- Subtracting a constant from a replica observable of polynomial growth keeps the growth bound,
with the norm of the constant added to the factor. -/
theorem norm_sub_const_le_mul_prod_one_add_norm_pow {σ : R → E} {a : G} (c : G) {C : ℝ} {m : ℕ}
    (ha : ‖a‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) : ‖a - c‖ ≤ (C + ‖c‖) * ∏ i, (1 + ‖σ i‖) ^ m := by
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ha (le_mul_of_one_le_right (norm_nonneg c)
    (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))))

/-- The growth bounds of two replica observables multiply; the observables take values in any
non-unital seminormed ring. -/
theorem norm_mul_le_mul_prod_one_add_norm_pow {A : Type*} [NonUnitalSeminormedRing A]
    {σ : R → E} {a b : A} {C D : ℝ} {m n : ℕ}
    (ha : ‖a‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) (hb : ‖b‖ ≤ D * ∏ i, (1 + ‖σ i‖) ^ n) :
    ‖a * b‖ ≤ C * D * ∏ i, (1 + ‖σ i‖) ^ (m + n) := by
  simp only [pow_add, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- The growth bounds of two replica observables multiply. -/
theorem abs_mul_le_mul_prod_one_add_norm_pow {σ : R → E} {a b C D : ℝ} {m n : ℕ}
    (ha : |a| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) (hb : |b| ≤ D * ∏ i, (1 + ‖σ i‖) ^ n) :
    |a * b| ≤ C * D * ∏ i, (1 + ‖σ i‖) ^ (m + n) :=
  by simpa only [Real.norm_eq_abs] using
    norm_mul_le_mul_prod_one_add_norm_pow (a := a) (b := b)
      (by simpa only [Real.norm_eq_abs] using ha) (by simpa only [Real.norm_eq_abs] using hb)

/-- A product of continuous linear functionals read on any finite family of replicas, possibly
with repetitions, grows polynomially in the replicas. -/
theorem norm_prod_apply_le_prod_one_add_norm_pow {𝕜 F I : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype I] (L : I → F →L[𝕜] 𝕜)
    (σ : R → F) (a : I → R) :
    ‖∏ z, L z (σ (a z))‖ ≤ (∏ z, ‖L z‖) * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I := by
  have hb (z : I) : ‖L z (σ (a z))‖ ≤ ‖L z‖ * ∏ k, (1 + ‖σ k‖) ^ 1 := by
    refine ((L z).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (le_add_of_nonneg_left zero_le_one).trans
      (by simpa only [pow_one] using one_add_norm_pow_le_prod σ 1 (a z))
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun z _ => hb z).trans_eq ?_
  simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow]

/-- A product of one coordinate `j` of Euclidean replicas, read on any finite family of replicas
with repetitions, has polynomial growth of degree the number of factors. -/
theorem abs_prod_apply_le_prod_one_add_norm_pow {ι I : Type*} [Fintype ι] [Fintype I]
    (x : R → EuclideanSpace ℝ ι) {j : ι} (a : I → R) :
    |∏ z, x (a z) j| ≤ 1 * ∏ k, (1 + ‖x k‖) ^ Fintype.card I := by
  have h := norm_prod_apply_le_prod_one_add_norm_pow (𝕜 := ℝ)
    (fun _ : I => EuclideanSpace.proj (𝕜 := ℝ) j) x a
  refine (Real.norm_eq_abs _ ▸ h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le y j

/-- A replica observable of polynomial growth, valued in any real normed space, scaled by the
product weight of confined energies is dominated by a product of one-replica functions. -/
theorem norm_exp_sum_smul_le_of_confining {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {κ A B : ℝ} {e : E → ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) {σ : R → E} {a : V} {C : ℝ} {m : ℕ}
    (ha : ‖a‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) :
    ‖Real.exp (∑ i, e (σ i)) • a‖ ≤
      C * ∏ i, Real.exp A * ((1 + ‖σ i‖) ^ m * Real.exp (B * ‖σ i‖ - κ * ‖σ i‖ ^ 2)) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine (mul_le_mul ha (exp_sum_le_prod_of_confining hconf σ) (Real.exp_pos _).le
    ((norm_nonneg _).trans ha)).trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by ring)

/-- A replica observable of polynomial growth times the product weight of confined energies is
dominated by a product of one-replica functions. -/
theorem abs_mul_exp_sum_le_of_confining {κ A B : ℝ} {e : E → ℝ}
    (hconf : ∀ x, e x ≤ A + B * ‖x‖ - κ * ‖x‖ ^ 2) {σ : R → E} {a C : ℝ} {m : ℕ}
    (ha : |a| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) :
    |a * Real.exp (∑ i, e (σ i))| ≤
      C * ∏ i, Real.exp A * ((1 + ‖σ i‖) ^ m * Real.exp (B * ‖σ i‖ - κ * ‖σ i‖ ^ 2)) := by
  simpa only [smul_eq_mul, mul_comm (Real.exp _), Real.norm_eq_abs] using
    norm_exp_sum_smul_le_of_confining (a := a) hconf (by simpa only [Real.norm_eq_abs] using ha)

/-- A replica observable of polynomial growth, valued in any seminormed group, read on distinct
replicas of a larger system through a norm-nonincreasing map, keeps its growth bound. -/
theorem norm_comp_le_prod_of_injective {E' R' : Type*} [SeminormedAddCommGroup E'] [Fintype R']
    {F : (R → E) → G} {C : ℝ} {m : ℕ} (hF : ∀ σ, ‖F σ‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    {g : E' → E} (hg : ∀ y, ‖g y‖ ≤ ‖y‖) {e : R → R'} (he : Function.Injective e) (σ : R' → E') :
    ‖F fun i => g (σ (e i))‖ ≤ |C| * ∏ j, (1 + ‖σ j‖) ^ m := by
  classical
  refine (hF _).trans (mul_le_mul (le_abs_self C) ?_
    (Finset.prod_nonneg fun _ _ => by positivity) (abs_nonneg C))
  exact Finset.prod_le_prod_of_injOn₀ e he.injOn (Finset.subset_univ _)
    (fun i _ => pow_le_pow_left₀ (by positivity) (add_le_add_right (hg _) 1) _)
    (fun _ _ => by positivity) fun _ _ _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

/-- A replica observable of polynomial growth, read on distinct replicas of a larger system
through a norm-nonincreasing map, keeps its growth bound. -/
theorem abs_comp_le_prod_of_injective {E' R' : Type*} [SeminormedAddCommGroup E'] [Fintype R']
    {F : (R → E) → ℝ} {C : ℝ} {m : ℕ} (hF : ∀ σ, |F σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    {g : E' → E} (hg : ∀ y, ‖g y‖ ≤ ‖y‖) {e : R → R'} (he : Function.Injective e) (σ : R' → E') :
    |F fun i => g (σ (e i))| ≤ |C| * ∏ j, (1 + ‖σ j‖) ^ m :=
  by simpa only [Real.norm_eq_abs] using
    norm_comp_le_prod_of_injective (F := F) (by simpa only [Real.norm_eq_abs] using hF) hg he σ

/-- A replica observable valued in any seminormed group, pulled back along `some` to `|R| + 1`
replicas, keeps its growth bound. -/
theorem norm_comp_some_le_prod {F : (R → E) → G} {C : ℝ} {m : ℕ}
    (hF : ∀ σ, ‖F σ‖ ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) (σ : Option R → E) :
    ‖F fun j => σ (some j)‖ ≤ C * ∏ o, (1 + ‖σ o‖) ^ m := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF 0))
    (Finset.prod_pos fun _ _ => by positivity)
  simpa only [abs_of_nonneg hC, id] using
    norm_comp_le_prod_of_injective hF (g := id) (fun _ => le_rfl) (Option.some_injective R) σ

/-- A replica observable pulled back along `some` to `|R| + 1` replicas keeps its growth bound. -/
theorem abs_comp_some_le_prod {F : (R → E) → ℝ} {C : ℝ} {m : ℕ}
    (hF : ∀ σ, |F σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) (σ : Option R → E) :
    |F fun j => σ (some j)| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m :=
  by simpa only [Real.norm_eq_abs] using
    norm_comp_some_le_prod (F := F) (by simpa only [Real.norm_eq_abs] using hF) σ

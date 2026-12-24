/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.EmpiricalVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapHighMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RemovedTermMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.JointReplicaLaw

/-!
# Higher moments of the empirical variance of `u'` (Talagrand Section 2.5, Theorem 2.5.2)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, Theorem 2.5.2,
Eqs. (2.99)--(2.106).

For the `s`-interpolating Hamiltonian (2.76) on `N + 1` spins and `M` constraints at any
`s ∈ [0, 1]`, under assumption (2.7) and small load `α K(D) ≤ 1`, any solution `(q, r)` of (2.68)
satisfies
$$\forall k \ge 0, \quad
  \nu_s\!\left(\left(\frac{1}{N + 1} \sum_{j < M}
    u'(S_{j, s}^1) u'(S_{j, s}^2) - r\right)^{2k}\right)
  \le \left(\frac{\alpha k L}{N + 1}\right)^k$$
(with the `k = 0` power understood as `1`).

The proof inducts on `k` over the normalized constraint partial sums (`M + 1` constraints):
$$C_n(\sigma) = \frac{1}{M + 1} \sum_{j \ge n}
  \left(u'(S_{j, s}(\sigma^0))\,u'(S_{j, s}(\sigma^1)) - \widehat{r}\right),
  \quad n : \mathrm{Fin}(M + 1),$$
showing $\nu_s(C_n^{2k}) \le (k L / (M + 1))^k$, then scales by $\alpha^{2k}$ via the identity
$$\alpha^{2k} \left(\frac{k L}{M + 1}\right)^k
  = \left(\frac{\alpha k L}{N + 1}\right)^k, \quad \alpha = \frac{M + 1}{N + 1}.$$
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### Pointwise partial-constraint bounds and row-swap symmetry -/

/-- Each constraint-derivative deviation `u'(S₀) u'(S₁) - r̂` has modulus at most `2 |D|²` when
`|u'| ≤ |D|` and `0 ≤ r̂ ≤ |D|²`. -/
private lemma abs_deriv_mul_sub_rhat_le {u : ℝ → ℝ} {D rhat : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ |D|) (hrhat : rhat ∈ Icc (0 : ℝ) (|D| ^ 2)) (x₀ x₁ : ℝ) :
    |deriv u x₀ * deriv u x₁ - rhat| ≤ 2 * |D| ^ 2 := by
  have hprod : |deriv u x₀ * deriv u x₁| ≤ |D| ^ 2 := abs_mul_le_sq_of_abs_le (hD₁ x₀) (hD₁ x₁)
  have hsub := abs_sub (deriv u x₀ * deriv u x₁) rhat
  rw [abs_of_nonneg hrhat.1] at hsub
  linarith [hrhat.2]

/-- Any normalized partial sum `(M + 1)⁻¹ ∑ j ∈ S, (u'(S^0_j) u'(S^1_j) - r̂)` over a subset
`S ⊆ Finset.univ` of `Fin (M + 1)` has modulus at most `2 |D|²`. -/
private lemma abs_partial_constraint_sub_le {M : ℕ} {u : ℝ → ℝ} {D rhat : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ |D|) (hrhat : rhat ∈ Icc (0 : ℝ) (|D| ^ 2))
    (S : Finset (Fin (M + 1))) (v₀ v₁ : Fin (M + 1) → ℝ) :
    |((M + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ S, (deriv u (v₀ j) * deriv u (v₁ j) - rhat)| ≤ 2 * |D| ^ 2 := by
  exact Finset.abs_inv_natCast_mul_sum_le (card_finset_fin_le S) (by positivity)
    fun j _ => abs_deriv_mul_sub_rhat_le hD₁ hrhat (v₀ j) (v₁ j)

/-- **Row-swap invariance of any measurable constraint-field observable** under
`(interpConstraintDisorderSwap j₁ j₂, interpConstraintStateSwap j₁ j₂)`. -/
private lemma integral_interpolating_constraint_swap
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (j₁ j₂ : Fin (M + 1))
    {Ψ : (Fin 2 → Fin (M + 1) → ℝ) → ℝ} (hΨ_m : Measurable Ψ) :
    let P_g := Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
    let S_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (j : Fin (M + 1)) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ j : Fin (M + 1), u (S_fn ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let ν_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :=
      μ_s.tilted (E_s ω)
    ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        Ψ (fun l j => S_fn ω (σ l) (Equiv.swap j₁ j₂ j))
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P =
      ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        Ψ (fun l j => S_fn ω (σ l) j)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P := by
  intro P_g P_z P_z' P μ_s S_fn E_s ν_s
  let Ω := ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu s q r
  have hEb (ω : Ω) (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      E_s ω x ≤ (M + 1 : ℕ) * B + ∑ i : Fin (N + 1), |Real.sqrt (1 - s) * ω.2 i * Real.sqrt r| := by
    refine add_le_add ((Finset.sum_le_sum fun _ _ => hB _).trans_eq (by simp))
      (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_unit_intCast, one_mul, abs_mul, abs_mul]
  have htilted_swap (ω : Ω) :
      ν_s (interpConstraintDisorderSwap j₁ j₂ ω) =
        (ν_s ω).map (interpConstraintStateSwap j₁ j₂) := by
    dsimp only [ν_s]
    rw [map_tilted_measurableEquiv (interpConstraintStateSwap j₁ j₂)
      (measurePreserving_interpConstraintStateSwap j₁ j₂)]
    congr 1; funext x
    dsimp only [Function.comp_apply]
    rw [interpConstraintStateSwap_symm_apply]
    dsimp only [E_s, S_fn, interpConstraintDisorderSwap]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap j₁ j₂)]
    exact Finset.sum_congr rfl fun _ _ => by simp
  let G_id (ω : Ω) (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
    Ψ (fun l j => S_fn ω (σ l) j)
  have hG_m : Measurable fun p : Ω × (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) =>
      G_id p.1 p.2 :=
    hΨ_m.comp (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun j =>
      measurable_interpField_replica_joint (L := N + 1) (M := M + 1) s q j l)
  let I_id (ω : Ω) : ℝ := ∫ σ, G_id ω σ ∂(Measure.pi fun _ : Fin 2 => ν_s ω)
  have hI_m : Measurable I_id :=
    measurable_integral_pi_tilted (μ := μ_s) hEm_joint hG_m
  have hpt_sw (ω : Ω) :
      I_id (interpConstraintDisorderSwap j₁ j₂ ω) =
        ∫ σ, Ψ (fun l j => S_fn ω (σ l) (Equiv.swap j₁ j₂ j))
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) := by
    dsimp only [I_id, G_id]
    rw [htilted_swap ω, integral_pi_map_equiv (ν_s ω) (interpConstraintStateSwap j₁ j₂)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have hS_sw (l : Fin 2) (j : Fin (M + 1)) :
        S_fn (interpConstraintDisorderSwap j₁ j₂ ω)
          (interpConstraintStateSwap j₁ j₂ (σ l)) j =
        S_fn ω (σ l) (Equiv.swap j₁ j₂ j) := by
      dsimp only [S_fn, interpConstraintDisorderSwap]
      simp [interpConstraintStateSwap_apply]
    dsimp only
    simp_rw [hS_sw]
  have hmp := measurePreserving_interpConstraintDisorderSwap (L := N + 1) j₁ j₂
  exact (integral_congr_ae (ae_of_all _ fun ω => (hpt_sw ω).symm)).trans
    (hmp.integral_comp_of_aestronglyMeasurable (g := I_id) hI_m.aestronglyMeasurable)

/-- **Constraint-symmetry identity Eq. (2.101) on `Finset.Ici n`:**
`ν_s(C_n^{2k+2}) = (|Ici n| / (M + 1)) * ν_s((u'(S^0_M) u'(S^1_M) - r̂) C_n^{2k+1})`. -/
private lemma integral_partial_constraint_succ_eq_last
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B D₁ : ℝ}
    (hB : ∀ x, u x ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (s q r rhat : ℝ) (n : Fin (M + 1)) (k : ℕ) :
    let P_g := Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
    let S_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (j : Fin (M + 1)) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ j : Fin (M + 1), u (S_fn ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let ν_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :=
      μ_s.tilted (E_s ω)
    let C_fn (v₀ v₁ : Fin (M + 1) → ℝ) : ℝ :=
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Ici n, (deriv u (v₀ j) * deriv u (v₁ j) - rhat)
    ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        C_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P =
      (((Finset.Ici n).card : ℝ) / ((M + 1 : ℕ) : ℝ)) *
        ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
          (deriv u (S_fn ω (σ 0) (Fin.last M)) * deriv u (S_fn ω (σ 1) (Fin.last M)) - rhat) *
            C_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 1)
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P := by
  intro P_g P_z P_z' P μ_s S_fn E_s ν_s C_fn
  let Ω := ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu s q r
  have hEb (ω : Ω) (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      E_s ω x ≤ (M + 1 : ℕ) * B + ∑ i : Fin (N + 1), |Real.sqrt (1 - s) * ω.2 i * Real.sqrt r| := by
    refine add_le_add ((Finset.sum_le_sum fun _ _ => hB _).trans_eq (by simp))
      (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_unit_intCast, one_mul, abs_mul, abs_mul]
  let C_bnd : ℝ := |D₁| ^ 2 + |rhat|
  have hCbnd0 : 0 ≤ C_bnd := by dsimp only [C_bnd]; positivity
  have hterm_b (v₀ v₁ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
      |deriv u (v₀ j) * deriv u (v₁ j) - rhat| ≤ C_bnd := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [sq]
    exact abs_mul_le_mul_of_abs_le ((hD₁ _).trans (le_abs_self D₁)) ((hD₁ _).trans (le_abs_self D₁))
  have hC_b (v₀ v₁ : Fin (M + 1) → ℝ) : |C_fn v₀ v₁| ≤ C_bnd :=
    Finset.abs_inv_natCast_mul_sum_le (card_finset_fin_le _) hCbnd0 fun j _ => hterm_b v₀ v₁ j
  let Ψ_j (j : Fin (M + 1)) (v : Fin 2 → Fin (M + 1) → ℝ) : ℝ :=
    (deriv u (v 0 j) * deriv u (v 1 j) - rhat) * C_fn (v 0) (v 1) ^ (2 * k + 1)
  have hΨ_m (j : Fin (M + 1)) : Measurable (Ψ_j j) := by
    have hdu (l : Fin 2) (m : Fin (M + 1)) :
        Measurable fun v : Fin 2 → Fin (M + 1) → ℝ => deriv u (v l m) :=
      (measurable_deriv u).comp ((measurable_pi_apply m).comp (measurable_pi_apply l))
    have hCm : Measurable fun v : Fin 2 → Fin (M + 1) → ℝ => C_fn (v 0) (v 1) :=
      (Finset.measurable_sum _ fun m _ =>
        ((hdu 0 m).mul (hdu 1 m)).sub_const rhat).const_mul _
    exact (((hdu 0 j).mul (hdu 1 j)).sub_const rhat).mul (hCm.pow_const (2 * k + 1))
  have hΨ_b (j : Fin (M + 1)) (v : Fin 2 → Fin (M + 1) → ℝ) :
      |Ψ_j j v| ≤ C_bnd ^ (2 * k + 2) := by
    dsimp only [Ψ_j]
    rw [abs_mul, abs_pow]
    calc |deriv u (v 0 j) * deriv u (v 1 j) - rhat| * |C_fn (v 0) (v 1)| ^ (2 * k + 1)
        ≤ C_bnd * C_bnd ^ (2 * k + 1) :=
          mul_le_mul (hterm_b (v 0) (v 1) j)
            (pow_le_pow_left₀ (abs_nonneg _) (hC_b (v 0) (v 1)) (2 * k + 1))
            (pow_nonneg (abs_nonneg _) _) hCbnd0
      _ = C_bnd ^ (2 * k + 2) := (pow_succ' C_bnd (2 * k + 1)).symm
  have hlast_mem : Fin.last M ∈ Finset.Ici n := Finset.mem_Ici.2 (Fin.le_last n)
  have hC_swap {j : Fin (M + 1)} (hj : j ∈ Finset.Ici n) (v₀ v₁ : Fin (M + 1) → ℝ) :
      C_fn (fun m => v₀ (Equiv.swap j (Fin.last M) m))
        (fun m => v₁ (Equiv.swap j (Fin.last M) m)) = C_fn v₀ v₁ := by
    dsimp only [C_fn]; congr 1
    refine Finset.sum_equiv (Equiv.swap j (Fin.last M)) (fun m => ?_) fun _ _ => rfl
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp only [*]
  have hsym_j {j : Fin (M + 1)} (hj : j ∈ Finset.Ici n) :
      (∫ ω, ∫ σ, Ψ_j j (fun l m => S_fn ω (σ l) m) ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P) =
        ∫ ω, ∫ σ, Ψ_j (Fin.last M) (fun l m => S_fn ω (σ l) m)
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P := by
    have hsw := integral_interpolating_constraint_swap (N := N) (M := M) hu hB s q r
      j (Fin.last M) (hΨ_m (Fin.last M))
    rw [← hsw]
    refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun σ => ?_))
    dsimp only [Ψ_j]
    rw [hC_swap hj (S_fn ω (σ 0)) (S_fn ω (σ 1)), Equiv.swap_apply_right]
  let G_j (j : Fin (M + 1)) (ω : Ω)
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
    Ψ_j j (fun l m => S_fn ω (σ l) m)
  have hGj_m (j : Fin (M + 1)) :
      Measurable fun p : Ω × (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) => G_j j p.1 p.2 :=
    (hΨ_m j).comp (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun m =>
      measurable_interpField_replica_joint (L := N + 1) (M := M + 1) s q m l)
  have hint_j (j : Fin (M + 1)) :
      Integrable (fun ω : Ω => ∫ σ, G_j j ω σ ∂(Measure.pi fun _ : Fin 2 => ν_s ω)) P :=
    integrable_integral_pi_tilted (P := P) (μ := μ_s) hEm_joint
      (G := G_j j) (hGj_m j) (M := C_bnd ^ (2 * k + 2))
      (fun ω σ => hΨ_b j (fun l m => S_fn ω (σ l) m))
  have hin_j (j : Fin (M + 1)) (ω : Ω) :
      Integrable (G_j j ω) (Measure.pi fun _ : Fin 2 => ν_s ω) :=
    Integrable.of_bound (Measurable.of_uncurry_left (hGj_m j)).aestronglyMeasurable
      (C_bnd ^ (2 * k + 2))
      (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hΨ_b j (fun l m => S_fn ω (σ l) m))
  have hsum := integral_integral_finset_sum_dep P
    (fun ω => Measure.pi fun _ : Fin 2 => ν_s ω) (Finset.Ici n) G_j
    (fun j _ ω => hin_j j ω) (fun j _ => hint_j j)
  have hpt_σ (ω : Ω) (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      ∑ j ∈ Finset.Ici n, G_j j ω σ =
        ((M + 1 : ℕ) : ℝ) * C_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2) := by
    dsimp only [G_j, Ψ_j]
    rw [← Finset.sum_mul]
    have hsum_c : ∑ j ∈ Finset.Ici n,
        (deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j) - rhat) =
        ((M + 1 : ℕ) : ℝ) * C_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) := by
      dsimp only [C_fn]
      have hM_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hsum_c, pow_succ']; ring
  have hlhs :
      (∫ ω, ∫ σ, (∑ j ∈ Finset.Ici n, G_j j ω σ) ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P) =
        ((M + 1 : ℕ) : ℝ) * ∫ ω, ∫ σ, C_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P := by
    simp_rw [hpt_σ, integral_const_mul]
  have hrhs :
      (∑ j ∈ Finset.Ici n, ∫ ω, ∫ σ, G_j j ω σ ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P) =
        ((Finset.Ici n).card : ℝ) *
          ∫ ω, ∫ σ, G_j (Fin.last M) ω σ ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P := by
    rw [Finset.sum_congr rfl fun j hj => hsym_j hj, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, hrhs] at hsum
  have hM_pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hmul : (((Finset.Ici n).card : ℝ) / ((M + 1 : ℕ) : ℝ)) *
      (∫ ω, ∫ σ, G_j (Fin.last M) ω σ ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P) =
      (((Finset.Ici n).card : ℝ) *
        ∫ ω, ∫ σ, G_j (Fin.last M) ω σ
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P) / ((M + 1 : ℕ) : ℝ) :=
    div_mul_eq_mul_div _ _ _
  dsimp only [G_j, Ψ_j] at hsum hmul
  rw [hmul, ← hsum, mul_div_cancel_left₀ _ hM_pos.ne']

/-- Symmetry identity `ν_s(C'^{2k}) = ν_s(C_{n+1}^{2k})` when `n < M`. -/
private lemma integral_partial_constraint_erase_last_eq_succ
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r rhat : ℝ) (n : Fin (M + 1)) (hn : n.val < M) (k : ℕ) :
    let P_g := Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
    let S_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (j : Fin (M + 1)) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ j : Fin (M + 1), u (S_fn ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let ν_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :=
      μ_s.tilted (E_s ω)
    ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        (((M + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ (Finset.Ici n).erase (Fin.last M),
            (deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j) - rhat)) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P =
      ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        (((M + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.Ici (⟨n.val + 1, by omega⟩ : Fin (M + 1)),
            (deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j) - rhat)) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P := by
  intro P_g P_z P_z' P μ_s S_fn E_s ν_s
  let n' : Fin (M + 1) := ⟨n.val + 1, by omega⟩
  let Ψ (v : Fin 2 → Fin (M + 1) → ℝ) : ℝ :=
    (((M + 1 : ℕ) : ℝ)⁻¹ *
      ∑ l ∈ Finset.Ici n', (deriv u (v 0 l) * deriv u (v 1 l) - rhat)) ^ (2 * k)
  have hΨ_m : Measurable Ψ := by
    have hdu (i : Fin 2) (l : Fin (M + 1)) :
        Measurable fun v : Fin 2 → Fin (M + 1) → ℝ => deriv u (v i l) :=
      (measurable_deriv u).comp ((measurable_pi_apply l).comp (measurable_pi_apply i))
    exact ((Finset.measurable_sum _ fun l _ =>
      ((hdu 0 l).mul (hdu 1 l)).sub_const rhat).const_mul _).pow_const (2 * k)
  have hsw := integral_interpolating_constraint_swap (N := N) (M := M) hu hB s q r
    n (Fin.last M) hΨ_m
  rw [← hsw]
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun σ => ?_))
  dsimp only [Ψ]
  rw [← Finset.sum_Ici_erase_last_eq_sum_Ici_succ_swap n hn
    (fun j => deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j) - rhat)]

/-! ### Cavity-in-`M` step Eq. (2.106), induction Eq. (2.100), and Theorem 2.5.2 -/

/-- **Cavity-in-`M` bound Eq. (2.106) on `|ν_s((u'(S^0_M) u'(S^1_M) - r̂) C'^{2k+1})|`:**
applying `exists_abs_integral_last_constraint_mul_le` with conjugate exponents
`τ₁ = (2k + 2)/(2k + 1)` and `τ₂ = 2k + 2` and weighted Young's inequality with parameter
`A = 2 (K_cav + 1) > 0` yields
`|ν_s(f*)| ≤ (1 / 2) ν_s(C'^{2k+2}) + (K_cav + 1) (2 (K_cav + 1))^{2k+1} ν_s((R_{1,2} - q)^{2k+2}) +
  K_cav / (N + 1) ν_s(|C'|^{2k+1})`. -/
private lemma exists_abs_integral_constraint_last_cavity_le (D : ℝ) :
    ∃ K_cav : ℝ, 0 ≤ K_cav ∧
      ∀ (N M : ℕ) {s q r : ℝ}, s ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ (k : ℕ) (n : Fin (M + 1)), n.val < M →
        let γ : Measure ℝ := gaussianReal 0 1
        let P₁ := ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => γ).prod
          (Measure.pi fun _ : Fin (M + 1) => γ)).prod (Measure.pi fun _ : Fin (N + 1) => γ)
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin (M + 1) => γ)
        let S_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (j : Fin (M + 1)) : ℝ :=
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
        let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
          (∑ j : Fin (M + 1), u (S_fn ω x j)) +
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        let ν_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :=
          μ_s.tilted (E_s ω)
        let rhat := perceptronRhat u q
        let C'_fn (v₀ v₁ : Fin (M + 1) → ℝ) : ℝ :=
          ((M + 1 : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ (Finset.Ici n).erase (Fin.last M), (deriv u (v₀ j) * deriv u (v₁ j) - rhat)
        let R_obs (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
          ((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
        |∫ ω, ∫ σ, (deriv u (S_fn ω (σ 0) (Fin.last M)) *
              deriv u (S_fn ω (σ 1) (Fin.last M)) - rhat) *
            C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 1)
            ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁| ≤
          (1 / 2) * (∫ ω, ∫ σ, C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
            ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁) +
          (K_cav + 1) * (2 * (K_cav + 1)) ^ (2 * k + 1) *
            (∫ ω, ∫ σ, (R_obs σ - q) ^ (2 * k + 2) ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁) +
          (K_cav / ((N : ℝ) + 1)) *
            (∫ ω, ∫ σ, |C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1))| ^ (2 * k + 1)
              ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁) := by
  obtain ⟨K_cav, hKcav0, h_cav⟩ := exists_abs_integral_last_constraint_mul_le (Fin 2) D
  refine ⟨K_cav, hKcav0, ?_⟩
  intro N M s q r hs hq_mem u hd hb k n hn γ P₁ μ_s S_fn E_s ν_s rhat C'_fn R_obs
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hD₁ : ∀ x, |deriv u x| ≤ |D| := hu.abs_deriv_le_abs
  have hrhat_mem : rhat ∈ Icc (0 : ℝ) (|D| ^ 2) :=
    rhat_mem_Icc hD₁ q
      (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le_abs q z)
  let C'₀ (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (a : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
    ((M + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.Ici (⟨n.val, hn⟩ : Fin M),
        (deriv u (Real.sqrt s *
            ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω₀.1.1 j i * (((a 0).1 i : ℤ) : ℝ)) +
          Real.sqrt (1 - s) * (Real.sqrt q * ω₀.1.2 j + Real.sqrt (1 - q) * (a 0).2 j)) *
        deriv u (Real.sqrt s *
            ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω₀.1.1 j i * (((a 1).1 i : ℤ) : ℝ)) +
          Real.sqrt (1 - s) * (Real.sqrt q * ω₀.1.2 j + Real.sqrt (1 - q) * (a 1).2 j)) - rhat)
  let f₀ (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (a : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
    C'₀ ω₀ a ^ (2 * k + 1)
  have hC'₀_m : Measurable fun p :
      (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => C'₀ p.1 p.2 :=
    (Finset.measurable_sum _ fun j _ =>
      (((measurable_deriv u).comp
        (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 0)).mul
        ((measurable_deriv u).comp
          (measurable_interpField_replica_joint (L := N + 1) (M := M) s q j 1))).sub_const
        rhat).const_mul _
  have hf₀_m : Measurable fun p :
      (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => f₀ p.1 p.2 :=
    hC'₀_m.pow_const (2 * k + 1)
  have hC'₀_b (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (a : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : |C'₀ ω₀ a| ≤ 2 * |D| ^ 2 := by
    exact Finset.abs_inv_natCast_mul_sum_le
      ((card_finset_fin_le _).trans M.le_succ) (by positivity)
      fun j _ => abs_deriv_mul_sub_rhat_le hD₁ hrhat_mem _ _
  have hf₀_b (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (a : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) :
      |f₀ ω₀ a| ≤ (2 * |D| ^ 2) ^ (2 * k + 1) := by
    dsimp only [f₀]; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC'₀_b ω₀ a) (2 * k + 1)
  let τ₁ : ℝ := (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)
  let τ₂ : ℝ := 2 * (k : ℝ) + 2
  have hτ_conj : τ₁.HolderConjugate τ₂ := by
    have hm_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    simpa only [τ₁, τ₂, show (2 * (k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 2 by ring] using
      Real.HolderConjugate.succ_div_self hm_pos
  have hcav := h_cav N M hs hq_mem (r := r) hd hb (by decide : (0 : Fin 2) ≠ 1)
    (f₀ := f₀) hf₀_m hf₀_b hτ_conj
  have hC'₀_eq (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
      (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      C'₀ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun l => ((σ l).1, Fin.init (σ l).2)) =
        C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) := by
    simp only [C'₀, C'_fn, S_fn, Fin.init_def]
    congr 1
    refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ici] at hj
      rw [Finset.mem_erase, Finset.mem_Ici]
      exact ⟨Fin.castSucc_ne_last j, hj⟩
    · intro j₁ _ j₂ _ h
      exact Fin.castSucc_injective M h
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_Ici] at hm
      rcases Fin.eq_castSucc_of_ne_last hm.1 with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_Ici.2 hm.2, rfl⟩
    · intros; rfl
  have hpow₁ (x : ℝ) : (|x| ^ (2 * k + 1)) ^ τ₁ = x ^ (2 * k + 2) := by
    have hexp : ((2 * k + 1 : ℕ) : ℝ) * τ₁ = ((2 * k + 2 : ℕ) : ℝ) := by
      dsimp only [τ₁]
      push_cast; field_simp
    rw [← Real.rpow_natCast _ (2 * k + 1), ← Real.rpow_mul (abs_nonneg _), hexp,
      Real.rpow_natCast, Even.pow_abs ⟨k + 1, by ring⟩]
  have hpow₂ (x : ℝ) : |x| ^ τ₂ = x ^ (2 * k + 2) := by
    rw [show τ₂ = ((2 * k + 2 : ℕ) : ℝ) by dsimp only [τ₂]; push_cast; ring,
      Real.rpow_natCast, Even.pow_abs ⟨k + 1, by ring⟩]
  simp only [f₀, hC'₀_eq, hpow₁, hpow₂, abs_pow] at hcav
  refine hcav.trans ?_
  -- Apply weighted Young's inequality with `A = 2 * (K_cav + 1) > 0`
  let X_m : ℝ := ∫ ω, ∫ σ, C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
    ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁
  let Y_m : ℝ := ∫ ω, ∫ σ, (R_obs σ - q) ^ (2 * k + 2)
    ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁
  let I_m : ℝ := ∫ ω, ∫ σ, |C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1))| ^ (2 * k + 1)
    ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁
  have hXm0 : 0 ≤ X_m :=
    integral_nonneg fun _ => integral_nonneg fun _ => Even.pow_nonneg ⟨k + 1, by ring⟩ _
  have hYm0 : 0 ≤ Y_m :=
    integral_nonneg fun _ => integral_nonneg fun _ => Even.pow_nonneg ⟨k + 1, by ring⟩ _
  let A : ℝ := 2 * (K_cav + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hyoung := rpow_inv_mul_rpow_inv_le_div_add_mul hτ_conj hA_pos hXm0 hYm0
  have hquot : τ₂ / τ₁ = ((2 * k + 1 : ℕ) : ℝ) := by
    dsimp only [τ₁, τ₂]
    push_cast; field_simp
  rw [hquot, Real.rpow_natCast] at hyoung
  have hK_le : K_cav ≤ K_cav + 1 := by linarith
  have hKA_le : K_cav * (X_m / A) ≤ (1 / 2) * X_m := by
    have h1 : K_cav / A ≤ 1 / 2 := by
      dsimp only [A]
      rw [div_le_div_iff₀ hA_pos zero_lt_two]
      linarith
    calc K_cav * (X_m / A) = (K_cav / A) * X_m := by ring
      _ ≤ (1 / 2) * X_m := mul_le_mul_of_nonneg_right h1 hXm0
  calc K_cav * (X_m ^ (1 / τ₁) * Y_m ^ (1 / τ₂) + 1 / ((N : ℝ) + 1) * I_m)
      ≤ K_cav * ((X_m / A + A ^ (2 * k + 1) * Y_m) + 1 / ((N : ℝ) + 1) * I_m) :=
        mul_le_mul_of_nonneg_left (add_le_add hyoung le_rfl) hKcav0
    _ = K_cav * (X_m / A) + K_cav * (A ^ (2 * k + 1) * Y_m) +
          (K_cav / ((N : ℝ) + 1)) * I_m := by ring
    _ ≤ (1 / 2) * X_m + (K_cav + 1) * A ^ (2 * k + 1) * Y_m +
          (K_cav / ((N : ℝ) + 1)) * I_m := by
        refine add_le_add (add_le_add hKA_le ?_) le_rfl
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hK_le (mul_nonneg (by positivity) hYm0)

/-- The constants of the induction step for Theorem 2.5.2: with
`L = 512 (K + 1)² + 64 D² (K + 1) + 128 D⁴ + 64`, the remainders are at most
`((k + 1) L / M) ^ (k + 1)`. -/
private lemma removed_term_remainders_le {K M N L : ℝ} (D : ℝ) (hK : 0 ≤ K) (hM : 0 < M)
    (hMN : M ≤ N) (k : ℕ)
    (hL : L = 512 * (K + 1) ^ 2 + 64 * |D| ^ 2 * (K + 1) + 128 * |D| ^ 4 + 64) :
    2 * ((K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * (64 * ((k : ℝ) + 1) / N) ^ (k + 1)) +
        ((12 * k + 8) * (2 * |D| ^ 2 * (2 * |D| ^ 2 / M)) + 2 * (K / N) * (2 * |D| ^ 2)) *
          ((k : ℝ) * L / M) ^ k ≤
      (((k : ℝ) + 1) * L / M) ^ (k + 1) := by
  have hN : 0 < N := hM.trans_le hMN
  have hL0 : 0 < L := by rw [hL]; positivity
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : 2 * ((K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * (64 * ((k : ℝ) + 1) / N) ^ (k + 1)) ≤
      1 / 2 * (((k : ℝ) + 1) * L / M) ^ (k + 1) := by
    have h (w y : ℝ) : w * w ^ (2 * k + 1) * y ^ (k + 1) = (w ^ 2 * y) ^ (k + 1) := by ring
    calc _ = 2 * (K + 1) * (2 * (K + 1)) ^ (2 * k + 1) * (64 * ((k : ℝ) + 1) / N) ^ (k + 1) := by
          ring
      _ = (256 * (K + 1) ^ 2 * (((k : ℝ) + 1) / N)) ^ (k + 1) :=
          (h _ _).trans (congrArg (· ^ (k + 1)) (by ring))
      _ ≤ (1 / 2 * (((k : ℝ) + 1) * L / M)) ^ (k + 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [show 1 / 2 * (((k : ℝ) + 1) * L / M) = 1 / 2 * L * (((k : ℝ) + 1) / M) by ring]
          refine mul_le_mul ?_ (div_le_div_of_nonneg_left (by positivity) hM hMN) (by positivity)
            (by positivity)
          rw [hL]
          linarith [show 0 ≤ 64 * |D| ^ 2 * (K + 1) + 128 * |D| ^ 4 by positivity]
      _ ≤ 1 / 2 * (((k : ℝ) + 1) * L / M) ^ (k + 1) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero) (by positivity)
  have h2 : (12 * k + 8) * (2 * |D| ^ 2 * (2 * |D| ^ 2 / M)) + 2 * (K / N) * (2 * |D| ^ 2) ≤
      1 / 2 * (((k : ℝ) + 1) * L / M) := by
    have h : K / N ≤ (k + 1) * (K + 1) / M := by
      refine (div_le_div_of_nonneg_left hK hM hMN).trans (div_le_div_of_nonneg_right ?_ hM.le)
      nlinarith
    calc _ ≤ (12 * k + 8) * (2 * |D| ^ 2 * (2 * |D| ^ 2 / M)) +
          2 * ((k + 1) * (K + 1) / M) * (2 * |D| ^ 2) := by gcongr
      _ = ((48 * k + 32) * |D| ^ 4 + 4 * ((k + 1) * (K + 1)) * |D| ^ 2) / M := by ring
      _ ≤ (1 / 2 * ((k + 1) * L)) / M := by
          refine div_le_div_of_nonneg_right ?_ hM.le
          rw [hL]
          have h3 : 0 ≤ (k + 1) * (28 * (|D| ^ 2 * (K + 1)) + 256 * (K + 1) ^ 2 + 32) := by
            positivity
          have h4 : 0 ≤ (16 * k + 32) * |D| ^ 4 := by positivity
          linarith
      _ = _ := by ring
  have h3 : ((k : ℝ) * L / M) ^ k ≤ (((k : ℝ) + 1) * L / M) ^ k := by
    gcongr
    linarith
  have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
  exact (add_le_add h1 h4).trans_eq (by ring)

/-- **One-step induction estimate for `ν_s(C_n^{2k+2})` (`n < M`) in Theorem 2.5.2:**
under `M + 1 ≤ N + 1`, `ν_s((R_{1,2} - q)^{2k+2}) ≤ (64 (k + 1) / (N + 1))^{k+1}`, and the
induction hypothesis `ν_s(C_m^{2k}) ≤ (k L / (M + 1))^k` for all `m : Fin (M + 1)` with
`L = 512 (K_cav + 1)² + 64 |D|² (K_cav + 1) + 128 |D|⁴ + 64`, we have
`ν_s(C_n^{2k+2}) ≤ ((k + 1) L / (M + 1))^{k+1}`. -/
private lemma integral_partial_constraint_step_lt
    {D K_cav : ℝ} (hKcav0 : 0 ≤ K_cav)
    (h_cav_step : ∀ (N M : ℕ) {s q r : ℝ}, s ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ (k : ℕ) (n : Fin (M + 1)), n.val < M →
      let γ : Measure ℝ := gaussianReal 0 1
      let P₁ := ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => γ).prod
        (Measure.pi fun _ : Fin (M + 1) => γ)).prod (Measure.pi fun _ : Fin (N + 1) => γ)
      let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
        (Measure.pi fun _ : Fin (M + 1) => γ)
      let S_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
          (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (j : Fin (M + 1)) : ℝ :=
        Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
          Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
      let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
          (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
        (∑ j : Fin (M + 1), u (S_fn ω x j)) +
          ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
      let ν_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :=
        μ_s.tilted (E_s ω)
      let rhat := perceptronRhat u q
      let C'_fn (v₀ v₁ : Fin (M + 1) → ℝ) : ℝ :=
        ((M + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ (Finset.Ici n).erase (Fin.last M), (deriv u (v₀ j) * deriv u (v₁ j) - rhat)
      let R_obs (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
        ((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
      |∫ ω, ∫ σ, (deriv u (S_fn ω (σ 0) (Fin.last M)) *
            deriv u (S_fn ω (σ 1) (Fin.last M)) - rhat) *
          C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 1)
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁| ≤
        (1 / 2) * (∫ ω, ∫ σ, C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁) +
        (K_cav + 1) * (2 * (K_cav + 1)) ^ (2 * k + 1) *
          (∫ ω, ∫ σ, (R_obs σ - q) ^ (2 * k + 2) ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁) +
        (K_cav / ((N : ℝ) + 1)) *
          (∫ ω, ∫ σ, |C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1))| ^ (2 * k + 1)
            ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁))
    {N M : ℕ} {s q r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq_mem : q ∈ Icc (0 : ℝ) 1)
    {u : ℝ → ℝ} (hd : ∀ j < 3, Differentiable ℝ (iteratedDeriv j u))
    (hb : ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D)
    (hMN : ((M + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1)
    {k : ℕ} (n : Fin (M + 1)) (hn : n.val < M) :
    let L : ℝ := 512 * (K_cav + 1) ^ 2 + 64 * |D| ^ 2 * (K_cav + 1) + 128 * |D| ^ 4 + 64
    let γ : Measure ℝ := gaussianReal 0 1
    let P₁ := ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => γ).prod
      (Measure.pi fun _ : Fin (M + 1) => γ)).prod (Measure.pi fun _ : Fin (N + 1) => γ)
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => γ)
    let S_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (j : Fin (M + 1)) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j)
    let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ j : Fin (M + 1), u (S_fn ω x j)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let ν_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :=
      μ_s.tilted (E_s ω)
    let rhat := perceptronRhat u q
    let C_fn (m : Fin (M + 1)) (v₀ v₁ : Fin (M + 1) → ℝ) : ℝ :=
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Ici m, (deriv u (v₀ j) * deriv u (v₁ j) - rhat)
    let R_obs (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
    (∫ ω, ∫ σ, (R_obs σ - q) ^ (2 * k + 2) ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁ ≤
        (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1)) →
    (∀ m : Fin (M + 1),
      ∫ ω, ∫ σ, C_fn m (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁ ≤
        ((k : ℝ) * L / ((M + 1 : ℕ) : ℝ)) ^ k) →
    ∫ ω, ∫ σ, C_fn n (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁ ≤
      (((k : ℝ) + 1) * L / ((M + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  intro L γ P₁ μ_s S_fn E_s ν_s rhat C_fn R_obs hR_ov ih
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hD_le : ∀ x, u x ≤ |D| := hu.le_abs
  have hD₁ : ∀ x, |deriv u x| ≤ |D| := hu.abs_deriv_le_abs
  have hrhat_mem : rhat ∈ Icc (0 : ℝ) (|D| ^ 2) :=
    rhat_mem_Icc hD₁ q
      (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hD_le q z)
  let C'_fn (v₀ v₁ : Fin (M + 1) → ℝ) : ℝ := ((M + 1 : ℕ) : ℝ)⁻¹ *
    ∑ j ∈ (Finset.Ici n).erase (Fin.last M), (deriv u (v₀ j) * deriv u (v₁ j) - rhat)
  have hM₁ : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  -- the joint law `Q` of the disorder and the two replicas
  obtain ⟨Q, hQ, hQi⟩ := exists_forall_integral_integral_pi_tilted_eq (ι := Fin 2) (μ := μ_s)
    (E := E_s) (measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu.measurable s q r) P₁
  have hT_m (j : Fin (M + 1)) := (((measurable_deriv u).comp
    (measurable_interpField_replica_joint (L := N + 1) (M := M + 1) s q j (0 : Fin 2))).mul
    ((measurable_deriv u).comp (measurable_interpField_replica_joint (L := N + 1) (M := M + 1)
      s q j (1 : Fin 2)))).sub_const rhat
  have hX_m := (Finset.measurable_sum (Finset.Ici n) fun j _ => hT_m j).const_mul
    ((M + 1 : ℕ) : ℝ)⁻¹
  have hY_m := (Finset.measurable_sum ((Finset.Ici n).erase (Fin.last M)) fun j _ =>
    hT_m j).const_mul ((M + 1 : ℕ) : ℝ)⁻¹
  -- pointwise bounds
  have hT_b (x₀ x₁ : ℝ) := abs_deriv_mul_sub_rhat_le hD₁ hrhat_mem x₀ x₁
  have hX_b (v₀ v₁ : Fin (M + 1) → ℝ) : |C_fn n v₀ v₁| ≤ 2 * |D| ^ 2 :=
    abs_partial_constraint_sub_le hD₁ hrhat_mem (Finset.Ici n) v₀ v₁
  have hY_b (v₀ v₁ : Fin (M + 1) → ℝ) : |C'_fn v₀ v₁| ≤ 2 * |D| ^ 2 :=
    abs_partial_constraint_sub_le hD₁ hrhat_mem ((Finset.Ici n).erase (Fin.last M)) v₀ v₁
  have hXY_b (v₀ v₁ : Fin (M + 1) → ℝ) :
      |C_fn n v₀ v₁ - C'_fn v₀ v₁| ≤ 2 * |D| ^ 2 / (M + 1 : ℕ) := by
    dsimp only [C_fn, C'_fn]
    rw [← mul_sub, ← Finset.sum_erase_add _ _ (Finset.mem_Ici.2 (Fin.le_last n)),
      add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.2 hM₁), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hT_b _ _) hM₁.le
  have hpow {x : ℝ} (hx : |x| ≤ 2 * |D| ^ 2) (m : ℕ) : ‖x ^ m‖ ≤ (2 * |D| ^ 2) ^ m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) hx m
  have hmul {t x : ℝ} (ht : |t| ≤ 2 * |D| ^ 2) (hx : |x| ≤ 2 * |D| ^ 2) (m : ℕ) :
      ‖t * x ^ m‖ ≤ 2 * |D| ^ 2 * (2 * |D| ^ 2) ^ m :=
    abs_mul_le_mul_of_abs_le ht (hpow hx m)
  -- the averages as integrals over `Q`
  have eX (m : ℕ) := hQi (G := fun ω σ => C_fn n (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ m)
    (hX_m.pow_const m).stronglyMeasurable fun ω σ => hpow (hX_b _ _) m
  have eY (m : ℕ) := hQi (G := fun ω σ => C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ m)
    (hY_m.pow_const m).stronglyMeasurable fun ω σ => hpow (hY_b _ _) m
  have eY' (m : ℕ) := hQi (G := fun ω σ => |C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1))| ^ m)
    (hY_m.norm.pow_const m).stronglyMeasurable fun ω σ => hpow (by simpa using hY_b _ _) m
  have eTX (m : ℕ) := hQi (G := fun ω σ => (deriv u (S_fn ω (σ 0) (Fin.last M)) *
      deriv u (S_fn ω (σ 1) (Fin.last M)) - rhat) * C_fn n (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ m)
    ((hT_m _).mul (hX_m.pow_const m)).stronglyMeasurable
    fun ω σ => hmul (hT_b _ _) (hX_b _ _) m
  have eTY (m : ℕ) := hQi (G := fun ω σ => (deriv u (S_fn ω (σ 0) (Fin.last M)) *
      deriv u (S_fn ω (σ 1) (Fin.last M)) - rhat) * C'_fn (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ m)
    ((hT_m _).mul (hY_m.pow_const m)).stronglyMeasurable
    fun ω σ => hmul (hT_b _ _) (hY_b _ _) m
  -- `ν_s(C_n^{2k+2})` is a multiple in `[0, 1]` of the average with the last factor singled out
  have hsymm : ∫ ω, ∫ σ, C_fn n (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁ ≤
      ∫ ω, ∫ σ, (deriv u (S_fn ω (σ 0) (Fin.last M)) * deriv u (S_fn ω (σ 1) (Fin.last M)) -
        rhat) * C_fn n (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 1)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁ := by
    have h : _ = _ * _ := integral_partial_constraint_succ_eq_last (N := N) (M := M)
      hu.measurable hD_le hD₁ s q r rhat n k
    have hc : 0 < ((Finset.Ici n).card : ℝ) / (M + 1 : ℕ) :=
      div_pos (Nat.cast_pos.2 (Finset.card_pos.2 Finset.nonempty_Ici)) hM₁
    have h0 : 0 ≤ ∫ ω, ∫ σ, C_fn n (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P₁ :=
      integral_nonneg fun _ => integral_nonneg fun _ => (even_two_mul (k + 1)).pow_nonneg _
    refine h.trans_le (mul_le_of_le_one_left (nonneg_of_mul_nonneg_right (h ▸ h0) hc) ?_)
    exact (div_le_one hM₁).2 (Nat.cast_le.2 (card_finset_fin_le _))
  have hcav := h_cav_step N M (r := r) hs hq_mem hd hb k n hn
  have hK : 0 ≤ (K_cav + 1) * (2 * (K_cav + 1)) ^ (2 * k + 1) := by positivity
  rw [eX]
  refine (integral_even_pow_le_of_removed_term (Q := Q) (hT_m (Fin.last M)).aestronglyMeasurable
    hX_m.aestronglyMeasurable hY_m.aestronglyMeasurable (b := 2 * |D| ^ 2) (by positivity)
    (d := 2 * |D| ^ 2 / (M + 1 : ℕ)) (by positivity) (.of_forall fun _ => hT_b _ _)
    (.of_forall fun _ => hX_b _ _) (.of_forall fun _ => hY_b _ _)
    (.of_forall fun _ => hXY_b _ _) (c := K_cav / ((N : ℝ) + 1)) (by positivity)
    ((eX _).symm.trans_le (hsymm.trans_eq (eTX _)))
    (A := (K_cav + 1) * (2 * (K_cav + 1)) ^ (2 * k + 1) *
      (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1)) ?_
    ((eX _).symm.trans_le (ih n)) ((eY _).symm.trans_le ?_)).trans
    (removed_term_remainders_le D hKcav0 hM₁ hMN k rfl)
  · refine (congrArg abs (eTY _)).symm.trans_le (hcav.trans ?_)
    refine add_le_add (add_le_add (congrArg _ (eY _)).le (mul_le_mul_of_nonneg_left hR_ov hK))
      (congrArg _ (eY' _)).le
  · exact (integral_partial_constraint_erase_last_eq_succ (N := N) (M := M) hu.measurable hD_le
      s q r rhat n hn k).trans_le (ih ⟨n.val + 1, by omega⟩)

/-- **Talagrand Theorem 2.5.2 (Eq. (2.99)), uniformly along the `s`-interpolating path:**
Given `D ∈ ℝ`, there exist constants `K, L ≥ 0` (chosen before `N, M, s, u, q, r, k`, with
`K = max K_0 1` built from the constant `K_0` of Theorem 2.5.1 so that `α ≤ 1` holds under
`α * K ≤ 1`) such that whenever `u` satisfies (2.7), `(M / (N + 1)) * K ≤ 1`, `(q, r)` solves
(2.68), and `s ∈ [0, 1]`, for every `k : ℕ`:
$$\nu_s\!\left(\left(\frac{1}{N + 1} \sum_{j < M}
    u'(S_{j, s}^1) u'(S_{j, s}^2) - r\right)^{2k}\right)
  \le \left(\frac{\alpha k L}{N + 1}\right)^k, \quad \alpha = \frac{M}{N + 1}$$
(with the `k = 0` power equal to `1`). -/
theorem integral_interpolating_empirical_variance_pow_le (D : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_s := (P_g.prod P_z).prod P_z'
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
        ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((N : ℝ) + 1)⁻¹ *
              ∑ j : Fin M, deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j) - r) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤
          ((M : ℝ) / ((N : ℝ) + 1) * (k : ℝ) * L / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K_ov, hKov0, h_ov⟩ := integral_interpolating_overlap_pow_le D
  obtain ⟨K_cav, hKcav0, h_cav_step⟩ := exists_abs_integral_constraint_last_cavity_le D
  let K : ℝ := max K_ov 1
  let L_ind : ℝ := 512 * (K_cav + 1) ^ 2 + 64 * |D| ^ 2 * (K_cav + 1) + 128 * |D| ^ 4 + 64
  refine ⟨K, L_ind, by positivity, by positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr k
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hD_le : ∀ x, u x ≤ |D| := hu.le_abs
  have hD₁ : ∀ x, |deriv u x| ≤ |D| := hu.abs_deriv_le_abs
  -- Case 1: k = 0 (`x^0 = 1 ≤ 1`)
  rcases k with _ | k
  · intro P_g P_z P_z' P_s μ_s S_fn E_s
    let Ω := ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)
    have hP_prob : IsProbabilityMeasure P_s := by dsimp only [P_s, P_g, P_z, P_z']; infer_instance
    have hEm := measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
    have hEb (ω : Ω) (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) :
        E_s ω x ≤ M * |D| + ∑ i : Fin (N + 1), |Real.sqrt (1 - s) * ω.2 i * Real.sqrt r| := by
      refine add_le_add ((Finset.sum_le_sum fun _ _ => hD_le _).trans_eq (by simp))
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_unit_intCast, one_mul, abs_mul, abs_mul]
    have hν_prob (ω : Ω) : IsProbabilityMeasure (μ_s.tilted (E_s ω)) :=
      isProbabilityMeasure_tilted_of_ae_le
        (Measurable.of_uncurry_left hEm).aemeasurable (ae_of_all _ (hEb ω))
    simp
  -- Case 2: M = 0 (`r = 0`, empty sum is `0`, `0^{2(k+1)} = 0 ≤ 0`)
  rcases M with _ | M
  · intro P_g P_z P_z' P_s μ_s S_fn E_s
    have hr0 : r = 0 := by simp [hr]
    simp [hr0]
  -- Case 3: M + 1 ≥ 1 and k + 1 ≥ 1: run induction on `k'` over `C_m` with `L_ind`
  intro P_g P_z P_z' P_s μ_s S_fn E_s
  let α : ℝ := ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hK_ge1 : 1 ≤ K := le_max_right _ 1
  have hα_le1 : α ≤ 1 := by
    have h1 : α * 1 ≤ α * K := mul_le_mul_of_nonneg_left hK_ge1 hα0
    linarith [hα]
  have hMN : ((M + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    exact (div_le_one (by positivity : (0 : ℝ) < (N : ℝ) + 1)).1 hα_le1
  have hα_ov : ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) * K_ov ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left K_ov 1) hα0).trans hα
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := by
    rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  let rhat := perceptronRhat u q
  have hrhat_mem : rhat ∈ Icc (0 : ℝ) (|D| ^ 2) :=
    rhat_mem_Icc hD₁ q
      (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hD_le q z)
  let Ω := ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)
  have hP_prob : IsProbabilityMeasure P_s := by dsimp only [P_s, P_g, P_z, P_z']; infer_instance
  have hEm := measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu.measurable s q r
  have hEb (ω : Ω) (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      E_s ω x ≤ (M + 1 : ℕ) * |D| +
        ∑ i : Fin (N + 1), |Real.sqrt (1 - s) * ω.2 i * Real.sqrt r| := by
    refine add_le_add ((Finset.sum_le_sum fun _ _ => hD_le _).trans_eq (by simp))
      (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_unit_intCast, one_mul, abs_mul, abs_mul]
  have hν_prob (ω : Ω) : IsProbabilityMeasure (μ_s.tilted (E_s ω)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (Measurable.of_uncurry_left hEm).aemeasurable (ae_of_all _ (hEb ω))
  let C_fn (m : Fin (M + 1)) (v₀ v₁ : Fin (M + 1) → ℝ) : ℝ :=
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Ici m, (deriv u (v₀ j) * deriv u (v₁ j) - rhat)
  -- Prove by induction on `k'` for ALL `k' : ℕ` and ALL `m : Fin (M + 1)` that
  -- `ν_s(C_m^{2 k'}) ≤ (k' * L_ind / (M + 1))^{k'}`!
  have hall : ∀ k' : ℕ, ∀ m : Fin (M + 1),
      ∫ ω, ∫ σ, C_fn m (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * k')
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤
      ((k' : ℝ) * L_ind / ((M + 1 : ℕ) : ℝ)) ^ k' := by
    intro k'
    induction k' with
    | zero =>
      intro m; simp
    | succ k' ih =>
      intro m
      by_cases hm_lt : m.val < M
      · -- `m < M`: apply `integral_partial_constraint_step_lt`!
        -- Wait: when `M + 1 > (k' + 1) L_ind` or not, `integral_partial_constraint_step_lt` works
        -- unconditionally for ALL `M, N, k'`! Let's check!
        have hR_ov := h_ov N (M + 1) hs hd hb hα_ov hq hr (k' + 1)
        dsimp only at hR_ov
        have hstep := integral_partial_constraint_step_lt hKcav0 h_cav_step
          hs hq_mem hd hb hMN m hm_lt
          (by simpa only [show 2 * (k' + 1) = 2 * k' + 2 by ring,
            show ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 by push_cast; ring] using hR_ov)
          ih
        simpa only [show 2 * (k' + 1) = 2 * k' + 2 by ring,
          show ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 by push_cast; ring] using hstep
      · -- `m = Fin.last M`: `|C_{last}| ≤ 2 |D|² / (M + 1)`, so
        -- `C_{last}^{2(k'+1)} ≤ (4 |D|⁴ / (M + 1)²)^{k'+1} ≤ ((k'+1) L_ind / (M + 1))^{k'+1}`!
        have hm_last : m = Fin.last M := by
          ext; have := m.isLt; simp [Fin.last]; omega
        rw [hm_last]
        have hpt_last (v₀ v₁ : Fin (M + 1) → ℝ) :
            C_fn (Fin.last M) v₀ v₁ ^ (2 * (k' + 1)) ≤
              (((k' + 1 : ℕ) : ℝ) * L_ind / ((M + 1 : ℕ) : ℝ)) ^ (k' + 1) := by
          have hIci_last : Finset.Ici (Fin.last M) = {Fin.last M} := by
            ext j
            simp only [Finset.mem_Ici, Finset.mem_singleton]
            exact ⟨fun h => le_antisymm (Fin.le_last j) h, fun h => by rw [h]⟩
          have habs_last : |C_fn (Fin.last M) v₀ v₁| ≤ 2 * |D| ^ 2 / ((M + 1 : ℕ) : ℝ) := by
            dsimp only [C_fn]
            rw [hIci_last, Finset.sum_singleton, abs_mul,
              abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (M + 1 : ℕ)))]
            calc ((M + 1 : ℕ) : ℝ)⁻¹ *
                  |deriv u (v₀ (Fin.last M)) * deriv u (v₁ (Fin.last M)) - rhat|
                ≤ ((M + 1 : ℕ) : ℝ)⁻¹ * (2 * |D| ^ 2) :=
                  mul_le_mul_of_nonneg_left (abs_deriv_mul_sub_rhat_le hD₁ hrhat_mem _ _)
                    (by positivity)
              _ = 2 * |D| ^ 2 / ((M + 1 : ℕ) : ℝ) := by ring
          have hsq : C_fn (Fin.last M) v₀ v₁ ^ 2 ≤
              ((k' + 1 : ℕ) : ℝ) * L_ind / ((M + 1 : ℕ) : ℝ) := by
            rw [← sq_abs]
            calc |C_fn (Fin.last M) v₀ v₁| ^ 2
                ≤ (2 * |D| ^ 2 / ((M + 1 : ℕ) : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) habs_last 2
              _ = 4 * |D| ^ 4 / (((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
                  rw [div_pow]; ring
              _ ≤ 4 * |D| ^ 4 / ((M + 1 : ℕ) : ℝ) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  have hM1 : (1 : ℝ) ≤ (M + 1 : ℕ) := by
                    exact_mod_cast Nat.succ_pos M
                  have hM_sq : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by
                    calc ((M + 1 : ℕ) : ℝ) = 1 * ((M + 1 : ℕ) : ℝ) := (one_mul _).symm
                      _ ≤ ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) :=
                          mul_le_mul_of_nonneg_right hM1 (by positivity)
                  exact mul_le_mul_of_nonneg_left hM_sq (by positivity)
              _ ≤ ((k' + 1 : ℕ) : ℝ) * L_ind / ((M + 1 : ℕ) : ℝ) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  have hk1 : (1 : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k'
                  have hL_ge : 4 * |D| ^ 4 ≤ L_ind := by
                    dsimp only [L_ind]
                    nlinarith [sq_nonneg (K_cav + 1),
                      mul_nonneg (sq_nonneg |D|) (by positivity : 0 ≤ K_cav + 1),
                      pow_nonneg (abs_nonneg D) 4]
                  calc 4 * |D| ^ 4 ≤ 1 * L_ind := by linarith
                    _ ≤ ((k' + 1 : ℕ) : ℝ) * L_ind :=
                        mul_le_mul_of_nonneg_right hk1 (by positivity)
          calc C_fn (Fin.last M) v₀ v₁ ^ (2 * (k' + 1))
              = (C_fn (Fin.last M) v₀ v₁ ^ 2) ^ (k' + 1) := pow_mul _ 2 (k' + 1)
            _ ≤ (((k' + 1 : ℕ) : ℝ) * L_ind / ((M + 1 : ℕ) : ℝ)) ^ (k' + 1) :=
                pow_le_pow_left₀ (sq_nonneg _) hsq (k' + 1)
        refine (le_abs_self _).trans ?_
        exact abs_integral_le_of_forall_abs_le P_s fun ω =>
          abs_integral_le_of_forall_abs_le _ fun σ => by
            rw [abs_of_nonneg (Even.pow_nonneg ⟨k' + 1, by ring⟩ _)]
            exact hpt_last (S_fn ω (σ 0)) (S_fn ω (σ 1))
  -- Now specialize `hall (k + 1) 0` and scale by `α^{2(k + 1)}`!
  have hC0 := hall (k + 1) 0
  have hpt_scale (ω : Ω) (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      (((N : ℝ) + 1)⁻¹ *
        ∑ j : Fin (M + 1), deriv u (S_fn ω (σ 0) j) * deriv u (S_fn ω (σ 1) j) - r) ^
          (2 * (k + 1)) =
      α ^ (2 * (k + 1)) * C_fn 0 (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * (k + 1)) := by
    rw [← mul_pow]
    congr 1
    dsimp only [C_fn, α]
    have hIci0 : (Finset.Ici (0 : Fin (M + 1))) = Finset.univ := by ext j; simp
    rw [hIci0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hr]
    have hM_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hN_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [rhat]
    field_simp
  simp_rw [hpt_scale, integral_const_mul]
  calc α ^ (2 * (k + 1)) *
        (∫ ω, ∫ σ, C_fn 0 (S_fn ω (σ 0)) (S_fn ω (σ 1)) ^ (2 * (k + 1))
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s)
      ≤ α ^ (2 * (k + 1)) *
          (((k + 1 : ℕ) : ℝ) * L_ind / ((M + 1 : ℕ) : ℝ)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hC0 (by positivity)
    _ = (((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) * L_ind /
          ((N : ℝ) + 1)) ^ (k + 1) := by
        rw [pow_mul, ← mul_pow]
        congr 1
        dsimp only [α]
        have hM_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hN_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp

/-- **Talagrand Theorem 2.5.2 (Eq. (2.99)) for the original perceptron (`s = 1`):**
under (2.7), `(M / (N + 1)) * K ≤ 1`, and `(q, r)` solving (2.68), for every `k : ℕ`:
$$\nu\!\left(\left(\frac{1}{N + 1} \sum_{j < M} u'(S_j^1) u'(S_j^2) - r\right)^{2k}\right)
  \le \left(\frac{\alpha k L}{N + 1}\right)^k.$$ -/
theorem integral_perceptron_empirical_variance_pow_le (D : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let S_perc (g : Fin M → Fin (N + 1) → ℝ) (τ : Fin (N + 1) → ℤˣ) (j : Fin M) : ℝ :=
          (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)
        ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            (((N : ℝ) + 1)⁻¹ *
              ∑ j : Fin M, deriv u (S_perc g (σ 0) j) * deriv u (S_perc g (σ 1) j) - r) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 =>
              (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
                fun τ : Fin (N + 1) → ℤˣ => ∑ j, u (S_perc g τ j))
            ∂P_g ≤
          ((M : ℝ) / ((N : ℝ) + 1) * (k : ℝ) * L / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K, L, hK0, hL0, h_interp⟩ := integral_interpolating_empirical_variance_pow_le D
  refine ⟨K, L, hK0, hL0, ?_⟩
  intro N M u hd hb hα q r hq hr k P_g S_perc
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h := h_interp N M hs1 hd hb hα hq hr k
  dsimp only at h
  refine (integral_interpolating_eq_integral_perceptron (R := Fin 2) u q r fun g τ =>
    (((N : ℝ) + 1)⁻¹ * ∑ j : Fin M, deriv u (S_perc g (τ 0) j) * deriv u (S_perc g (τ 1) j) - r) ^
      (2 * k)).symm.trans_le (le_of_eq_of_le ?_ h)
  simp only [S_perc, Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero]

end SpinGlasses


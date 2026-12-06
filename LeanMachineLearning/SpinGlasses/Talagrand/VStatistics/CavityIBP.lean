/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance

/-!
# Lemma 5.3.2: the derivative of the second cavity interpolation, integrated by parts

Talagrand, Section 5.3, Lemma 5.3.2 (the identity behind (5.35)). The derivative of
`s ↦ 𝔼 ν_{t,s}(f)` (`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy`) is the expected
replica difference of the energy speed `∑_{k∈J} ∂_kV(S̃) (−sin s S_{k,t} + cos s θ_k)`. Each field
`S_{k,t} = ∑_j cavityCoef_j(σ) G_{k,j} + √((1-t)/(N+1)) ξ_k` and `θ_k = √q z_k + √(1-q) ξ̂_k` is
split into standard Gaussian coordinates (`ProbabilityTheory.IsStdGaussianCoord`):

* the quenched coordinates `G_{k,j}` (row entries and coupling, `cavityQuenchedCoord`) and `z_k`,
  integrated by parts with `IsStdGaussianCoord.integral_mul_replicaDiff_tilted_update`;
* the base coordinates `ξ_k`, `ξ̂_k`, integrated by parts inside the Gibbs measure with
  `IsStdGaussianCoord.replicaDiff_tilted_mul_update` (the normalizer does not move).

The one-replica terms cancel because `∑_j cavityCoef_j² + (1-t)/(N+1) = 1` and `q + (1 - q) = 1`;
what remains is `2 sin s cos s 𝔼⟨f · pair((q − R^t) ∑_{k∈J} ∂_kV(S̃) ⊗ ∂_kV(S̃))⟩`.

## Main statements

* `SpinGlasses.integral_replicaDiff_mul_cavityFieldDeriv_eq`: one removed constraint `k ∈ J`.
* `SpinGlasses.integral_replicaDiff_cavityFieldEnergyDeriv_eq`: the sum over `J`.
* `SpinGlasses.hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq`: Lemma 5.3.2 as a
  derivative, for a `SmartPathFieldPotential` and old rows whose entries in the rows `k ∈ J` are
  integrable standard Gaussian coordinates;
  `…_gaussianRows` for the book's i.i.d. `𝒩(0, 1)` rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Finset
open scoped NNReal Topology

namespace SpinGlasses

variable {N M : ℕ}

/-! ### Gaussian coordinates of the cavity disorder and the lines they move along -/

/-- The quenched Gaussian coordinates of the field `S_{k,t}`, indexed like `cavityCoef`: the row
entries `g_{k,i}` (`i : Fin N`) and the coupling `a_k` (`Unit`). -/
def cavityQuenchedCoord (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) : ℝ :=
  Sum.elim (fun i => p.1.1.1 k i) (fun _ => p.1.1.2 k) j

/-- The line through `p` along the coordinate `cavityQuenchedCoord k j`. -/
def cavityQuenchedUpdate (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (τ : ℝ) : SmartPathDisorder N M × (Fin M → ℝ) :=
  Sum.elim (fun i => (((update p.1.1.1 k (update (p.1.1.1 k) i τ), p.1.1.2), p.1.2), p.2))
    (fun _ => (((p.1.1.1, update p.1.1.2 k τ), p.1.2), p.2)) j

theorem cavityQuenchedUpdate_self (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    cavityQuenchedUpdate k j p (cavityQuenchedCoord k j p) = p := by
  rcases j with i | u <;> simp [cavityQuenchedUpdate, cavityQuenchedCoord]

theorem cavityQuenchedUpdate_snd_fst (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (τ : ℝ) :
    (cavityQuenchedUpdate k j p τ).1.2 = p.1.2 ∧ (cavityQuenchedUpdate k j p τ).2 = p.2 := by
  rcases j with i | u <;> simp [cavityQuenchedUpdate]

/-- Along `cavityQuenchedCoord k j`, the field `S_{k,t}` is affine with slope
`cavityCoef N t σ j`, and the other fields do not move. -/
theorem smartPathField_cavityQuenchedUpdate (t : ℝ) (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (τ : ℝ) (x : SmartPathState N M) :
    smartPathField t (cavityQuenchedUpdate k j p τ).1 x =
      update (smartPathField t p.1 x) k
        (smartPathField t (cavityQuenchedUpdate k j p 0).1 x k + cavityCoef N t x.1 j * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk
  · rw [update_self]
    rcases j with i | u
    · simp only [cavityQuenchedUpdate, Sum.elim_inl, smartPathField_eq, smartPathFieldNoAux_eq,
        update_self, cavityCoef]
      have hu : ∀ i', update (p.1.1.1 k') i τ i' =
          update (p.1.1.1 k') i 0 i' + if i' = i then τ else 0 :=
        fun i' => by by_cases h : i' = i <;> simp [h]
      simp only [hu, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · simp only [cavityQuenchedUpdate, Sum.elim_inr, smartPathField_eq, smartPathFieldNoAux_eq,
        update_self, cavityCoef]
      ring
  · rw [update_of_ne hk]
    rcases j with i | u <;>
      simp only [cavityQuenchedUpdate, Sum.elim_inl, Sum.elim_inr, smartPathField_eq,
        smartPathFieldNoAux_eq, update_of_ne hk]

/-- Along `cavityQuenchedCoord k j` with `k ∈ J`, the interpolated field vector moves in its
coordinate `k` only, with slope `cos s · cavityCoef N t σ j`. -/
theorem cavityFieldVec_cavityQuenchedUpdate {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J)
    (t q s : ℝ) (j : Fin N ⊕ Unit) (p : SmartPathDisorder N M × (Fin M → ℝ)) (τ : ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVec J t q s (cavityQuenchedUpdate k j p τ).1 (cavityQuenchedUpdate k j p τ).2 x =
      update (cavityFieldVec J t q s p.1 p.2 x) k
        (cavityFieldVec J t q s (cavityQuenchedUpdate k j p 0).1
            (cavityQuenchedUpdate k j p 0).2 x k +
          Real.cos s * cavityCoef N t x.1.1 j * τ) := by
  have hS := smartPathField_cavityQuenchedUpdate t k j p τ x.1
  have hz := (cavityQuenchedUpdate_snd_fst k j p τ).2
  have hz0 := (cavityQuenchedUpdate_snd_fst k j p 0).2
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVec_def, hk, ite_true, hz, hz0, hS]
    ring
  · simp only [update_of_ne hk', cavityFieldVec_def, hz, hS]

/-- Along `z_k` with `k ∈ J`, the interpolated field vector moves in its coordinate `k` only, with
slope `sin s · √q`. -/
theorem cavityFieldVec_update_z {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (τ : ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVec J t q s ω (update z k τ) x =
      update (cavityFieldVec J t q s ω z x) k
        (cavityFieldVec J t q s ω (update z k 0) x k + Real.sin s * Real.sqrt q * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVec_def, hk, ite_true]
    ring
  · simp only [update_of_ne hk', cavityFieldVec_def]

/-- Along `ξ̂_k` with `k ∈ J`, the interpolated field vector moves in its coordinate `k` only, with
slope `sin s · √(1 - q)`. -/
theorem cavityFieldVec_update_xiHat {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (a : SmartPathState N M) (ξ : Fin M → ℝ)
    (τ : ℝ) :
    cavityFieldVec J t q s ω z (a, update ξ k τ) =
      update (cavityFieldVec J t q s ω z (a, ξ)) k
        (cavityFieldVec J t q s ω z (a, update ξ k 0) k + Real.sin s * Real.sqrt (1 - q) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVec_def, hk, ite_true]
    ring
  · simp only [update_of_ne hk', cavityFieldVec_def]

/-- Along `ξ_k` with `k ∈ J`, the interpolated field vector moves in its coordinate `k` only, with
slope `cos s · √((1 - t)/(N + 1))`. -/
theorem cavityFieldVec_update_xi {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (σ : PerceptronSpin N) (ξ ξ' : Fin M → ℝ)
    (τ : ℝ) :
    cavityFieldVec J t q s ω z ((σ, update ξ k τ), ξ') =
      update (cavityFieldVec J t q s ω z ((σ, ξ), ξ')) k
        (cavityFieldVec J t q s ω z ((σ, update ξ k 0), ξ') k +
          Real.cos s * Real.sqrt ((1 - t) / (N + 1)) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVec_def, hk, ite_true]
    rw [smartPathField_xi_self t ω k' σ ξ τ]
    ring
  · simp only [update_of_ne hk', cavityFieldVec_def, smartPathField_xi_of_ne t ω hk']

/-- **The quenched coordinates are standard Gaussian.** If the entry `(k, i)` of the old rows is a
standard Gaussian coordinate of their law, so is `cavityQuenchedCoord k (inl i)` for the cavity
disorder; the coupling `a_k` always is. -/
theorem isStdGaussianCoord_cavityQuenchedCoord {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsFiniteMeasure Pold] (v : ℝ≥0) {k : Fin M}
    (hPold : ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ))) (j : Fin N ⊕ Unit) :
    IsStdGaussianCoord ((smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (cavityQuenchedCoord k j) (cavityQuenchedUpdate k j) := by
  rw [smartPathDisorder_eq]
  rcases j with i | u
  · exact ((((hPold i).prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod_left
      (Q := gaussianReal 0 v)).prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1) :)
  · exact ((((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal).prod_right (P := Pold)).prod_left
      (Q := gaussianReal 0 v)).prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1) :)

/-- The shared Gaussian `z_k` is a standard Gaussian coordinate of the cavity disorder. -/
theorem isStdGaussianCoord_cavity_z (Pold : Measure (Fin M → Fin N → ℝ)) [IsFiniteMeasure Pold]
    (v : ℝ≥0) (k : Fin M) :
    IsStdGaussianCoord ((smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun p => p.2 k) (fun p τ => (p.1, update p.2 k τ)) := by
  rw [smartPathDisorder_eq]
  exact ((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
    isStdGaussianCoord_gaussianReal).prod_right (P := (Pold.prod (Measure.pi fun _ : Fin M =>
      gaussianReal 0 1)).prod (gaussianReal 0 v)) :)

/-- The rows of independent standard Gaussians have standard Gaussian entries. -/
theorem isStdGaussianCoord_gaussianRows (k : Fin M) (i : Fin N) :
    IsStdGaussianCoord (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (fun g => g k i) (fun g τ => update g k (update (g k) i τ)) :=
  ((IsStdGaussianCoord.pi (μ := fun _ : Fin N => gaussianReal 0 1) (j := i)
    isStdGaussianCoord_gaussianReal).pi
    (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) (j := k) :)

/-! ### One coordinate at a time: the cavity instances -/

theorem measurable_cavityFieldVec_slice (J : Finset (Fin M)) (t q s : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    Measurable fun x : SmartPathState N M × (Fin M → ℝ) => cavityFieldVec J t q s p.1 p.2 x := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [cavityFieldVec_def, smartPathField_eq, smartPathFieldNoAux_eq]
  split_ifs <;> fun_prop

theorem measurable_cavityFieldEnergy_slice {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (J : Finset (Fin M)) (t q s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      cavityFieldEnergy V J t q s p.1 p.2 x := by
  simp only [cavityFieldEnergy_def]
  exact (by fun_prop : Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
    ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2).add
      (hV.comp (measurable_cavityFieldVec_slice J t q s p))

/-- The cavity Gibbs measure is a probability measure. -/
theorem isProbabilityMeasure_tilted_cavityFieldEnergy {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (J : Finset (Fin M)) (t q s : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    IsProbabilityMeasure (((smartPathBase N M).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) :=
  isProbabilityMeasure_tilted_of_ae_le
    (measurable_cavityFieldEnergy_slice hVm J t q s p).aemeasurable
    (ae_of_all _ fun x => cavityFieldEnergy_le hB J t q s p.1 p.2 x)

/-- The part of the cavity energy that does not see the field vector. -/
theorem measurable_cavity_spinEnergy (t : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) =>
      ((p.2.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.1.2 := by
  have hε : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => ((p.2.1.1.2 : ℤ) : ℝ) := by fun_prop
  exact (hε.mul_const _).mul ((measurable_snd.comp measurable_fst).comp measurable_fst)

theorem cavity_spinEnergy_le (t : ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (y : ℝ) :
    ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * y ≤ Real.sqrt (1 - t) * |y| :=
  (le_abs_self _).trans (le_of_eq (by
    rw [abs_mul, abs_mul, abs_units_cast_eq_one, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]))

/-- **Quenched integration by parts in one Gaussian coordinate of the cavity disorder.** Let `c` be
a standard Gaussian coordinate of a finite disorder law `P` whose lines leave `y` unchanged and
move the interpolated field `S̃_k` only, with slope `b₀ X(x)`. Then
`𝔼[c · replicaDiff F (X ∂_kV(S̃))] =
b₀ 𝔼[replicaDiff F (X² (∂_k²V + (∂_kV)²)(S̃)) + 2 ⟨F · pair(X ∂_kV(S̃) ⊗ X ∂_kV(S̃))⟩]`. -/
theorem integral_mul_replicaDiff_cavity_quenched {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {k : Fin M}
    (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' k (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' k (update S k r)) (V'' k (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable (V' k)) (hV''m : Measurable (V'' k)) {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' k S| ≤ D) (hD₂ : ∀ S, |V'' k S| ≤ D₂)
    (J : Finset (Fin M)) (t q s : ℝ) {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))}
    [IsFiniteMeasure P] {c : SmartPathDisorder N M × (Fin M → ℝ) → ℝ}
    {upd : SmartPathDisorder N M × (Fin M → ℝ) → ℝ → SmartPathDisorder N M × (Fin M → ℝ)}
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ p, upd p (c p) = p)
    (hy : ∀ p τ, (upd p τ).1.2 = p.1.2) {X : SmartPathState N M × (Fin M → ℝ) → ℝ}
    (hX : Measurable X) {BX : ℝ} (hXb : ∀ x, |X x| ≤ BX) (b₀ : ℝ)
    (hline : ∀ p x, ∃ A, ∀ τ, cavityFieldVec J t q s (upd p τ).1 (upd p τ).2 x =
      update (cavityFieldVec J t q s p.1 p.2 x) k (A + b₀ * X x * τ))
    {F : (R → SmartPathState N M × (Fin M → ℝ)) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) :
    ∫ p, c p * replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) F
        (fun x => X x * V' k (cavityFieldVec J t q s p.1 p.2 x)) ∂P =
      b₀ * ∫ p, (replicaDiff (((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2)) F
          (fun x => X x ^ 2 * (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
            V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x))) +
        2 * replicaPairAverage (((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2)) F
          (fun x y => X x * V' k (cavityFieldVec J t q s p.1 p.2 x) *
            (X y * V' k (cavityFieldVec J t q s p.1 p.2 y)))) ∂P := by
  set μ := (smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1) with hμ
  set Y : SmartPathDisorder N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → Fin M → ℝ :=
    fun p x => cavityFieldVec J t q s p.1 p.2 x with hYdef
  have hν (p : SmartPathDisorder N M × (Fin M → ℝ)) :=
    isProbabilityMeasure_tilted_cavityFieldEnergy hVm hB J t q s p
  have hE (p : SmartPathDisorder N M × (Fin M → ℝ)) : cavityFieldEnergy V J t q s p.1 p.2 =
      fun x => ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2 + V (Y p x) :=
    funext fun x => cavityFieldEnergy_def V J t q s p.1 p.2 x
  have h := hP.integral_mul_replicaDiff_tilted_update (μ := μ) (R := R) hc hupd hV hV' hVm hV'm
    hV''m hB hD hD₂ (e := fun p x => ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2) (Y := Y)
    (measurable_cavity_spinEnergy t) (measurable_cavityFieldVec J t q s)
    (fun p => ⟨Real.sqrt (1 - t) * |p.1.2|, fun x => cavity_spinEnergy_le t x p.1.2⟩)
    (fun p τ x => by simp only [hy]) (b := fun x => b₀ * X x) (hX.const_mul b₀) hX
    (Bb := |b₀| * BX) (hbb := fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hXb x) (abs_nonneg _)) hXb hline hF hFb
  simp only [hE] at hν ⊢
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hm : Measurable fun x => X x * V' k (Y p x) :=
    hX.mul (hV'm.comp (measurable_cavityFieldVec_slice J t q s p))
  have hm'' : Measurable fun x => V'' k (Y p x) :=
    hV''m.comp (measurable_cavityFieldVec_slice J t q s p)
  have hbXV : ∀ x, |X x * V' k (Y p x)| ≤ BX * D := fun x => by
    rw [abs_mul]; exact mul_le_mul (hXb x) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hXb x))
  have := hν p
  have hbr := replicaDiffWith_replicaDiff_eq (μ.tilted fun x =>
    ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2 + V (Y p x)) F hF hFb
    (fun x => X x * V' k (Y p x)) hm hbXV b₀
  have e1 : (fun x => b₀ * X x * V' k (Y p x)) = fun x => b₀ * (X x * V' k (Y p x)) :=
    funext fun x => mul_assoc _ _ _
  have e2 : (fun x => X x * (b₀ * X x) * V'' k (Y p x)) =
      fun x => b₀ * (X x ^ 2 * V'' k (Y p x)) := funext fun x => by ring
  have e3 : replicaDiff (μ.tilted fun x => ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2 +
        V (Y p x)) F (fun x => X x ^ 2 * (V'' k (Y p x) + V' k (Y p x) * V' k (Y p x))) =
      replicaDiff (μ.tilted fun x => ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2 +
        V (Y p x)) F (fun x => X x ^ 2 * V'' k (Y p x)) +
      replicaDiff (μ.tilted fun x => ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2 +
        V (Y p x)) F (fun x => X x * V' k (Y p x) * (X x * V' k (Y p x))) := by
    rw [← replicaDiff_add _ F hF.aestronglyMeasurable hFb
      (h₁ := fun x => X x ^ 2 * V'' k (Y p x))
      (h₂ := fun x => X x * V' k (Y p x) * (X x * V' k (Y p x)))
      (integrable_of_measurable_bound ((hX.pow_const 2).mul hm'') (M := BX ^ 2 * D₂)
        fun x => by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hXb x) 2) (hD₂ _) (abs_nonneg _)
            (pow_nonneg ((abs_nonneg _).trans (hXb x)) 2))
      (integrable_of_measurable_bound (hm.mul hm) (M := BX * D * (BX * D)) fun x => by
        rw [abs_mul]
        exact mul_le_mul (hbXV x) (hbXV x) (abs_nonneg _) ((abs_nonneg _).trans (hbXV x)))]
    congr 1
    funext x
    ring
  beta_reduce at hbr
  simp only [e1, e2]
  rw [hbr, e3]
  simp only [replicaDiff_const_mul]
  generalize replicaDiff _ F (fun x => X x ^ 2 * V'' k (Y p x)) = A₁
  generalize replicaDiff _ F (fun x => X x * V' k (Y p x) * (X x * V' k (Y p x))) = A₂
  generalize replicaPairAverage _ F (fun x y => X x * V' k (Y p x) * (X y * V' k (Y p y))) = A₃
  ring

/-- **Integration by parts in one Gaussian coordinate of the cavity base law.** Let `c` be a
standard Gaussian coordinate of `μ = smartPathBase ⊗ 𝒩(0, 1)^M` whose lines leave the spins
unchanged and move the interpolated field `S̃_k` only, with constant slope `b₀`. For an observable
of the spins, `replicaDiff ν F (c X₀ ∂_kV(S̃)) = X₀ b₀ replicaDiff ν F ((∂_k²V + (∂_kV)²)(S̃))`. -/
theorem replicaDiff_cavity_base {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {k : Fin M}
    (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' k (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' k (update S k r)) (V'' k (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable (V' k)) (hV''m : Measurable (V'' k)) {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' k S| ≤ D) (hD₂ : ∀ S, |V'' k S| ≤ D₂)
    (J : Finset (Fin M)) (t q s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ))
    {c : SmartPathState N M × (Fin M → ℝ) → ℝ}
    {upd : SmartPathState N M × (Fin M → ℝ) → ℝ → SmartPathState N M × (Fin M → ℝ)}
    (hμ : IsStdGaussianCoord ((smartPathBase N M).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) c upd)
    (hc : Integrable c ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
    (hupd : ∀ x, upd x (c x) = x) (hspin : ∀ x τ, (upd x τ).1.1 = x.1.1) (X₀ b₀ : ℝ)
    (hline : ∀ x, ∃ A, ∀ τ, cavityFieldVec J t q s p.1 p.2 (upd x τ) =
      update (cavityFieldVec J t q s p.1 p.2 x) k (A + b₀ * τ))
    {f : (R → PerceptronSpin N) → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C) :
    replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x => c x * (X₀ * V' k (cavityFieldVec J t q s p.1 p.2 x))) =
      X₀ * b₀ * replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x => V'' k (cavityFieldVec J t q s p.1 p.2 x) +
          V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x)) := by
  classical
  have hE : cavityFieldEnergy V J t q s p.1 p.2 =
      fun x => ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2 +
        V (cavityFieldVec J t q s p.1 p.2 x) :=
    funext fun x => cavityFieldEnergy_def V J t q s p.1 p.2 x
  have hY : Measurable fun x => cavityFieldVec J t q s p.1 p.2 x :=
    measurable_cavityFieldVec_slice J t q s p
  have h := hμ.replicaDiff_tilted_mul_update (R := R) hc hupd hV hV' hVm hV'm hV''m hB hD hD₂
    (e := fun x => ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2) (Y := fun x =>
      cavityFieldVec J t q s p.1 p.2 x)
    ((measurable_cavity_spinEnergy t).comp measurable_prodMk_left) hY
    (fun x => cavity_spinEnergy_le t x p.1.2) (fun x τ => by simp only [hspin])
    (b := fun _ => b₀) (X := fun _ => X₀) measurable_const measurable_const (Bb := |b₀|)
    (BX := |X₀|) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) hline
    (F := fun σ => f fun r => (σ r).1.1) (hf.comp (measurable_pi_iff.2 fun r =>
      (measurable_fst.comp measurable_fst).comp (measurable_pi_apply r))) (C := C)
    (fun σ => hfb _) (fun σ r τ => by
      have h : (fun r' => (update σ r (upd (σ r) τ) r').1.1) = fun r' => (σ r').1.1 := by
        funext r'
        by_cases hr : r' = r
        · subst hr; rw [update_self, hspin]
        · rw [update_of_ne hr]
      exact congrArg f h)
  rw [hE, h, ← replicaDiff_const_mul]

/-! ### Splitting the energy speed into its Gaussian coordinates -/

theorem abs_cavityCoef_le (t : ℝ) (σ : PerceptronSpin N) (j : Fin N ⊕ Unit) :
    |cavityCoef N t σ j| ≤ (Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)) := by
  have h1 : 0 ≤ (Real.sqrt (N + 1 : ℕ))⁻¹ := by positivity
  have h2 : 0 ≤ Real.sqrt (t / (N + 1)) := Real.sqrt_nonneg _
  rcases j with i | u
  · simp only [cavityCoef, Sum.elim_inl, abs_mul, abs_units_cast_eq_one, mul_one, abs_of_nonneg h1]
    linarith
  · simp only [cavityCoef, Sum.elim_inr, abs_mul, abs_units_cast_eq_one, mul_one, abs_of_nonneg h2]
    linarith

theorem measurable_cavityCoef (t : ℝ) (j : Fin N ⊕ Unit) :
    Measurable fun x : SmartPathState N M × (Fin M → ℝ) => cavityCoef N t x.1.1 j :=
  (measurable_of_countable fun σ : PerceptronSpin N => cavityCoef N t σ j).comp
    (measurable_fst.comp measurable_fst)

theorem abs_cavityCoef_dotProduct_le (t : ℝ) (σ τ : PerceptronSpin N) :
    |cavityCoef N t σ ⬝ᵥ cavityCoef N t τ| ≤
      (N + 1) * (((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1))) *
        ((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)))) := by
  rw [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    ((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1))) *
      ((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)))) fun j _ => ?_).trans
    (le_of_eq ?_))
  · rw [abs_mul]
    exact mul_le_mul (abs_cavityCoef_le t σ j) (abs_cavityCoef_le t τ j) (abs_nonneg _)
      (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit, nsmul_eq_mul]
    push_cast
    ring

theorem measurable_cavityCoef_dotProduct (t : ℝ) :
    Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) =>
      cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_cavityCoef t j).comp measurable_fst).mul
      ((measurable_cavityCoef t j).comp measurable_snd)

/-- **The speed of one interpolated field, coordinate by coordinate.** For `k ∈ J`,
`∂_kV(S̃) · dS̃_k/ds = ∑_j g_{k,j} (−sin s · cavityCoef_j ∂_kV) + z_k cos s √q ∂_kV
+ ξ_k (−sin s √((1-t)/(N+1))) ∂_kV + ξ̂_k cos s √(1-q) ∂_kV`. -/
theorem mul_cavityFieldDeriv_eq {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q s w : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (x : SmartPathState N M × (Fin M → ℝ)) :
    w * cavityFieldDeriv J t q s p.1 p.2 x k =
      (∑ j, cavityQuenchedCoord k j p * (-Real.sin s * (cavityCoef N t x.1.1 j * w))) +
        p.2 k * (Real.cos s * (Real.sqrt q * w)) +
        x.1.2 k * (-Real.sin s * Real.sqrt ((1 - t) / (N + 1)) * w) +
        x.2 k * (Real.cos s * Real.sqrt (1 - q) * w) := by
  have hsum : ∑ j, cavityQuenchedCoord k j p * (-Real.sin s * (cavityCoef N t x.1.1 j * w)) =
      -Real.sin s * w * (cavityCoef N t x.1.1 ⬝ᵥ Sum.elim (p.1.1.1 k) (fun _ => p.1.1.2 k)) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rcases j with i | u <;> simp only [cavityQuenchedCoord, Sum.elim_inl, Sum.elim_inr] <;> ring
  rw [hsum, cavityFieldDeriv_def, ite_eq_left hk, smartPathField_eq_dotProduct]
  ring

/-- The auxiliary coordinates times a bounded observable are integrable under the cavity Gibbs
measure. -/
theorem integrable_tilted_cavity_aux_mul {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (J : Finset (Fin M)) (t q s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ))
    (k : Fin M) {g : SmartPathState N M × (Fin M → ℝ) → ℝ} (hg : Measurable g) {G : ℝ}
    (hgb : ∀ x, |g x| ≤ G) :
    Integrable (fun x => x.1.2 k * g x) (((smartPathBase N M).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) ∧
    Integrable (fun x => x.2 k * g x) (((smartPathBase N M).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) := by
  have hγ : Integrable (fun ξ : Fin M → ℝ => ξ k) (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
      (by simpa using integrable_pow_gaussianReal 0 1 1)
  have hE := (measurable_cavityFieldEnergy_slice hVm J t q s p).aemeasurable
    (μ := (smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
  have hEb := ae_of_all ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    fun x => cavityFieldEnergy_le hB J t q s p.1 p.2 x
  refine ⟨integrable_tilted_of_ae_le hE hEb ?_, integrable_tilted_of_ae_le hE hEb ?_⟩
  · have h1 : Integrable (fun x : SmartPathState N M × (Fin M → ℝ) => x.1.2 k)
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
      ((hγ.comp_snd _ : Integrable (fun x : SmartPathState N M => x.2 k) (smartPathBase N M))
        |>.comp_fst _)
    exact (h1.bdd_mul_of_abs_le hg.aestronglyMeasurable (ae_of_all _ hgb)).congr
      (ae_of_all _ fun x => mul_comm _ _)
  · exact ((hγ.comp_snd _).bdd_mul_of_abs_le hg.aestronglyMeasurable (ae_of_all _ hgb)).congr
      (ae_of_all _ fun x => mul_comm _ _)

/-- The auxiliary coordinate `ξ_k` of the cavity base law is a standard Gaussian coordinate. -/
theorem isStdGaussianCoord_cavityBase_xi (k : Fin M) :
    IsStdGaussianCoord ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun x => x.1.2 k) (fun x τ => ((x.1.1, update x.1.2 k τ), x.2)) := by
  have h : IsStdGaussianCoord (smartPathBase N M) (fun x => x.2 k)
      (fun x τ => (x.1, update x.2 k τ)) := by
    rw [smartPathBase_eq]
    exact ((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal).prod_right
        (P := (Measure.count : Measure (PerceptronSpin N))) :)
  exact (h.prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1) :)

/-- The new auxiliary coordinate `ξ̂_k` of the cavity base law is a standard Gaussian
coordinate. -/
theorem isStdGaussianCoord_cavityBase_xiHat (k : Fin M) :
    IsStdGaussianCoord ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun x => x.2 k) (fun x τ => (x.1, update x.2 k τ)) :=
  ((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
    isStdGaussianCoord_gaussianReal).prod_right (P := smartPathBase N M) :)

theorem integrable_cavityBase_aux (k : Fin M) :
    Integrable (fun x : SmartPathState N M × (Fin M → ℝ) => x.1.2 k)
      ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ∧
    Integrable (fun x : SmartPathState N M × (Fin M → ℝ) => x.2 k)
      ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have hγ : Integrable (fun ξ : Fin M → ℝ => ξ k) (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
      (by simpa using integrable_pow_gaussianReal 0 1 1)
  exact ⟨(hγ.comp_snd _ : Integrable (fun x : SmartPathState N M => x.2 k) (smartPathBase N M))
    |>.comp_fst _, hγ.comp_snd _⟩

/-- **The replica difference of one field speed, coordinate by coordinate.** For `k ∈ J` and an
observable of the spins, the auxiliary coordinates `ξ_k`, `ξ̂_k` are integrated by parts at fixed
disorder; the quenched coordinates `g_{k,j}`, `z_k` are left as factors. -/
theorem replicaDiff_mul_cavityFieldDeriv_eq {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {J : Finset (Fin M)} {k : Fin M}
    (hk : k ∈ J) (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' k (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' k (update S k r)) (V'' k (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable (V' k)) (hV''m : Measurable (V'' k)) {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' k S| ≤ D) (hD₂ : ∀ S, |V'' k S| ≤ D₂) (t q s : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) {f : (R → PerceptronSpin N) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C) :
    Integrable (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x) *
        cavityFieldDeriv J t q s p.1 p.2 x k) (((smartPathBase N M).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) ∧
    replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x) *
          cavityFieldDeriv J t q s p.1 p.2 x k) =
      (∑ j, cavityQuenchedCoord k j p * (-Real.sin s * replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
          (fun x => cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x)))) +
        p.2 k * (Real.cos s * replicaDiff (((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
          (fun x => Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 x))) +
        (-Real.sin s * Real.sqrt ((1 - t) / (N + 1)) *
            (Real.cos s * Real.sqrt ((1 - t) / (N + 1))) +
          Real.cos s * Real.sqrt (1 - q) * (Real.sin s * Real.sqrt (1 - q))) *
          replicaDiff (((smartPathBase N M).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
          (fun x => V'' k (cavityFieldVec J t q s p.1 p.2 x) +
            V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x)) := by
  classical
  have := isProbabilityMeasure_tilted_cavityFieldEnergy hVm hB J t q s p
  set c₂ := Real.sqrt ((1 - t) / (N + 1)) with hc₂
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1 :=
    hf.comp (measurable_pi_iff.2 fun r =>
      (measurable_fst.comp measurable_fst).comp (measurable_pi_apply r))
  have hY : Measurable fun x => cavityFieldVec J t q s p.1 p.2 x :=
    measurable_cavityFieldVec_slice J t q s p
  have hV'Y : Measurable fun x => V' k (cavityFieldVec J t q s p.1 p.2 x) := hV'm.comp hY
  have hcb (x : SmartPathState N M × (Fin M → ℝ)) (j : Fin N ⊕ Unit) (w : ℝ) :
      |cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x)| ≤
        ((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1))) * D := by
    rw [abs_mul]
    exact mul_le_mul (abs_cavityCoef_le t x.1.1 j) (hD _) (abs_nonneg _) (by positivity)
  have hcst (a : ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
      |a * V' k (cavityFieldVec J t q s p.1 p.2 x)| ≤ |a| * D := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
  have hAj (j : Fin N ⊕ Unit) : Integrable (fun x => cavityQuenchedCoord k j p *
      (-Real.sin s * (cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x))))
      (((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) :=
    ((integrable_of_measurable_bound ((measurable_cavityCoef t j).mul hV'Y)
      fun x => hcb x j 0).const_mul _).const_mul _
  have hA := integrable_finsetSum Finset.univ fun j _ => hAj j
  have hBz : Integrable (fun x => p.2 k * (Real.cos s * (Real.sqrt q *
      V' k (cavityFieldVec J t q s p.1 p.2 x))))
      (((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) :=
    ((integrable_of_measurable_bound (hV'Y.const_mul _) (hcst _)).const_mul _).const_mul _
  have hξ := (integrable_tilted_cavity_aux_mul hVm hB J t q s p k
    (g := fun x => -Real.sin s * c₂ * V' k (cavityFieldVec J t q s p.1 p.2 x))
    (hV'Y.const_mul _) (hcst _)).1
  have hξ' := (integrable_tilted_cavity_aux_mul hVm hB J t q s p k
    (g := fun x => Real.cos s * Real.sqrt (1 - q) * V' k (cavityFieldVec J t q s p.1 p.2 x))
    (hV'Y.const_mul _) (hcst _)).2
  have hsplit : (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x) *
      cavityFieldDeriv J t q s p.1 p.2 x k) = fun x =>
      (∑ j, cavityQuenchedCoord k j p *
          (-Real.sin s * (cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x)))) +
        p.2 k * (Real.cos s * (Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 x))) +
        x.1.2 k * (-Real.sin s * c₂ * V' k (cavityFieldVec J t q s p.1 p.2 x)) +
        x.2 k * (Real.cos s * Real.sqrt (1 - q) * V' k (cavityFieldVec J t q s p.1 p.2 x)) :=
    funext fun x => mul_cavityFieldDeriv_eq hk t q s _ p x
  refine ⟨by rw [hsplit]; exact ((hA.add hBz).add hξ).add hξ', ?_⟩
  rw [hsplit, replicaDiff_add _ _ hFm.aestronglyMeasurable (fun σ => hfb _) ?_ ?_,
    replicaDiff_add _ _ hFm.aestronglyMeasurable (fun σ => hfb _) ?_ ?_,
    replicaDiff_add _ _ hFm.aestronglyMeasurable (fun σ => hfb _) ?_ ?_,
    replicaDiff_finset_sum _ _ hFm.aestronglyMeasurable (fun σ => hfb _) _ _ fun j _ => hAj j,
    replicaDiff_cavity_base hV hV' hVm hV'm hV''m hB hD hD₂ J t q s p
      (isStdGaussianCoord_cavityBase_xi k) (integrable_cavityBase_aux k).1 (fun x => by simp)
      (fun x τ => rfl) (-Real.sin s * c₂) (Real.cos s * c₂)
      (fun x => ⟨_, fun τ => cavityFieldVec_update_xi hk t q s p.1 p.2 x.1.1 x.1.2 x.2 τ⟩)
      hf hfb,
    replicaDiff_cavity_base hV hV' hVm hV'm hV''m hB hD hD₂ J t q s p
      (isStdGaussianCoord_cavityBase_xiHat k) (integrable_cavityBase_aux k).2 (fun x => by simp)
      (fun x τ => rfl) (Real.cos s * Real.sqrt (1 - q)) (Real.sin s * Real.sqrt (1 - q))
      (fun x => ⟨_, fun τ => cavityFieldVec_update_xiHat hk t q s p.1 p.2 x.1 x.2 τ⟩)
      hf hfb]
  · simp only [replicaDiff_const_mul]
    ring
  · exact hA
  · exact hBz
  · exact hA.add hBz
  · exact hξ
  · exact (hA.add hBz).add hξ
  · exact hξ'

/-! ### Assembly: the derivative of the second interpolation -/

theorem integrable_cavityQuenchedCoord {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (v : ℝ≥0) {k : Fin M} (hPold : ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    (j : Fin N ⊕ Unit) :
    Integrable (cavityQuenchedCoord k j) ((smartPathDisorder Pold v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have hγ : Integrable (fun ξ : Fin M → ℝ => ξ k) (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
      (by simpa using integrable_pow_gaussianReal 0 1 1)
  rw [smartPathDisorder_eq]
  rcases j with i | u
  · exact (((hPold i).comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)).comp_fst
      (gaussianReal 0 v)).comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)
  · exact (((hγ.comp_snd Pold).comp_fst (gaussianReal 0 v))).comp_fst
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- **One field of the second interpolation, integrated by parts.** For `k ∈ J`, `t, q ∈ [0, 1]`
and an observable of the spins, the expected replica difference of the speed of the field `k` is
`2 sin s cos s 𝔼 ⟨f · pair((q − R^t) ∂_kV(S̃) ⊗ ∂_kV(S̃))⟩`: the one-replica terms cancel
because `S_{k,t}` and `θ_k` both have variance one, and the cross-replica terms carry the
covariance `R^t` of `S_{k,t}` and `q` of `θ_k`. -/
theorem integral_replicaDiff_mul_cavityFieldDeriv_eq {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {J : Finset (Fin M)} {k : Fin M}
    (hk : k ∈ J) (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' k (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' k (update S k r)) (V'' k (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable (V' k)) (hV''m : Measurable (V'' k)) {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' k S| ≤ D) (hD₂ : ∀ S, |V'' k S| ≤ D₂) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {f : (R → PerceptronSpin N) → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C) :
    Integrable (fun p => replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x) *
          cavityFieldDeriv J t q s p.1 p.2 x k))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ∧
    ∫ p, replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x) *
          cavityFieldDeriv J t q s p.1 p.2 x k)
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
      2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y)))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  set μ := (smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1) with hμ
  set P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    with hPdef
  set F : (R → SmartPathState N M × (Fin M → ℝ)) → ℝ := fun σ => f fun r => (σ r).1.1 with hF
  set c₂ := Real.sqrt ((1 - t) / (N + 1)) with hc₂
  set cb := (Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)) with hcb
  set n : ℝ := (Fintype.card R : ℝ) with hn
  have hcb0 : 0 ≤ cb := by positivity
  have hprob := isProbabilityMeasure_tilted_cavityFieldEnergy (N := N) hVm hB J t q s
  have hFm : Measurable F := hf.comp (measurable_pi_iff.2 fun r =>
    (measurable_fst.comp measurable_fst).comp (measurable_pi_apply r))
  have hFb : ∀ σ, |F σ| ≤ C := fun σ => hfb _
  have hEm := measurable_cavityFieldEnergy (N := N) hVm J t q s
  have hYm := measurable_cavityFieldVec (N := N) J t q s
  have hV'Ym := hV'm.comp hYm
  have hcm (j : Fin N ⊕ Unit) : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => cavityCoef N t p.2.1.1 j :=
    (measurable_cavityCoef (M := M) t j).comp measurable_snd
  have hWm : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) =>
      V'' k (cavityFieldVec J t q s p.1.1 p.1.2 p.2) +
        V' k (cavityFieldVec J t q s p.1.1 p.1.2 p.2) *
          V' k (cavityFieldVec J t q s p.1.1 p.1.2 p.2) :=
    (hV''m.comp hYm).add (hV'Ym.mul hV'Ym)
  have hWb : ∀ S, |V'' k S + V' k S * V' k S| ≤ D₂ + D * D := fun S => by
    refine (abs_add_le _ _).trans (add_le_add (hD₂ S) ?_)
    rw [abs_mul]
    exact mul_le_mul (hD S) (hD S) (abs_nonneg _) ((abs_nonneg _).trans (hD S))
  have hcVb (j : Fin N ⊕ Unit) (x : SmartPathState N M × (Fin M → ℝ)) (S : Fin M → ℝ) :
      |cavityCoef N t x.1.1 j * V' k S| ≤ cb * D := by
    rw [abs_mul]
    exact mul_le_mul (abs_cavityCoef_le t x.1.1 j) (hD S) (abs_nonneg _) hcb0
  have hqVb (S : Fin M → ℝ) : |Real.sqrt q * V' k S| ≤ |Real.sqrt q| * D := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD S) (abs_nonneg _)
  -- replica differences of bounded observables, as functions of the disorder
  have hrD {h : SmartPathDisorder N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ}
      (hh : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => h p.1 p.2) {H : ℝ} (hhb : ∀ p x, |h p x| ≤ H) :
      Measurable (fun p => replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F
        (h p)) ∧
      ∀ p, |replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F (h p)| ≤
        C * (n * H + n * H) :=
    ⟨measurable_replicaDiff_tilted hEm hh hFm, fun p => by
      have := hprob p
      exact abs_replicaDiff_le _ F hFm hFb _ hh.of_uncurry_left (hhb p)⟩
  have hmulI {c : SmartPathDisorder N M × (Fin M → ℝ) → ℝ} (hc : Integrable c P)
      {g : SmartPathDisorder N M × (Fin M → ℝ) → ℝ} (hg : Measurable g) {K : ℝ}
      (hgb : ∀ p, |g p| ≤ K) (a : ℝ) : Integrable (fun p => c p * (a * g p)) P :=
    (hc.bdd_mul_of_abs_le (hg.const_mul a).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb p) (abs_nonneg _))).congr
      (ae_of_all _ fun p => mul_comm _ _)
  have hG (j : Fin N ⊕ Unit) := integrable_cavityQuenchedCoord v hPoldi j (k := k)
  have hz : Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) => p.2 k) P :=
    (integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => x) (by simpa using integrable_pow_gaussianReal 0 1 1)).comp_snd _
  have hrDj (j : Fin N ⊕ Unit) := hrD (h := fun p x => cavityCoef N t x.1.1 j *
    V' k (cavityFieldVec J t q s p.1 p.2 x)) ((hcm j).mul hV'Ym) fun p x => hcVb j x _
  have hrDz := hrD (h := fun p x => Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 x))
    (hV'Ym.const_mul _) fun p x => hqVb _
  have hrDW := hrD (h := fun p x => V'' k (cavityFieldVec J t q s p.1 p.2 x) +
    V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x))
    hWm fun p x => hWb _
  set κ := -Real.sin s * c₂ * (Real.cos s * c₂) +
    Real.cos s * Real.sqrt (1 - q) * (Real.sin s * Real.sqrt (1 - q)) with hκ
  have hint1 (j : Fin N ⊕ Unit) := hmulI (hG j) (hrDj j).1 (hrDj j).2 (-Real.sin s)
  have hint2 := hmulI hz hrDz.1 hrDz.2 (Real.cos s)
  have hint3 := (integrable_of_measurable_bound hrDW.1 hrDW.2 (m := P)).const_mul κ
  have hpt (p : SmartPathDisorder N M × (Fin M → ℝ)) :=
    (replicaDiff_mul_cavityFieldDeriv_eq hk hV hV' hVm hV'm hV''m hB hD hD₂ t q s p hf hfb).2
  refine ⟨(((integrable_finsetSum Finset.univ fun j _ => hint1 j).add hint2).add hint3).congr
    (ae_of_all _ fun p => (hpt p).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add ?_ hint3, integral_add ?_ hint2,
    integral_finsetSum _ fun j _ => hint1 j]
  rotate_left
  · exact integrable_finsetSum Finset.univ fun j _ => hint1 j
  · exact (integrable_finsetSum Finset.univ fun j _ => hint1 j).add hint2
  -- the quenched coordinates
  have hQj (j : Fin N ⊕ Unit) := integral_mul_replicaDiff_cavity_quenched (R := R) hV hV' hVm
    hV'm hV''m hB hD hD₂ J t q s (isStdGaussianCoord_cavityQuenchedCoord v hPold j) (hG j)
    (cavityQuenchedUpdate_self k j) (fun p τ => (cavityQuenchedUpdate_snd_fst k j p τ).1)
    (measurable_cavityCoef t j) (fun x => abs_cavityCoef_le t x.1.1 j) (Real.cos s)
    (fun p x => ⟨_, fun τ => cavityFieldVec_cavityQuenchedUpdate hk t q s j p τ x⟩) hFm hFb
  have hQz := integral_mul_replicaDiff_cavity_quenched (R := R) hV hV' hVm hV'm hV''m hB hD
    hD₂ J t q s (isStdGaussianCoord_cavity_z Pold v k) hz (fun p => by simp)
    (fun p τ => rfl) (X := fun _ => Real.sqrt q) measurable_const
    (fun _ => (abs_of_nonneg (Real.sqrt_nonneg q)).le) (Real.sin s)
    (fun p x => ⟨_, fun τ => cavityFieldVec_update_z hk t q s p.1 p.2 τ x⟩) hFm hFb
  have e1 (j : Fin N ⊕ Unit) : ∫ p, cavityQuenchedCoord k j p * (-Real.sin s *
      replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F
        (fun x => cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x))) ∂P =
      -Real.sin s * ∫ p, cavityQuenchedCoord k j p *
      replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F
        (fun x => cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x)) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  have e2 : ∫ p, p.2 k * (Real.cos s * replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2))
      F (fun x => Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 x))) ∂P =
      Real.cos s * ∫ p, p.2 k * replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2))
      F (fun x => Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 x)) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  rw [← hμ, ← hPdef] at hQj hQz
  simp only [e1, e2, hQj, hQz, integral_const_mul]
  -- back to one integral
  have hpx : Measurable fun q' : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      ((SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ))) =>
      (q'.1, q'.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpy : Measurable fun q' : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      ((SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ))) =>
      (q'.1, q'.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hQjI (j : Fin N ⊕ Unit) : Integrable (fun p =>
      replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F
        (fun x => cavityCoef N t x.1.1 j ^ 2 * (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
          V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x))) +
      2 * replicaPairAverage (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F
        (fun x y => cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x) *
          (cavityCoef N t y.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 y)))) P := by
    have h := hrD (h := fun p x => cavityCoef N t x.1.1 j ^ 2 *
      (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x)))
      (((hcm j).pow_const 2).mul hWm) (H := cb ^ 2 * (D₂ + D * D)) fun p x => by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_cavityCoef_le t x.1.1 j) 2)
          (hWb _) (abs_nonneg _) (by positivity)
    refine (integrable_of_measurable_bound h.1 h.2).add
      ((integrable_replicaPairAverage_tilted_of_bound hEm hprob
        ((((hcm j).comp hpx).mul (hV'Ym.comp hpx)).mul (((hcm j).comp hpy).mul
          (hV'Ym.comp hpy))) (K := cb * D * (cb * D)) (fun p x y => ?_) hFm hFb).const_mul 2)
    rw [abs_mul]
    exact mul_le_mul (hcVb j x _) (hcVb j y _) (abs_nonneg _) ((abs_nonneg _).trans (hcVb j x 0))
  have hQzI : Integrable (fun p =>
      replicaDiff (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F
        (fun x => Real.sqrt q ^ 2 * (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
          V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x))) +
      2 * replicaPairAverage (μ.tilted (cavityFieldEnergy V J t q s p.1 p.2)) F
        (fun x y => Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 x) *
          (Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 y)))) P := by
    have h := hrD (h := fun p x => Real.sqrt q ^ 2 *
      (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x)))
      (hWm.const_mul _) (H := |Real.sqrt q ^ 2| * (D₂ + D * D)) fun p x => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hWb _) (abs_nonneg _)
    refine (integrable_of_measurable_bound h.1 h.2).add
      ((integrable_replicaPairAverage_tilted_of_bound hEm hprob
        (((hV'Ym.comp hpx).const_mul _).mul ((hV'Ym.comp hpy).const_mul _))
        (K := |Real.sqrt q| * D * (|Real.sqrt q| * D)) (fun p x y => ?_) hFm hFb).const_mul 2)
    rw [abs_mul]
    exact mul_le_mul (hqVb _) (hqVb _) (abs_nonneg _) ((abs_nonneg _).trans (hqVb 0))
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => ((hQjI j).const_mul _).const_mul _,
    ← integral_add ?_ ?_, ← integral_add ?_ ?_]
  rotate_left
  · exact (integrable_finsetSum _ fun j _ => ((hQjI j).const_mul _).const_mul _).add
      ((hQzI.const_mul _).const_mul _)
  · exact (integrable_of_measurable_bound hrDW.1 hrDW.2 (m := P)).const_mul κ
  · exact integrable_finsetSum _ fun j _ => ((hQjI j).const_mul _).const_mul _
  · exact (hQzI.const_mul _).const_mul _
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  -- the algebra at fixed disorder
  have := hprob p
  set ν := μ.tilted (cavityFieldEnergy V J t q s p.1 p.2) with hν
  have hY := measurable_cavityFieldVec_slice J t q s p
  have hV'x := hV'm.comp hY
  have hWx : Measurable fun x => V'' k (cavityFieldVec J t q s p.1 p.2 x) +
      V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x) :=
    (hV''m.comp hY).add (hV'x.mul hV'x)
  have hsumrD : ∑ j, replicaDiff ν F (fun x => cavityCoef N t x.1.1 j ^ 2 *
      (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x))) =
      (1 - c₂ ^ 2) * replicaDiff ν F (fun x => V'' k (cavityFieldVec J t q s p.1 p.2 x) +
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x)) := by
    rw [← replicaDiff_finset_sum ν F hFm.aestronglyMeasurable hFb Finset.univ
      (fun j x => cavityCoef N t x.1.1 j ^ 2 * (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x)))
      fun j _ => integrable_of_measurable_bound (((measurable_cavityCoef t j).pow_const 2).mul hWx)
        (M := cb ^ 2 * (D₂ + D * D)) fun x => by
          show |_ * _| ≤ _
          rw [abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_cavityCoef_le t x.1.1 j) 2)
            (hWb _) (abs_nonneg _) (by positivity), ← replicaDiff_const_mul]
    congr 1
    funext x
    rw [← Finset.sum_mul]
    congr 1
    have h := cavityCoef_dotProduct_self_add ht x.1.1
    rw [dotProduct] at h
    simp only [sq] at h ⊢
    linarith
  have hR (x y : SmartPathState N M × (Fin M → ℝ)) :=
    abs_cavityCoef_dotProduct_le t x.1.1 y.1.1
  have hVV (x y : SmartPathState N M × (Fin M → ℝ)) :
      |V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y)| ≤
        D * D := by
    rw [abs_mul]; exact mul_le_mul (hD _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hD 0))
  have hVVm : Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) =>
      V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y)) :=
    (hV'x.comp measurable_fst).mul (hV'x.comp measurable_snd)
  have hRm := measurable_cavityCoef_dotProduct (N := N) (M := M) t
  have hsumPA : ∑ j, replicaPairAverage ν F (fun x y =>
      cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x) *
        (cavityCoef N t y.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 y))) =
      replicaPairAverage ν F (fun x y => cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1 *
        (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y))) := by
    rw [← replicaPairAverage_finset_sum ν hFm hFb Finset.univ (K := cb * D * (cb * D))
      (U := fun j x y => cavityCoef N t x.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 x) *
        (cavityCoef N t y.1.1 j * V' k (cavityFieldVec J t q s p.1 p.2 y)))
      (fun j _ => (((measurable_cavityCoef t j).comp measurable_fst).mul
        (hV'x.comp measurable_fst)).mul (((measurable_cavityCoef t j).comp measurable_snd).mul
          (hV'x.comp measurable_snd)))
      (fun j _ x y => by
        rw [abs_mul]
        exact mul_le_mul (hcVb j x _) (hcVb j y _) (abs_nonneg _)
          ((abs_nonneg _).trans (hcVb j x 0)))]
    congr 1
    funext x y
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hzrD : replicaDiff ν F (fun x => Real.sqrt q ^ 2 *
      (V'' k (cavityFieldVec J t q s p.1 p.2 x) +
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x))) =
      q * replicaDiff ν F (fun x => V'' k (cavityFieldVec J t q s p.1 p.2 x) +
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x)) := by
    simp only [Real.sq_sqrt hq.1]
    exact replicaDiff_const_mul ν F q _
  have hzPA : replicaPairAverage ν F (fun x y => Real.sqrt q *
      V' k (cavityFieldVec J t q s p.1 p.2 x) *
        (Real.sqrt q * V' k (cavityFieldVec J t q s p.1 p.2 y))) =
      q * replicaPairAverage ν F (fun x y => V' k (cavityFieldVec J t q s p.1 p.2 x) *
        V' k (cavityFieldVec J t q s p.1 p.2 y)) := by
    rw [← replicaPairAverage_const_mul]
    congr 1
    funext x y
    linear_combination (V' k (cavityFieldVec J t q s p.1 p.2 x) *
      V' k (cavityFieldVec J t q s p.1 p.2 y)) * Real.mul_self_sqrt hq.1
  have hkPA : replicaPairAverage ν F (fun x y =>
      (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
        (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y))) =
      q * replicaPairAverage ν F (fun x y => V' k (cavityFieldVec J t q s p.1 p.2 x) *
        V' k (cavityFieldVec J t q s p.1 p.2 y)) -
      replicaPairAverage ν F (fun x y => cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1 *
        (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y))) := by
    rw [← replicaPairAverage_const_mul, ← replicaPairAverage_sub ν hFm hFb
      (U₁ := fun x y => q * (V' k (cavityFieldVec J t q s p.1 p.2 x) *
        V' k (cavityFieldVec J t q s p.1 p.2 y)))
      (U₂ := fun x y => cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1 *
        (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y)))
      (hVVm.const_mul q) (hRm.mul hVVm) (K := (|q| + (N + 1) * (cb * cb)) * (D * D))
      (fun x y => ?_) (fun x y => ?_)]
    · congr 1
      funext x y
      ring
    · rw [abs_mul]
      exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (hVV x y) (abs_nonneg _)
        (by positivity)
    · rw [abs_mul]
      exact mul_le_mul ((hR x y).trans (le_add_of_nonneg_left (abs_nonneg _))) (hVV x y)
        (abs_nonneg _) (by positivity)
  have hdist (a b : Fin N ⊕ Unit → ℝ) : ∑ j, -Real.sin s * (Real.cos s * (a j + 2 * b j)) =
      -Real.sin s * (Real.cos s * (∑ j, a j + 2 * ∑ j, b j)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1q := Real.mul_self_sqrt (sub_nonneg.2 hq.2)
  rw [hdist, hsumrD, hsumPA, hzrD, hzPA, hkPA, hκ]
  linear_combination (Real.cos s * Real.sin s * replicaDiff ν F
    (fun x => V'' k (cavityFieldVec J t q s p.1 p.2 x) +
      V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 x))) * h1q

/-- **The derivative of the second interpolation, integrated by parts (Lemma 5.3.2, main
identity).** For a field energy `V` with bounded first and diagonal second partials,
`t, q ∈ [0, 1]`,
old rows whose entries `g_{k,i}` (`k ∈ J`) are integrable standard Gaussian coordinates of their
law, and an observable `f` of the spins,
`𝔼 replicaDiff ν_s f (dE_s/ds) =
2 sin s cos s 𝔼 ⟨f · pair((q − R^t) ∑_{k∈J} ∂_kV(S̃) ⊗ ∂_kV(S̃))⟩_s`. -/
theorem integral_replicaDiff_cavityFieldEnergyDeriv_eq {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ k S r, HasDerivAt (fun r => V (update S k r)) (V' k (update S k r)) r)
    (hV' : ∀ k S r, HasDerivAt (fun r => V' k (update S k r)) (V'' k (update S k r)) r)
    (hVm : Measurable V) (hV'm : ∀ k, Measurable (V' k)) (hV''m : ∀ k, Measurable (V'' k))
    {B D D₂ : ℝ} (hB : ∀ S, V S ≤ B) (hD : ∀ k S, |V' k S| ≤ D) (hD₂ : ∀ k S, |V'' k S| ≤ D₂)
    (J : Finset (Fin M)) {t q : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {f : (R → PerceptronSpin N) → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C) :
    ∫ p, replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (cavityFieldEnergyDeriv V' J t q s p.1 p.2)
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
      2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  set cb := (Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)) with hcb
  have hprob := isProbabilityMeasure_tilted_cavityFieldEnergy (N := N) hVm hB J t q s
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1 :=
    hf.comp (measurable_pi_iff.2 fun r =>
      (measurable_fst.comp measurable_fst).comp (measurable_pi_apply r))
  have hRm := measurable_cavityCoef_dotProduct (N := N) (M := M) t
  have hkb (k : Fin M) (x y : SmartPathState N M × (Fin M → ℝ)) (S S' : Fin M → ℝ) :
      |(q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) * (V' k S * V' k S')| ≤
        (|q| + (N + 1) * (cb * cb)) * (D * D) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl
      (abs_cavityCoef_dotProduct_le t x.1.1 y.1.1)))
      (mul_le_mul (hD k S) (hD k S') (abs_nonneg _) ((abs_nonneg _).trans (hD k S)))
      (by positivity) (by positivity)
  have hkm (k : Fin M) : Measurable fun q' : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      ((SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ))) =>
      (q - cavityCoef N t q'.2.1.1.1 ⬝ᵥ cavityCoef N t q'.2.2.1.1) *
        (V' k (cavityFieldVec J t q s q'.1.1 q'.1.2 q'.2.1) *
          V' k (cavityFieldVec J t q s q'.1.1 q'.1.2 q'.2.2)) :=
    (measurable_const.sub (hRm.comp measurable_snd)).mul
      (((hV'm k).comp (measurable_cavityFieldVec_comp J t q s (by fun_prop) (by fun_prop)
        (by fun_prop))).mul ((hV'm k).comp (measurable_cavityFieldVec_comp J t q s
          (by fun_prop) (by fun_prop) (by fun_prop))))
  have hderiv (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      cavityFieldEnergyDeriv V' J t q s p.1 p.2 = fun x => ∑ k ∈ J,
        V' k (cavityFieldVec J t q s p.1 p.2 x) * cavityFieldDeriv J t q s p.1 p.2 x k :=
    funext fun x => by
      rw [cavityFieldEnergyDeriv_def]
      exact (Finset.sum_subset (Finset.subset_univ J) fun k _ hk => by
        rw [cavityFieldDeriv_def]; simp only [hk, ↓reduceIte, mul_zero]).symm
  have hK (k : Fin M) (hk : k ∈ J) := integral_replicaDiff_mul_cavityFieldDeriv_eq hk (hV k)
    (hV' k) hVm (hV'm k) (hV''m k) hB (hD k) (hD₂ k) ht hq s v (hPold k hk) (hPoldi k hk) hf hfb
  have hpt (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (cavityFieldEnergyDeriv V' J t q s p.1 p.2) =
      ∑ k ∈ J, replicaDiff (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x) *
          cavityFieldDeriv J t q s p.1 p.2 x k) := by
    have := hprob p
    rw [hderiv p]
    exact replicaDiff_finset_sum _ _ hFm.aestronglyMeasurable (fun σ => hfb _) J _ fun k hk =>
      (replicaDiff_mul_cavityFieldDeriv_eq hk (hV k) (hV' k) hVm (hV'm k) (hV''m k) hB (hD k)
        (hD₂ k) t q s p hf hfb).1
  have hpa (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y)) =
      ∑ k ∈ J, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y))) := by
    have := hprob p
    rw [← replicaPairAverage_finset_sum _ hFm (fun σ => hfb _) J
      (U := fun k x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
        (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y)))
      (fun k _ => (measurable_const.sub hRm).mul (((hV'm k).comp
        ((measurable_cavityFieldVec_slice J t q s p).comp measurable_fst)).mul
          ((hV'm k).comp ((measurable_cavityFieldVec_slice J t q s p).comp measurable_snd))))
      (fun k _ x y => hkb k x y _ _)]
    congr 1
    funext x y
    rw [Finset.mul_sum]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun k hk => (hK k hk).1,
    integral_congr_ae (ae_of_all _ hpa), integral_finsetSum _ fun k _ =>
      integrable_replicaPairAverage_tilted_of_bound
        (measurable_cavityFieldEnergy (N := N) hVm J t q s)
        hprob (hkm k) (fun p x y => hkb k x y _ _) hFm (fun σ => hfb _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => (hK k hk).2

/-- **Lemma 5.3.2, the derivative of the second interpolation.** For a field energy `V` with
`|V| ≤ B`, partials `|∂_kV| ≤ D`, diagonal second partials `|∂_k²V| ≤ D₂`
(`SmartPathFieldPotential`), `t, q ∈ [0, 1]`, old rows
with integrable entries that are standard Gaussian coordinates of their law in the rows `k ∈ J`,
and a bounded measurable function `f` of the spins of the replicas,
`d/ds 𝔼 ν_s(f) = 2 sin s cos s 𝔼 ⟨f · pair((q − R^t) ∑_{k∈J} ∂_kV(S̃) ⊗ ∂_kV(S̃))⟩_s`. -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {f : (R → PerceptronSpin N) → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C)
    (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s := by
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1 :=
    hf.comp (measurable_pi_iff.2 fun r =>
      (measurable_fst.comp measurable_fst).comp (measurable_pi_apply r))
  have h := hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy hV.hasFDerivAt
    hV.measurable_partial hV.abs_le (le_max_right D 0)
    (fun k S => (hV.abs_partial_le k S).trans (le_max_left _ _)) J t q v
    (fun k i => (hPoldi k i).abs) hFm (fun σ => hfb _) s
  rwa [integral_replicaDiff_cavityFieldEnergyDeriv_eq
    (fun k S r => hV.hasDerivAt_comp_update S k r)
    (fun k S r => hV.hasDerivAt_partial_comp_update S k r) hV.measurable hV.measurable_partial
    hV.measurable_partial₂ hV.le hV.abs_partial_le hV.abs_partial₂_le J ht hq s v hPold
    (fun k _ i => hPoldi k i) hf hfb] at h

/-- **Lemma 5.3.2 for the book's Gaussian rows.** -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_gaussianRows {R : Type*}
    [Fintype R] [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    {f : (R → PerceptronSpin N) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s :=
  hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq hV J ht hq v
    (fun k _ i => isStdGaussianCoord_gaussianRows k i)
    (fun k i => integrable_comp_eval (μ := fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1) (i := k) (integrable_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1)
        (i := i) (f := fun x : ℝ => x) (by simpa using integrable_pow_gaussianReal 0 1 1)))
    hf hfb s

end SpinGlasses

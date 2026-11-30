/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaProdFactorization
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram

/-!
# Splitting Gaussian variance in a marked Gibbs replica average

Separate a fixed part of the thermal variance and integrate it out with the marks. Two
common Gaussian coordinates keep the remaining path in the square-root form used by the
confined Gibbs derivative theorem. This is the change of variables used for Talagrand
Theorem 3.2.14.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped Matrix MeasureTheory NNReal

namespace MeasureTheory

/-- Split a Gaussian coordinate into two independent parts and integrate out the second with
its marks. The squared coefficients may be zero. -/
theorem integral_pi_tilted_prod_gaussianReal_eq_integral_fst_of_sq_eq_add
    {A R F : Type*} [MeasurableSpace A] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} [SigmaFinite μ]
    {E : A → ℝ} (hE : Integrable (fun x => Real.exp (E x)) μ)
    {s : A → ℝ} (hs : Measurable s) {u : ℝ → ℝ} (hu : Measurable u)
    {U : ℝ} (hU : ∀ z, u z ≤ U)
    {f : (R → A) → F} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun x : R → A => (∏ r, Real.exp (E (x r))) • f x)
      (Measure.pi fun _ : R => μ))
    {g : R → ℝ → ℝ} (hg : ∀ r, Measurable (g r)) {C : ℝ} (hC : ∀ r z, |g r z| ≤ C)
    {a b c : ℝ} (hvar : c ^ 2 = a ^ 2 + b ^ 2) :
    let γ := gaussianReal 0 1
    let W (y : ℝ) := ∫ z, Real.exp (u (y + b * z)) ∂γ
    let G (r : R) (y : ℝ) := (∫ z, g r (y + b * z) * Real.exp (u (y + b * z)) ∂γ) / W y
    (∫ σ : R → A × ℝ, (∏ r, g r (s (σ r).1 + c * (σ r).2)) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (μ.prod γ).tilted fun p => E p.1 + u (s p.1 + c * p.2))) =
    ∫ σ : R → A × ℝ, (∏ r, G r (s (σ r).1 + a * (σ r).2)) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R =>
        (μ.prod γ).tilted fun p => E p.1 + Real.log (W (s p.1 + a * p.2))) := by
  intro γ W G
  let ν (d : ℝ) := gaussianReal 0 (NNReal.mk (d ^ 2) (sq_nonneg d))
  have hν (d : ℝ) : γ.map (d * ·) = ν d := by
    simpa only [ν, γ, mul_zero, mul_one] using
      (gaussianReal_map_const_mul (μ := 0) (v := 1) d)
  have hconv : ν a ∗ ν b = ν c := by
    simp only [ν, gaussianReal_conv_gaussianReal, add_zero]
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    exact hvar.symm
  let T (d : ℝ) (p : A × ℝ) := (p.1, d * p.2)
  have hT (d : ℝ) : Measurable (T d) := measurable_fst.prodMk (measurable_snd.const_mul d)
  have hmap (d : ℝ) : (μ.prod γ).map (T d) = μ.prod (ν d) := by
    change (μ.prod γ).map (Prod.map id (d * ·)) = _
    have hm : Measurable (d * · : ℝ → ℝ) := measurable_id.const_mul d
    rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, hν]
  have hme : AEMeasurable E μ := Real.aemeasurable_of_aemeasurable_exp hE.aemeasurable
  have hfield : Measurable (fun p : A × ℝ => s p.1 + p.2) :=
    (hs.comp measurable_fst).add measurable_snd
  have hfieldR (r : R) : Measurable (fun σ : R → A × ℝ => s (σ r).1 + (σ r).2) :=
    hfield.comp (measurable_pi_apply r)
  have hf' : StronglyMeasurable (fun σ : R → A × ℝ => f (fun r => (σ r).1)) :=
    hf.comp_measurable (Measurable.of_eval fun r => measurable_fst.comp (measurable_pi_apply r))
  let e (p : A × ℝ) := E p.1 + u (s p.1 + p.2)
  let obs (σ : R → A × ℝ) := (∏ r, g r (s (σ r).1 + (σ r).2)) • f (fun r => (σ r).1)
  have hl : AEMeasurable e ((μ.prod γ).map (T c)) := by
    rw [hmap]
    exact hme.comp_fst.add (hu.comp hfield).aemeasurable
  have hol : StronglyMeasurable obs :=
    (Finset.measurable_prod _ fun r _ => (hg r).comp (hfieldR r)).stronglyMeasurable.smul hf'
  have hleft := integral_pi_tilted_comp_of_aemeasurable (R := R)
    (hT c).aemeasurable hl hol.aestronglyMeasurable
  rw [hmap] at hleft
  have hprob (d : ℝ) : IsProbabilityMeasure (ν d) := by
    dsimp only [ν]
    infer_instance
  have hsplit := integral_pi_tilted_prod_conv_eq_integral_fst
    (ν a) (ν b) hE hs hu hU hf hfi hg hC
  rw [hconv] at hsplit
  have hbmap : AEMeasurable (b * · : ℝ → ℝ) γ :=
    (measurable_id.const_mul b).aemeasurable
  have hW (y : ℝ) : (∫ z, Real.exp (u (y + z)) ∂ν b) = W y := by
    have hmeas : Measurable (fun z => Real.exp (u (y + z))) :=
      (hu.comp (measurable_id.const_add y)).exp
    rw [← hν, integral_map hbmap hmeas.aestronglyMeasurable]
  have hG (r : R) (y : ℝ) :
      (∫ z, g r (y + z) * Real.exp (u (y + z)) ∂ν b) /
          (∫ z, Real.exp (u (y + z)) ∂ν b) = G r y := by
    have hmeas : Measurable (fun z => g r (y + z) * Real.exp (u (y + z))) :=
      ((hg r).mul hu.exp).comp (measurable_id.const_add y)
    rw [hW, ← hν, integral_map hbmap hmeas.aestronglyMeasurable]
  simp_rw [hG, hW] at hsplit
  have hWm : Measurable W :=
    (hu.comp (measurable_fst.add (measurable_snd.const_mul b))).exp.stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  have hGm (r : R) : Measurable (G r) :=
    (((hg r).mul hu.exp).comp (measurable_fst.add (measurable_snd.const_mul b)))
      |>.stronglyMeasurable.integral_prod_right'.measurable |>.div hWm
  let e' (p : A × ℝ) := E p.1 + Real.log (W (s p.1 + p.2))
  let obs' (σ : R → A × ℝ) :=
    (∏ r, G r (s (σ r).1 + (σ r).2)) • f (fun r => (σ r).1)
  have hr : AEMeasurable e' ((μ.prod γ).map (T a)) := by
    rw [hmap]
    exact (Real.aemeasurable_of_aemeasurable_exp hE.aemeasurable).comp_fst.add
      ((Real.measurable_log.comp hWm).comp hfield).aemeasurable
  have hor : StronglyMeasurable obs' :=
    (Finset.measurable_prod _ fun r _ => (hGm r).comp (hfieldR r)).stronglyMeasurable.smul hf'
  have hright := integral_pi_tilted_comp_of_aemeasurable (R := R)
    (hT a).aemeasurable hr hor.aestronglyMeasurable
  rw [hmap] at hright
  exact hleft.trans (hsplit.trans hright.symm)

end MeasureTheory

namespace ProbabilityTheory

/-- Rescale the path part of the two coefficient families by `a` and give each its own static
coordinate of weight `s`. The covariance differences are multiplied by `a ^ 2` and orthogonality
is preserved, so the existing path theorems apply verbatim with index type `K ⊕ Fin 2`. -/
theorem dotProduct_sub_dotProduct_sumElim_smul {K : Type*} [Fintype K] (a s : ℝ) (x x' y : K → ℝ) :
    let X : (K → ℝ) → K ⊕ Fin 2 → ℝ := fun z => Sum.elim (a • z) ![s, 0]
    let Y : K ⊕ Fin 2 → ℝ := Sum.elim (a • y) ![0, s]
    X x ⬝ᵥ X x' - Y ⬝ᵥ Y = a ^ 2 * (x ⬝ᵥ x' - y ⬝ᵥ y) ∧
      X x ⬝ᵥ Y = a ^ 2 * (x ⬝ᵥ y) := by
  intro X Y
  have h (p q : K → ℝ) (c d : Fin 2 → ℝ) :
      Sum.elim p c ⬝ᵥ Sum.elim q d = p ⬝ᵥ q + c ⬝ᵥ d := sumElim_dotProduct_sumElim p q c d
  have h2 (b c d e : ℝ) : (![b, c] : Fin 2 → ℝ) ⬝ᵥ ![d, e] = b * d + c * e := by
    simp [dotProduct, Fin.sum_univ_two]
  simp only [X, Y, h, h2, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  constructor <;> ring


/-- At time `A * w`, the two extra common Gaussian coordinates in the rescaled path may
be absorbed into its original common coordinate. The change of law is independent of the
spin coefficients and also works when the common variance is zero. -/
theorem exists_measurePreserving_auxCavity_split_common (K : Type*) [Fintype K]
    {A w : ℝ} (hA₀ : 0 ≤ A) (hA₁ : A < 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    ∃ T : (((K ⊕ Unit) ⊕ Fin 2) → ℝ) → ((K ⊕ Unit) → ℝ),
      MeasurePreserving T
        (Measure.pi fun _ : (K ⊕ Unit) ⊕ Fin 2 => gaussianReal 0 1)
        (Measure.pi fun _ : K ⊕ Unit => gaussianReal 0 1) ∧
      ∀ (x : K → ℝ) (q : ℝ) (ω : ((K ⊕ Unit) ⊕ Fin 2) → ℝ),
        let s := Real.sqrt (1 - A) * Real.sqrt q
        let X : (K ⊕ Unit) ⊕ Fin 2 → ℝ :=
          Sum.elim (Real.sqrt A • Sum.elim x (0 : Unit → ℝ)) ![s, 0]
        let Y : (K ⊕ Unit) ⊕ Fin 2 → ℝ :=
          Sum.elim (Real.sqrt A • Sum.elim (0 : K → ℝ) (fun _ => Real.sqrt q)) ![0, s]
        Real.sqrt w * (X ⬝ᵥ ω) + Real.sqrt (1 - w) * (Y ⬝ᵥ ω) =
          Real.sqrt (A * w) * (x ⬝ᵥ fun i => T ω (Sum.inl i)) +
            Real.sqrt (1 - A * w) * Real.sqrt q * T ω (Sum.inr ()) := by
  have hA : 0 ≤ 1 - A := sub_nonneg.2 hA₁.le
  have hw : 0 ≤ 1 - w := sub_nonneg.2 hw₁
  have hv : 0 < 1 - A * w := sub_pos.2
    ((mul_le_of_le_one_right hA₀ hw₁).trans_lt hA₁)
  let d : Unit ⊕ Fin 2 → ℝ :=
    Sum.elim (fun _ => Real.sqrt (1 - w) * Real.sqrt A)
      ![Real.sqrt w * Real.sqrt (1 - A), Real.sqrt (1 - w) * Real.sqrt (1 - A)]
  let c : Unit ⊕ Fin 2 → ℝ := (Real.sqrt (1 - A * w))⁻¹ • d
  have hd : d ⬝ᵥ d = 1 - A * w := by
    simp only [d, sumElim_dotProduct_sumElim]
    simp only [dotProduct, Fintype.sum_unique, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← pow_two, ← pow_two, ← pow_two]
    simp only [mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hA₀, Real.sq_sqrt hw₀, Real.sq_sqrt hA]
    ring
  have hc : c ⬝ᵥ c = 1 := by
    simp only [c, smul_dotProduct, dotProduct_smul, smul_eq_mul, hd]
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  let e := MeasurableEquiv.piCongrLeft (fun _ : K ⊕ (Unit ⊕ Fin 2) => ℝ)
    (Equiv.sumAssoc K Unit (Fin 2))
  let T₁ (ω : K ⊕ (Unit ⊕ Fin 2) → ℝ) :=
    (fun k => ω (Sum.inl k), c ⬝ᵥ fun i => ω (Sum.inr i))
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : K ⊕ Unit => ℝ)
  let e₃ := (MeasurableEquiv.funUnique Unit ℝ).symm
  let T ω := e₂.symm ((MeasurableEquiv.refl (K → ℝ)).prodCongr e₃ (T₁ (e ω)))
  refine ⟨T, ?_, ?_⟩
  · have h₁ := measurePreserving_inl_dotProduct_inr (K := K) hc
    have h₂ := (MeasurePreserving.id (Measure.pi fun _ : K => gaussianReal 0 1)).prod
      ((measurePreserving_funUnique (gaussianReal 0 1) Unit).symm _)
    have h₃ := (measurePreserving_sumPiEquivProdPi
      (fun _ : K ⊕ Unit => gaussianReal 0 1)).symm e₂
    exact h₃.comp (h₂.comp (h₁.comp
      (measurePreserving_piCongrLeft (fun _ : K ⊕ (Unit ⊕ Fin 2) => gaussianReal 0 1)
        (Equiv.sumAssoc K Unit (Fin 2)))))
  · intro x q ω s X Y
    let z (i : Unit ⊕ Fin 2) : ℝ :=
      Sum.elim (fun _ => ω (Sum.inl (Sum.inr ()))) (fun j => ω (Sum.inr j)) i
    have hinl (i : K) : T ω (Sum.inl i) = ω (Sum.inl (Sum.inl i)) := rfl
    have hinr : T ω (Sum.inr ()) = c ⬝ᵥ z := by
      change (c ⬝ᵥ fun i => e ω (Sum.inr i)) = c ⬝ᵥ z
      congr 1
      funext i
      rcases i with i | j
      · cases i
        rfl
      · rfl
    simp_rw [hinl, hinr]
    have hsqrt : Real.sqrt (A * w) = Real.sqrt A * Real.sqrt w := Real.sqrt_mul hA₀ w
    have hcz : Real.sqrt (1 - A * w) * (c ⬝ᵥ z) = d ⬝ᵥ z := by
      simp only [c, smul_dotProduct, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hv), one_mul]
    rw [hsqrt, mul_right_comm (Real.sqrt (1 - A * w)), hcz]
    have hω : ω = Sum.elim (Sum.elim (fun i => ω (Sum.inl (Sum.inl i)))
        (fun i => ω (Sum.inl (Sum.inr i)))) (fun i => ω (Sum.inr i)) := by
      funext i
      rcases i with (i | i) | i <;> rfl
    conv_lhs => rw [hω]
    simp only [X, Y, d, z, sumElim_dotProduct_sumElim,
      smul_dotProduct, smul_eq_mul, zero_dotProduct]
    simp only [dotProduct, Fintype.sum_unique, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
    dsimp only [s]
    ring

end ProbabilityTheory

namespace MeasureTheory

/-- The marked replica average on the path at time `A * w` can be evaluated on a path at time
`w` with a fixed Gaussian smoothing and two extra common coordinates. The field coefficients
of the latter path are suitable for the square-root path derivative formula. -/
theorem integral_integral_pi_tilted_prod_gaussianReal_sqrt_eq_split
    {D K R : Type*} [MeasurableSpace D] [Fintype K] [Fintype R]
    {μ : Measure D} [SigmaFinite μ]
    {E : D → ℝ} (hE : Integrable (fun x => Real.exp (E x)) μ) (hEm : Measurable E)
    (X : D → K → ℝ) (hX : ∀ i, Measurable (fun x => X x i))
    {u : ℝ → ℝ} (hu : Measurable u) {U : ℝ} (hU : ∀ x, u x ≤ U)
    {f : (R → D) → ℝ} (hf : Measurable f)
    (hfi : Integrable (fun x : R → D => (∏ r, Real.exp (E (x r))) * f x)
      (Measure.pi fun _ : R => μ))
    {g : R → ℝ → ℝ} (hg : ∀ r, Measurable (g r)) {C : ℝ} (hC : ∀ r z, |g r z| ≤ C)
    (q : ℝ) {δ A w : ℝ} (hδ : 0 ≤ δ)
    (hA₀ : 0 ≤ A) (hA₁ : A < 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    let γ := gaussianReal 0 1
    let ν := μ.prod γ
    let b := Real.sqrt ((1 - A) * δ)
    let W (y : ℝ) := ∫ z, Real.exp (u (y + b * z)) ∂γ
    let G (r : R) (y : ℝ) := (∫ z, g r (y + b * z) * Real.exp (u (y + b * z)) ∂γ) / W y
    let s := Real.sqrt (1 - A) * Real.sqrt q
    let X' (x : D) : (K ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (X x) (0 : Unit → ℝ)) ![s, 0]
    let Y' : (K ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (0 : K → ℝ) (fun _ => Real.sqrt q)) ![0, s]
    let S (ω : K ⊕ Unit → ℝ) (p : D × ℝ) :=
      Real.sqrt (A * w) * (X p.1 ⬝ᵥ fun i => ω (Sum.inl i)) +
        Real.sqrt (1 - A * w) * Real.sqrt q * ω (Sum.inr ()) +
        Real.sqrt (1 - A * w) * Real.sqrt δ * p.2
    let S' (ω : (K ⊕ Unit) ⊕ Fin 2 → ℝ) (p : D × ℝ) :=
      Real.sqrt w * (X' p.1 ⬝ᵥ ω) +
        Real.sqrt (1 - w) * (Y' ⬝ᵥ ω + Real.sqrt (A * δ) * p.2)
    (∫ ω, ∫ σ : R → D × ℝ, (∏ r, g r (S ω (σ r))) * f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E p.1 + u (S ω p))
      ∂(Measure.pi fun _ : K ⊕ Unit => γ)) =
    ∫ ω, ∫ σ : R → D × ℝ, (∏ r, G r (S' ω (σ r))) * f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E p.1 + Real.log (W (S' ω p)))
      ∂(Measure.pi fun _ : (K ⊕ Unit) ⊕ Fin 2 => γ) := by
  intro γ ν b W G s X' Y' S S'
  let a := Real.sqrt (1 - w) * Real.sqrt (A * δ)
  let c := Real.sqrt (1 - A * w) * Real.sqrt δ
  let SC (ω : K ⊕ Unit → ℝ) (x : D) :=
    Real.sqrt (A * w) * (X x ⬝ᵥ fun i => ω (Sum.inl i)) +
      Real.sqrt (1 - A * w) * Real.sqrt q * ω (Sum.inr ())
  let Sₐ (ω : K ⊕ Unit → ℝ) (p : D × ℝ) := SC ω p.1 + a * p.2
  have hv : 0 ≤ 1 - A * w :=
    sub_nonneg.2 ((mul_le_of_le_one_right hA₀ hw₁).trans hA₁.le)
  have hvar : c ^ 2 = a ^ 2 + b ^ 2 := by
    simp only [a, b, c, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hδ,
      Real.sq_sqrt (sub_nonneg.2 hw₁), Real.sq_sqrt (mul_nonneg hA₀ hδ),
      Real.sq_sqrt (mul_nonneg (sub_nonneg.2 hA₁.le) hδ)]
    ring
  have hSC : Measurable (fun p : ((K ⊕ Unit) → ℝ) × D => SC p.1 p.2) := by
    have hdot : Measurable (fun p : ((K ⊕ Unit) → ℝ) × D =>
        X p.2 ⬝ᵥ fun i => p.1 (Sum.inl i)) :=
      Finset.measurable_sum _ fun i _ =>
        ((hX i).comp measurable_snd).mul ((measurable_pi_apply _).comp measurable_fst)
    exact (hdot.const_mul _).add (((measurable_pi_apply _).comp measurable_fst).const_mul _)
  have hsplit (ω : K ⊕ Unit → ℝ) :=
    integral_pi_tilted_prod_gaussianReal_eq_integral_fst_of_sq_eq_add hE
      (hSC.comp measurable_prodMk_left : Measurable (SC ω)) hu hU hf.stronglyMeasurable
      (by simpa only [smul_eq_mul] using hfi) hg hC hvar
  simp only [smul_eq_mul] at hsplit
  obtain ⟨T, hT, hfield⟩ :=
    exists_measurePreserving_auxCavity_split_common K hA₀ hA₁ hw₀ hw₁
  let F (ω : K ⊕ Unit → ℝ) :=
    ∫ σ : R → D × ℝ, (∏ r, G r (Sₐ ω (σ r))) * f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E p.1 + Real.log (W (Sₐ ω p)))
  have hSₐ : Measurable (fun p : ((K ⊕ Unit) → ℝ) × (D × ℝ) => Sₐ p.1 p.2) :=
    (hSC.comp (measurable_fst.prodMk measurable_snd.fst)).add (measurable_snd.snd.const_mul a)
  have hW : Measurable W :=
    (hu.comp (measurable_fst.add (measurable_snd.const_mul b))).exp.stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  have hG (r : R) : Measurable (G r) :=
    (((hg r).mul hu.exp).comp (measurable_fst.add (measurable_snd.const_mul b)))
      |>.stronglyMeasurable.integral_prod_right'.measurable |>.div hW
  have hF : Measurable F :=
    measurable_integral_pi_tilted
      ((hEm.comp measurable_snd.fst).add ((Real.measurable_log.comp hW).comp hSₐ))
      ((Finset.measurable_prod _ fun r _ => (hG r).comp (hSₐ.comp (measurable_fst.prodMk
        ((measurable_pi_apply r).comp measurable_snd)))).mul (hf.comp
        (Measurable.of_eval fun r => measurable_fst.comp
          ((measurable_pi_apply r).comp measurable_snd))))
  trans ∫ ω, F ω ∂(Measure.pi fun _ : K ⊕ Unit => γ)
  · exact integral_congr_ae (ae_of_all _ fun ω => hsplit ω)
  rw [← hT.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hS (p : D × ℝ) : S' ω p = Sₐ (T ω) p := by
    have h := hfield (X p.1) q ω
    change Real.sqrt w * (X' p.1 ⬝ᵥ ω) + Real.sqrt (1 - w) * (Y' ⬝ᵥ ω) =
      SC (T ω) p.1 at h
    dsimp only [S', Sₐ, a]
    rw [mul_add, ← add_assoc, h]
    ring
  simp only [F, hS]

end MeasureTheory

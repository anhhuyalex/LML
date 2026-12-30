/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionBoundaryGrading
public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionMinimalTransition

/-!
# The minimal transition of the normal form over variables with vanishing squares

Take one variable for each bond, with square zero, and let distinct sets of bonds have distinct
boundaries. The resonant normal form of the convolution matrix then exists with a conjugator which
respects the boundary grading, and its entry from the empty state to the boundary of all bonds is
the weak order sum of the bonds.

## Main results

* `Matrix.exists_exp_conj_apply_eq_weakOrderSum`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, Lemmas A.3 and A.4.
-/

public section

open Finset Matrix MvPolynomial IsNilpotent

namespace Matrix

local notation "𝕄[" δ ", " w "]" =>
  Matrix.of fun s s' ↦ ∑ b : Finset _ with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, w e

local notation "Sq[" E ", " R "]" =>
  MvPolynomial E R ⧸ Ideal.span (Set.range fun e : E ↦ (X e : MvPolynomial E R) ^ 2)

variable {R H E A κ : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [DecidableEq H]
  [Fintype H] [Fintype E] [DecidableEq E]

/-- The matrices which carry each state to another along monomials of sets of bonds. -/
private def boundaryGraded [CommRing A] [Algebra R A] (δ : E → H) (x : E → A)
    (hx : ∀ e, x e * x e = 0) : Subalgebra R (Matrix H H A) where
  carrier := {M | ∀ s s', M s s' ∈
    Submodule.span R ((fun C ↦ ∏ e ∈ C, x e) '' {C | ∑ e ∈ C, δ e = s' - s})}
  zero_mem' s s' := zero_mem _
  add_mem' hM hN s s' := add_mem (hM s s') (hN s s')
  algebraMap_mem' r s s' := by
    rw [algebraMap_matrix_apply]
    split_ifs with h
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp [h], prod_empty⟩)
    · exact zero_mem _
  one_mem' s s' := by
    rw [Matrix.one_apply]
    split_ifs with h
    · exact Submodule.subset_span ⟨∅, by simp [h], prod_empty⟩
    · exact zero_mem _
  mul_mem' {M N} hM hN s s' := by
    refine sum_mem fun t _ ↦ ?_
    refine Submodule.span_induction₂ (p := fun a b _ _ ↦ a * b ∈ Submodule.span R
      ((fun C ↦ ∏ e ∈ C, x e) '' {C | ∑ e ∈ C, δ e = s' - s})) ?_ (by simp) (by simp)
      (fun _ _ _ _ _ _ h h' ↦ by rw [add_mul]; exact add_mem h h')
      (fun _ _ _ _ _ _ h h' ↦ by rw [mul_add]; exact add_mem h h')
      (fun r _ _ _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h)
      (fun r _ _ _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h)
      (hM s t) (hN t s')
    rintro _ _ ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩
    change (∏ e ∈ B, x e) * ∏ e ∈ C, x e ∈ _
    by_cases h : Disjoint B C
    · refine Submodule.subset_span ⟨B ∪ C, ?_, prod_union h⟩
      rw [Set.mem_ofPred_eq, sum_union h, hB, hC]
      abel
    · obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 h
      rw [← mul_prod_erase B x he, ← mul_prod_erase C x he', mul_mul_mul_comm, hx, zero_mul]
      exact zero_mem _

omit [Fintype E] in
private lemma exp_mem_boundaryGraded [CommRing A] [Algebra R A] [Algebra ℚ A] (δ : E → H)
    (x : E → A) (hx : ∀ e, x e * x e = 0) {M : Matrix H H A}
    (hM : M ∈ boundaryGraded (R := R) δ x hx) : exp M ∈ boundaryGraded (R := R) δ x hx := by
  refine sum_mem fun k _ ↦ ?_
  rw [show ((k.factorial : ℚ)⁻¹) • M ^ k = algebraMap ℚ R (k.factorial : ℚ)⁻¹ • M ^ k from ?_]
  · exact Subalgebra.smul_mem _ (pow_mem hM k) _
  refine Matrix.ext fun s s' ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def, Algebra.smul_def]
  congr 1
  exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ A)
    ((algebraMap R A).comp (algebraMap ℚ R))) _

omit [Algebra ℚ R] [Fintype E] in
private lemma apply_eq_zero_of_boundaryGraded [CommRing A] [Algebra R A] (δ : E → H) (x : E → A)
    (hx : ∀ e, x e * x e = 0) {M : Matrix H H A} (hM : M ∈ boundaryGraded (R := R) δ x hx)
    (s s' : H) (h : ∀ B : Finset E, ∑ e ∈ B, δ e ≠ s' - s) : M s s' = 0 := by
  have := hM s s'
  rwa [show {C : Finset E | ∑ e ∈ C, δ e = s' - s} = ∅ from Set.eq_empty_of_forall_notMem h,
    Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at this

omit [Algebra ℚ R] [Fintype E] in
private lemma apply_eq_mul_of_boundaryGraded [CommRing A] [Algebra R A] (δ : E → H)
    (hinj : Function.Injective fun B : Finset E ↦ ∑ e ∈ B, δ e) (x : E → A)
    (hx : ∀ e, x e * x e = 0) {M : Matrix H H A} (hM : M ∈ boundaryGraded (R := R) δ x hx)
    (B : Finset E) (s s' : H) (h : ∑ e ∈ B, δ e = s' - s) : ∃ c, M s s' = c * ∏ e ∈ B, x e := by
  have := hM s s'
  rw [show {C : Finset E | ∑ e ∈ C, δ e = s' - s} = {B} from
    Set.ext fun C ↦ ⟨fun hC ↦ hinj (hC.trans h.symm), fun hC ↦ hC ▸ h⟩, Set.image_singleton] at this
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨algebraMap R A r, by rw [← hr, Algebra.smul_def]⟩

omit [Algebra ℚ R] [Fintype E] in
/-- The entries on the diagonal of a graded matrix are constants, read by an augmentation. -/
private lemma apply_self_eq_of_boundaryGraded [CommRing A] [Algebra R A] (δ : E → H)
    (hinj : Function.Injective fun B : Finset E ↦ ∑ e ∈ B, δ e) (x : E → A)
    (hx : ∀ e, x e * x e = 0) (ε : A →ₐ[R] R) {M : Matrix H H A}
    (hM : M ∈ boundaryGraded (R := R) δ x hx) (s : H) : M s s = algebraMap R A (ε (M s s)) := by
  obtain ⟨c, hc⟩ : ∃ c : R, c • (1 : A) = M s s := by
    refine Submodule.mem_span_singleton.1 (Submodule.span_mono ?_ (hM s s))
    rintro _ ⟨C, hC, rfl⟩
    rw [Set.mem_ofPred_eq, sub_self] at hC
    rw [show C = ∅ from hinj (hC.trans sum_empty.symm)]
    exact prod_empty
  rw [← hc, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]

omit [Algebra ℚ R] [Fintype E] [DecidableEq E] in
/-- An augmentation which kills the variables turns the convolution matrix into the identity. -/
private lemma mapMatrix_convolution_eq_one [Fintype E] [CommRing A] [Algebra R A] (δ : E → H)
    (x : E → A) (ε : A →ₐ[R] R) (hε : ∀ e, ε (x e) = 0) :
    ε.toRingHom.mapMatrix 𝕄[δ, x] = 1 := by
  classical
  refine Matrix.ext fun s s' ↦ ?_
  change ε (∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, x e) = (1 : Matrix H H R) s s'
  rw [map_sum, sum_filter, sum_eq_single ∅]
  · rw [sum_empty, prod_empty, map_one, Matrix.one_apply]
    exact if_congr (by rw [eq_comm, sub_eq_zero, eq_comm]) rfl rfl
  · intro b _ hb
    obtain ⟨e, he⟩ := ne_empty_iff_nonempty.1 hb
    rw [map_prod, prod_eq_zero he (hε e), ite_self]
  · simp

/-- **The constant terms of a graded conjugation**: the conjugator and the conjugate are `1` on
the diagonal where the weight is. -/
private lemma conj_apply_self_eq_one [CommRing A] [Algebra R A] [Algebra ℚ A] (δ : E → H)
    (hinj : Function.Injective fun B : Finset E ↦ ∑ e ∈ B, δ e) (x : E → A)
    (hx : ∀ e, x e * x e = 0) (ε : A →ₐ[R] R) (hε : ∀ e, ε (x e) = 0) (d : H → R)
    {S : Matrix H H A} (hS : IsNilpotent S) (hSε : ∀ s s', ε (S s s') = 0)
    (hVg : exp (-S) ∈ boundaryGraded (R := R) δ x hx)
    (hNg : exp S * (diagonal (fun s ↦ algebraMap R A (d s)) * 𝕄[δ, x]) * exp (-S) ∈
      boundaryGraded (R := R) δ x hx) (s : H) :
    exp (-S) s s = 1 ∧ (d s = 1 →
      (exp S * (diagonal (fun s ↦ algebraMap R A (d s)) * 𝕄[δ, x]) * exp (-S)) s s = 1) := by
  classical
  have hmapS : ε.toRingHom.mapMatrix S = 0 := Matrix.ext fun s s' ↦ hSε s s'
  have hmapV : ε.toRingHom.mapMatrix (exp (-S)) = 1 := by
    rw [IsNilpotent.map_exp hS.neg, map_neg, hmapS, neg_zero, exp_zero]
  have hmapU : ε.toRingHom.mapMatrix (exp S) = 1 := by
    rw [IsNilpotent.map_exp hS, hmapS, exp_zero]
  have hmapN : ε.toRingHom.mapMatrix
      (exp S * (diagonal (fun s ↦ algebraMap R A (d s)) * 𝕄[δ, x]) * exp (-S)) = diagonal d := by
    rw [map_mul, map_mul, hmapU, hmapV, one_mul, mul_one, map_mul,
      mapMatrix_convolution_eq_one δ x ε hε, mul_one]
    refine Matrix.ext fun s s' ↦ ?_
    obtain rfl | h := eq_or_ne s s'
    · simp
    · simp [h]
  refine ⟨?_, fun hds ↦ ?_⟩
  · have h : ε (exp (-S) s s) = 1 := by simpa using congrFun (congrFun hmapV s) s
    rw [apply_self_eq_of_boundaryGraded δ hinj x hx ε hVg, h, map_one]
  · have h : ε ((exp S * (diagonal (fun s ↦ algebraMap R A (d s)) * 𝕄[δ, x]) * exp (-S)) s s)
        = 1 := by simpa [hds] using congrFun (congrFun hmapN s) s
    rw [apply_self_eq_of_boundaryGraded δ hinj x hx ε hNg, h, map_one]

/-- **The amplitude of a graded conjugator** (Li, Li, Qi and Sun, Lemma A.4). -/
private lemma exp_conj_apply_eq_weakOrderSum [Nonempty E] [CommRing A] [Algebra R A]
    [Algebra ℚ A] (δ : E → H) (hδ : ∀ e, δ e + δ e = 0)
    (hinj : Function.Injective fun B : Finset E ↦ ∑ e ∈ B, δ e) (x : E → A)
    (hx : ∀ e, x e * x e = 0) (ε : A →ₐ[R] R) (hε : ∀ e, ε (x e) = 0) (d : H → R) (hd0 : d 0 = 1)
    (hd1 : d (∑ e, δ e) = 1)
    (hd : ∀ B : Finset E, B.Nonempty → B ≠ univ → IsUnit (1 - d (∑ e ∈ B, δ e)))
    {S : Matrix H H A} (hS : IsNilpotent S) (hSg : S ∈ boundaryGraded (R := R) δ x hx)
    (hSε : ∀ s s', ε (S s s') = 0)
    (hN : ∀ B : Finset E, B.Nonempty → B ≠ univ →
      (exp S * (diagonal (fun s ↦ algebraMap R A (d s)) * 𝕄[δ, x]) * exp (-S))
        (∑ e ∈ B, δ e) 0 = 0) :
    (exp S * (diagonal (fun s ↦ algebraMap R A (d s)) * 𝕄[δ, x]) * exp (-S)) (∑ e, δ e) 0 =
      algebraMap R A (weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
        (fun B ↦ d (∑ e ∈ B, δ e) * Ring.inverse (1 - d (∑ e ∈ B, δ e))) univ) * ∏ e, x e := by
  set T := diagonal (fun s ↦ algebraMap R A (d s)) * 𝕄[δ, x] with hT
  have hneg (B : Finset E) : -(∑ e ∈ B, δ e) = ∑ e ∈ B, δ e := by
    simp only [← sum_neg_distrib, neg_eq_of_add_eq_zero_left (hδ _)]
  have hTg : T ∈ boundaryGraded (R := R) δ x hx := fun s s' ↦ by
    rw [hT, diagonal_mul, of_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (sum_mem fun b hb ↦
      Submodule.subset_span ⟨b, (mem_filter.1 hb).2, rfl⟩)
  have hVg := exp_mem_boundaryGraded (R := R) δ x hx (neg_mem hSg)
  have hNg := mul_mem (mul_mem (exp_mem_boundaryGraded (R := R) δ x hx hSg) hTg) hVg
  have hdiag := conj_apply_self_eq_one δ hinj x hx ε hε d hS hSε hVg hNg
  refine (apply_eq_weakOrderSum_of_mul_eq_mul δ hδ hinj x hx (fun s ↦ algebraMap R A (d s))
    (by simp [hd1]) (fun B hB hB' ↦ by simpa using (hd B hB hB').map (algebraMap R A))
    (fun B ↦ algebraMap R A (d (∑ e ∈ B, δ e) * Ring.inverse (1 - d (∑ e ∈ B, δ e))))
    (fun B hB hB' ↦ by
      rw [← map_one (algebraMap R A), ← map_sub, ← map_mul, mul_assoc,
        Ring.inverse_mul_cancel _ (hd B hB hB'), mul_one])
    (V := exp (-S)) (N := exp S * T * exp (-S)) ?_
    (apply_eq_zero_of_boundaryGraded δ x hx hVg) (apply_eq_mul_of_boundaryGraded δ hinj x hx hVg)
    (hdiag 0).1 (hdiag _).1 ((hdiag 0).2 hd0) ?_ ?_).trans ?_
  · rw [← mul_assoc, ← mul_assoc, ← exp_add_of_commute (Commute.neg_left (.refl S)) hS.neg hS,
      neg_add_cancel, exp_zero, one_mul]
  · intro s hs hs'
    by_cases h : ∃ C : Finset E, ∑ e ∈ C, δ e = 0 - s
    · obtain ⟨C, hC⟩ := h
      have hCs : ∑ e ∈ C, δ e = s := by rw [← hneg C, hC, zero_sub, neg_neg]
      rw [← hCs]
      refine hN C (ne_empty_iff_nonempty.1 fun h ↦ hs ?_) fun h ↦ hs' ?_
      · rw [← hCs, h, sum_empty]
      · rw [← hCs, h]
    · exact apply_eq_zero_of_boundaryGraded δ x hx hNg _ _ (not_exists.1 h)
  · exact apply_eq_mul_of_boundaryGraded δ hinj x hx hNg univ _ _ (by rw [zero_sub, hneg])
  · rw [map_weakOrderSum]
    rfl

omit [Algebra ℚ R] [Fintype E] [DecidableEq E] in
/-- A monomial which uses a variable twice vanishes when the squares do. -/
private lemma mk_monomial_eq_zero {ν : E →₀ ℕ} {e : E} (he : 2 ≤ ν e) (r : R) :
    monomial ν r ∈ Ideal.span (Set.range fun e : E ↦ (X e : MvPolynomial E R) ^ 2) := by
  refine Ideal.mem_of_dvd _ (Dvd.intro (monomial (ν - Finsupp.single e 2) r) ?_)
    (Ideal.subset_span ⟨e, rfl⟩)
  dsimp only
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 he)]

omit [Algebra ℚ R] [DecidableEq H] [Fintype H] [DecidableEq E] in
/-- A polynomial whose squarefree monomials step by `h` lies, after the squares are set to zero,
in the span of the products over the sets of bonds which step by `h`. -/
private lemma mk_mem_span_prod (δ : E → H) (p : MvPolynomial E R) (h : H)
    (hp : ∀ ν : E →₀ ℕ, ν.degree ≤ Fintype.card E → p.coeff ν ≠ 0 → Finsupp.weight δ ν = h) :
    (Ideal.Quotient.mk (Ideal.span (Set.range fun e : E ↦ (X e : MvPolynomial E R) ^ 2)) p) ∈
      Submodule.span R ((fun C ↦ ∏ e ∈ C, Ideal.Quotient.mk
        (Ideal.span (Set.range fun e : E ↦ (X e : MvPolynomial E R) ^ 2)) (X e)) ''
          {C | ∑ e ∈ C, δ e = h}) := by
  classical
  rw [as_sum p, map_sum]
  refine sum_mem fun ν hν ↦ ?_
  by_cases hsq : ∃ e, 2 ≤ ν e
  · obtain ⟨e, he⟩ := hsq
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (mk_monomial_eq_zero he _)]
    exact zero_mem _
  have h1 : ∀ e ∈ ν.support, ν e = 1 := fun e he ↦ by
    have := Finsupp.mem_support_iff.1 he
    have := not_exists.1 hsq e
    omega
  have hmono : monomial ν (p.coeff ν) = p.coeff ν • ∏ e ∈ ν.support, X e := by
    rw [monomial_eq, smul_eq_C_mul, Finsupp.prod]
    exact congrArg _ (prod_congr rfl fun e he ↦ by rw [h1 e he, pow_one])
  have hsum : ∑ e ∈ ν.support, δ e = h := by
    have hdeg : ν.degree ≤ Fintype.card E := by
      rw [Finsupp.degree_apply, sum_congr rfl h1, ← card_eq_sum_ones]
      exact card_le_univ _
    rw [← hp ν hdeg (mem_support_iff.1 hν), Finsupp.weight_apply, Finsupp.sum]
    exact sum_congr rfl fun e he ↦ by rw [h1 e he, one_smul]
  rw [hmono, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul, map_prod]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν.support, hsum, rfl⟩)

omit [Algebra ℚ R] [DecidableEq E] in
/-- A monomial of degree greater than the number of variables vanishes when the squares do. -/
private lemma idealOfVars_pow_le_span_sq :
    idealOfVars E R ^ (Fintype.card E + 1) ≤
      Ideal.span (Set.range fun e : E ↦ (X e : MvPolynomial E R) ^ 2) := by
  intro p hp
  rw [as_sum p]
  refine sum_mem fun ν hν ↦ ?_
  have hdeg : Fintype.card E + 1 ≤ ν.degree := (mem_pow_idealOfVars_iff _ _).1 hp ν hν
  obtain ⟨e, he⟩ : ∃ e, 2 ≤ ν e := by
    by_contra! h
    have : ν.degree ≤ Fintype.card E := by
      rw [Finsupp.degree_eq_sum, Fintype.card_eq_sum_ones]
      exact sum_le_sum fun e _ ↦ Nat.lt_succ_iff.1 (h e)
    omega
  exact mk_monomial_eq_zero he _

omit [Algebra ℚ R] [Fintype E] [DecidableEq E] in
/-- The variables square to zero in the quotient by the squares. -/
private lemma mk_X_mul_self (e : E) :
    (Ideal.Quotient.mk (Ideal.span (Set.range fun e : E ↦ (X e : MvPolynomial E R) ^ 2))) (X e) *
      Ideal.Quotient.mk _ (X e) = 0 := by
  rw [← map_mul, ← sq]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨e, rfl⟩)

/-- **The graded resonant normal form over variables with vanishing squares** (Li, Li, Qi and Sun,
Lemma A.3): the conjugator over the truncated polynomials, after the squares are set to zero. -/
private lemma exists_boundaryGraded_exp_conj (δ : E → H) (c : H → κ) (d : H → Rˣ)
    (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s)) :
    letI x : E → Sq[E, R] := fun e ↦ Ideal.Quotient.mk _ (X e)
    letI T : Matrix H H (Sq[E, R]) := diagonal (fun s ↦ algebraMap R _ (d s : R)) * 𝕄[δ, x]
    ∃ S : Matrix H H (Sq[E, R]), IsNilpotent S ∧ (∀ s s', c s = c s' → S s s' = 0) ∧
      (∀ s s', c s ≠ c s' → (exp S * T * exp (-S) : Matrix H H (Sq[E, R])) s s' = 0) ∧
      (∀ s s', S s s' ∈ Ideal.span (Set.range x)) ∧
      S ∈ boundaryGraded (R := R) δ x mk_X_mul_self := by
  set x : E → Sq[E, R] := fun e ↦ Ideal.Quotient.mk _ (X e) with hx
  set π := Ideal.Quotient.mk (idealOfVars E R ^ (Fintype.card E + 1)) with hπ
  have hker : RingHom.ker π = idealOfVars E R ^ (Fintype.card E + 1) := Ideal.mk_ker
  set ψ := Ideal.Quotient.factorₐ R (idealOfVars_pow_le_span_sq (E := E) (R := R)) with hψ
  have hψπ (p : MvPolynomial E R) : ψ (π p) = Ideal.Quotient.mk _ p := rfl
  have hI := Ideal.map_pow_eq_bot_of_le_ker π hker.ge
  have hd' (s s' : H) (h : c s ≠ c s') : IsUnit (π (C (d s' : R)) - π (C (d s : R))) := by
    rw [← map_sub, ← map_sub]
    exact ((hd s s' h).map C).map π
  obtain ⟨S, ⟨hS, h0, hC⟩, -⟩ := existsUnique_exp_conj_convolution δ (fun e ↦ π (X e))
    (c := c) (d := fun s ↦ Units.map (π.comp C).toMonoidHom (d s)) hI
    (fun e ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)) hd'
  change ∀ s s', c s ≠ c s' → (exp S * (diagonal (fun s ↦ π (C (d s : R))) *
    𝕄[δ, fun e ↦ π (X e)]) * exp (-S)) s s' = 0 at hC
  have hSnil : IsNilpotent S := isNilpotent_of_forall_mem hI hS
  set S' := ψ.toRingHom.mapMatrix S with hS'
  have hmap : ψ.toRingHom.mapMatrix (exp S * (diagonal (fun s ↦ π (C (d s : R))) *
      𝕄[δ, fun e ↦ π (X e)]) * exp (-S)) =
      exp S' * (diagonal (fun s ↦ algebraMap R _ (d s : R)) * 𝕄[δ, x]) * exp (-S') := by
    rw [map_mul, map_mul, map_mul, IsNilpotent.map_exp hSnil, IsNilpotent.map_exp hSnil.neg,
      map_neg]
    refine congrArg₂ _ (congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)) rfl
    · exact diagonal_map (map_zero ψ)
    · refine Matrix.ext fun s s' ↦ ?_
      change ψ (∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, π (X e)) =
        ∑ b : Finset E with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, x e
      simp only [map_sum, map_prod, hψπ, hx]
  have h0' (s s' : H) (h : c s = c s') : S' s s' = 0 := by
    change ψ (S s s') = 0
    rw [h0 s s' h, map_zero]
  have hC' (s s' : H) (h : c s ≠ c s') : (exp S' *
      (diagonal (fun s ↦ algebraMap R _ (d s : R)) * 𝕄[δ, x]) * exp (-S') :
        Matrix H H (Sq[E, R])) s s' = 0 := by
    rw [← hmap]
    change ψ _ = 0
    rw [hC s s' h, map_zero]
  have hgr : S' ∈ boundaryGraded (R := R) δ x mk_X_mul_self := fun s s' ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (S s s')
    change ψ (S s s') ∈ _
    rw [← hp, hψπ]
    exact mk_mem_span_prod δ p _ fun ν hν hcoeff ↦
      weight_eq_of_coeff_exp_conj_convolution_ne_zero δ π Ideal.Quotient.mk_surjective hker hd
        hS h0 hC hp hν hcoeff
  have hspan (s s' : H) : S' s s' ∈ Ideal.span (Set.range x) := by
    have h : (idealOfVars E R).map π ≤ (Ideal.span (Set.range x)).comap ψ.toRingHom := by
      refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
      rintro _ ⟨e, rfl⟩
      exact Ideal.subset_span ⟨e, rfl⟩
    exact h (hS s s')
  exact ⟨S', hSnil.map ψ.toRingHom.mapMatrix, h0', hC', hspan, hgr⟩

/-- **The minimal transition of the resonant normal form** (Li, Li, Qi and Sun, Lemmas A.3 and
A.4): there is a conjugator over the variables with vanishing squares, and the transition from the
empty state to the boundary of all bonds is the weak order sum. -/
theorem exists_exp_conj_apply_eq_weakOrderSum [Nonempty E] (δ : E → H)
    (hδ : ∀ e, δ e + δ e = 0) (hinj : Function.Injective fun B : Finset E ↦ ∑ e ∈ B, δ e)
    (c : H → κ) (d : H → Rˣ) (hd : ∀ s s', c s ≠ c s' → IsUnit ((d s' : R) - d s))
    (hd0 : d 0 = 1) (hd1 : d (∑ e, δ e) = 1)
    (hc : ∀ B : Finset E, B.Nonempty → B ≠ univ → c (∑ e ∈ B, δ e) ≠ c 0) :
    letI x : E → Sq[E, R] := fun e ↦ Ideal.Quotient.mk _ (X e)
    letI T : Matrix H H (Sq[E, R]) := diagonal (fun s ↦ algebraMap R _ (d s : R)) * 𝕄[δ, x]
    ∃ S : Matrix H H (Sq[E, R]), IsNilpotent S ∧ (∀ s s', c s = c s' → S s s' = 0) ∧
      (∀ s s', c s ≠ c s' → (exp S * T * exp (-S)) s s' = 0) ∧
      (exp S * T * exp (-S)) (∑ e, δ e) 0 =
        algebraMap R _ (weakOrderSum (A := Empty) Empty.elim Empty.elim (∅ : Set Empty)
          (fun B ↦ (d (∑ e ∈ B, δ e) : R) * Ring.inverse (1 - (d (∑ e ∈ B, δ e) : R))) univ) *
            ∏ e, x e := by
  set x : E → Sq[E, R] := fun e ↦ Ideal.Quotient.mk _ (X e) with hx
  obtain ⟨S, hSnil, h0, hC, hspan, hgr⟩ := exists_boundaryGraded_exp_conj δ c d hd
  have hker0 : Ideal.span (Set.range fun e : E ↦ (X e : MvPolynomial E R) ^ 2) ≤
      RingHom.ker (aeval (R := R) (0 : E → R)).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
      aeval_X, Pi.zero_apply, zero_pow two_ne_zero]
  set ε : Sq[E, R] →ₐ[R] R := Ideal.Quotient.liftₐ _ (aeval 0) (fun p hp ↦ hker0 hp) with hε
  have hεx (e : E) : ε (x e) = 0 := by
    change aeval (0 : E → R) (X e) = 0
    rw [aeval_X, Pi.zero_apply]
  have hεS (s s' : H) : ε (S s s') = 0 :=
    (Ideal.span_le (I := RingHom.ker ε.toRingHom)).2 (by rintro _ ⟨e, rfl⟩; exact hεx e)
      (hspan s s')
  refine ⟨S, hSnil, h0, hC, ?_⟩
  refine exp_conj_apply_eq_weakOrderSum δ hδ hinj x mk_X_mul_self ε hεx (fun s ↦ (d s : R))
    (by rw [hd0, Units.val_one]) (by rw [hd1, Units.val_one]) (fun B hB hB' ↦ ?_) hSnil hgr hεS
    fun B hB hB' ↦ hC _ _ (hc B hB hB')
  have h := hd _ _ (hc B hB hB').symm
  rwa [hd0, Units.val_one, ← neg_sub, IsUnit.neg_iff] at h

end Matrix

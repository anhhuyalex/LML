/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Log
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.EigenvaluePerturbation
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantCoupling
import LeanMachineLearning.ForMathlib.Algebra.ConvolutionBlockDiagonalization
import LeanMachineLearning.ForMathlib.FieldTheory.RatFuncSimpleRoot
import LeanMachineLearning.ForMathlib.RingTheory.MvPowerSeries.CurryLog

/-!
# The transverse series of the vacuum eigenvalue is the expansion of a rational function

The vacuum eigenvalue of the Ising transfer matrix is a power series in the longitudinal variable
  and
the transverse variables of the directions. Computed with one variable per bond and coefficients
rational in the longitudinal variable, it gives the same coefficients.

## Main results

* `Ising.coe_coeff_eigenvalue_eq`: the coefficient of a transverse monomial in the rational
  eigenvalue expands to the series in the longitudinal variable read off the power series
  eigenvalue.
* `Ising.exists_coeff_logOf_eigenvalue_first_residue`: on one cross section the logarithm of the
  eigenvalue has a simple pole at a root of unity in its first transverse degree, with residue the
  sum of the squares of the tree sums.
* `Ising.exists_coeff_logOf_eigenvalue_regular`: in lower transverse degrees it is regular.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.2, where the coefficients are shown to
  be rational.
-/

public section

open Finset MvPolynomial
open scoped Matrix LaurentSeries RatFunc

namespace Ising

variable {V E k A : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Field k] [CommRing A]
  [Algebra k A] {r N : ℕ}

/-- `1 - X ^ n` is a unit of the rational functions for `n ≠ 0`. -/
private lemma isUnit_one_sub_X_pow {n : ℕ} (hn : n ≠ 0) :
    IsUnit (1 - RatFunc.X ^ n : RatFunc k) := by
  refine (sub_ne_zero.2 fun h ↦ hn ?_).isUnit
  have : (Polynomial.X ^ n : Polynomial k) = 1 :=
    RatFunc.algebraMap_injective k (by simpa using h.symm)
  simpa using congrArg Polynomial.natDegree this

/-- The rational functions expand to Laurent series over any `k`-algebra. -/
private lemma exists_ratFunc_hom_laurentSeries (k B : Type*) [Field k] [CommRing B] [Algebra k B] :
    ∃ f : RatFunc k →+* B⸨X⸩, f RatFunc.X = HahnSeries.single 1 1 ∧
      ∀ c m, (f c).coeff m = algebraMap k B ((c : k⸨X⸩).coeff m) := by
  let ι : k⸨X⸩ →+* B⸨X⸩ :=
    { toFun := fun x ↦ x.map (algebraMap k B)
      map_one' := HahnSeries.map_one (algebraMap k B).toMonoidWithZeroHom
      map_mul' := fun _ _ ↦ HahnSeries.map_mul (algebraMap k B).toNonUnitalRingHom
      map_zero' := HahnSeries.map_zero (algebraMap k B : ZeroHom k B)
      map_add' := fun _ _ ↦ HahnSeries.map_add (algebraMap k B).toAddMonoidHom }
  refine ⟨ι.comp (algebraMap (RatFunc k) k⸨X⸩), ?_, fun c m ↦ rfl⟩
  change ((RatFunc.X : RatFunc k) : k⸨X⸩).map (algebraMap k B) = _
  rw [RatFunc.coe_X]
  ext n
  simp [HahnSeries.coeff_single, apply_ite (algebraMap k B)]

/-- Evaluating a polynomial with rational coefficients at the classes of the variables: the
coefficient of `p ^ n` of the Laurent expansion is the class of the polynomial of the coefficients
of `p ^ n`. -/
private lemma exists_coeff_eval₂_eq {σ : Type*} [Finite σ] (I : Ideal (MvPolynomial σ k))
    (q : MvPolynomial σ (RatFunc k)) (f : RatFunc k →+* (MvPolynomial σ k ⧸ I)⸨X⸩)
    (hf : ∀ c m, (f c).coeff m = algebraMap k (MvPolynomial σ k ⧸ I) ((c : k⸨X⸩).coeff m)) (n : ℤ) :
    ∃ P : MvPolynomial σ k, (∀ d, P.coeff d = ((q.coeff d : RatFunc k) : k⸨X⸩).coeff n) ∧
      (q.eval₂ f fun i ↦ HahnSeries.C (Ideal.Quotient.mk I (X i))).coeff n =
        Ideal.Quotient.mk I P := by
  classical
  cases nonempty_fintype σ
  refine ⟨∑ m ∈ q.support, monomial m (((q.coeff m : RatFunc k) : k⸨X⸩).coeff n), fun d ↦ ?_, ?_⟩
  · simp only [AddMonoidAlgebra.coeff_sum, sum_apply, MvPolynomial.coeff_monomial, sum_ite_eq,
      MvPolynomial.mem_support_iff, ne_eq, ite_not, ite_eq_right_iff]
    intro h
    simp [h]
  rw [MvPolynomial.eval₂_eq', HahnSeries.coeff_sum, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hm : ∏ i, HahnSeries.C (Γ := ℤ) (Ideal.Quotient.mk I (X i)) ^ m i =
      HahnSeries.C (∏ i, Ideal.Quotient.mk I (X i) ^ m i) := by
    simp [map_prod, map_pow]
  rw [hm]
  refine HahnSeries.coeff_mul_single_zero.trans ?_
  rw [hf, monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, map_prod]
  simp only [map_pow]
  rfl

/-- A ring homomorphism carries an eigenvector of the transfer matrix with weights `p`, `x` to one
of the matrix with the image weights. -/
private lemma mulVec_comp_eq {H R B : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]
    [CommRing R] [CommRing B] (δ : E → H) (g : R →+* B) {p u : H → R} {x : E → R} {c : R}
    {D : H → B} {z : E → B} (hp : ∀ s, g (p s) = D s) (hx : ∀ e, g (x e) = z e)
    (h : (Matrix.of fun s s' ↦ p s * ∑ F : Finset E with ∑ e ∈ F, δ e = s' - s,
      ∏ e ∈ F, x e).mulVec u = c • u) :
    (Matrix.of fun s s' ↦ D s * ∑ F : Finset E with ∑ e ∈ F, δ e = s' - s,
      ∏ e ∈ F, z e).mulVec (g ∘ u) = g c • (g ∘ u) := by
  funext s
  have := congrArg g (congrFun h s)
  rw [RingHom.map_mulVec, Pi.smul_apply, smul_eq_mul, map_mul] at this
  refine Eq.trans ?_ this
  congr 1
  congr 1
  ext s' s''
  simp [hp, hx, map_sum, map_prod]

omit [Algebra k A] in
/-- **The two vacuum eigenvalues have the same image**: evaluate the transverse variables at
nilpotent elements `τ (X i)` of a `k`-algebra, and expand in the longitudinal variable. -/
private lemma map_eigenvalue_eq (a b : E → V) (dir : E → Fin r)
    (τ : MvPowerSeries (Fin r) k →+* A)
    (hτ : Ideal.span (Set.range fun i ↦ τ (MvPowerSeries.X i)) ^ N = ⊥)
    {μ : MvPowerSeries (Fin (r + 1)) k} {v : (V → ZMod 2) → MvPowerSeries (Fin (r + 1)) k}
    (hv0 : v 0 = 1)
    (hv : (Matrix.of fun s s' : V → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
      ∑ B : Finset E with ∑ e ∈ B, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ B, MvPowerSeries.X (dir e).succ).mulVec v = μ • v)
    {q : MvPolynomial E (RatFunc k)}
    {w : (V → ZMod 2) → MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ N} (hw0 : w 0 = 1)
    (hw : (Matrix.of fun s s' : V → ZMod 2 ↦
      (Ideal.Quotient.mk _ (C (RatFunc.X ^ hammingNorm s)) :
        MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ N) *
      ∑ B : Finset E with ∑ e ∈ B, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ B, Ideal.Quotient.mk _ (X e)).mulVec w =
      Ideal.Quotient.mk (idealOfVars E (RatFunc k) ^ N) q • w)
    (f : RatFunc k →+* A⸨X⸩) (hf : f RatFunc.X = HahnSeries.single 1 1) :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.map τ (MvPowerSeries.finSuccEquiv k r μ)) =
      q.eval₂ f fun e ↦ HahnSeries.C (τ (MvPowerSeries.X (dir e))) := by
  classical
  set y : Fin r → A := fun i ↦ τ (MvPowerSeries.X i) with hy
  let Φ : MvPowerSeries (Fin (r + 1)) k →+* A⸨X⸩ :=
    (HahnSeries.ofPowerSeries ℤ A).comp
      ((PowerSeries.map τ).comp (MvPowerSeries.finSuccEquiv k r).toRingEquiv.toRingHom)
  have hΦ (x) : Φ x = HahnSeries.ofPowerSeries ℤ A
      (PowerSeries.map τ (MvPowerSeries.finSuccEquiv k r x)) := rfl
  have hΦ0 : Φ (MvPowerSeries.X 0) = f RatFunc.X := by
    rw [hΦ, show MvPowerSeries.finSuccEquiv k r (MvPowerSeries.X 0) = PowerSeries.X by
      simp [MvPowerSeries.finSuccEquiv], PowerSeries.map_X, HahnSeries.ofPowerSeries_X, hf]
  have hΦS (i : Fin r) : Φ (MvPowerSeries.X i.succ) = HahnSeries.C (y i) := by
    rw [hΦ, show MvPowerSeries.finSuccEquiv k r (MvPowerSeries.X i.succ) =
      PowerSeries.C (MvPowerSeries.X i) by simp [MvPowerSeries.finSuccEquiv], PowerSeries.map_C,
      HahnSeries.ofPowerSeries_C]
  let Ψ : MvPolynomial E (RatFunc k) →+* A⸨X⸩ := eval₂Hom f fun e ↦ HahnSeries.C (y (dir e))
  set J : Ideal A⸨X⸩ := (Ideal.span (Set.range y)).map HahnSeries.C with hJ
  have hJN : J ^ N = ⊥ := by rw [hJ, ← Ideal.map_pow, hτ, Ideal.map_bot]
  have hyJ (i : Fin r) : HahnSeries.C (y i) ∈ J :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  have hker : idealOfVars E (RatFunc k) ^ N ≤ RingHom.ker Ψ := by
    have h : (idealOfVars E (RatFunc k)).map Ψ ≤ J := by
      rw [idealOfVars, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
      simpa [Ψ] using hyJ (dir e)
    rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Ideal.map_pow, ← hJN]
    exact Ideal.pow_right_mono h N
  let Ψ' := Ideal.Quotient.lift _ Ψ fun x hx ↦ hker hx
  -- the two images of the eigenvalue equation
  set δ : E → V → ZMod 2 := fun e ↦ Pi.single (a e) 1 + Pi.single (b e) 1 with hδ
  set D : (V → ZMod 2) → A⸨X⸩ := fun s ↦ f RatFunc.X ^ hammingNorm s with hD
  set T : Matrix (V → ZMod 2) (V → ZMod 2) A⸨X⸩ := Matrix.of fun s s' ↦
    D s * ∑ B : Finset E with ∑ e ∈ B, δ e = s' - s, ∏ e ∈ B, HahnSeries.C (y (dir e)) with hT
  have hΦv : T.mulVec (Φ ∘ v) = Φ μ • (Φ ∘ v) :=
    mulVec_comp_eq δ Φ (p := fun s ↦ MvPowerSeries.X 0 ^ hammingNorm s)
      (x := fun e ↦ MvPowerSeries.X (dir e).succ) (fun s ↦ by rw [map_pow, hΦ0]) (fun e ↦ hΦS _) hv
  have hΨw : T.mulVec (Ψ' ∘ w) = Ψ' (Ideal.Quotient.mk _ q) • (Ψ' ∘ w) :=
    mulVec_comp_eq δ Ψ' (p := fun s ↦ Ideal.Quotient.mk _ (C (RatFunc.X ^ hammingNorm s)))
      (x := fun e ↦ Ideal.Quotient.mk _ (X e)) (fun s ↦ by simp [Ψ', Ψ, hD])
      (fun e ↦ by simp [Ψ', Ψ]) hw
  have hdiag (s s' : V → ZMod 2) : (T - Matrix.diagonal D) s s' ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := Finset.map_sum_filter_prod_eq_ite δ (fun e ↦ HahnSeries.C (y (dir e)))
      (Ideal.Quotient.mk J) (fun e ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hyJ _)) (s' - s)
    rw [Matrix.sub_apply, map_sub, hT, Matrix.of_apply, map_mul, this, Matrix.diagonal_apply]
    simp only [sub_eq_zero, eq_comm (a := s')]
    split_ifs <;> simp
  have hunit (s : V → ZMod 2) (hs : s ≠ 0) : IsUnit (D 0 - D s) := by
    simpa [hD] using (isUnit_one_sub_X_pow (k := k) (hammingNorm_pos_iff.2 hs).ne').map f
  exact (Matrix.eigenvalue_eq_of_sub_diagonal_mem hJN hdiag hunit hΦv (by simp [hv0]) hΨw
    (by simp [hw0])).trans (by simp [Ψ', Ψ, hy])

/-- The polynomials in the transverse variables, truncated after degree `N - 1`. -/
local notation "𝒬" => MvPolynomial (Fin r) k ⧸ idealOfVars (Fin r) k ^ N

/-- **The transverse coefficients of the vacuum eigenvalue are rational** (Li, Li, Qi and Sun,
Lemma A.2): let `μ` be the eigenvalue of the transfer matrix over the power series in the
longitudinal variable `X 0` and the variables `X i.succ` of the transverse directions, and `lam` the
eigenvalue over the rational functions in the longitudinal variable, with one variable per bond,
truncated after degree `N - 1`. For a representative `q` of `lam`, give the bonds of each direction
one variable. Then the coefficient of a monomial of degree less than `N` expands to the series of
the coefficients of `μ` at that monomial. -/
theorem coe_coeff_eigenvalue_eq (a b : E → V) (dir : E → Fin r)
    {μ : MvPowerSeries (Fin (r + 1)) k} {v : (V → ZMod 2) → MvPowerSeries (Fin (r + 1)) k}
    (hv0 : v 0 = 1)
    (hv : (Matrix.of fun s s' : V → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
      ∑ A : Finset E with ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ A, MvPowerSeries.X (dir e).succ).mulVec v = μ • v)
    {q : MvPolynomial E (RatFunc k)}
    {w : (V → ZMod 2) → MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ N} (hw0 : w 0 = 1)
    (hw : (Matrix.of fun s s' : V → ZMod 2 ↦
      (Ideal.Quotient.mk _ (C (RatFunc.X ^ hammingNorm s)) :
        MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ N) *
      ∑ A : Finset E with ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ A, Ideal.Quotient.mk _ (X e)).mulVec w =
      Ideal.Quotient.mk (idealOfVars E (RatFunc k) ^ N) q • w)
    {d : Fin r →₀ ℕ} (hd : d.degree < N) :
    (((aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) (RatFunc k))) q).coeff d : RatFunc k) :
        k⸨X⸩) =
      (PowerSeries.mk fun n ↦ MvPowerSeries.coeff (Finsupp.cons n d) μ : PowerSeries k) := by
  classical
  -- both sides live in the Laurent series over the truncated transverse polynomials
  let τ := (MvPowerSeries.truncTotalAlgHom (Fin r) k N).toRingHom
  have hτX (i : Fin r) : τ (MvPowerSeries.X i) = Ideal.Quotient.mk _ (X i) := by
    rw [← MvPolynomial.coe_X]
    exact (MvPowerSeries.truncTotalAlgHom (Fin r) k N).commutes (X i)
  have hτ : Ideal.span (Set.range fun i ↦ τ (MvPowerSeries.X i)) ^ N = ⊥ := by
    rw [show (Set.range fun i ↦ τ (MvPowerSeries.X i)) =
        Ideal.Quotient.mk (idealOfVars (Fin r) k ^ N) '' Set.range X by
      rw [← Set.range_comp]
      exact congrArg _ (funext hτX), ← Ideal.map_span, ← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  obtain ⟨f, hf, hfc⟩ := exists_ratFunc_hom_laurentSeries k 𝒬
  have heq : HahnSeries.ofPowerSeries ℤ 𝒬 (PowerSeries.map τ (MvPowerSeries.finSuccEquiv k r μ)) =
      q.eval₂ f fun e ↦ HahnSeries.C (τ (MvPowerSeries.X (dir e))) :=
    map_eigenvalue_eq a b dir τ hτ hv0 hv hw0 hw f hf
  simp only [hτX] at heq
  set q' := aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) (RatFunc k))) q with hq'
  set z : Fin r → 𝒬⸨X⸩ := fun i ↦
    HahnSeries.C (Ideal.Quotient.mk (idealOfVars (Fin r) k ^ N) (X i)) with hz
  have hΨq : q.eval₂ f (z ∘ dir) = q'.eval₂ f z := by
    have h : eval₂Hom f (z ∘ dir) = (eval₂Hom f z).comp
          (aeval fun e ↦ (X (dir e) : MvPolynomial (Fin r) (RatFunc k))).toRingHom :=
      MvPolynomial.ringHom_ext (fun c ↦ by simp) fun e ↦ by simp
    exact congrArg (· q) h
  replace heq : HahnSeries.ofPowerSeries ℤ 𝒬 (PowerSeries.map τ
      (MvPowerSeries.finSuccEquiv k r μ)) = q'.eval₂ f z := heq.trans hΨq
  ext n
  obtain ⟨P, hPd, hright⟩ := exists_coeff_eval₂_eq (idealOfVars (Fin r) k ^ N) q' f
    hfc n
  change (q'.eval₂ f z).coeff n = _ at hright
  replace hPd := hPd d
  rw [← heq] at hright
  rw [← hPd, PowerSeries.coeff_coe]
  split_ifs with hn
  · rw [PowerSeries.coeff_coe, ite_eq_left hn, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hright
    exact MvPolynomial.mem_pow_idealOfVars_iff' _ _ |>.1 hright d hd
  · rw [PowerSeries.coeff_coe, ite_eq_right hn, PowerSeries.coeff_map] at hright
    replace hright : Ideal.Quotient.mk (idealOfVars (Fin r) k ^ N) (MvPowerSeries.truncTotal N
        (PowerSeries.coeff n.natAbs (MvPowerSeries.finSuccEquiv k r μ))) =
        Ideal.Quotient.mk _ P := hright
    rw [Ideal.Quotient.eq] at hright
    have h2 := MvPolynomial.mem_pow_idealOfVars_iff' _ _ |>.1 hright d hd
    rw [AddMonoidAlgebra.coeff_sub, sub_apply,
      sub_eq_zero, MvPowerSeries.coeff_truncTotal _ hd,
      MvPowerSeries.coeff_coeff_finSuccEquiv] at h2
    rw [PowerSeries.coeff_mk]
    exact h2.symm

open scoped Matrix.TreeSum

omit [Fintype E] in
/-- Sending bond variables to transverse variables preserves vanishing in low degrees. -/
private lemma coeff_aeval_dir_eq_zero {R : Type*} [CommRing R] (dir : E → Fin r)
    {p : MvPolynomial E R} (hp : p ∈ idealOfVars E R ^ N) {d : Fin r →₀ ℕ} (hd : d.degree < N) :
    (aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) R)) p).coeff d = 0 := by
  set Φ := aeval (R := R) fun e ↦ (X (dir e) : MvPolynomial (Fin r) R)
  have h : (idealOfVars E R).map Φ.toRingHom ≤ idealOfVars (Fin r) R := by
    refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨e, rfl⟩
    change Φ (X e) ∈ idealOfVars (Fin r) R
    rw [aeval_X]
    exact Ideal.subset_span ⟨dir e, rfl⟩
  have hmem : Φ p ∈ idealOfVars (Fin r) R ^ N := by
    refine Ideal.pow_right_mono h N ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hp
  exact (mem_pow_idealOfVars_iff' _ _).1 hmem d hd

omit [Fintype E] in
/-- Sending bond variables to transverse variables commutes with a change of coefficients. -/
private lemma aeval_dir_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (dir : E → Fin r) (p : MvPolynomial E R) :
    aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) S)) (MvPolynomial.map f p) =
      MvPolynomial.map f (aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) R)) p) := by
  have h : (aeval (R := S) fun e ↦ (X (dir e) : MvPolynomial (Fin r) S)).toRingHom.comp
      (MvPolynomial.map f) = (MvPolynomial.map f).comp
      (aeval (R := R) fun e ↦ (X (dir e) : MvPolynomial (Fin r) R)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp) fun e ↦ by simp
  exact congrArg (· p) h

/-- A rational series and a Laurent series which agree through the degree of `D` have logarithms
with the same coefficient at `D`. -/
private lemma coe_coeff_logOf_eq {σ : Type*} [CharZero k] {G : MvPowerSeries σ (RatFunc k)}
    {H : MvPowerSeries σ (PowerSeries k)} (hG : MvPowerSeries.constantCoeff G = 1)
    (hH : MvPowerSeries.constantCoeff H = 1) {D : σ →₀ ℕ} (hD : D.degree ≠ 0)
    (h : ∀ d : σ →₀ ℕ, d.degree ≤ D.degree →
      ((MvPowerSeries.coeff d G : RatFunc k) : k⸨X⸩) =
        (MvPowerSeries.coeff d H : PowerSeries k)) :
    ((MvPowerSeries.coeff D (MvPowerSeries.logOf G) : RatFunc k) : k⸨X⸩) =
      (MvPowerSeries.coeff D (MvPowerSeries.logOf H) : PowerSeries k) := by
  have key := MvPowerSeries.coeff_logOf_eq_add_coeff_sub
    (g := MvPowerSeries.map (algebraMap (RatFunc k) k⸨X⸩) G)
    (h := MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k) H)
    (by rw [MvPowerSeries.constantCoeff_map, hH, map_one]) hD
    (MvPowerSeries.le_order fun d hd ↦ by
      rw [map_sub, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, sub_eq_zero]
      exact h d (by exact_mod_cast le_of_lt hd)) rfl
  rw [← MvPowerSeries.map_logOf _ hG, ← MvPowerSeries.map_logOf _ hH, map_sub,
    MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_map] at key
  have h0 := h D le_rfl
  change ((MvPowerSeries.coeff D G : RatFunc k) : k⸨X⸩) =
    HahnSeries.ofPowerSeries ℤ k (MvPowerSeries.coeff D H) at h0
  change algebraMap (RatFunc k) k⸨X⸩ _ = _ at h0
  rw [h0, sub_self, add_zero] at key
  exact key

/-- The vacuum eigenvalue through transverse degree `2 * m`, as a series over the rational
functions: its coefficients expand to those of `μ`, and after multiplication by `1 - X ^ (m + 1)`
they are regular at `ζ` with the values of the sum of the squares of the tree sums. -/
private lemma exists_ratFunc_eigenvalue_residue [DecidableEq E] [CharZero k] {m : ℕ} (hm : 1 ≤ m)
    (a b : E → V) (dir : E → Fin r) {ζ : k} (hζ : IsPrimitiveRoot ζ (m + 1))
    {μ : MvPowerSeries (Fin (r + 1)) k} {v : (V → ZMod 2) → MvPowerSeries (Fin (r + 1)) k}
    (hv0 : v 0 = 1)
    (hv : (Matrix.of fun s s' : V → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
      ∑ A : Finset E with ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ A, MvPowerSeries.X (dir e).succ).mulVec v = μ • v) :
    ∃ Q : MvPowerSeries (Fin r) (RatFunc k), MvPowerSeries.constantCoeff Q = 1 ∧
      ∀ d : Fin r →₀ ℕ, d.degree < 2 * m + 1 →
        ((MvPowerSeries.coeff d Q : RatFunc k) : k⸨X⸩) =
          (MvPowerSeries.coeff d (MvPowerSeries.curryRingHom k r μ) : PowerSeries k) ∧
        ∃ y : TauCeti.RationalSpecialization.regularSubring ζ,
          (y : RatFunc k) = algebraMap (Polynomial k) (RatFunc k)
            (1 - Polynomial.X ^ (m + 1)) * MvPowerSeries.coeff d Q ∧
          TauCeti.RationalSpecialization.regularEval ζ y =
            (aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) k))
              (∑ t : V → ZMod 2 with hammingNorm t = m + 1, 𝒫[a, b, ζ, t] ^ 2)).coeff d := by
  classical
  obtain ⟨lam, w, x, hw0, hlam, hw, hx, hxg⟩ :=
    Matrix.exists_eigenvalue_first_residue_sum_trees (E := E) (V := V) hm a b hζ
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective lam
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk, ← map_mul, Ideal.Quotient.eq] at hx
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hxg
  have hw' : (Matrix.of fun s s' : V → ZMod 2 ↦
      (Ideal.Quotient.mk _ (C (RatFunc.X ^ hammingNorm s)) :
        MvPolynomial E (RatFunc k) ⧸ idealOfVars E (RatFunc k) ^ (2 * m + 1)) *
      ∑ A : Finset E with ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ A, Ideal.Quotient.mk _ (X e)).mulVec w =
      Ideal.Quotient.mk (idealOfVars E (RatFunc k) ^ (2 * m + 1)) q • w := by
    refine (congrArg (Matrix.mulVec · w) ?_).trans hw
    ext s s'
    rw [Matrix.diagonal_mul]
    rfl
  set Q := aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) (RatFunc k))) q with hQ
  have hQ0 : Q.coeff 0 = 1 := by
    rw [map_one (Ideal.Quotient.mk _) |>.symm, ← map_sub, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 (Ideal.pow_le_self (by omega))] at hlam
    have := coeff_aeval_dir_eq_zero (N := 1) dir (d := 0) (by rwa [pow_one]) (by simp)
    rwa [map_sub, map_one, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero,
      MvPolynomial.coeff_one, ite_eq_left rfl] at this
  refine ⟨Q, ?_, fun d hd ↦ ⟨?_, ?_⟩⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, hQ0]
  · rw [MvPolynomial.coeff_coe, hQ, coe_coeff_eigenvalue_eq a b dir hv0 hv hw0 hw' hd]
    exact congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun n ↦ by
      rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_coeff_curryRingHom])
  refine ⟨(aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) _)) y).coeff d, ?_, ?_⟩
  · have := coeff_aeval_dir_eq_zero dir hx hd
    rw [map_sub, aeval_dir_map, map_mul, aeval_C, AddMonoidAlgebra.coeff_sub, sub_apply,
      sub_eq_zero, algebraMap_eq, coeff_C_mul, MvPolynomial.coeff_map] at this
    rw [MvPolynomial.coeff_coe, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    exact this
  · have := coeff_aeval_dir_eq_zero dir hxg hd
    rwa [map_sub, aeval_dir_map, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero,
      MvPolynomial.coeff_map] at this

/-- The coefficients of `log μ` expand those of `log Q`, when the coefficients of `μ` expand those
of `Q` up to the same degree. -/
private lemma coe_coeff_logOf_eigenvalue [CharZero k] {M : ℕ}
    {μ : MvPowerSeries (Fin (r + 1)) k} {Q : MvPowerSeries (Fin r) (RatFunc k)}
    (hQ0 : MvPowerSeries.constantCoeff Q = 1)
    (hQ : ∀ d : Fin r →₀ ℕ, d.degree < M + 1 →
      ((MvPowerSeries.coeff d Q : RatFunc k) : k⸨X⸩) =
        (MvPowerSeries.coeff d (MvPowerSeries.curryRingHom k r μ) : PowerSeries k))
    {D : Fin r →₀ ℕ} (hD : D.degree ≤ M) :
    ((MvPowerSeries.coeff D (MvPowerSeries.logOf Q) : RatFunc k) : k⸨X⸩) =
      (PowerSeries.mk fun n ↦
        MvPowerSeries.coeff (Finsupp.cons n D) (MvPowerSeries.logOf μ) : PowerSeries k) := by
  have h0 : (0 : Fin r →₀ ℕ).degree < M + 1 := by
    rw [map_zero]
    omega
  have hcurry : MvPowerSeries.constantCoeff (MvPowerSeries.curryRingHom k r μ) = 1 := by
    refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
    have := hQ 0 h0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hQ0] at this
    rw [map_one, ← this]
    exact map_one (algebraMap (RatFunc k) k⸨X⸩)
  have hμ : MvPowerSeries.constantCoeff μ = 1 := by
    have := congrArg (PowerSeries.coeff 0) hcurry
    rwa [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_coeff_curryRingHom, Finsupp.cons_zero_zero,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_one] at this
  have key : ((MvPowerSeries.coeff D (MvPowerSeries.logOf Q) : RatFunc k) : k⸨X⸩) =
      (MvPowerSeries.coeff D
        (MvPowerSeries.logOf (MvPowerSeries.curryRingHom k r μ)) : PowerSeries k) := by
    by_cases hD0 : D.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff D).1 hD0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_logOf hQ0,
        MvPowerSeries.constantCoeff_logOf hcurry, map_zero]
      exact (map_zero (HahnSeries.ofPowerSeries ℤ k)).symm
    · exact coe_coeff_logOf_eq hQ0 hcurry hD0 fun d hd ↦ hQ d (by omega)
  rw [key]
  refine congrArg _ (PowerSeries.ext fun n ↦ ?_)
  rw [MvPowerSeries.coeff_coeff_logOf_curry hμ hcurry, PowerSeries.coeff_mk]

/-- **Below the first resonance the coefficients of the logarithm of the vacuum eigenvalue are
regular** (Li, Li, Qi and Sun, proof of Proposition A.1): for `ζ` a primitive root of unity of order
`m + 1` and `D` of degree less than `2 * m`, the series in the longitudinal variable of the
coefficient of `log μ` at `D` expands a rational function which is regular at `ζ`. -/
theorem exists_coeff_logOf_eigenvalue_regular [CharZero k] {m : ℕ} (hm : 1 ≤ m)
    (a b : E → V) (dir : E → Fin r) {ζ : k} (hζ : IsPrimitiveRoot ζ (m + 1))
    {μ : MvPowerSeries (Fin (r + 1)) k} {v : (V → ZMod 2) → MvPowerSeries (Fin (r + 1)) k}
    (hv0 : v 0 = 1)
    (hv : (Matrix.of fun s s' : V → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
      ∑ A : Finset E with ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ A, MvPowerSeries.X (dir e).succ).mulVec v = μ • v)
    {D : Fin r →₀ ℕ} (hD : D.degree < 2 * m) :
    ∃ f : TauCeti.RationalSpecialization.regularSubring ζ,
      ((f : RatFunc k) : k⸨X⸩) =
        (PowerSeries.mk fun n ↦
          MvPowerSeries.coeff (Finsupp.cons n D) (MvPowerSeries.logOf μ) : PowerSeries k) := by
  classical
  obtain ⟨Q, hQ0, hQ⟩ := exists_ratFunc_eigenvalue_residue hm a b dir hζ hv0 hv
  let _ : Algebra ℚ (TauCeti.RationalSpecialization.regularSubring ζ) :=
    ((algebraMap k (TauCeti.RationalSpecialization.regularSubring ζ)).comp
      (algebraMap ℚ k)).toAlgebra
  have hreg (d : Fin r →₀ ℕ) (hd : d.degree < 2 * m) :
      ∃ z : TauCeti.RationalSpecialization.regularSubring ζ,
        (z : RatFunc k) = MvPowerSeries.coeff d Q := by
    obtain ⟨y, hy, hyP⟩ := (hQ d (by omega)).2
    have h0 : TauCeti.RationalSpecialization.regularEval ζ y = 0 := by
      rw [hyP]
      refine coeff_aeval_dir_eq_zero dir (Ideal.sum_mem _ fun t ht ↦ ?_) hd
      have h := Matrix.sum_trees_mem_pow (E := E) a b ζ (mem_filter.1 ht).2
      rw [two_mul, pow_add, pow_two]
      exact Ideal.mul_mem_mul h h
    obtain ⟨z, hz⟩ := TauCeti.RationalSpecialization.exists_mul_eq_of_regularEval_eq_zero
      (p := 1 - Polynomial.X ^ (m + 1)) (by simp [hζ.pow_eq_one]) (by
        simp [hζ.ne_zero m.succ_ne_zero, Nat.cast_add_one_ne_zero (R := k) m]) h0
    refine ⟨z, mul_left_cancel₀ (a := 1 - RatFunc.X ^ (m + 1))
      (isUnit_one_sub_X_pow m.succ_ne_zero).ne_zero ?_⟩
    have hp : algebraMap (Polynomial k) (RatFunc k) (1 - Polynomial.X ^ (m + 1)) =
        1 - RatFunc.X ^ (m + 1) := by rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    rw [← hp, ← hy, ← hz]
    rfl
  suffices ∃ f : TauCeti.RationalSpecialization.regularSubring ζ,
      (f : RatFunc k) = MvPowerSeries.coeff D (MvPowerSeries.logOf Q) by
    obtain ⟨f, hf⟩ := this
    refine ⟨f, ?_⟩
    rw [hf]
    exact coe_coeff_logOf_eigenvalue hQ0 (fun d hd ↦ (hQ d hd).1) (by omega)
  by_cases hD0 : D.degree = 0
  · refine ⟨0, ?_⟩
    rw [(Finsupp.degree_eq_zero_iff D).1 hD0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_logOf hQ0, ZeroMemClass.coe_zero]
  obtain ⟨z, hz⟩ := MvPowerSeries.exists_coeff_logOf_eq_add
    (TauCeti.RationalSpecialization.regularSubring ζ).subtype hQ0 hD0
    (fun d hd ↦ hreg d (by omega)) rfl
  obtain ⟨y, hy⟩ := hreg D hD
  refine ⟨y + z, ?_⟩
  rw [hz, ← hy]
  rfl

/-- **The first residue of the logarithm of the vacuum eigenvalue** on one cross section (Li, Li,
Qi and Sun, proof of Proposition A.1, before the passage to the bulk): let `D` have degree `2 * m`
and `ζ` be a primitive root of unity of order `m + 1`. The series in the longitudinal variable of
the coefficient of `log μ` at `D` expands `f / (1 - X ^ (m + 1))` with `f` regular at `ζ`, and
`f` takes at `ζ` the value of the sum of the squares of the tree sums. -/
theorem exists_coeff_logOf_eigenvalue_first_residue [DecidableEq E] [CharZero k] {m : ℕ}
    (hm : 1 ≤ m) (a b : E → V) (dir : E → Fin r) {ζ : k} (hζ : IsPrimitiveRoot ζ (m + 1))
    {μ : MvPowerSeries (Fin (r + 1)) k} {v : (V → ZMod 2) → MvPowerSeries (Fin (r + 1)) k}
    (hv0 : v 0 = 1)
    (hv : (Matrix.of fun s s' : V → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
      ∑ A : Finset E with ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
        ∏ e ∈ A, MvPowerSeries.X (dir e).succ).mulVec v = μ • v)
    {D : Fin r →₀ ℕ} (hD : D.degree = 2 * m) :
    ∃ f : TauCeti.RationalSpecialization.regularSubring ζ,
      (((f : RatFunc k) / (1 - RatFunc.X ^ (m + 1)) : RatFunc k) : k⸨X⸩) =
        (PowerSeries.mk fun n ↦
          MvPowerSeries.coeff (Finsupp.cons n D) (MvPowerSeries.logOf μ) : PowerSeries k) ∧
      TauCeti.RationalSpecialization.regularEval ζ f =
        (aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin r) k))
          (∑ t : V → ZMod 2 with hammingNorm t = m + 1, 𝒫[a, b, ζ, t] ^ 2)).coeff D := by
  classical
  obtain ⟨Q, hQ0, hQ⟩ := exists_ratFunc_eigenvalue_residue hm a b dir hζ hv0 hv
  obtain ⟨f, hf, hfP⟩ := TauCeti.RationalSpecialization.exists_eq_mul_coeff_logOf (t := ζ)
    (p := 1 - Polynomial.X ^ (m + 1)) (N := 2 * m) (by simp [hζ.pow_eq_one]) (by
      simp [hζ.ne_zero m.succ_ne_zero, Nat.cast_add_one_ne_zero (R := k) m]) hQ0 (by omega)
    (fun d hd ↦ (hQ d (by omega)).2) (fun d hd ↦ by
      refine coeff_aeval_dir_eq_zero dir (Ideal.sum_mem _ fun t ht ↦ ?_) hd
      have h := Matrix.sum_trees_mem_pow (E := E) a b ζ (mem_filter.1 ht).2
      rw [two_mul, pow_add, pow_two]
      exact Ideal.mul_mem_mul h h) hD
  have hfQ : (f : RatFunc k) / (1 - RatFunc.X ^ (m + 1)) =
      MvPowerSeries.coeff D (MvPowerSeries.logOf Q) := by
    rw [hf, map_sub, map_one, map_pow, RatFunc.algebraMap_X,
      mul_div_cancel_left₀ _ (isUnit_one_sub_X_pow m.succ_ne_zero).ne_zero]
  refine ⟨f, ?_, hfP⟩
  rw [hfQ]
  exact coe_coeff_logOf_eigenvalue hQ0 (fun d hd ↦ (hQ d hd).1) (by omega)

end Ising

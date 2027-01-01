/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import TauCeti.Analysis.Meromorphic.Germ
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.EndpointCharts
public import TauCeti.Topology.Separation.Hausdorff
public import LeanMachineLearning.ForMathlib.Analysis.Complex.RootBranches

/-!
# Germs which are algebraic over the meromorphic functions

A germ at `0` which is algebraic over the field `Mer(ℂ)` of meromorphic functions on the plane is,
off a closed countable set, a root of a holomorphic family of monic separable polynomials, whose
coefficients and roots can be cleared of poles by a polynomial on any disk.

Used for Proposition E.7 of
Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun, *Differential transcendence and
non-holonomicity of the three-dimensional Ising model*, arXiv:2612.02396.
-/

@[expose] public section

open Filter Metric Set Topology Polynomial TauCeti.RiemannSurface

open scoped PowerSeries

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-- The poles of a meromorphic function on the plane. -/
def poles (a : MeromorphicFunction ℂ) : Set ℂ := {z | a z = OnePoint.infty}

theorem eventually_notMem_poles (a : MeromorphicFunction ℂ) (x : ℂ) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ a.poles :=
  a.eventually_ne_infty x

theorem analyticAt_finitePart_of_notMem_poles {a : MeromorphicFunction ℂ} {z : ℂ}
    (h : z ∉ a.poles) : AnalyticAt ℂ a.finitePart z := by
  have : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ a.finitePart y := by
    filter_upwards [a.continuous.continuousAt.eventually (isOpen_ne.mem_nhds h)] with y hy
    exact (a.mdifferentiableAt_finitePart hy).differentiableAt
  exact Complex.analyticAt_iff_eventually_differentiableAt.2 this

/-- Meromorphic functions without poles on `Ω` form a subring. -/
def regularOn (Ω : Set ℂ) : Subring (MeromorphicFunction ℂ) where
  carrier := {a | ∀ z ∈ Ω, z ∉ a.poles}
  zero_mem' z _ := by simp [poles]
  one_mem' z _ := by simp [poles]
  add_mem' {a b} ha hb z hz := by
    refine (a + b).apply_ne_infty_of_eventually_norm_finitePart_le
      (R := ‖a.finitePart z‖ + ‖b.finitePart z‖ + 2) ?_
    have hc {c : MeromorphicFunction ℂ} (h : z ∉ c.poles) :
        ∀ᶠ y in 𝓝[≠] z, ‖c.finitePart y‖ ≤ ‖c.finitePart z‖ + 1 :=
      nhdsWithin_le_nhds <| ((analyticAt_finitePart_of_notMem_poles h).continuousAt.norm.eventually
        (eventually_le_nhds (lt_add_one _)))
    filter_upwards [a.finitePart_add_eventuallyEq b z, hc (ha z hz), hc (hb z hz)] with y h h₁ h₂
    rw [h]
    exact (norm_add_le _ _).trans (by linarith)
  neg_mem' {a} ha z hz := by
    refine (-a).apply_ne_infty_of_eventually_norm_finitePart_le
      (R := ‖a.finitePart z‖ + 1) ?_
    have h : ∀ᶠ y in 𝓝[≠] z, ‖a.finitePart y‖ ≤ ‖a.finitePart z‖ + 1 :=
      nhdsWithin_le_nhds <| ((analyticAt_finitePart_of_notMem_poles
        (ha z hz)).continuousAt.norm.eventually (eventually_le_nhds (lt_add_one _)))
    filter_upwards [a.finitePart_neg_eventuallyEq z, h] with y h₁ h₂
    rwa [h₁, Pi.neg_apply, norm_neg]
  mul_mem' {a b} ha hb z hz := by
    refine (a * b).apply_ne_infty_of_eventually_norm_finitePart_le
      (R := (‖a.finitePart z‖ + 1) * (‖b.finitePart z‖ + 1)) ?_
    have hc {c : MeromorphicFunction ℂ} (h : z ∉ c.poles) :
        ∀ᶠ y in 𝓝[≠] z, ‖c.finitePart y‖ ≤ ‖c.finitePart z‖ + 1 :=
      nhdsWithin_le_nhds <| ((analyticAt_finitePart_of_notMem_poles h).continuousAt.norm.eventually
        (eventually_le_nhds (lt_add_one _)))
    filter_upwards [a.finitePart_mul_eventuallyEq b z, hc (ha z hz), hc (hb z hz)] with y h h₁ h₂
    rw [h, Pi.mul_apply, norm_mul]
    gcongr

/-- Evaluation at a point of `Ω` is a ring homomorphism on the functions regular on `Ω`. -/
noncomputable def evalRegular {Ω : Set ℂ} (z : ℂ) (hz : z ∈ Ω) : regularOn Ω →+* ℂ where
  toFun a := (a : MeromorphicFunction ℂ).finitePart z
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by
    have h (c : regularOn Ω) :=
      (analyticAt_finitePart_of_notMem_poles (c.property z hz)).continuousAt
    exact (h (a + b)).eq_of_eventuallyEq_nhdsNE ((h a).add (h b))
      ((a : MeromorphicFunction ℂ).finitePart_add_eventuallyEq _ z)
  map_mul' a b := by
    have h (c : regularOn Ω) :=
      (analyticAt_finitePart_of_notMem_poles (c.property z hz)).continuousAt
    exact (h (a * b)).eq_of_eventuallyEq_nhdsNE ((h a).mul (h b))
      ((a : MeromorphicFunction ℂ).finitePart_mul_eventuallyEq _ z)

instance : CharZero (MeromorphicFunction ℂ) :=
  (RingHom.charZero_iff (algebraMap ℂ (MeromorphicFunction ℂ)).injective).1 inferInstance

/-- Finitely many meromorphic functions have a common closed countable set of poles whose complement
contains a punctured neighbourhood of every point. -/
theorem exists_isClosed_countable_poles (s : Finset (MeromorphicFunction ℂ)) :
    ∃ S : Set ℂ, IsClosed S ∧ S.Countable ∧ (∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S) ∧
      ∀ a ∈ s, a.poles ⊆ S := by
  refine ⟨⋃ a ∈ s, a.poles, isClosed_biUnion_finset fun a _ => ?_, ?_, fun x => ?_,
    fun a ha => subset_biUnion_of_mem (u := poles) ha⟩
  · exact isClosed_eq a.continuous continuous_const
  · refine Set.Countable.biUnion s.countable_toSet fun a _ => ?_
    have : DiscreteTopology a.poles := discreteTopology_subtype_iff.2 fun x _ => by
      rw [← disjoint_iff, disjoint_principal_right]
      exact a.eventually_notMem_poles x
    have := TopologicalSpace.separableSpace_iff_countable.1
      (inferInstance : TopologicalSpace.SeparableSpace a.poles)
    exact Set.countable_coe_iff.1 this
  · refine (eventually_all_finset s).2 (fun a _ => a.eventually_notMem_poles x)
      |>.mono fun y hy h => ?_
    simp only [mem_iUnion] at h
    obtain ⟨a, ha, h⟩ := h
    exact hy a ha h

/-- The coefficients of a polynomial over `Mer(ℂ)` are analytic off a set containing their poles. -/
theorem analyticAt_finitePart_coeff {Q : (MeromorphicFunction ℂ)[X]} {S : Set ℂ}
    (hS : ∀ a ∈ Q.coeffs, poles a ⊆ S) {z : ℂ} (hz : z ∉ S) (j : ℕ) :
    AnalyticAt ℂ (Q.coeff j).finitePart z := by
  refine analyticAt_finitePart_of_notMem_poles fun hpole => ?_
  by_cases h0 : Q.coeff j = 0
  · simp [h0, poles] at hpole
  · exact hz (hS _ (coeff_mem_coeffs h0) hpole)

end TauCeti.RiemannSurface.MeromorphicFunction

namespace Complex

/-- A meromorphic function can be multiplied by a nonzero polynomial to become bounded on a disk,
off its poles. -/
theorem exists_polynomial_norm_mul_le {h : ℂ → ℂ} (hh : ∀ x, _root_.MeromorphicAt h x) {S : Set ℂ}
    (hS : IsClosed S) (hne : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S) (han : ∀ z ∉ S, ContinuousAt h z)
    (R : ℝ) : ∃ q : ℂ[X], q.Monic ∧ (∀ b, q.IsRoot b → b ∈ S) ∧
      ∃ C, ∀ z ∈ closedBall (0 : ℂ) R, z ∉ S → ‖q.eval z * h z‖ ≤ C := by
  have hfin : (S ∩ closedBall (0 : ℂ) R).Finite := by
    refine ((isCompact_closedBall _ _).inter_left hS).finite ?_
    refine ⟨discreteTopology_subtype_iff.2 fun x _ => ?_⟩
    rw [← disjoint_iff, disjoint_principal_right]
    exact (hne x).mono fun y hy h => hy h.1
  choose n hn using fun x => hh x
  set q : ℂ[X] := ∏ b ∈ hfin.toFinset, (X - C b) ^ n b with hq
  have hmonic : q.Monic := monic_prod_of_monic _ _ fun b _ => (monic_X_sub_C b).pow _
  refine ⟨q, hmonic, fun b hb => ?_, ?_⟩
  · rw [IsRoot, hq, eval_prod, Finset.prod_eq_zero_iff] at hb
    obtain ⟨a, ha, h⟩ := hb
    rw [eval_pow, eval_sub, eval_X, eval_C] at h
    rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero h)]
    exact (hfin.mem_toFinset.1 ha).1
  refine (isCompact_closedBall (0 : ℂ) R).induction_on
    (p := fun s => ∃ C, ∀ z ∈ s, z ∉ S → ‖q.eval z * h z‖ ≤ C) ⟨0, fun _ h => h.elim⟩
    (fun s t hst ⟨C, hC⟩ => ⟨C, fun z hz => hC z (hst hz)⟩)
    (fun s t ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun z hz hzS => hz.elim
      (fun h => (hC z h hzS).trans (le_max_left _ _))
      fun h => (hD z h hzS).trans (le_max_right _ _)⟩) fun x hx => ?_
  -- Near `x` the product is the restriction of a function continuous at `x`.
  obtain ⟨g, hg, hgeq⟩ : ∃ g : ℂ → ℂ, ContinuousAt g x ∧
      ∀ᶠ z in 𝓝 x, z ∉ S → q.eval z * h z = g z := by
    by_cases hxS : x ∈ S
    · have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hxS, hx⟩
      refine ⟨fun z => (∏ b ∈ hfin.toFinset.erase x, (X - C b) ^ n b).eval z
        * ((z - x) ^ n x • h z), (Polynomial.continuous _).continuousAt.mul (hn x).continuousAt,
        Eventually.of_forall fun z _ => ?_⟩
      rw [hq, ← Finset.prod_erase_mul _ _ hmem, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_assoc _ _ _
    · exact ⟨fun z => q.eval z * h z, q.continuous.continuousAt.mul (han x hxS),
        Eventually.of_forall fun _ _ => rfl⟩
  refine ⟨{z | (z ∉ S → q.eval z * h z = g z) ∧ ‖g z‖ ≤ ‖g x‖ + 1},
    nhdsWithin_le_nhds (hgeq.and (hg.norm.eventually (eventually_le_nhds (lt_add_one _)))),
    ‖g x‖ + 1, fun z hz hzS => by rw [hz.1 hzS]; exact hz.2⟩

/-- A monic polynomial bounded away from its roots. -/
theorem pow_natDegree_le_norm_eval {q : ℂ[X]} (hq : q.Monic) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ b, q.IsRoot b → δ ≤ ‖z - b‖) : δ ^ q.natDegree ≤ ‖q.eval z‖ := by
  have hs : q.Splits := IsAlgClosed.splits q
  have hn : ‖q.eval z‖ = (q.roots.map fun b => ‖z - b‖).prod := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hq]
    rw [eval_multiset_prod, ← normHom_apply, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun b _ => ?_)
    simp
  rw [hn, hs.natDegree_eq_card_roots]
  have : (q.roots.map fun _ => δ).prod ≤ (q.roots.map fun b => ‖z - b‖).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hδ) fun b hb =>
      h b (isRoot_of_mem_roots hb)
  simpa using this

/-- Common bound for the poles of the coefficients of a monic family and for its roots. -/
theorem exists_polynomial_norm_eval_mul_root_le {d : ℕ} {F : ℂ → ℂ[X]}
    (hF : ∀ z, (F z).Monic) (hFd : ∀ z, (F z).natDegree = d) {h : ℕ → ℂ → ℂ}
    (hh : ∀ j x, _root_.MeromorphicAt (h j) x) {S : Set ℂ} (hS : IsClosed S)
    (hne : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S) (han : ∀ j, ∀ z ∉ S, ContinuousAt (h j) z)
    (hco : ∀ z ∉ S, ∀ j, (F z).coeff j = h j z) (R : ℝ) :
    ∃ q : ℂ[X], q.Monic ∧ (∀ b, q.IsRoot b → b ∈ S) ∧ ∃ B : ℝ, 1 ≤ B ∧
      ∀ z ∈ closedBall (0 : ℂ) R, z ∉ S → ‖q.eval z‖ ≤ B ∧
        ∀ w, (F z).IsRoot w → ‖q.eval z * w‖ ≤ B := by
  choose q hq hroot C hC using fun j =>
    exists_polynomial_norm_mul_le (hh j) hS hne (han j) R
  set Q := ∏ j ∈ Finset.range d, q j with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun j _ => hq j
  -- Bound every `Q * h j` and `Q` itself on the disk.
  have hb (p : ℂ[X]) : ∃ M, ∀ z ∈ closedBall (0 : ℂ) R, ‖p.eval z‖ ≤ M :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn p.continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := hb Q
  choose M hM using fun j => hb (∏ k ∈ (Finset.range d).erase j, q k)
  set B : ℝ := 1 + |M₀| + ∑ j ∈ Finset.range d, |M j| * |C j| with hB
  have hsum : 0 ≤ ∑ j ∈ Finset.range d, |M j| * |C j| := by positivity
  refine ⟨Q, hQm, fun b hb => ?_, B, by linarith [abs_nonneg M₀], fun z hz hzS => ?_⟩
  · rw [IsRoot, hQ, eval_prod, Finset.prod_eq_zero_iff] at hb
    obtain ⟨j, -, hj⟩ := hb
    exact hroot j b hj
  have hQz : ‖Q.eval z‖ ≤ |M₀| := (hM₀ z hz).trans (le_abs_self _)
  refine ⟨hQz.trans (by linarith), fun w hw => ?_⟩
  have hw' : ‖w‖ ≤ 1 + ∑ j ∈ Finset.range d, ‖h j z‖ := by
    have hlt := IsRoot.norm_lt_cauchyBound (hF z).ne_zero hw
    have hsup : cauchyBound (F z) ≤ 1 + ∑ j ∈ Finset.range d, ‖(F z).coeff j‖₊ := by
      rw [cauchyBound, (hF z).leadingCoeff, nnNorm_one, div_one, add_comm, hFd]
      gcongr
      exact Finset.sup_le fun j hj =>
        Finset.single_le_sum (f := fun j => ‖(F z).coeff j‖₊) (fun _ _ => zero_le) hj
    have := NNReal.coe_le_coe.2 (hlt.le.trans hsup)
    simpa [hco z hzS] using this
  have hj : ∀ j ∈ Finset.range d, ‖Q.eval z‖ * ‖h j z‖ ≤ |M j| * |C j| := fun j hj => by
    rw [hQ, ← Finset.prod_erase_mul _ _ hj, eval_mul, norm_mul, mul_assoc, ← norm_mul]
    exact mul_le_mul ((hM j z hz).trans (le_abs_self _))
      ((hC j z hz hzS).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hw' (norm_nonneg _)).trans ?_
  rw [mul_add, mul_one, Finset.mul_sum]
  have := Finset.sum_le_sum hj
  linarith

end Complex

namespace PowerSeries

open TauCeti.RiemannSurface.MeromorphicFunction

/-- Evaluating a polynomial over `Mer(ℂ)` at a germ, pointwise. -/
theorem coe_eval₂_germAtZero {φ : ℂ → ℂ} (hφ : _root_.MeromorphicAt φ 0)
    (P : (MeromorphicFunction ℂ)[X]) :
    ((P.eval₂ germAtZero.toRingHom
      (TauCeti.meromorphicGerms.mk φ hφ) : TauCeti.meromorphicGerms ℂ 0) :
      Germ (𝓝[≠] (0 : ℂ)) ℂ)
      = ↑(fun z => ∑ j ∈ Finset.range (P.natDegree + 1),
          (P.coeff j).finitePart z * φ z ^ j) := by
  rw [eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum]
  have : (fun z => ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).finitePart z * φ z ^ j)
      = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).finitePart * φ ^ j := by
    ext z; simp
  rw [this]
  change _ = Germ.coeRingHom (𝓝[≠] (0 : ℂ)) (∑ j ∈ Finset.range (P.natDegree + 1),
    (P.coeff j).finitePart * φ ^ j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg (a : MeromorphicFunction ℂ) :
      ((germAtZero.toRingHom a : TauCeti.meromorphicGerms ℂ 0) : Germ (𝓝[≠] (0 : ℂ)) ℂ)
        = ↑a.finitePart := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, germAtZero_apply]
    exact TauCeti.meromorphicGerms.coe_mk _ _
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hg, TauCeti.meromorphicGerms.coe_mk]
  rfl

/-- A relation over `Mer(ℂ)` for a germ at `0` can be taken monic and irreducible. -/
theorem exists_irreducible_of_eventually_sum_eq_zero {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    {P : (MeromorphicFunction ℂ)[X]} (hP : P ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ Finset.range (P.natDegree + 1),
      (P.coeff j).finitePart z * φ z ^ j = 0) :
    ∃ Q : (MeromorphicFunction ℂ)[X], Q.Monic ∧ Irreducible Q ∧
      ∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff j).finitePart z * φ z ^ j = 0 := by
  let : Algebra (MeromorphicFunction ℂ) (TauCeti.meromorphicGerms ℂ 0) :=
    germAtZero.toRingHom.toAlgebra
  set g : TauCeti.meromorphicGerms ℂ 0 := TauCeti.meromorphicGerms.mk φ hφ.meromorphicAt with hg
  have hzero (Q : (MeromorphicFunction ℂ)[X]) : Polynomial.aeval g Q = 0 ↔
      ∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff j).finitePart z * φ z ^ j = 0 := by
    rw [Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
      show algebraMap (MeromorphicFunction ℂ) (TauCeti.meromorphicGerms ℂ 0)
        = germAtZero.toRingHom from rfl,
      coe_eval₂_germAtZero hφ.meromorphicAt]
    exact Germ.coe_eq
  have halg : IsAlgebraic (MeromorphicFunction ℂ) g := ⟨P, hP, (hzero P).2 h⟩
  have hint : IsIntegral (MeromorphicFunction ℂ) g := halg.isIntegral
  exact ⟨minpoly _ g, minpoly.monic hint, minpoly.irreducible hint,
    (hzero _).1 (minpoly.aeval _ g)⟩

/-- A germ which is algebraic over `Mer(ℂ)` is a branch of a holomorphic family of separable
polynomials, off a closed countable set. -/
theorem exists_isSeparableFamily_of_relation {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    {P : (MeromorphicFunction ℂ)[X]} (hP : P ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ Finset.range (P.natDegree + 1),
      (P.coeff j).finitePart z * φ z ^ j = 0) :
    ∃ (S : Set ℂ) (F : ℂ → ℂ[X]) (d : ℕ) (a : ℕ → ℂ → ℂ), IsClosed S ∧ S.Countable ∧
      (∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S) ∧ Polynomial.IsSeparableFamily Sᶜ F d ∧
      (∀ z, (F z).Monic) ∧ (∀ z, (F z).natDegree = d) ∧ (∀ j x, _root_.MeromorphicAt (a j) x) ∧
      (∀ j, ∀ z ∉ S, ContinuousAt (a j) z) ∧ (∀ z ∉ S, ∀ j, (F z).coeff j = a j z) ∧
      ∀ᶠ z in 𝓝[≠] 0, (F z).IsRoot (φ z) := by
  classical
  obtain ⟨Q, hQm, hQi, hQ⟩ := exists_irreducible_of_eventually_sum_eq_zero hφ hP h
  obtain ⟨A, B, hAB⟩ := hQi.separable
  obtain ⟨S, hS, hSc, hSne, hpoles⟩ :=
    exists_isClosed_countable_poles (Q.coeffs ∪ A.coeffs ∪ B.coeffs)
  have hreg (p : (MeromorphicFunction ℂ)[X]) (hp : p.coeffs ⊆ Q.coeffs ∪ A.coeffs ∪ B.coeffs) :
      (p.coeffs : Set (MeromorphicFunction ℂ)) ⊆ regularOn Sᶜ :=
    fun a ha z hz hpole => hz (hpoles a (hp ha) hpole)
  set Q' := Q.toSubring _ (hreg Q (Finset.subset_union_left.trans Finset.subset_union_left))
  set A' := A.toSubring _ (hreg A (Finset.subset_union_right.trans Finset.subset_union_left))
  set B' := B.toSubring _ (hreg B Finset.subset_union_right)
  have hAB' : A' * Q' + B' * Polynomial.derivative Q' = 1 := by
    apply Polynomial.map_injective (regularOn Sᶜ).subtype Subtype.val_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      ← Polynomial.derivative_map, Polynomial.map_toSubring, Polynomial.map_toSubring,
      Polynomial.map_toSubring]
    exact hAB
  have hQ'm : Q'.Monic := (monic_toSubring _ _ _).2 hQm
  set d := Q.natDegree with hd
  set F : ℂ → ℂ[X] := fun z =>
    if hz : z ∈ Sᶜ then Q'.map (evalRegular z hz) else Polynomial.X ^ d with hF
  have hFz (z : ℂ) (hz : z ∈ Sᶜ) : F z = Q'.map (evalRegular z hz) := dite_eq_left hz
  have hdeg (z : ℂ) : (F z).natDegree = d := by
    by_cases hz : z ∈ Sᶜ
    · rw [hFz z hz, hQ'm.natDegree_map, natDegree_toSubring]
    · simp only [hF, dite_eq_right hz, Polynomial.natDegree_X_pow]
  have hcoeff (z : ℂ) (hz : z ∉ S) (j : ℕ) : (F z).coeff j = (Q.coeff j).finitePart z := by
    rw [hFz z hz, Polynomial.coeff_map]
    change ((Q'.coeff j : MeromorphicFunction ℂ)).finitePart z = _
    rw [Polynomial.coeff_toSubring]
  have han (j : ℕ) (z : ℂ) (hz : z ∉ S) : AnalyticAt ℂ (Q.coeff j).finitePart z :=
    analyticAt_finitePart_coeff (fun a ha => hpoles a (Finset.mem_union_left _
      (Finset.mem_union_left _ ha))) hz j
  refine ⟨S, F, d, fun j => (Q.coeff j).finitePart, hS, hSc, hSne, ⟨hS.isOpen_compl, fun j => ?_,
    fun z _ => hdeg z, fun z hz => ?_⟩, fun z => ?_, hdeg,
    fun j x => meromorphicAt_iff_meromorphicAt.1 ((Q.coeff j).meromorphicAt_finitePart x),
    fun j z hz => (han j z hz).continuousAt, hcoeff, ?_⟩
  · exact DifferentiableOn.congr (fun z hz => (han j z hz).differentiableAt.differentiableWithinAt)
      fun z hz => hcoeff z hz j
  · refine ⟨A'.map (evalRegular z hz), B'.map (evalRegular z hz), ?_⟩
    rw [hFz z hz, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hAB', Polynomial.map_one]
  · by_cases hz : z ∈ Sᶜ
    · rw [hFz z hz]; exact hQ'm.map _
    · simp only [hF, dite_eq_right hz]; exact Polynomial.monic_X_pow _
  · filter_upwards [hQ, hSne 0] with z hz hzS
    have : (F z).eval (φ z) = ∑ j ∈ Finset.range (d + 1), (Q.coeff j).finitePart z * φ z ^ j := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg z).le)]
      exact Finset.sum_congr rfl fun j _ => by rw [hcoeff z hzS]
    exact this.trans hz

end PowerSeries

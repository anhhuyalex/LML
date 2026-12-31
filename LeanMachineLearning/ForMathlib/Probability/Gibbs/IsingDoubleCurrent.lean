/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrent
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrentCorrelation
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# The percolation of a double random current

For the ferromagnetic Ising model on a finite graph `G`, with fields `h ≥ 0` and couplings `J ≥ 0`,
take two independent sourceless random currents, one with the fields and one without, and keep the
edges of `G` which one of them crosses. The law of this random graph is
`G.doubleCurrentPercolation h J`. A field is an extra variable of the current, so no ghost vertex
is needed. Write `⟨·⟩_h` and `⟨·⟩_0` for the two Ising measures.

## Main results

* `SimpleGraph.real_reachable_doubleCurrentPercolation`: `x` and `y` are connected with
  probability `⟨σ x σ y⟩_h ⟨σ x σ y⟩_0`.
* `SimpleGraph.integral_spin_mul_spin_sub_le_sqrt`: `⟨σ x σ y⟩_h - ⟨σ x σ y⟩_0` is at most a
  constant, depending only on the couplings along a path from `x` to `y`, times the square root of
  the probability that `x` is connected to a vertex with a nonzero field.
* `SimpleGraph.real_sup_doubleCurrentPercolation_le`: insertion tolerance: opening a set `S` of
  edges costs at most the factor `∏ e ∈ S, (1 + 2 / J e ^ 2)`.

## References

* M. Aizenman, H. Duminil-Copin, V. Sidoravicius, *Random currents and continuity of Ising model's
  spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719-742.
* A. Raoufi, *Translation-invariant Gibbs states of the Ising model: general setting*, Ann. Probab.
  48 (2020), 760-777, Section 3.

The bound on the difference of the two correlations through the second moment of the current along a
path is not taken from these sources.
-/

public section

open Finset MeasureTheory MeasureTheory.Current
open scoped Nat

namespace SimpleGraph

/-- On finitely many vertices every set of graphs is measurable. -/
instance {V : Type*} [Finite V] : DiscreteMeasurableSpace (SimpleGraph V) := by
  refine ⟨fun s ↦ ?_⟩
  have hinj : Function.Injective (Adj : SimpleGraph V → V → V → Prop) := fun _ _ h ↦
    SimpleGraph.ext h
  exact ⟨Adj '' s, .of_discrete, hinj.preimage_image s⟩

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (h : V → ℝ) (J : Sym2 V → ℝ)

attribute [local instance low] Classical.propDecidable

/-- The characters: one for each edge and one for each field. -/
local notation "χ" =>
  (Sum.elim (fun e : G.edgeSet ↦ edgeCharacter (Subtype.val e))
    (fun v : V ↦ Pi.evalMonoidHom (fun _ ↦ ℤˣ) v))

/-- The couplings of the model with the fields `f`. -/
local notation "K[" f "]" => (Sum.elim (fun e : G.edgeSet ↦ J (Subtype.val e)) (f : V → ℝ))

/-- The source of a current. -/
local notation "∂ " n:max => ∏ e, χ e ^ (n : G.edgeSet ⊕ V → ℕ) e

/-- The weight of a current in the model with the fields `f`. -/
local notation "w[" f "] " n:max =>
  ∏ e, K[f] e ^ (n : G.edgeSet ⊕ V → ℕ) e / ((n : G.edgeSet ⊕ V → ℕ) e)!

/-- The edges which the current `n` crosses. -/
local notation "𝔾 " n:max =>
  (fromEdgeSet (Subtype.val ''
    ((fun e : G.edgeSet ↦ (n : G.edgeSet ⊕ V → ℕ) (Sum.inl e)) ⁻¹' (Singleton.singleton 0)ᶜ)))

/-- A configuration which is `-1` exactly on `C`. -/
local notation "τ[" C "]" => (Set.mulIndicator (C : Set V) fun _ ↦ (-1 : ℤˣ))

/-- The sum over the pairs of currents without sources, over those satisfying `Q`, weighted by
`F`. -/
local notation "T[" Q ", " F "]" =>
  ∑' p : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ),
    ite (Q p) ((w[h] (Prod.fst p)) * (w[0] (Prod.snd p)) * F p) 0

/-- The sum over the currents without sources. -/
local notation "Z[" f "] " ψ:max =>
  ∑' n : G.edgeSet ⊕ V → ℕ, ite (Eq (∂ n) ψ) (w[f] n) 0

/-- The spin at `x`. -/
local notation "σ[" z ", " x "]" => (((z x : ℤˣ) : ℤ) : ℝ)

omit [Fintype V] [Fintype G.edgeSet] in
/-- Two vertices are adjacent in the graph of a current if the current crosses their edge. -/
private lemma currentGraph_adj (n : G.edgeSet ⊕ V → ℕ) (a b : V) :
    (𝔾 n).Adj a b ↔ ∃ he : s(a, b) ∈ G.edgeSet, n (Sum.inl ⟨s(a, b), he⟩) ≠ 0 := by
  rw [fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨e, he⟩, hn, rfl⟩, -⟩
    exact ⟨he, hn⟩
  · rintro ⟨he, hn⟩
    exact ⟨⟨⟨_, he⟩, hn, rfl⟩, G.ne_of_adj he⟩

/-- The law of the edges crossed by two independent sourceless currents of the Ising model on `G`,
one with the fields `h` and one without field. -/
noncomputable def doubleCurrentPercolation : Measure (SimpleGraph V) :=
  Measure.sum fun p : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) ↦
    ENNReal.ofReal
      (ite ((∂ p.1) = 1 ∧ (∂ p.2) = 1) ((w[h] p.1) * (w[0] p.2)) 0 /
        ((Z[h] 1) * Z[0] 1)) • Measure.dirac (𝔾 (p.1 + p.2))

variable {G h J}

/-- A current with the fields set to `0` is a current which does not use the fields. -/
private lemma weight_zero_eq (n : G.edgeSet ⊕ V → ℕ) :
    (w[0] n) = if ∀ v, n (Sum.inr v) = 0 then w[h] n else 0 := by
  split_ifs with hn
  · refine prod_congr rfl fun e _ ↦ ?_
    rcases e with e | v
    · rfl
    · simp [hn v]
  · obtain ⟨v, hv⟩ := not_forall.1 hn
    exact prod_eq_zero (mem_univ (Sum.inr v)) (by simp [hv])

omit [Fintype V] [Fintype G.edgeSet] in
private lemma nonneg_couplings (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v)
    (e : G.edgeSet ⊕ V) : 0 ≤ K[f] e := by
  rcases e with e | v
  · exact hJ _ e.property
  · exact hf v

private lemma pairWeight_nonneg (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (p : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ)) : 0 ≤ (w[h] p.1) * (w[0] p.2) :=
  mul_nonneg (current_weight_nonneg _ (nonneg_couplings hJ hh) _)
    (current_weight_nonneg _ (nonneg_couplings hJ fun _ ↦ le_rfl) _)

private lemma summable_pair (Q : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) → Prop)
    [DecidablePred Q] {F : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) → ℝ} {C : ℝ}
    (hF : ∀ p, |F p| ≤ C) :
    Summable fun p ↦ if Q p then (w[h] p.1) * (w[0] p.2) * F p else 0 := by
  have hsum := (summable_current_weight K[h]).abs.mul_of_nonneg
    (summable_current_weight K[0]).abs (fun _ ↦ abs_nonneg _) fun _ ↦ abs_nonneg _
  refine Summable.of_norm_bounded (hsum.mul_right C) fun p ↦ ?_
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hF _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hF p))

private lemma tsum_one_pos (f : V → ℝ) : 0 < Z[f] 1 := by
  classical
  exact tsum_current_one_pos χ K[f]

/-- The probability of an event is a ratio of sums over pairs of currents. -/
private lemma real_doubleCurrentPercolation (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (A : Set (SimpleGraph V)) :
    (G.doubleCurrentPercolation h J).real A =
      (T[fun p ↦ ((∂ p.1) = 1 ∧ (∂ p.2) = 1) ∧ 𝔾 (p.1 + p.2) ∈ A, fun _ ↦ (1 : ℝ)]) /
        ((Z[h] 1) * Z[0] 1) := by
  classical
  have hN := mul_pos (tsum_one_pos (G := G) (J := J) h) (tsum_one_pos (G := G) (J := J) 0)
  have hs := summable_pair (h := h) (J := J) (fun p ↦ ((∂ p.1) = 1 ∧ (∂ p.2) = 1) ∧
    𝔾 (p.1 + p.2) ∈ A) (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp
  have h0 (p : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ)) :
      0 ≤ (if ((∂ p.1) = 1 ∧ (∂ p.2) = 1) ∧ 𝔾 (p.1 + p.2) ∈ A then
        (w[h] p.1) * (w[0] p.2) * 1 else 0) / ((Z[h] 1) * Z[0] 1) := by
    refine div_nonneg ?_ hN.le
    split_ifs
    · rw [mul_one]
      exact pairWeight_nonneg hh hJ p
    · exact le_rfl
  rw [measureReal_def, doubleCurrentPercolation, Measure.sum_apply _ .of_discrete,
    ← tsum_div_const]
  refine (congrArg ENNReal.toReal ?_).trans (ENNReal.toReal_ofReal (tsum_nonneg h0))
  rw [ENNReal.ofReal_tsum_of_nonneg h0 (hs.div_const _)]
  refine tsum_congr fun p ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ .of_discrete, smul_eq_mul]
  by_cases hA : 𝔾 (p.1 + p.2) ∈ A
  · rw [Set.indicator_of_mem (by exact hA), Pi.one_apply, mul_one]
    simp only [hA, and_true, mul_one]
  · rw [Set.indicator_of_notMem (by exact hA), mul_zero]
    simp only [hA, and_false, ite_false, zero_div, ENNReal.ofReal_zero]

/-- The percolation of a double current is a probability measure. -/
theorem isProbabilityMeasure_doubleCurrentPercolation (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) :
    IsProbabilityMeasure (G.doubleCurrentPercolation h J) := by
  classical
  have hN := mul_pos (tsum_one_pos (G := G) (J := J) h) (tsum_one_pos (G := G) (J := J) 0)
  have key : (G.doubleCurrentPercolation h J).real Set.univ = 1 := by
    rw [real_doubleCurrentPercolation hh hJ, div_eq_one_iff_eq hN.ne']
    have hs (f : V → ℝ) : Summable fun n : G.edgeSet ⊕ V → ℕ ↦
        ‖if (∂ n) = 1 then w[f] n else 0‖ := by
      refine (summable_current_weight K[f]).abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ ?_
      split_ifs
      · exact le_of_eq (Real.norm_eq_abs _)
      · rw [norm_zero]
        exact abs_nonneg _
    rw [tsum_mul_tsum_of_summable_norm (hs h) (hs 0)]
    refine tsum_congr fun p ↦ ?_
    simp only [Set.mem_univ, and_true, mul_one, ite_zero_mul_ite_zero]
  have : IsFiniteMeasure (G.doubleCurrentPercolation h J) := by
    refine ⟨lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
    rw [measureReal_def, htop] at key
    simp at key
  exact ⟨by rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, key]⟩

/-- The percolation of a double current uses only edges of `G`. -/
theorem ae_le_doubleCurrentPercolation :
    ∀ᵐ H ∂G.doubleCurrentPercolation h J, H ≤ G := by
  rw [ae_iff, doubleCurrentPercolation, Measure.sum_apply _ .of_discrete, tsum_eq_zero_iff]
  intro p
  rw [smul_apply, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem,
    smul_zero]
  refine not_not.2 fun a b hab ↦ ?_
  obtain ⟨he, -⟩ := (currentGraph_adj G _ a b).1 hab
  exact he

/-- Flipping the spins of a set which no edge of the current leaves, and on which the current uses
no field, does not change the source. -/
private lemma source_apply_flip (n : G.edgeSet ⊕ V → ℕ) (C : Set V)
    (hedge : ∀ a b (he : s(a, b) ∈ G.edgeSet), n (Sum.inl ⟨s(a, b), he⟩) ≠ 0 → (a ∈ C ↔ b ∈ C))
    (hfield : ∀ v ∈ C, n (Sum.inr v) = 0) :
    (∂ n) τ[C] = 1 := by
  classical
  rw [prod_apply]
  refine prod_eq_one fun c _ ↦ ?_
  rw [pow_apply]
  by_cases hn : n c = 0
  · rw [hn, pow_zero]
  rcases c with ⟨e, he⟩ | v
  · induction e with
    | _ a b =>
      have hab := hedge a b he hn
      rw [Sum.elim_inl]
      by_cases ha : a ∈ C
      · simp [edgeCharacter, ha, hab.1 ha]
      · simp [edgeCharacter, ha, mt hab.2 ha]
  · have hv : v ∉ C := fun hv ↦ hn (hfield v hv)
    simp [hv]

omit [Fintype V] [Fintype G.edgeSet] in
/-- The product of the edge characters along a walk is the product of the two end spins. -/
private lemma prod_map_edgeCharacter {x y : V} (p : G.Walk x y) :
    (p.edges.map edgeCharacter).prod =
      Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y := by
  induction p with
  | nil => simp [character_mul_self]
  | @cons a b c hab p ih =>
    rw [Walk.edges_cons, List.map_cons, List.prod_cons, ih,
      show edgeCharacter s(a, b) = Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) a *
        Pi.evalMonoidHom (fun _ ↦ ℤˣ) b from rfl,
      mul_assoc, ← mul_assoc (Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) b), character_mul_self, one_mul]

/-- The current which crosses every edge of a path once has the two ends as sources. -/
private lemma source_indicator_path {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    (∂ (Sum.elim (fun e : G.edgeSet ↦ if (e : Sym2 V) ∈ p.edges then 1 else 0) 0)) =
      Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y := by
  classical
  rw [← prod_map_edgeCharacter p, ← List.prod_toFinset _ hp.isTrail.edges_nodup,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, pow_zero, prod_const_one, mul_one,
    pow_ite, pow_one]
  rw [← prod_filter]
  have himage : (univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ p.edges).image Subtype.val =
      p.edges.toFinset := by
    ext e
    simp only [mem_image, mem_filter_univ, List.mem_toFinset, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨p.edges_subset_edgeSet he, he⟩⟩
  rw [← himage, prod_image Subtype.val_injective.injOn]

/-- A sub-current on the edges with sources `x` and `y` exists exactly if `x` and `y` are
connected by the edges which the current crosses. -/
private lemma exists_le_source_eq_iff_reachable (N : G.edgeSet ⊕ V → ℕ) (x y : V) :
    (∃ k, k ≤ Sum.elim (fun e : G.edgeSet ↦ N (Sum.inl e)) 0 ∧ (∂ k) =
      Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y) ↔
      (𝔾 N).Reachable x y := by
  classical
  constructor
  · rintro ⟨k, hk, hsource⟩
    by_contra hxy
    have hflip := source_apply_flip k {v | (𝔾 N).Reachable x v} (fun a b he hn ↦ ?_)
      fun v _ ↦ Nat.le_zero.1 (hk (Sum.inr v))
    · rw [hsource, mul_apply, Pi.evalMonoidHom_apply, Pi.evalMonoidHom_apply,
        Set.mulIndicator_of_mem (show x ∈ {v | (𝔾 N).Reachable x v} from Reachable.refl x),
        Set.mulIndicator_of_notMem (show y ∉ {v | (𝔾 N).Reachable x v} from hxy), mul_one] at hflip
      exact absurd hflip (by decide)
    have hN : N (Sum.inl ⟨s(a, b), he⟩) ≠ 0 := fun h0 ↦
      hn (Nat.le_zero.1 ((hk _).trans_eq h0))
    have hadj : (𝔾 N).Adj a b := (currentGraph_adj G N a b).2 ⟨he, hN⟩
    exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  · intro hxy
    obtain ⟨p, hp⟩ := hxy.exists_isPath
    have hle : 𝔾 N ≤ G := fun a b hab ↦ ((currentGraph_adj G N a b).1 hab).1
    refine ⟨Sum.elim (fun e : G.edgeSet ↦
      if (e : Sym2 V) ∈ (p.mapLe hle).edges then 1 else 0) 0, ?_,
      source_indicator_path (hp.mapLe hle)⟩
    rintro (e | v)
    · simp only [Sum.elim_inl]
      split_ifs with he
      · rw [Walk.edges_mapLe_eq_edges] at he
        have h1 := p.edges_subset_edgeSet he
        rw [edgeSet_fromEdgeSet] at h1
        obtain ⟨⟨e', h2, hee'⟩, -⟩ := h1
        obtain rfl : e' = e := Subtype.ext hee'
        exact Nat.one_le_iff_ne_zero.2 h2
      · exact Nat.zero_le _
    · exact le_rfl

/-- **The switching lemma** for a current with fields and a current without field. -/
private lemma tsum_switching_fields (ψ : (V → ℤˣ) →* ℤˣ) (x y : V) :
    T[fun p ↦ (∂ p.1) = ψ ∧ (∂ p.2) =
        Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y, fun _ ↦ (1 : ℝ)] =
      T[fun p ↦ ((∂ p.1) = ψ * (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x *
          Pi.evalMonoidHom (fun _ ↦ ℤˣ) y) ∧ (∂ p.2) = 1) ∧ (𝔾 (p.1 + p.2)).Reachable x y,
        fun _ ↦ (1 : ℝ)] := by
  classical
  set A : Finset (G.edgeSet ⊕ V) := univ.filter fun e ↦ e.isLeft with hA
  have hmem (n : G.edgeSet ⊕ V → ℕ) : (∀ e ∉ A, n e = 0) ↔ ∀ v, n (Sum.inr v) = 0 := by
    simp [hA, Sum.forall]
  have key := tsum_switching_subset χ K[h] A ψ
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y) (F := fun _ ↦ 1)
    (C := 1) fun _ ↦ by simp
  refine Eq.trans ?_ (key.trans ?_)
  · refine tsum_congr fun p ↦ ?_
    rw [weight_zero_eq (h := h)]
    by_cases hv : ∀ v, p.2 (Sum.inr v) = 0
    · simp only [ite_eq_left hv]
      exact if_congr (and_congr_right' (and_iff_left ((hmem _).2 hv)).symm) rfl rfl
    · simp only [ite_eq_right hv, (hmem _).not.2 hv, and_false, ite_false, mul_zero, zero_mul,
        ite_self]
  · refine tsum_congr fun p ↦ ?_
    have hiff : (∃ k ∈ Iic fun e ↦ if e ∈ A then (p.1 + p.2) e else 0,
        (∂ k) = Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y) ↔
        (𝔾 (p.1 + p.2)).Reachable x y := by
      rw [← exists_le_source_eq_iff_reachable]
      have hfun : (fun e ↦ if e ∈ A then (p.1 + p.2) e else 0) =
          Sum.elim (fun e : G.edgeSet ↦ (p.1 + p.2) (Sum.inl e)) 0 := by
        funext e
        rcases e with e | v <;> simp [hA]
      simp only [mem_Iic, hfun]
    rw [weight_zero_eq (h := h)]
    by_cases hv : ∀ v, p.2 (Sum.inr v) = 0
    swap
    · simp only [ite_eq_right hv, (hmem _).not.2 hv, and_false, ite_false, mul_zero, zero_mul,
        ite_self]
    by_cases hr : (𝔾 (p.1 + p.2)).Reachable x y
    · simp only [ite_eq_left hv, hiff, hr, and_true, ite_true, mul_one]
      exact if_congr (and_congr_right' (and_iff_left ((hmem _).2 hv))) rfl rfl
    · simp only [ite_eq_left hv, hiff, hr, and_false, ite_false, mul_zero, ite_self]

/-- A correlation as a ratio of sums over currents. -/
private lemma integral_spin_mul_spin_eq_div (f : V → ℝ) (x y : V) :
    ∫ z, σ[z, x] * σ[z, y] ∂Measure.count.tilted (G.isingEnergy f J) =
      (Z[f] (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y)) / Z[f] 1 := by
  classical
  have henergy : G.isingEnergy f J =
      fun z ↦ ∑ c, K[f] c * ((χ c z : ℤ) : ℝ) := funext fun z ↦ by
    rw [isingEnergy_apply, Fintype.sum_sum_type, add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)]
    exact Fintype.sum_congr _ _ fun e ↦ by
      rw [Sum.elim_inl, Sum.elim_inl, intCast_edgeCharacter]
  rw [henergy, ← integral_tilted_count_character χ K[f]]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp

/-- A product of sums over currents with given sources is a sum over pairs. -/
private lemma tsum_mul_tsum_eq_pair (ψ ρ : (V → ℤˣ) →* ℤˣ) :
    (Z[h] ψ) * (Z[0] ρ) =
      T[fun p ↦ (∂ p.1) = ψ ∧ (∂ p.2) = ρ, fun _ ↦ (1 : ℝ)] := by
  classical
  have hs (f : V → ℝ) (ρ' : (V → ℤˣ) →* ℤˣ) : Summable fun n : G.edgeSet ⊕ V → ℕ ↦
      ‖if (∂ n) = ρ' then w[f] n else 0‖ := by
    refine (summable_current_weight K[f]).abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    split_ifs
    · exact le_of_eq (Real.norm_eq_abs _)
    · rw [norm_zero]
      exact abs_nonneg _
  rw [tsum_mul_tsum_of_summable_norm (hs h ψ) (hs 0 ρ)]
  refine tsum_congr fun p ↦ ?_
  simp only [mul_one, ite_zero_mul_ite_zero]

/-- **Connections in a double current** (the switching lemma): `x` and `y` are connected with
probability `⟨σ x σ y⟩_h ⟨σ x σ y⟩_0`. -/
theorem real_reachable_doubleCurrentPercolation (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (x y : V) :
    (G.doubleCurrentPercolation h J).real {H | H.Reachable x y} =
      (∫ z, σ[z, x] * σ[z, y] ∂Measure.count.tilted (G.isingEnergy h J)) *
        ∫ z, σ[z, x] * σ[z, y] ∂Measure.count.tilted (G.isingEnergy 0 J) := by
  classical
  rw [real_doubleCurrentPercolation hh hJ, integral_spin_mul_spin_eq_div,
    integral_spin_mul_spin_eq_div, div_mul_div_comm,
    tsum_mul_tsum_eq_pair (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y)
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y),
    tsum_switching_fields, character_mul_self]
  rfl

/-- The difference of the two correlations is carried by the pairs of currents in which `x` is
connected to a field but not to `y`, so by any event containing the connections to a field. -/
private lemma integral_spin_mul_spin_sub_le_div (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (x y : V) (A : Set (SimpleGraph V))
    (hA : ∀ H : SimpleGraph V, ∀ v, h v ≠ 0 → H.Reachable x v → H ∈ A) :
    (∫ z, σ[z, x] * σ[z, y] ∂Measure.count.tilted (G.isingEnergy h J)) -
        ∫ z, σ[z, x] * σ[z, y] ∂Measure.count.tilted (G.isingEnergy 0 J) ≤
      (T[fun p ↦ ((∂ p.1) = Pi.evalMonoidHom (fun _ ↦ ℤˣ) x *
          Pi.evalMonoidHom (fun _ ↦ ℤˣ) y ∧ (∂ p.2) = 1) ∧ 𝔾 (p.1 + p.2) ∈ A,
          fun _ ↦ (1 : ℝ)]) /
        ((Z[h] 1) * Z[0] 1) := by
  classical
  have h1 := tsum_one_pos (G := G) (J := J) h
  have h0 := tsum_one_pos (G := G) (J := J) 0
  set ψ : (V → ℤˣ) →* ℤˣ :=
    Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y with hψ
  rw [integral_spin_mul_spin_eq_div, integral_spin_mul_spin_eq_div, ← hψ,
    ← mul_div_mul_right _ (Z[h] 1) h0.ne', ← mul_div_mul_left (Z[0] ψ) _ h1.ne', ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos h1 h0).le
  rw [tsum_mul_tsum_eq_pair, tsum_mul_tsum_eq_pair, tsum_switching_fields 1 x y, ← hψ, one_mul,
    sub_le_iff_le_add, ← Summable.tsum_add (summable_pair _ (C := 1) fun _ ↦ by simp)
      (summable_pair _ (C := 1) fun _ ↦ by simp)]
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_pair _ (C := 1) fun _ ↦ by simp)
    ((summable_pair _ (C := 1) fun _ ↦ by simp).add (summable_pair _ (C := 1) fun _ ↦ by simp))
  have hW := pairWeight_nonneg hh hJ p
  by_cases hsrc : (∂ p.1) = ψ ∧ (∂ p.2) = 1
  swap
  · simp only [hsrc, false_and, ite_false, add_zero, le_refl]
  by_cases hxy : (𝔾 (p.1 + p.2)).Reachable x y
  · simp only [hsrc, hxy, and_self, true_and, ite_true, mul_one]
    split_ifs <;> linarith
  by_cases hfield : 𝔾 (p.1 + p.2) ∈ A
  · simp only [hsrc, hxy, hfield, and_self, ite_true, and_false, ite_false, add_zero,
      le_refl]
  have hzero : (w[h] p.1) = 0 := by
    by_contra hw
    have hflip := source_apply_flip p.1 {v | (𝔾 (p.1 + p.2)).Reachable x v}
      (fun a b he hn ↦ ?_) fun v hv ↦ ?_
    · rw [hsrc.1, hψ, mul_apply, Pi.evalMonoidHom_apply, Pi.evalMonoidHom_apply,
        Set.mulIndicator_of_mem (show x ∈ {v | (𝔾 (p.1 + p.2)).Reachable x v} from
          Reachable.refl x),
        Set.mulIndicator_of_notMem (show y ∉ {v | (𝔾 (p.1 + p.2)).Reachable x v} from hxy),
        mul_one] at hflip
      exact absurd hflip (by decide)
    · have hadj : (𝔾 (p.1 + p.2)).Adj a b :=
        (currentGraph_adj G _ a b).2 ⟨he, fun h' ↦ hn (Nat.add_eq_zero_iff.1 h').1⟩
      exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    · by_contra hn
      refine hw (prod_eq_zero (mem_univ (Sum.inr v)) ?_)
      have hv0 : h v = 0 := not_not.1 fun h' ↦ hfield (hA _ v h' hv)
      rw [Sum.elim_inr, hv0, zero_pow hn, zero_div]
  simp [hzero]

/-- Currents with a source are lighter than currents without source. -/
private lemma tsum_current_le (ψ : (V → ℤˣ) →* ℤˣ) : (Z[h] ψ) ≤ Z[h] 1 := by
  classical
  have hs (ρ' : (V → ℤˣ) →* ℤˣ) : Summable fun n : G.edgeSet ⊕ V → ℕ ↦
      if (∂ n) = ρ' then w[h] n else 0 := by
    refine (summable_current_weight K[h]).abs.of_norm_bounded fun n ↦ ?_
    split_ifs
    · exact le_of_eq (Real.norm_eq_abs _)
    · rw [norm_zero]
      exact abs_nonneg _
  have h1 := tsum_one_pos (G := G) (J := J) h
  have key := integral_tilted_count_character χ K[h] ψ
  have : IsProbabilityMeasure (Measure.count.tilted fun z ↦
      ∑ c, K[h] c * ((χ c z : ℤ) : ℝ)) := isProbabilityMeasure_tilted .of_finite
  refine (div_le_one h1).1 (key ▸ (le_abs_self _).trans ?_)
  exact abs_integral_units_cast_le _ _

/-- The orders of the factorial moments which make up the square of the current along `γ`: `2` on
`S`, `1` on the rest of `γ`. -/
private noncomputable def momentOrder {E : Type*} (γ S : Finset E) : E ⊕ V → ℕ :=
  Sum.elim (fun e ↦ if e ∈ S then 2 else if e ∈ γ then 1 else 0) 0

/-- The squared product of the current along `γ` as a sum of falling factorials. -/
private lemma sq_prod_div_eq (γ : Finset G.edgeSet) (n : G.edgeSet ⊕ V → ℕ) :
    (∏ e ∈ γ, (n (Sum.inl e) : ℝ) / J e) ^ 2 =
      (∑ S ∈ γ.powerset, ∏ e, ((n e).descFactorial (momentOrder γ S e) : ℝ)) /
        ∏ e ∈ γ, J e ^ 2 := by
  rw [← prod_pow]
  simp only [div_pow]
  rw [prod_div_distrib]
  congr 1
  have h2 (m : ℕ) : (m : ℝ) ^ 2 = (m.descFactorial 2 : ℝ) + (m.descFactorial 1 : ℝ) := by
    rw [Nat.cast_descFactorial_two, Nat.descFactorial_one]
    ring
  simp only [h2]
  rw [prod_add]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [mem_powerset] at hS
  rw [Fintype.prod_sum_type]
  simp only [momentOrder, Sum.elim_inr, Pi.zero_apply, Nat.descFactorial_zero, Nat.cast_one,
    prod_const_one, mul_one, Sum.elim_inl]
  rw [← prod_subset (subset_univ γ) fun e _ he ↦ by
      rw [ite_eq_right (fun h' ↦ he (hS h')), ite_eq_right he, Nat.descFactorial_zero,
        Nat.cast_one],
    ← prod_sdiff hS, mul_comm (∏ e ∈ γ \ S, _)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun e he ↦ by rw [ite_eq_left he])
    (prod_congr rfl fun e he ↦ ?_)
  rw [mem_sdiff] at he
  rw [ite_eq_right he.2, ite_eq_left he.1]

/-- The factorial moments of order at most `2` of a current are finite. -/
private lemma summable_descFactorial (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (k : G.edgeSet ⊕ V → ℕ) (hk : ∀ e, k e ≤ 2) :
    Summable fun n : G.edgeSet ⊕ V → ℕ ↦
      if (∂ n) = 1 then (w[h] n) * ∏ e, ((n e).descFactorial (k e) : ℝ) else 0 := by
  refine (summable_current_weight fun e ↦ 4 * K[h] e).abs.of_norm_bounded fun n ↦ ?_
  have h0 : 0 ≤ (w[h] n) := current_weight_nonneg _ (nonneg_couplings hJ hh) _
  have hle : ∏ e, ((n e).descFactorial (k e) : ℝ) ≤ ∏ e, (4 : ℝ) ^ n e := by
    refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun e _ ↦ ?_
    have h3 : (n e).descFactorial (k e) ≤ 4 ^ n e := by
      refine (Nat.descFactorial_le_pow _ _).trans ?_
      refine (Nat.pow_le_pow_left (Nat.le_succ _) _).trans ?_
      refine (Nat.pow_le_pow_right (Nat.succ_pos _) (hk e)).trans ?_
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self 2
    exact_mod_cast h3
  have hweight : (∏ e, (4 * K[h] e) ^ n e / ((n e)! : ℝ)) = (w[h] n) * ∏ e, (4 : ℝ) ^ n e := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ by rw [mul_pow]; ring
  rw [hweight]
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0,
      abs_of_nonneg (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
      abs_of_nonneg (prod_nonneg fun _ _ ↦ by positivity)]
    exact mul_le_mul_of_nonneg_left hle h0
  · rw [norm_zero]
    exact abs_nonneg _

/-- One term of the second moment of the current along `γ`. -/
private lemma tsum_descFactorial_le (γ : Finset G.edgeSet) (hγ : ∀ e ∈ γ, 0 < J e)
    (S : Finset G.edgeSet) (hS : S ∈ γ.powerset) :
    ∑' n : G.edgeSet ⊕ V → ℕ, (if (∂ n) = 1 then
        (w[h] n) * ∏ e, ((n e).descFactorial (momentOrder γ S e) : ℝ) else 0) ≤
      (∏ e ∈ γ \ S, (J e)⁻¹) * (∏ e ∈ γ, J e ^ 2) * Z[h] 1 := by
  have hD0 : 0 < ∏ e ∈ γ, J e ^ 2 := prod_pos fun e he ↦ pow_pos (hγ e he) 2
  rw [mem_powerset] at hS
  rw [tsum_current_mul_descFactorial χ K[h] 1 ((momentOrder γ S)), one_mul]
  have hpow : (∏ e, K[h] e ^ momentOrder γ S e) = (∏ e ∈ γ \ S, (J e)⁻¹) * ∏ e ∈ γ, J e ^ 2 := by
    rw [Fintype.prod_sum_type, ← prod_sdiff (f := fun e : G.edgeSet ↦ J e ^ 2) hS,
      ← mul_assoc, ← prod_mul_distrib]
    simp only [momentOrder, Sum.elim_inr, Pi.zero_apply, pow_zero, prod_const_one, mul_one,
      Sum.elim_inl]
    rw [← prod_subset (subset_univ γ) fun e _ he ↦ by
        rw [ite_eq_right (fun h' ↦ he (hS h')), ite_eq_right he, pow_zero],
      ← prod_sdiff hS]
    refine congrArg₂ (· * ·) (prod_congr rfl fun e he ↦ ?_)
      (prod_congr rfl fun e he ↦ by rw [ite_eq_left he])
    rw [mem_sdiff] at he
    rw [ite_eq_right he.2, ite_eq_left he.1, pow_one, sq, inv_mul_cancel_left₀ (hγ e he.1).ne']
  rw [hpow]
  exact mul_le_mul_of_nonneg_left (tsum_current_le _) (mul_nonneg
    (prod_nonneg fun e he ↦ inv_nonneg.2 (hγ e (mem_sdiff.1 he).1).le) hD0.le)

/-- The second moment of the current along a set of edges is bounded. -/
private lemma tsum_current_sq_le (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (γ : Finset G.edgeSet) (hγ : ∀ e ∈ γ, 0 < J e) :
    Summable (fun n : G.edgeSet ⊕ V → ℕ ↦ if (∂ n) = 1 then
        (w[h] n) * (∏ e ∈ γ, (n (Sum.inl e) : ℝ) / J e) ^ 2 else 0) ∧
      ∑' n : G.edgeSet ⊕ V → ℕ, (if (∂ n) = 1 then
          (w[h] n) * (∏ e ∈ γ, (n (Sum.inl e) : ℝ) / J e) ^ 2 else 0) ≤
        (∏ e ∈ γ, (1 + (J e)⁻¹)) * Z[h] 1 := by
  classical
  have hD0 : 0 < ∏ e ∈ γ, J e ^ 2 := prod_pos fun e he ↦ pow_pos (hγ e he) 2
  have hsum (n : G.edgeSet ⊕ V → ℕ) : (if (∂ n) = 1 then
        (w[h] n) * (∏ e ∈ γ, (n (Sum.inl e) : ℝ) / J e) ^ 2 else 0) =
      (∑ S ∈ γ.powerset, if (∂ n) = 1 then
        (w[h] n) * ∏ e, ((n e).descFactorial (momentOrder γ S e) : ℝ) else 0) /
        ∏ e ∈ γ, J e ^ 2 := by
    split_ifs
    · rw [sq_prod_div_eq, mul_div_assoc', mul_sum]
    · simp
  have hsummable (S : Finset G.edgeSet) :=
    summable_descFactorial (J := J) hh hJ (momentOrder γ S) fun e ↦ by
    rcases e with e | v
    · simp only [momentOrder, Sum.elim_inl]
      split_ifs <;> omega
    · simp [momentOrder]
  refine ⟨((summable_sum fun S _ ↦ hsummable S).div_const _).congr fun n ↦ (hsum n).symm, ?_⟩
  rw [tsum_congr hsum, tsum_div_const, Summable.tsum_finsetSum fun S _ ↦ hsummable S,
    div_le_iff₀ hD0]
  refine (sum_le_sum (tsum_descFactorial_le γ hγ)).trans_eq ?_
  rw [← sum_mul, ← sum_mul, prod_add]
  simp only [prod_const_one, one_mul]
  ring

/-- Adding one to a current along a set of edges, in terms of its weight. -/
private lemma weight_add_indicator {s : List (Sym2 V)} (hs : ∀ e ∈ s, 0 < J e)
    (n : G.edgeSet ⊕ V → ℕ) :
    (w[h] (n + Sum.elim (fun e : G.edgeSet ↦ if (e : Sym2 V) ∈ s then 1 else 0) 0)) *
        ∏ e ∈ univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ s),
          ((n + Sum.elim (fun e : G.edgeSet ↦ if (e : Sym2 V) ∈ s then 1 else 0) 0 :
            G.edgeSet ⊕ V → ℕ) (Sum.inl e) : ℝ) / J e = w[h] n := by
  set u : G.edgeSet ⊕ V → ℕ :=
    Sum.elim (fun e : G.edgeSet ↦ if (e : Sym2 V) ∈ s then 1 else 0) 0 with hu
  set γ : Finset G.edgeSet := univ.filter fun e ↦ (e : Sym2 V) ∈ s with hγ
  have hweight := current_weight_mul_descFactorial K[h] n u
  have hdesc : (∏ e, ((((n + u) e).descFactorial (u e) : ℕ) : ℝ)) =
      ∏ e ∈ γ, ((n + u) (Sum.inl e) : ℝ) := by
    rw [Fintype.prod_sum_type, hγ, prod_filter]
    simp only [hu, Sum.elim_inr, Pi.zero_apply, Nat.descFactorial_zero, Nat.cast_one,
      prod_const_one, mul_one]
    refine prod_congr rfl fun e _ ↦ ?_
    simp only [Pi.add_apply, Sum.elim_inl]
    split_ifs <;> simp
  have hcoup : (∏ e, K[h] e ^ u e) = ∏ e ∈ γ, J e := by
    rw [Fintype.prod_sum_type, hγ, prod_filter]
    simp only [hu, Sum.elim_inr, Pi.zero_apply, pow_zero, prod_const_one, mul_one, Sum.elim_inl,
      pow_ite, pow_one]
  rw [hdesc, hcoup] at hweight
  have hJ0 : ∏ e ∈ γ, J e ≠ 0 := prod_ne_zero_iff.2 fun e he ↦ (hs _ (mem_filter.1 he).2).ne'
  have hdiv : ∏ e ∈ γ, ((n + u) (Sum.inl e) : ℝ) / J e =
      (∏ e ∈ γ, ((n + u) (Sum.inl e) : ℝ)) / ∏ e ∈ γ, J e := prod_div_distrib ..
  rw [hdiv, mul_div_assoc', hweight, mul_div_cancel_left₀ _ hJ0]

/-- Removing the sources of the first current: add one along a path. -/
private lemma tsum_source_path_le (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hpJ : ∀ e ∈ p.edges, 0 < J e)
    (A : Set (SimpleGraph V)) (hA : IsUpperSet A)
    (hs : Summable fun q : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) ↦
      open Classical in if ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A then
        (w[h] q.1) * (w[0] q.2) *
          ∏ e ∈ univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ p.edges),
            (q.1 (Sum.inl e) : ℝ) / J e else 0) :
    (T[fun q ↦ ((∂ q.1) = Pi.evalMonoidHom (fun _ ↦ ℤˣ) x *
        Pi.evalMonoidHom (fun _ ↦ ℤˣ) y ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A, fun _ ↦ (1 : ℝ)]) ≤
      T[fun q ↦ ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A,
        fun q ↦ ∏ e ∈ univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ p.edges),
          (q.1 (Sum.inl e) : ℝ) / J e] := by
  classical
  set u : G.edgeSet ⊕ V → ℕ :=
    Sum.elim (fun e : G.edgeSet ↦ if (e : Sym2 V) ∈ p.edges then 1 else 0) 0 with hu
  set shift : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) →
      (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) := fun q ↦ (q.1 + u, q.2) with hshift
  have hinj : Function.Injective shift := fun a b hab ↦
    Prod.ext (add_right_cancel (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
  have hsu : (∂ u) = Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y :=
    source_indicator_path hp
  refine Summable.tsum_le_tsum_of_inj shift hinj (fun q _ ↦ ?_) (fun q ↦ ?_)
    (summable_pair _ (C := 1) fun _ ↦ by simp) hs
  · split_ifs
    · refine mul_nonneg (pairWeight_nonneg hh hJ q) (prod_nonneg fun e _ ↦ ?_)
      exact div_nonneg (Nat.cast_nonneg _) (hJ _ e.property)
    · exact le_rfl
  by_cases hq : ((∂ q.1) = Pi.evalMonoidHom (fun _ ↦ ℤˣ) x *
      Pi.evalMonoidHom (fun _ ↦ ℤˣ) y ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A
  swap
  · rw [ite_eq_right hq]
    split_ifs
    · refine mul_nonneg (pairWeight_nonneg hh hJ _) (prod_nonneg fun e _ ↦ ?_)
      exact div_nonneg (Nat.cast_nonneg _) (hJ _ e.property)
    · exact le_rfl
  have hsource : (∂ (q.1 + u)) = 1 := by
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]
    rw [hq.1.1, hsu, character_mul_self]
  have hmono : 𝔾 (q.1 + q.2) ≤ 𝔾 (q.1 + u + q.2) := by
    refine fromEdgeSet_mono (Set.image_mono fun e hn h0 ↦ hn ?_)
    simp only [Set.mem_singleton_iff, Pi.add_apply] at h0 ⊢
    omega
  rw [ite_eq_left hq, ite_eq_left (show ((∂ (shift q).1) = 1 ∧ (∂ (shift q).2) = 1) ∧
    𝔾 ((shift q).1 + (shift q).2) ∈ A from ⟨⟨hsource, hq.1.2⟩, hA hmono hq.2⟩)]
  refine le_of_eq ?_
  change (w[h] q.1) * (w[0] q.2) * 1 = (w[h] (q.1 + u)) * (w[0] q.2) *
    ∏ e ∈ univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ p.edges),
      ((q.1 + u) (Sum.inl e) : ℝ) / J e
  rw [mul_one, mul_right_comm, weight_add_indicator hpJ q.1]

/-- **The Cauchy–Schwarz inequality** for a sum with weights `W`, restricted to an event. -/
private lemma summable_and_tsum_indicator_mul_le_sqrt {ι : Type*} {W X : ι → ℝ} {Q R : ι → Prop}
    [DecidablePred Q] [DecidablePred R] (hW : ∀ i, 0 ≤ W i) (hX : ∀ i, 0 ≤ X i)
    (hQR : ∀ i, Q i → R i) (hQ : Summable fun i ↦ if Q i then W i else 0)
    (hR : Summable fun i ↦ if R i then W i * X i ^ 2 else 0) :
    (Summable fun i ↦ if Q i then W i * X i else 0) ∧
      ∑' i, (if Q i then W i * X i else 0) ≤
        √(∑' i, if R i then W i * X i ^ 2 else 0) * √(∑' i, if Q i then W i else 0) := by
  set f : ι → ℝ := fun i ↦ if Q i then √(W i) else 0 with hf
  set g : ι → ℝ := fun i ↦ if R i then √(W i) * X i else 0 with hg
  have hf0 (i) : 0 ≤ f i := by
    simp only [hf]
    split_ifs
    exacts [Real.sqrt_nonneg _, le_rfl]
  have hg0 (i) : 0 ≤ g i := by
    simp only [hg]
    split_ifs
    exacts [mul_nonneg (Real.sqrt_nonneg _) (hX _), le_rfl]
  have hf2 (i) : f i ^ (2 : ℝ) = if Q i then W i else 0 := by
    rw [Real.rpow_two]
    simp only [hf]
    split_ifs
    exacts [Real.sq_sqrt (hW i), zero_pow two_ne_zero]
  have hg2 (i) : g i ^ (2 : ℝ) = if R i then W i * X i ^ 2 else 0 := by
    rw [Real.rpow_two]
    simp only [hg]
    split_ifs
    exacts [by rw [mul_pow, Real.sq_sqrt (hW i)], zero_pow two_ne_zero]
  have hfg (i) : f i * g i = if Q i then W i * X i else 0 := by
    by_cases hq : Q i
    · simp only [hf, hg, ite_eq_left hq, ite_eq_left (hQR i hq)]
      rw [← mul_assoc, Real.mul_self_sqrt (hW i)]
    · simp [hf, hq]
  obtain ⟨hsum, hholder⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hf0 hg0 (hQ.congr fun i ↦ (hf2 i).symm)
    (hR.congr fun i ↦ (hg2 i).symm)
  refine ⟨hsum.congr hfg, ?_⟩
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, tsum_congr hfg, tsum_congr hf2,
    tsum_congr hg2, mul_comm] at hholder
  exact hholder

/-- The second moment of a double current along a set of edges. -/
private lemma summable_and_tsum_pair_sq_le (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (γ : Finset G.edgeSet) (hγ : ∀ e ∈ γ, 0 < J e) :
    Summable (fun q : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) ↦
        if (∂ q.1) = 1 ∧ (∂ q.2) = 1 then
          (w[h] q.1) * (w[0] q.2) * (∏ e ∈ γ, (q.1 (Sum.inl e) : ℝ) / J e) ^ 2 else 0) ∧
      ∑' q : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ), (if (∂ q.1) = 1 ∧ (∂ q.2) = 1 then
          (w[h] q.1) * (w[0] q.2) * (∏ e ∈ γ, (q.1 (Sum.inl e) : ℝ) / J e) ^ 2 else 0) ≤
        (∏ e ∈ γ, (1 + (J e)⁻¹)) * ((Z[h] 1) * Z[0] 1) := by
  obtain ⟨hsq, hsqle⟩ := tsum_current_sq_le hh hJ γ hγ
  set X : (G.edgeSet ⊕ V → ℕ) → ℝ := fun n ↦ ∏ e ∈ γ, (n (Sum.inl e) : ℝ) / J e
  have hs0 : Summable fun n : G.edgeSet ⊕ V → ℕ ↦ if (∂ n) = 1 then w[0] n else 0 := by
    refine (summable_current_weight K[0]).abs.of_norm_bounded fun n ↦ ?_
    split_ifs
    · exact le_of_eq (Real.norm_eq_abs _)
    · rw [norm_zero]
      exact abs_nonneg _
  have hterm (q : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ)) :
      (if (∂ q.1) = 1 then (w[h] q.1) * X q.1 ^ 2 else 0) * (if (∂ q.2) = 1 then w[0] q.2 else 0) =
        if (∂ q.1) = 1 ∧ (∂ q.2) = 1 then (w[h] q.1) * (w[0] q.2) * X q.1 ^ 2 else 0 := by
    rw [ite_zero_mul_ite_zero]
    split_ifs <;> ring
  have hsn : Summable fun n : G.edgeSet ⊕ V → ℕ ↦
      ‖if (∂ n) = 1 then (w[h] n) * X n ^ 2 else 0‖ := hsq.norm
  refine ⟨(summable_mul_of_summable_norm hsn hs0.norm).congr hterm, ?_⟩
  rw [← tsum_congr hterm, ← tsum_mul_tsum_of_summable_norm hsn hs0.norm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsqle (tsum_one_pos (G := G) (J := J) 0).le

/-- The weight of the pairs with sources `x`, `y` and none, in an increasing event. -/
private lemma tsum_source_le_sqrt (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hpJ : ∀ e ∈ p.edges, 0 < J e)
    (A : Set (SimpleGraph V)) (hA : IsUpperSet A) :
    (T[fun q ↦ ((∂ q.1) = Pi.evalMonoidHom (fun _ ↦ ℤˣ) x *
        Pi.evalMonoidHom (fun _ ↦ ℤˣ) y ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A, fun _ ↦ (1 : ℝ)]) ≤
      √((∏ e ∈ univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ p.edges), (1 + (J e)⁻¹)) *
          ((Z[h] 1) * Z[0] 1)) *
        √(T[fun q ↦ ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A, fun _ ↦ (1 : ℝ)]) := by
  set γ : Finset G.edgeSet := univ.filter fun e ↦ (e : Sym2 V) ∈ p.edges with hγ
  have hγJ : ∀ e ∈ γ, 0 < J e := fun e he ↦ hpJ _ (mem_filter.1 he).2
  obtain ⟨hsum, hle⟩ := summable_and_tsum_pair_sq_le hh hJ γ hγJ
  have hX0 (n : G.edgeSet ⊕ V → ℕ) : 0 ≤ ∏ e ∈ γ, (n (Sum.inl e) : ℝ) / J e :=
    prod_nonneg fun e _ ↦ div_nonneg (Nat.cast_nonneg _) (hJ _ e.property)
  obtain ⟨hfgsum, hholder⟩ := summable_and_tsum_indicator_mul_le_sqrt
    (W := fun q : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) ↦ (w[h] q.1) * (w[0] q.2))
    (X := fun q ↦ ∏ e ∈ γ, (q.1 (Sum.inl e) : ℝ) / J e)
    (Q := fun q ↦ ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A)
    (R := fun q ↦ (∂ q.1) = 1 ∧ (∂ q.2) = 1) (fun q ↦ pairWeight_nonneg hh hJ q)
    (fun q ↦ hX0 _) (fun q hq ↦ hq.1)
    ((summable_pair (h := h) (J := J) (fun q ↦ ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A)
      (F := fun _ ↦ 1) (C := 1) fun _ ↦ by simp).congr fun q ↦ by simp only [mul_one]) hsum
  refine (tsum_source_path_le hh hJ hp hpJ A hA hfgsum).trans (hholder.trans ?_)
  refine mul_le_mul (Real.sqrt_le_sqrt hle) (le_of_eq (congrArg _ (tsum_congr fun q ↦ ?_)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp only [mul_one]

/-- **The difference of the correlations with and without fields** (after Aizenman,
Duminil-Copin and Sidoravicius): for a path `p` from `x` to `y`,
`⟨σ x σ y⟩_h - ⟨σ x σ y⟩_0` is at most `√(∏ e ∈ p, (1 + 1 / J e))` times the square root of the
probability that the double current connects `x` to a vertex with a nonzero field. -/
theorem integral_spin_mul_spin_sub_le_sqrt (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hpJ : ∀ e ∈ p.edges, 0 < J e) :
    (∫ z, σ[z, x] * σ[z, y] ∂Measure.count.tilted (G.isingEnergy h J)) -
        ∫ z, σ[z, x] * σ[z, y] ∂Measure.count.tilted (G.isingEnergy 0 J) ≤
      √(∏ e ∈ univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ p.edges), (1 + (J e)⁻¹)) *
        √((G.doubleCurrentPercolation h J).real {H | ∃ v, h v ≠ 0 ∧ H.Reachable x v}) := by
  obtain ⟨A, hAdef⟩ : ∃ A : Set (SimpleGraph V), A = {H | ∃ v, h v ≠ 0 ∧ H.Reachable x v} :=
    ⟨_, rfl⟩
  have hA : IsUpperSet A := by
    rw [hAdef]
    exact fun H H' hH ⟨v, hv, hr⟩ ↦ ⟨v, hv, hr.mono hH⟩
  rw [← hAdef]
  have hN := mul_pos (tsum_one_pos (G := G) (J := J) h) (tsum_one_pos (G := G) (J := J) 0)
  refine (integral_spin_mul_spin_sub_le_div hh hJ x y A fun H v hv hr ↦
    hAdef ▸ ⟨v, hv, hr⟩).trans ?_
  have hPreal := real_doubleCurrentPercolation (G := G) (h := h) (J := J) hh hJ A
  rw [hPreal, Real.sqrt_div' _ hN.le, ← mul_div_assoc, div_le_div_iff₀ hN (Real.sqrt_pos.2 hN)]
  have key := tsum_source_le_sqrt hh hJ hp hpJ A hA
  have hC : 0 ≤ ∏ e ∈ univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ p.edges), (1 + (J e)⁻¹) :=
    prod_nonneg fun e _ ↦ add_nonneg zero_le_one (inv_nonneg.2 (hJ _ e.property))
  rw [Real.sqrt_mul hC] at key
  refine (mul_le_mul_of_nonneg_right key (Real.sqrt_nonneg _)).trans_eq ?_
  conv_rhs => rw [← Real.mul_self_sqrt hN.le]
  ring

/-- A current which is `0` or `2` on every edge has no source. -/
private lemma source_two_on (R : Finset G.edgeSet) :
    (∂ (Sum.elim (fun e : G.edgeSet ↦ if e ∈ R then 2 else 0) 0)) = 1 := by
  refine prod_eq_one fun e _ ↦ ?_
  rcases e with e | v
  · simp only [Sum.elim_inl]
    split_ifs
    · rw [sq, character_mul_self]
    · rw [pow_zero]
  · exact pow_zero _

omit [Fintype V] [Fintype G.edgeSet] in
/-- Adding `2` on the edges of `S` which neither current crosses opens exactly `S`. -/
private lemma currentGraph_add_two {S R : Finset G.edgeSet} (hR : R ⊆ S)
    (n m : G.edgeSet ⊕ V → ℕ) (hfil : S.filter (fun e ↦ (n + m) (Sum.inl e) = 0) = R) :
    𝔾 (n + (m + Sum.elim (fun e : G.edgeSet ↦ if e ∈ R then 2 else 0) 0)) =
      𝔾 (n + m) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) := by
  rw [← fromEdgeSet_union, ← Set.image_union]
  refine congrArg (fun t ↦ fromEdgeSet (Subtype.val '' t)) (Set.ext fun e ↦ ?_)
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, mem_coe,
    Pi.add_apply, Sum.elim_inl]
  have hfilter (he : e ∈ S) (h0 : n (Sum.inl e) + m (Sum.inl e) = 0) : e ∈ R :=
    hfil ▸ mem_filter.2 ⟨he, h0⟩
  have hzero (he : e ∈ R) : n (Sum.inl e) + m (Sum.inl e) = 0 := by
    rw [← hfil] at he
    exact (mem_filter.1 he).2
  by_cases hmem : e ∈ R
  · simp only [ite_eq_left hmem, hR hmem, or_true, iff_true]
    omega
  · simp only [ite_eq_right hmem, add_zero]
    exact ⟨.inl, fun h' ↦ h'.elim id fun he h0 ↦ hmem (hfilter he h0)⟩

/-- The price of adding `2` to a current without field on edges which it does not cross. -/
private lemma weight_eq_mul_add_two {R : Finset G.edgeSet} (hR : ∀ e ∈ R, J e ≠ 0)
    (m : G.edgeSet ⊕ V → ℕ) (hm : ∀ e ∈ R, m (Sum.inl e) = 0) :
    (w[0] m) = (∏ e ∈ R, 2 / J e ^ 2) *
      w[0] (m + Sum.elim (fun e : G.edgeSet ↦ if e ∈ R then 2 else 0) 0) := by
  set u : G.edgeSet ⊕ V → ℕ := Sum.elim (fun e : G.edgeSet ↦ if e ∈ R then 2 else 0) 0 with hu
  have hfac (e : G.edgeSet ⊕ V) : K[0] e ^ m e / ((m e)! : ℝ) =
      (Sum.elim (fun e : G.edgeSet ↦ if e ∈ R then 2 / J e ^ 2 else 1) 1 e) *
        (K[0] e ^ (m + u) e / (((m + u) e)! : ℝ)) := by
    rcases e with e | v
    · by_cases he : e ∈ R
      · have h0 := hm e he
        have hJ0 : J e ≠ 0 := hR e he
        simp [hu, he, h0]
        field_simp
      · simp [hu, he]
    · simp [hu]
  rw [prod_congr rfl fun e _ ↦ hfac e, prod_mul_distrib]
  refine congrArg (· * _) ?_
  rw [Fintype.prod_sum_type]
  simp [prod_ite_mem]

/-- Adding `2` to the second current on edges which neither current crosses. -/
private lemma tsum_open_le (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (S : Finset G.edgeSet) (hS : ∀ e ∈ S, 0 < J e) (R : Finset G.edgeSet) (hR : R ⊆ S)
    (A : Set (SimpleGraph V)) :
    T[fun q ↦ (((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧
        𝔾 (q.1 + q.2) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) ∈ A) ∧
        S.filter (fun e ↦ (q.1 + q.2) (Sum.inl e) = 0) = R, fun _ ↦ (1 : ℝ)] ≤
      (∏ e ∈ R, 2 / J e ^ 2) *
        T[fun q ↦ ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧ 𝔾 (q.1 + q.2) ∈ A, fun _ ↦ (1 : ℝ)] := by
  classical
  set u : G.edgeSet ⊕ V → ℕ := Sum.elim (fun e : G.edgeSet ↦ if e ∈ R then 2 else 0) 0 with hu
  set c : ℝ := ∏ e ∈ R, 2 / J e ^ 2 with hc
  have hc0 : 0 ≤ c := prod_nonneg fun e _ ↦ div_nonneg zero_le_two (sq_nonneg _)
  set add : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) →
      (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ) := fun q ↦ (q.1, q.2 + u) with hadd
  have hinj : Function.Injective add := fun a b hab ↦
    Prod.ext (congrArg Prod.fst hab :) (add_right_cancel (congrArg Prod.snd hab))
  have hsu : (∂ u) = 1 := source_two_on R
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum_of_inj add hinj (fun q _ ↦ ?_) (fun q ↦ ?_)
    (summable_pair _ (C := 1) fun _ ↦ by simp)
    ((summable_pair _ (C := 1) fun _ ↦ by simp).mul_left c)
  · refine mul_nonneg hc0 ?_
    split_ifs
    · rw [mul_one]
      exact pairWeight_nonneg hh hJ q
    · exact le_rfl
  by_cases hq : (((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧
      𝔾 (q.1 + q.2) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) ∈ A) ∧
      S.filter (fun e ↦ (q.1 + q.2) (Sum.inl e) = 0) = R
  swap
  · rw [ite_eq_right hq]
    refine mul_nonneg hc0 ?_
    split_ifs
    · rw [mul_one]
      exact pairWeight_nonneg hh hJ _
    · exact le_rfl
  obtain ⟨⟨⟨h1, h2⟩, hA⟩, hfil⟩ := hq
  have hzero : ∀ e ∈ R, (q.1 + q.2) (Sum.inl e) = 0 := fun e he ↦ by
    rw [← hfil] at he
    exact (mem_filter.1 he).2
  have hsource : (∂ (q.2 + u)) = 1 := by
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]
    rw [h2, hsu, mul_one]
  have hgraph : 𝔾 (q.1 + (q.2 + u)) =
      𝔾 (q.1 + q.2) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) :=
    currentGraph_add_two hR q.1 q.2 hfil
  have hweight : (w[0] q.2) = c * w[0] (q.2 + u) :=
    weight_eq_mul_add_two (fun e he ↦ (hS e (hR he)).ne') q.2 fun e he ↦
      (Nat.add_eq_zero_iff.1 (hzero e he)).2
  rw [ite_eq_left (show ((((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧
      𝔾 (q.1 + q.2) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) ∈ A) ∧
      S.filter (fun e ↦ (q.1 + q.2) (Sum.inl e) = 0) = R) from ⟨⟨⟨h1, h2⟩, hA⟩, hfil⟩),
    ite_eq_left (show ((∂ (add q).1) = 1 ∧ (∂ (add q).2) = 1) ∧ 𝔾 ((add q).1 + (add q).2) ∈ A from
      ⟨⟨h1, hsource⟩, by rw [hgraph]; exact hA⟩)]
  refine le_of_eq ?_
  beta_reduce
  rw [hweight]
  ring

/-- **Insertion tolerance** of the percolation of a double current: opening the edges of `S` maps
an event to one which is at most `∏ e ∈ S, (1 + 2 / J e ^ 2)` times as likely. -/
theorem real_sup_doubleCurrentPercolation_le (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (S : Finset G.edgeSet) (hS : ∀ e ∈ S, 0 < J e) (A : Set (SimpleGraph V)) :
    (G.doubleCurrentPercolation h J).real
        {H | H ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) ∈ A} ≤
      (∏ e ∈ S, (1 + 2 / J e ^ 2)) * (G.doubleCurrentPercolation h J).real A := by
  classical
  have hN := mul_pos (tsum_one_pos (G := G) (J := J) h) (tsum_one_pos (G := G) (J := J) 0)
  rw [real_doubleCurrentPercolation hh hJ, real_doubleCurrentPercolation hh hJ, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hN.le
  simp only [Set.mem_ofPred_eq]
  have hsplit (q : (G.edgeSet ⊕ V → ℕ) × (G.edgeSet ⊕ V → ℕ)) :
      (if ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧
          𝔾 (q.1 + q.2) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) ∈ A then
        (w[h] q.1) * (w[0] q.2) * 1 else 0) =
      ∑ R ∈ S.powerset, if (((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧
          𝔾 (q.1 + q.2) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) ∈ A) ∧
          S.filter (fun e ↦ (q.1 + q.2) (Sum.inl e) = 0) = R then
        (w[h] q.1) * (w[0] q.2) * 1 else 0 := by
    by_cases hb : ((∂ q.1) = 1 ∧ (∂ q.2) = 1) ∧
        𝔾 (q.1 + q.2) ⊔ fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) ∈ A
    · simp only [hb, and_self, true_and, ite_true]
      rw [sum_ite_eq, ite_eq_left (mem_powerset.2 (filter_subset _ _))]
    · simp only [hb, false_and, ite_false, sum_const_zero]
  rw [tsum_congr hsplit, Summable.tsum_finsetSum fun R _ ↦
    summable_pair _ (C := 1) fun _ ↦ by simp, prod_one_add, sum_mul]
  exact sum_le_sum fun R hR ↦ tsum_open_le hh hJ S hS R (mem_powerset.1 hR) A

end SimpleGraph

/-
Independent restatement of Theorems 1.1, 1.2, 1.3 and (1.6) of Marinari, Mourrat and Parisi
(arXiv:2612.39737v1). The graphs, the energy and both free energies are written here from
Mathlib only and then proved equal to those of the formalization.
This file is not part of LeanMachineLearning. It runs inside the unzipped `EA` project of
https://doi.org/10.5281/zenodo.25575328, after `lake exe cache get` and `lake build`:
    lake env lean /path/to/this/file
-/
import EA

open MeasureTheory ProbabilityTheory Filter Topology

namespace Audit

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The paper's objects, written from Mathlib only -/

def sp (σ : V → Bool) (i : V) : ℝ := if σ i then 1 else -1

def pairSpin (σ : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => sp σ i * sp σ j, fun _ _ => mul_comm _ _⟩

/-- β H_G(σ), with H_G of (1.1). -/
noncomputable def energy (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (β : ℝ)
    (g : G.edgeSet → ℝ) (σ : V → Bool) : ℝ :=
  β * ((Real.sqrt z)⁻¹ * ∑ e : G.edgeSet, g e * pairSpin σ e.val)

/-- (1.2). -/
noncomputable def F (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (β : ℝ) : ℝ :=
  -(1 / (Fintype.card V : ℝ)) * ∫ g, Real.log (∑ σ : V → Bool, Real.exp (energy G z β g σ))
    ∂Measure.pi (fun _ : G.edgeSet => gaussianReal 0 1)

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- (1.3) with the sum over pairs i < j. -/
noncomputable def SK (n : ℕ) (β : ℝ) : ℝ :=
  -(1 / (n : ℝ)) * ∫ g, Real.log (∑ σ : Fin n → Bool,
      Real.exp (β * ((Real.sqrt n)⁻¹ * ∑ p : Pair n, g p * (sp σ p.1.1 * sp σ p.1.2))))
    ∂Measure.pi (fun _ : Pair n => gaussianReal 0 1)

theorem F_eq (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (β : ℝ) :
    EA.free G z β = F G z β := by
  have h : ∀ g : G.edgeSet → ℝ, EA.logZ (β • EA.hamiltonian G z g)
      = Real.log (∑ σ : V → Bool, Real.exp (energy G z β g σ)) := by
    intro g
    unfold EA.logZ
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, EA.hamiltonian, energy, div_eq_inv_mul]
    rfl
  simp only [EA.free, EA.freeWith, F, h, EA.N]
  ring

def pairEquivFun (n : ℕ) (p : Pair n) : (⊤ : SimpleGraph (Fin n)).edgeSet :=
  ⟨s(p.1.1, p.1.2), ne_of_lt p.2⟩

theorem pairEquivFun_bij (n : ℕ) : Function.Bijective (pairEquivFun n) := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ he
    have := Sym2.eq_iff.mp (congrArg Subtype.val he)
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h (lt_asymm h')
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := he
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨⟨(a, b), h⟩, rfl⟩
      · exact ⟨⟨(b, a), h⟩, Subtype.ext Sym2.eq_swap⟩

theorem SK_eq (n : ℕ) (β : ℝ) : EA.SK n β = SK n β := by
  let e := Equiv.ofBijective _ (pairEquivFun_bij n)
  have hm := measurePreserving_piCongrLeft
    (fun _ : (⊤ : SimpleGraph (Fin n)).edgeSet => gaussianReal 0 1) e
  show EA.free (⊤ : SimpleGraph (Fin n)) (Fintype.card (Fin n)) β = _
  rw [F_eq, Fintype.card_fin]
  unfold F SK
  rw [Fintype.card_fin, ← hm.integral_comp']
  refine congrArg (fun t : ℝ => -(1 / (n : ℝ)) * t) ?_
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  refine congrArg Real.log (Finset.sum_congr rfl fun σ _ => ?_)
  unfold energy
  congr 3
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-! ## Sanity: the expectations are genuine integrals -/

theorem integrable_logZ (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (β : ℝ) :
    Integrable (fun g => Real.log (∑ σ : V → Bool, Real.exp (energy G z β g σ)))
      (Measure.pi (fun _ : G.edgeSet => gaussianReal 0 1)) := by
  have hi : ∀ σ : V → Bool, Integrable (fun g => energy G z β g σ)
      (Measure.pi (fun _ : G.edgeSet => gaussianReal 0 1)) := by
    intro σ
    refine ((integrable_finset_sum _ fun e _ => ?_).const_mul _).const_mul _
    have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    exact ((measurePreserving_eval (fun _ : G.edgeSet => gaussianReal 0 1)
      e).integrable_comp_of_integrable h1).mul_const _
  refine Integrable.mono' (g := fun g => Real.log (Fintype.card (V → Bool))
      + ∑ σ, |energy G z β g σ|) ((integrable_const _).add
      (integrable_finset_sum _ fun σ _ => (hi σ).abs)) ?_ (ae_of_all _ fun g => ?_)
  · refine (Real.measurable_log.comp ?_).aestronglyMeasurable
    unfold energy
    fun_prop
  · have hle : ∀ σ, |energy G z β g σ| ≤ ∑ τ, |energy G z β g τ| := fun σ =>
      Finset.single_le_sum (f := fun τ => |energy G z β g τ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ σ)
    let σ0 : V → Bool := fun _ => true
    have hpos : 0 < ∑ σ : V → Bool, Real.exp (energy G z β g σ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨σ0, Finset.mem_univ _⟩
    have hcard : (0 : ℝ) < Fintype.card (V → Bool) := by
      exact_mod_cast Fintype.card_pos
    have hlog : 0 ≤ Real.log (Fintype.card (V → Bool)) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h1 : energy G z β g σ0 ≤ Real.log (∑ σ, Real.exp (energy G z β g σ)) := by
        rw [Real.le_log_iff_exp_le hpos]
        exact Finset.single_le_sum (f := fun σ => Real.exp (energy G z β g σ))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ0)
      have := neg_le_of_abs_le (hle σ0)
      linarith
    · rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log hcard]
      calc ∑ σ, Real.exp (energy G z β g σ)
          ≤ ∑ _σ : V → Bool, Real.exp (∑ τ, |energy G z β g τ|) :=
            Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr ((le_abs_self _).trans (hle σ))
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem F_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) :
    F G z 0 = -Real.log 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [F, energy, Real.log_pow]

/-! ## The three theorems, restated -/

theorem thm_1_2 (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ)
    (htrans : ∀ i j : V, ∃ π : G ≃g G, π i = j) (hreg : ∀ i, G.degree i = z)
    (hz : 1 ≤ z) [Nonempty V] (β : ℝ) :
    |F G z β - SK (Fintype.card V) β| ≤ (3/2 + 4*β^2) * (z:ℝ)^(-(1/5:ℝ)) := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have ht : MulAction.IsPretransitive (G ≃g G) V := ⟨fun a b => htrans a b⟩
  have h := EA.Paper.theorem_1_2 ht i (by rw [hreg i]; exact hz) β
  rw [EA.Ising.graphFree_eq, F_eq, SK_eq, hreg i] at h
  exact h

def box (G : SimpleGraph V) (D : ℕ) : SimpleGraph (Fin D → V) :=
  SimpleGraph.fromRel fun x y => ∃ i, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

theorem box_eq (G : SimpleGraph V) (D : ℕ) : box G D = EA.power G D := by
  ext x y
  constructor
  · rintro ⟨_, h | ⟨i, h, hu⟩⟩
    · exact h
    · exact ⟨i, h.symm, fun j hj => (hu j hj).symm⟩
  · intro h
    exact ⟨h.ne, Or.inl h⟩

open Classical in
theorem thm_1_3 (G : SimpleGraph V) [DecidableRel G.Adj] (z D : ℕ)
    (htrans : ∀ i j : V, ∃ π : G ≃g G, π i = j) (hreg : ∀ i, G.degree i = z)
    (hz : 1 ≤ z) (hD : 3 ≤ D) [Nonempty V] (β : ℝ) :
    |F (box G D) (D*z) β - SK (Fintype.card V ^ D) β| ≤
      (3/2 + 6*β^2) * Real.sqrt (Real.log D / D) := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have ht : MulAction.IsPretransitive (G ≃g G) V := ⟨fun a b => htrans a b⟩
  have h := EA.Paper.theorem_1_3 ht i (by rw [hreg i]; exact hz) hD β
  rw [EA.Ising.graphFree_eq, F_eq, SK_eq, hreg i] at h
  convert h using 4
  exact box_eq G D

def myTorus (D L : ℕ) [NeZero L] : SimpleGraph (Fin D → ZMod L) :=
  SimpleGraph.fromRel fun x y => ∃ i, x i - y i = 1 ∧ ∀ j, j ≠ i → x j = y j

open Classical in
theorem thm_1_1 (D L : ℕ) [NeZero L] (hD : 3 ≤ D) (hL : 3 ≤ L) (β : ℝ) :
    |F (myTorus D L) (2*D) β - SK (L^D) β| ≤
      (3/2 + 6*β^2) * Real.sqrt (Real.log D / D) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hg : myTorus D (n+1) = EA.torus D (n+1) := by
    refine SimpleGraph.ext (funext fun x => funext fun y => propext ?_)
    rw [EA.torus_adj hL]
    constructor
    · rintro ⟨_, ⟨i, h, hu⟩ | ⟨i, h, hu⟩⟩
      · exact ⟨i, Or.inl h, hu⟩
      · exact ⟨i, Or.inr h, fun j hj => (hu j hj).symm⟩
    · rintro ⟨i, h, hu⟩
      refine ⟨fun hxy => ?_, ?_⟩
      · subst hxy
        have h1 : (1 : Fin (n+1)) = 0 := by
          rcases h with h | h <;> simpa using h.symm
        have := congrArg Fin.val h1
        rw [Fin.val_one'', Nat.mod_eq_of_lt (by omega)] at this
        simp at this
      · rcases h with h | h
        · exact Or.inl ⟨i, h, hu⟩
        · exact Or.inr ⟨i, h, fun j hj => (hu j hj).symm⟩
  have h := (EA.Paper.theorem_1_1 hD β).1 (n+1) hL
  rw [EA.Ising.graphFree_eq, F_eq, SK_eq] at h
  convert h using 4

open Classical in
/-- (1.4) and (1.6): the SK limit exists and the limsup bound holds. -/
theorem thm_1_6 (D : ℕ) (hD : 3 ≤ D) (β : ℝ) :
    ∃ f, Tendsto (fun N => SK N β) atTop (𝓝 f) ∧
      ∀ ε > 0, ∀ᶠ L in atTop, ∀ _ : NeZero L,
        |F (myTorus D L) (2*D) β - f| ≤
          (3/2 + 6*β^2) * Real.sqrt (Real.log D / D) + ε := by
  refine ⟨EA.SKLimit β, ?_, fun ε hε => ?_⟩
  · simpa only [SK_eq] using EA.SK_tendsto β
  · have hs : Tendsto (fun L : ℕ => SK (L^D) β) atTop (𝓝 (EA.SKLimit β)) := by
      have := (EA.SK_tendsto β).comp (tendsto_pow_atTop (α := ℕ) (by omega : D ≠ 0))
      simpa only [Function.comp_def, SK_eq] using this
    filter_upwards [Metric.tendsto_nhds.mp hs ε hε, eventually_ge_atTop 3] with L h1 h3 _
    have h2 := thm_1_1 D L hD h3 β
    rw [Real.dist_eq] at h1
    have h4 := abs_sub_le (F (myTorus D L) (2*D) β) (SK (L^D) β) (EA.SKLimit β)
    linarith

end Audit

#print axioms Audit.thm_1_1
#print axioms Audit.thm_1_2
#print axioms Audit.thm_1_3
#print axioms Audit.thm_1_6
#print axioms Audit.integrable_logZ
#print axioms Audit.F_zero

/- Every theorem of EA.Paper, with its axioms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (n, c) =>
    if (`EA.Paper).isPrefixOf n && !n.isInternal && c matches .thmInfo _ then some n else none
  let mut all : NameSet := {}
  for n in names do
    let ax ← liftCoreM (collectAxioms n)
    for a in ax do all := all.insert a
  logInfo m!"{names.length} theorems in EA.Paper: {names}\naxioms: {all.toList}"

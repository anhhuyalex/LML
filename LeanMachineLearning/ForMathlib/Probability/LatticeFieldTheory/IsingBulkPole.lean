/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.FieldTheory.RatFuncBaseChange
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingBulkCoefficients
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantEmbedding
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantGrid
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingTransverseResidue

/-!
# The poles of the bulk coefficients of the three-dimensional Ising model

On `ℤ ^ 3` give the bonds of direction `i` the variable `X i`, with direction `0` the transfer
direction. Give the two transverse directions the variables `g 0` and `g 1`, which may be
equal. In the transverse degree `w (g 0) ^ (2 n + 2) * w (g 1) ^ (2 n)`, `n ≥ 1`, the bulk
coefficients of `log Z`, as a series in the longitudinal variable `p`, form a rational function of
`p` with a pole at `exp (π i / (n + 1))`.

## Main results

* `Ising.exists_pole_of_far_faces`: the pole of an alternating sum over regions of a bond graph.
* `Ising.exists_coeff_logOf_box_regular`: the coefficients of one box below the first resonance.
* `Ising.exists_bulk_coeff_pole`, `Ising.exists_bulk_coeff_rational_with_pole`: the bulk
  coefficients form such a rational function.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Proposition A.1. The source counts translation
  classes of configurations; here a single caterpillar at the far corner of the box suffices, since
  all terms have the same sign.
-/

public section

open Finset Matrix MvPowerSeries
open scoped Matrix.TreeSum LaurentSeries RatFunc

namespace Ising

-- the sites of the cross section of sides `m`
local macro "V[" m:term "]" : term =>
  `((Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (Nat.cast ($m i)) : Finset (Fin 2 → ℤ)))

-- the bonds of the cross section of sides `m`
local macro "E[" m:term "]" : term =>
  `((Finset.filter (fun e : (Fin 2 → ℤ) × Fin 2 ↦
      Prod.fst e + Pi.single (Prod.snd e) (1 : ℤ) ∈ V[$m])
    (Finset.product V[$m] Finset.univ) : Finset ((Fin 2 → ℤ) × Fin 2)))

-- the source of a bond of the cross section of sides `m`
local macro "𝔞[" m:term "]" : term =>
  `(fun e : E[$m] ↦ (⟨Prod.fst (Subtype.val e),
    (Finset.mem_product.1 (Finset.mem_filter.1 (Subtype.prop e)).1).1⟩ : V[$m]))

-- the target of a bond of the cross section of sides `m`
local macro "𝔟[" m:term "]" : term =>
  `(fun e : E[$m] ↦ (⟨Prod.fst (Subtype.val e) + Pi.single (Prod.snd (Subtype.val e)) (1 : ℤ),
    (Finset.mem_filter.1 (Subtype.prop e)).2⟩ : V[$m]))

-- the transfer matrix of the cross section of sides `m`, the transverse variables given by `g`
local macro "𝕋[" g:term ", " m:term "]" : term =>
  `(Matrix.of fun s s' : V[$m] → ZMod 2 ↦
    (MvPowerSeries.X 0 : MvPowerSeries (Fin (_ + 1)) ℂ) ^ hammingNorm s *
    ∑ A : Finset E[$m] with ∑ e ∈ A, (fun x : V[$m] ↦ (Pi.single (Prod.fst (Subtype.val e)) 1 +
        Pi.single (Prod.fst (Subtype.val e) + Pi.single (Prod.snd (Subtype.val e)) (1 : ℤ)) 1 :
          (Fin 2 → ℤ) → ZMod 2) (Subtype.val x)) = s' - s,
      ∏ e ∈ A, MvPowerSeries.X (Fin.succ ($g (Prod.snd (Subtype.val e)))))

-- the primitive root of unity `exp (π i / (n + 1))`
local macro "ζ[" n:term "]" : term =>
  `(Complex.exp (Real.pi * Complex.I / (($n + 1 : ℕ) : ℂ)))

/-- `exp (π i / (n + 1))` is a primitive root of unity of order `2 * (n + 1)`. -/
theorem isPrimitiveRoot_exp_pi_div (n : ℕ) :
    IsPrimitiveRoot (Complex.exp (Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))) (2 * (n + 1)) := by
  have h := Complex.isPrimitiveRoot_exp (2 * (n + 1)) (by omega)
  convert h using 2
  push_cast
  have : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  field_simp

/-- The residue of a region off some faces is the sum over the configurations of the large one
which vanish on these faces. -/
private lemma residue_eq {r : ℕ} {T : Finset (Fin 2)} {V E V' E' : Type*} [Fintype V]
    [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (a b : E → V) (a' b' : E' → V') (dir : E → Fin r) (dir' : E' → Fin r) (ιV : V' ↪ V)
    (ιE : E' ↪ E) (ha' : ∀ e, a (ιE e) = ιV (a' e)) (hb' : ∀ e, b (ιE e) = ιV (b' e))
    (hdir : ∀ e, dir (ιE e) = dir' e)
    (hfull : ∀ e, a e ∈ Set.range ιV → b e ∈ Set.range ιV → e ∈ Set.range ιE)
    (Φ : Fin 2 → Finset V) (hrange : ∀ v, v ∈ Set.range ιV ↔ ∀ i ∈ T, v ∉ Φ i) (k : ℕ) (ζ : ℂ) :
    MvPolynomial.aeval (fun e ↦ (MvPolynomial.X (dir' e) : MvPolynomial (Fin r) ℂ))
        (∑ t : V' → ZMod 2 with hammingNorm t = k, 𝒫[a', b', ζ, t] ^ 2) =
      MvPolynomial.aeval (fun e ↦ (MvPolynomial.X (dir e) : MvPolynomial (Fin r) ℂ))
        (∑ u : V → ZMod 2 with hammingNorm u = k ∧ ∀ i ∈ T, ∀ v ∈ Φ i, u v = 0,
          𝒫[a, b, ζ, u] ^ 2) := by
  classical
  have h := Matrix.aeval_sum_sq_trees_of_embedding a b a' b' ιV ιE ha' hb' hfull ζ dir k
  simp only [hdir] at h
  refine h.symm.trans (congrArg _ (sum_congr (filter_congr fun u _ ↦ and_congr_right fun _ ↦ ?_)
    fun _ _ ↦ rfl))
  simp only [hrange]
  refine ⟨fun h i hi v hv ↦ h v fun hmv ↦ hmv i hi hv, fun h v hv ↦ ?_⟩
  by_contra hu
  exact hv fun i hi hvi ↦ hu (h i hi v hvi)

/-- **The pole of an alternating sum over regions**: let no site be on more than four bonds, let
the bonds carry transverse variables `dir`, let a caterpillar meet the two faces `Φ i`, and let the
region `V' T`, `T ⊆ {0, 1}`, with its bonds, be the part off the faces `Φ i`, `i ∈ T`. Then the
alternating sum over `T` of the coefficients of `log (μ T)` in the square of the caterpillar's
monomial, for the vacuum eigenvalues `μ T` of these regions, is the expansion of a rational function
of the longitudinal variable with a pole at `exp (π i / (n + 1))`. -/
theorem exists_pole_of_far_faces {n r : ℕ} (hn : 1 ≤ n) {V E : Type*} [Finite V] [Finite E]
    (a b : E → V) (dir : E → Fin r) (hdeg : ∀ v, {e | a e = v ∨ b e = v}.ncard ≤ 4)
    (s : Fin (n + 2) → V) (t : Fin n → V) (hinj : Function.Injective (Sum.elim s t))
    (h : Fin (n + 1) → E) (w : Fin n → E)
    (hh : ∀ i, s(a (h i), b (h i)) = s(s i.castSucc, s i.succ))
    (hw : ∀ i, s(a (w i), b (w i)) = s(s i.castSucc.succ, t i)) (Φ : Fin 2 → Finset V)
    (hΦ : ∀ i, ∃ x, Sum.elim s t x ∈ Φ i) {V' E' : Finset (Fin 2) → Type*}
    [∀ T, Fintype (V' T)] [∀ T, DecidableEq (V' T)] [∀ T, Fintype (E' T)] (a' b' : ∀ T, E' T → V' T)
    (dir' : ∀ T, E' T → Fin r)
    (ιV : ∀ T, V' T ↪ V) (ιE : ∀ T, E' T ↪ E) (ha' : ∀ T e, a (ιE T e) = ιV T (a' T e))
    (hb' : ∀ T e, b (ιE T e) = ιV T (b' T e)) (hdir : ∀ T e, dir (ιE T e) = dir' T e)
    (hfull : ∀ T e, a e ∈ Set.range (ιV T) → b e ∈ Set.range (ιV T) → e ∈ Set.range (ιE T))
    (hrange : ∀ T v, v ∈ Set.range (ιV T) ↔ ∀ i ∈ T, v ∉ Φ i)
    {D : Fin r →₀ ℕ}
    (hD : D = ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1) +
      ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1))
    {μ : Finset (Fin 2) → MvPowerSeries (Fin (r + 1)) ℂ}
    (hμ : ∀ T, ∃ v : (V' T → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ, v 0 = 1 ∧
      (Matrix.of fun s s' : V' T → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
        ∑ A : Finset (E' T) with
            ∑ e ∈ A, (Pi.single (a' T e) 1 + Pi.single (b' T e) 1 : V' T → ZMod 2) = s' - s,
          ∏ e ∈ A, MvPowerSeries.X (dir' T e).succ).mulVec v = μ T • v) :
    ∃ f : TauCeti.RationalSpecialization.regularSubring ζ[n],
      (((f : RatFunc ℂ) / (1 - RatFunc.X ^ (2 * (n + 1))) : RatFunc ℂ) : ℂ⸨X⸩) =
        (PowerSeries.mk fun N ↦ ∑ T : Finset (Fin 2), (-1) ^ #T *
          MvPowerSeries.coeff (Finsupp.cons N D) (logOf (μ T)) : PowerSeries ℂ) ∧
      TauCeti.RationalSpecialization.regularEval ζ[n] f ≠ 0 := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype V
  have hDdeg : D.degree = 2 * (2 * n + 1) := by
    simp only [hD, map_add, map_sum, Finsupp.degree_single, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hζ : IsPrimitiveRoot ζ[n] (2 * n + 1 + 1) := isPrimitiveRoot_exp_pi_div n
  have hf (T : Finset (Fin 2)) := by
    have hv := hμ T
    exact exists_coeff_logOf_eigenvalue_first_residue (m := 2 * n + 1) (by omega) (a' T) (b' T)
      (dir' T) hζ hv.choose_spec.1 hv.choose_spec.2 hDdeg
  choose f hf hfR using hf
  refine ⟨∑ T : Finset (Fin 2), (-1) ^ #T * f T, ?_, ?_⟩
  · have h := RatFunc.coe_sum_neg_one_pow_mul (univ : Finset (Finset (Fin 2))) card
      (fun T ↦ (f T : RatFunc ℂ) / (1 - RatFunc.X ^ (2 * (n + 1))))
      (fun T N ↦ MvPowerSeries.coeff (Finsupp.cons N D) (logOf (μ T))) fun T _ ↦ hf T
    simpa only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      NegMemClass.coe_neg, OneMemClass.coe_one, div_eq_mul_inv, sum_mul, mul_assoc] using h
  have key := Matrix.sum_neg_one_pow_coeff_aeval_sum_sq_trees_ne_zero a b dir
    (fun v ↦ by simpa [← Set.ncard_coe_finset] using hdeg v) hn s t hinj h w hh hw Φ hΦ
  rw [← hD] at key
  rw [map_sum]
  simp only [map_mul, map_pow, map_neg, map_one, hfR]
  refine fun h0 ↦ key (Eq.trans (sum_congr rfl fun T _ ↦ congrArg _ ?_) h0)
  have hres := residue_eq a b (a' T) (b' T) dir (dir' T) (ιV T) (ιE T) (ha' T) (hb' T) (hdir T)
    (hfull T) Φ (hrange T) (2 * (n + 1)) ζ[n]
  convert congrArg (fun p : MvPolynomial (Fin r) ℂ ↦ p.coeff D) hres.symm using 8

/-- A site of a box with one layer removed from some of its far sides. -/
private lemma forall_lt_sub_iff (m : Fin 2 → ℕ) (hm : ∀ i, 1 ≤ m i) (T : Finset (Fin 2))
    (x : Fin 2 → ℤ) :
    (∀ i, 0 ≤ x i ∧ x i < ((m i - if i ∈ T then 1 else 0 : ℕ) : ℤ)) ↔
      (∀ i, 0 ≤ x i ∧ x i < (m i : ℤ)) ∧ ∀ i ∈ T, x i ≠ (m i : ℤ) - 1 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun h i ↦ ?_⟩
  · have := h i
    have := hm i
    split_ifs at * <;> omega
  · have := h i
    have := hm i
    rw [ite_eq_left hi] at *
    omega
  · have := h.1 i
    have := hm i
    split_ifs with hi
    · have := h.2 i hi
      omega
    · omega

/-- The pole for a box and its three smaller boxes, with abstract sites and bonds. -/
private lemma exists_pole_of_regions {r : ℕ} (g : Fin 2 → Fin r)
    (μ : Finset (Fin 2) → MvPowerSeries (Fin (r + 1)) ℂ) {n : ℕ}
    (hn : 1 ≤ n) (m : Fin 2 → ℕ) (hm0 : 2 * n + 2 < m 0) (hm1 : 2 * n < m 1) {V E : Type*}
    [Finite V] [Finite E] (pos : V → Fin 2 → ℤ) (hpos : Function.Injective pos)
    (hbox : ∀ x, (∃ v, pos v = x) ↔ ∀ i, 0 ≤ x i ∧ x i < (m i : ℤ)) (a b : E → V)
    (dir : E → Fin 2) (hb : ∀ e, pos (b e) = pos (a e) + Pi.single (dir e) 1)
    (hinje : Function.Injective fun e ↦ (a e, dir e))
    (hbonds : ∀ (u v : V) (d : Fin 2), pos v = pos u + Pi.single d 1 →
      ∃ e, a e = u ∧ b e = v ∧ dir e = d)
    {V' E' : Finset (Fin 2) → Type*} [∀ T, Fintype (V' T)] [∀ T, DecidableEq (V' T)]
    [∀ T, Fintype (E' T)] (pos' : ∀ T, V' T → Fin 2 → ℤ)
    (hpos' : ∀ T, Function.Injective (pos' T))
    (hbox' : ∀ T x, (∃ v, pos' T v = x) ↔
      ∀ i, 0 ≤ x i ∧ x i < ((m i - if i ∈ T then 1 else 0 : ℕ) : ℤ))
    (a' b' : ∀ T, E' T → V' T) (dir' : ∀ T, E' T → Fin 2)
    (hb' : ∀ T e, pos' T (b' T e) = pos' T (a' T e) + Pi.single (dir' T e) 1)
    (hinje' : ∀ T, Function.Injective fun e ↦ (a' T e, dir' T e))
    (hbonds' : ∀ T (u v : V' T) (d : Fin 2), pos' T v = pos' T u + Pi.single d 1 →
      ∃ e, a' T e = u ∧ b' T e = v ∧ dir' T e = d)
    (hμ : ∀ T, ∃ v : (V' T → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ, v 0 = 1 ∧
      (Matrix.of fun s s' : V' T → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
        ∑ A : Finset (E' T) with
            ∑ e ∈ A, (Pi.single (a' T e) 1 + Pi.single (b' T e) 1 : V' T → ZMod 2) = s' - s,
          ∏ e ∈ A, MvPowerSeries.X (g (dir' T e)).succ).mulVec v = μ T • v) :
    ∃ f : TauCeti.RationalSpecialization.regularSubring ζ[n],
      (((f : RatFunc ℂ) / (1 - RatFunc.X ^ (2 * (n + 1))) : RatFunc ℂ) : ℂ⸨X⸩) =
        (PowerSeries.mk fun N ↦ ∑ T : Finset (Fin 2), (-1) ^ #T *
          MvPowerSeries.coeff (Finsupp.cons N
              (Finsupp.single (g 0) (2 * n + 2) + Finsupp.single (g 1) (2 * n)))
            (logOf (μ T)) : PowerSeries ℂ) ∧
      TauCeti.RationalSpecialization.regularEval ζ[n] f ≠ 0 := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype V
  have hm : ∀ i, 1 ≤ m i := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hsub (T : Finset (Fin 2)) (u : V' T) :=
    (forall_lt_sub_iff m hm T _).1 ((hbox' T _).1 ⟨u, rfl⟩)
  choose ιV ιE hιV hιa hιb hιd hfull using fun T ↦ Matrix.exists_embeddings_of_positions
    (δ := fun d : Fin 2 ↦ (Pi.single d 1 : Fin 2 → ℤ)) (hpos' T) hb hinje hbonds (hb' T)
    (hinje' T) (hbonds' T) fun u ↦ (hbox _).2 (hsub T u).1
  have hrange (T) (v : V) : v ∈ Set.range (ιV T) ↔ ∀ i ∈ T, pos v i ≠ (m i : ℤ) - 1 := by
    refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ hιV T u ▸ (hsub T u).2, fun h ↦ ?_⟩
    obtain ⟨u, hu⟩ := (hbox' T (pos v)).2
      ((forall_lt_sub_iff m hm T _).2 ⟨(hbox _).1 ⟨v, rfl⟩, h⟩)
    exact ⟨u, hpos (by rw [hιV, hu])⟩
  have hbc (x y : ℕ) (hx : x ≤ n + 1) (hy : y ≤ 1) : ∃ v : V,
      pos v = ![(m 0 : ℤ) - n - 2, (m 1 : ℤ) - 2] + ![(x : ℤ), y] := by
    refine (hbox _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · change 0 ≤ (m 0 : ℤ) - n - 2 + x ∧ (m 0 : ℤ) - n - 2 + x < m 0
      omega
    · change 0 ≤ (m 1 : ℤ) - 2 + y ∧ (m 1 : ℤ) - 2 + y < m 1
      omega
  obtain ⟨s, t, h, w, hinj, hh, hw, hdh, hdw, hs, ht⟩ :=
    exists_caterpillar_grid (n := n) _ hbc a b dir hbonds
  have hdeg (v : V) : {e : E | a e = v ∨ b e = v}.ncard ≤ 4 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    exact card_grid_bonds_le_four hpos a b dir hb hinje v
  have hD : (Finsupp.single (g 0) (2 * n + 2) + Finsupp.single (g 1) (2 * n) : Fin r →₀ ℕ) =
      ((∑ i, Finsupp.single (g (dir (h i))) 1) + ∑ i, Finsupp.single (g (dir (w i))) 1) +
        ((∑ i, Finsupp.single (g (dir (h i))) 1) + ∑ i, Finsupp.single (g (dir (w i))) 1) := by
    ext i
    simp only [hdh, hdw, sum_const, card_univ, Fintype.card_fin, add_apply,
      FunLike.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> omega
  refine exists_pole_of_far_faces (μ := μ) hn a b (fun e ↦ g (dir e)) hdeg s t hinj h w hh hw
    (fun i ↦ univ.filter fun v : V ↦ pos v i = (m i : ℤ) - 1)
    (Fin.forall_fin_two.2 ⟨⟨Sum.inl (Fin.last (n + 1)), (mem_filter_univ _).2 (by
        change pos (s (Fin.last (n + 1))) 0 = _
        rw [hs]
        change (m 0 : ℤ) - n - 2 + ((n + 1 : ℕ) : ℤ) = _
        omega)⟩, ⟨Sum.inr ⟨0, hn⟩, (mem_filter_univ _).2 (by
        change pos (t ⟨0, hn⟩) 1 = _
        rw [ht]
        change (m 1 : ℤ) - 2 + 1 = _
        omega)⟩⟩)
    a' b' (fun T e ↦ g (dir' T e)) ιV ιE hιa hιb (fun T e ↦ congrArg g (hιd T e)) hfull
    (fun T v ↦ (hrange T v).trans (by simp only [mem_filter_univ])) hD hμ

-- an equation of restricted boundaries, for the box encoding
private lemma restrict_single_add_single {α : Type*} [DecidableEq α] {W : Finset α} (p q : W) :
    (fun x : W ↦ (Pi.single p.val 1 + Pi.single q.val 1 : α → ZMod 2) x.val) =
      Pi.single p 1 + Pi.single q 1 := by
  funext x
  simp only [Pi.add_apply, Pi.single_apply, Subtype.ext_iff]

/-- A finite region of the square grid with its bonds, as abstract sites with positions, together
with the vacuum eigenvector of its transfer matrix. -/
private lemma exists_abstract_data {r : ℕ} (g : Fin 2 → Fin r) (W : Finset (Fin 2 → ℤ))
    (B : Finset ((Fin 2 → ℤ) × Fin 2))
    (hB : ∀ e, e ∈ B ↔ e.1 ∈ W ∧ e.1 + Pi.single e.2 1 ∈ W) (P : (Fin 2 → ℤ) → Prop)
    (hW : ∀ x, x ∈ W ↔ P x) {μ : MvPowerSeries (Fin (r + 1)) ℂ}
    (hμ : ∃ v : (W → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ, v 0 = 1 ∧
      (Matrix.of fun s s' : W → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
        ∑ A : Finset B with ∑ e ∈ A, (fun x : W ↦ (Pi.single e.val.1 1 +
            Pi.single (e.val.1 + Pi.single e.val.2 (1 : ℤ)) 1 : (Fin 2 → ℤ) → ZMod 2) x.val) =
              s' - s,
          ∏ e ∈ A, MvPowerSeries.X (g e.val.2).succ).mulVec v = μ • v) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (pos : V → Fin 2 → ℤ)
      (a b : E → V) (dir : E → Fin 2), Function.Injective pos ∧
      (∀ x, (∃ v, pos v = x) ↔ P x) ∧ (∀ e, pos (b e) = pos (a e) + Pi.single (dir e) 1) ∧
      (Function.Injective fun e ↦ (a e, dir e)) ∧
      (∀ (u v : V) (d : Fin 2), pos v = pos u + Pi.single d 1 →
        ∃ e, a e = u ∧ b e = v ∧ dir e = d) ∧
      ∃ w : (V → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ, w 0 = 1 ∧
        (Matrix.of fun s s' : V → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
          ∑ A : Finset E with
              ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
            ∏ e ∈ A, MvPowerSeries.X (g (dir e)).succ).mulVec w = μ • w := by
  obtain ⟨v, hv0, hv⟩ := hμ
  let a (e : B) : W := ⟨e.val.1, ((hB _).1 e.property).1⟩
  let b (e : B) : W := ⟨e.val.1 + Pi.single e.val.2 1, ((hB _).1 e.property).2⟩
  have key (e : B) : (fun x : W ↦ (Pi.single e.val.1 1 +
      Pi.single (e.val.1 + Pi.single e.val.2 (1 : ℤ)) 1 : (Fin 2 → ℤ) → ZMod 2) x.val) =
      Pi.single (a e) 1 + Pi.single (b e) 1 :=
    restrict_single_add_single (a e) (b e)
  refine ⟨W, B, inferInstance, inferInstance, inferInstance, Subtype.val, a, b, fun e ↦ e.val.2,
    Subtype.val_injective, fun x ↦ ?_, fun _ ↦ rfl,
    fun e f h ↦ Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.val) h :) (congrArg Prod.snd h :)),
    fun u v d huv ↦ ⟨⟨(u.val, d), (hB _).2 ⟨u.property, huv ▸ v.property⟩⟩, rfl,
      Subtype.ext huv.symm, rfl⟩, v, hv0, ?_⟩
  · exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (hW _).1 w.property, fun hx ↦ ⟨⟨x, (hW _).2 hx⟩, rfl⟩⟩
  simpa only [key] using hv

/-- The box of sides `m` with its bonds, as abstract sites with positions, together with the vacuum
eigenvector of its transfer matrix. -/
private lemma exists_box_data {r : ℕ} (g : Fin 2 → Fin r) (m : Fin 2 → ℕ)
    {μ : MvPowerSeries (Fin (r + 1)) ℂ}
    (hμ : ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ,
      v 0 = 1 ∧ 𝕋[g, m].mulVec v = μ • v) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (pos : V → Fin 2 → ℤ)
      (a b : E → V) (dir : E → Fin 2), Function.Injective pos ∧
      (∀ x, (∃ v, pos v = x) ↔ ∀ i, 0 ≤ x i ∧ x i < (m i : ℤ)) ∧
      (∀ e, pos (b e) = pos (a e) + Pi.single (dir e) 1) ∧
      (Function.Injective fun e ↦ (a e, dir e)) ∧
      (∀ (u v : V) (d : Fin 2), pos v = pos u + Pi.single d 1 →
        ∃ e, a e = u ∧ b e = v ∧ dir e = d) ∧
      ∃ w : (V → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ, w 0 = 1 ∧
        (Matrix.of fun s s' : V → ZMod 2 ↦ MvPowerSeries.X 0 ^ hammingNorm s *
          ∑ A : Finset E with
              ∑ e ∈ A, (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) = s' - s,
            ∏ e ∈ A, MvPowerSeries.X (g (dir e)).succ).mulVec w = μ • w := by
  have hW (x : Fin 2 → ℤ) : x ∈ V[m] ↔ ∀ i, 0 ≤ x i ∧ x i < (m i : ℤ) := by
    simp only [Fintype.mem_piFinset, mem_Ico]
  have hB (e : (Fin 2 → ℤ) × Fin 2) :
      e ∈ E[m] ↔ e.1 ∈ V[m] ∧ e.1 + Pi.single e.2 1 ∈ V[m] :=
    mem_filter.trans (and_congr_left' (mem_product.trans (and_iff_left (mem_univ _))))
  -- the sets of sites and of bonds are only used through their members
  generalize E[m] = B at hμ hB
  generalize V[m] = W at hμ hW hB
  exact exists_abstract_data g W B hB _ hW hμ

/-- **Below the first resonance the coefficients of one cross section are regular**: for `ζ` a
primitive root of unity of order `k + 1` and `D` of degree less than `2 * k`, the series in the
longitudinal variable of the coefficient of `log μ` at `D` expands a rational function which is
regular at `ζ`. -/
theorem exists_coeff_logOf_box_regular {r k : ℕ} (g : Fin 2 → Fin r) (m : Fin 2 → ℕ)
    {μ : MvPowerSeries (Fin (r + 1)) ℂ}
    (hμ : ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ,
      v 0 = 1 ∧ 𝕋[g, m].mulVec v = μ • v)
    (hk : 1 ≤ k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (k + 1)) {D : Fin r →₀ ℕ}
    (hD : D.degree < 2 * k) :
    ∃ f : TauCeti.RationalSpecialization.regularSubring ζ,
      ((f : RatFunc ℂ) : ℂ⸨X⸩) =
        (PowerSeries.mk fun N ↦ MvPowerSeries.coeff (Finsupp.cons N D) (logOf μ) :
          PowerSeries ℂ) := by
  obtain ⟨V, E, _, _, _, pos, a, b, dir, -, -, -, -, -, w, hw0, hw⟩ := exists_box_data g m hμ
  exact exists_coeff_logOf_eigenvalue_regular hk a b (fun e ↦ g (dir e)) hζ hw0 hw hD

/-- **The bulk coefficients of the three-dimensional Ising model have poles** (Li, Li, Qi and Sun,
Proposition A.1). Let `μ m` be the vacuum eigenvalues of the transfer matrices of the cross
sections of sides `m`, the transverse direction `i` carrying the variable `g i`. For `n ≥ 1` the
alternating sum over four cross sections of the coefficients of `log (μ m)` in the transverse degree
`w (g 0) ^ (2 n + 2) * w (g 1) ^ (2 n)` is, for every cross section with sides larger than these
exponents, the expansion of a rational function
`f / (1 - p ^ (2 n + 2))` of the longitudinal variable, with `f` regular and nonzero at
`exp (π i / (n + 1))`. By `exists_transverse_stabilization` this sum is the bulk coefficient. -/
theorem exists_bulk_coeff_pole {n r : ℕ} (hn : 1 ≤ n) (g : Fin 2 → Fin r)
    {μ : (Fin 2 → ℕ) → MvPowerSeries (Fin (r + 1)) ℂ}
    (hμ : ∀ m : Fin 2 → ℕ, ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin (r + 1)) ℂ,
      v 0 = 1 ∧ 𝕋[g, m].mulVec v = μ m • v)
    (m : Fin 2 → ℕ) (hm0 : 2 * n + 2 < m 0) (hm1 : 2 * n < m 1) :
    ∃ f : TauCeti.RationalSpecialization.regularSubring ζ[n],
      (((f : RatFunc ℂ) / (1 - RatFunc.X ^ (2 * (n + 1))) : RatFunc ℂ) : ℂ⸨X⸩) =
        (PowerSeries.mk fun N ↦ ∑ T : Finset (Fin 2), (-1) ^ #T *
          MvPowerSeries.coeff (Finsupp.cons N
              (Finsupp.single (g 0) (2 * n + 2) + Finsupp.single (g 1) (2 * n)))
            (logOf (μ fun i ↦ m i - if i ∈ T then 1 else 0)) : PowerSeries ℂ) ∧
      TauCeti.RationalSpecialization.regularEval ζ[n] f ≠ 0 := by
  obtain ⟨V, E, _, _, _, pos, a, b, dir, hpos, hbox, hb, hinje, hbonds, -⟩ :=
    exists_box_data g m (hμ m)
  have hsmall (T : Finset (Fin 2)) :=
    exists_box_data g _ (hμ fun i ↦ m i - if i ∈ T then 1 else 0)
  choose V' E' instV instD instE pos' a' b' dir' hpos' hbox' hb' hinje' hbonds' hμ' using hsmall
  refine exists_pole_of_regions g (fun T ↦ μ fun i ↦ m i - if i ∈ T then 1 else 0) hn m hm0 hm1
    pos hpos hbox a b dir hb hinje hbonds pos' hpos' hbox' a' b' dir' hb' hinje' hbonds' hμ'

/-- **The bulk coefficients form a rational function with a pole** (Li, Li, Qi and Sun,
Proposition A.1), without assumptions: there are vacuum eigenvalues `μ m` of the transfer matrices
such that for `n ≥ 1` one rational function `f / (1 - p ^ (2 n + 2))`, with `f` regular and nonzero
at `exp (π i / (n + 1))`, expands to the four cross section alternating sum of the coefficients of
`log (μ m)` in the transverse degree `w₀ ^ (2 n + 2) w₁ ^ (2 n)`, whichever large cross section
`m` is used. -/
theorem exists_bulk_coeff_rational_with_pole :
    ∃ μ : (Fin 2 → ℕ) → MvPowerSeries (Fin 3) ℂ,
      (∀ m : Fin 2 → ℕ, ∃ v : (V[m] → ZMod 2) → MvPowerSeries (Fin 3) ℂ,
        v 0 = 1 ∧ 𝕋[id, m].mulVec v = μ m • v) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ f : TauCeti.RationalSpecialization.regularSubring ζ[n],
        TauCeti.RationalSpecialization.regularEval ζ[n] f ≠ 0 ∧
        ∀ m : Fin 2 → ℕ, 2 * n + 2 < m 0 → 2 * n < m 1 →
          (((f : RatFunc ℂ) / (1 - RatFunc.X ^ (2 * (n + 1))) : RatFunc ℂ) : ℂ⸨X⸩) =
            (PowerSeries.mk fun N ↦ ∑ T : Finset (Fin 2), (-1) ^ #T *
              MvPowerSeries.coeff (Finsupp.cons N
                  (Finsupp.single 0 (2 * n + 2) + Finsupp.single 1 (2 * n)))
                (logOf (μ fun i ↦ m i - if i ∈ T then 1 else 0)) : PowerSeries ℂ) := by
  obtain ⟨μ, -, -, hμ, -, hconst⟩ := exists_transverse_stabilization (r := 2) (K := ℂ)
  refine ⟨μ, hμ, fun n hn ↦ ?_⟩
  obtain ⟨f, hf, hf0⟩ := exists_bulk_coeff_pole hn id hμ ![2 * n + 3, 2 * n + 1]
    (show 2 * n + 2 < 2 * n + 3 by omega) (show 2 * n < 2 * n + 1 by omega)
  simp only [id_eq] at hf
  refine ⟨f, hf0, fun m hm0 hm1 ↦ hf.trans (congrArg _ (PowerSeries.ext fun N ↦ ?_))⟩
  obtain ⟨c, hc⟩ := hconst (Finsupp.cons N
    (Finsupp.single 0 (2 * n + 2) + Finsupp.single 1 (2 * n)))
  have hlt (m' : Fin 2 → ℕ) (h0 : 2 * n + 2 < m' 0) (h1 : 2 * n < m' 1) (i : Fin 2) :
      Finsupp.cons N (Finsupp.single 0 (2 * n + 2) + Finsupp.single 1 (2 * n)) i.succ < m' i := by
    rw [Finsupp.cons_succ]
    fin_cases i <;> simpa
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    hc _ (hlt _ (show 2 * n + 2 < 2 * n + 3 by omega) (show 2 * n < 2 * n + 1 by omega)),
    hc m (hlt m hm0 hm1)]

end Ising

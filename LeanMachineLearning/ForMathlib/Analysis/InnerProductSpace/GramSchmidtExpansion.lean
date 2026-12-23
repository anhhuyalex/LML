/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Causality, measurability and expansions for the Gram-Schmidt process

Facts about `InnerProductSpace.gramSchmidtNormed` for a family indexed by a well-ordered type: the
vector number `n` reads only the vectors up to `n`, it depends measurably on the family, and the
vectors of the family are expanded in it, including when the family is linearly dependent.

## Main results

* `InnerProductSpace.sum_inner_smul_eq_of_mem_span`: expansion in a pairwise orthogonal family of
  vectors of norm one or zero.
* `InnerProductSpace.gramSchmidtNormed_congr`: causality.
* `InnerProductSpace.measurable_gramSchmidtNormed`: measurability in the family.
* `InnerProductSpace.sum_inner_gramSchmidtNormed_smul`: the expansion of a vector of the family.
* `InnerProductSpace.sum_inner_gramSchmidtNormed_mul_inner`: Parseval's identity.
* `InnerProductSpace.sum_smul_eq_sum_gramSchmidtNormed`: the expansion of a linear combination.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A vector in the span of pairwise orthogonal vectors, each of norm one or zero, is the sum of
its components along them. -/
theorem sum_inner_smul_eq_of_mem_span {ι : Type*} {q : ι → E} {s : Finset ι}
    (hon : Pairwise fun i j => ⟪q i, q j⟫_𝕜 = 0) (hq : ∀ i, q i ≠ 0 → ‖q i‖ = 1) {x : E}
    (hx : x ∈ Submodule.span 𝕜 (q '' s)) : ∑ j ∈ s, ⟪q j, x⟫_𝕜 • q j = x := by
  have hself (i : ι) : ⟪q i, q i⟫_𝕜 • q i = q i := by
    by_cases h : q i = 0
    · simp [h]
    rw [inner_self_eq_norm_sq_to_K, hq i h, RCLike.ofReal_one, one_pow, one_smul]
  refine Submodule.span_induction (p := fun x _ => ∑ j ∈ s, ⟪q j, x⟫_𝕜 • q j = x)
    ?_ ?_ ?_ ?_ hx
  · rintro x ⟨i, hi, rfl⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hon hj, zero_smul])
      (fun h => absurd hi h), hself]
  · simp
  · intro x y _ _ hx hy
    simp only [inner_add_right, add_smul, sum_add_distrib, hx, hy]
  · intro c x _ hx
    simp only [inner_smul_right, mul_smul, ← smul_sum, hx]

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι] {f f' : ι → E}

/-- The Gram-Schmidt process only reads the vectors up to the current index. -/
theorem gramSchmidt_congr {n : ι} (h : ∀ i ≤ n, f i = f' i) :
    gramSchmidt 𝕜 f n = gramSchmidt 𝕜 f' n := by
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [gramSchmidt_def, gramSchmidt_def, h n le_rfl]
    refine congrArg (f' n - ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_Iio.1 hi
    rw [ih i hi' fun j hj => h j (hj.trans hi'.le)]

/-- The normalised Gram-Schmidt process only reads the vectors up to the current index. -/
theorem gramSchmidtNormed_congr {n : ι} (h : ∀ i ≤ n, f i = f' i) :
    gramSchmidtNormed 𝕜 f n = gramSchmidtNormed 𝕜 f' n := by
  simp only [gramSchmidtNormed, gramSchmidt_congr h]

/-- The normalised Gram-Schmidt process is measurable in the family of vectors. -/
theorem measurable_gramSchmidtNormed {A : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional 𝕜 E] {F : A → ι → E} {n : ι}
    (hF : ∀ i ≤ n, Measurable fun a => F a i) :
    Measurable fun a => gramSchmidtNormed 𝕜 (F a) n := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have h (m : ι) : m ≤ n → Measurable fun a => gramSchmidt 𝕜 (F a) m := by
    induction m using WellFoundedLT.induction with
    | _ m ih =>
      intro hm
      rw [show (fun a => gramSchmidt 𝕜 (F a) m) = fun a => F a m - ∑ i ∈ Finset.Iio m,
          (𝕜 ∙ gramSchmidt 𝕜 (F a) i).starProjection (F a m) from
        funext fun a => gramSchmidt_def 𝕜 (F a) m]
      simp only [Submodule.starProjection_singleton]
      refine (hF m hm).sub (Finset.measurable_sum _ fun i hi => ?_)
      have hi' := Finset.mem_Iio.1 hi
      have h1 := ih i hi' (hi'.le.trans hm)
      have h2 := hF m hm
      fun_prop
  have h1 := h n le_rfl
  simp only [gramSchmidtNormed]
  fun_prop

omit [WellFoundedLT ι] in
/-- The normalised Gram-Schmidt vectors have norm at most one. -/
theorem norm_gramSchmidtNormed_le (n : ι) : ‖gramSchmidtNormed 𝕜 f n‖ ≤ 1 := by
  by_cases h : gramSchmidtNormed 𝕜 f n = 0
  · simp [h]
  · exact (gramSchmidtNormed_unit_length' h).le

omit [WellFoundedLT ι] in
/-- A vector of the family is the sum of its components along the normalised Gram-Schmidt vectors
up to its index, or along any larger finite set of them. -/
theorem sum_inner_gramSchmidtNormed_smul {k : ι} {s : Finset ι} (hs : Set.Iic k ⊆ s) :
    ∑ j ∈ s, ⟪gramSchmidtNormed 𝕜 f j, f k⟫_𝕜 • gramSchmidtNormed 𝕜 f j =
      f k := by
  refine sum_inner_smul_eq_of_mem_span (fun i j hij => ?_)
    (fun _ h => gramSchmidtNormed_unit_length' h) ?_
  · simp only [gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal 𝕜 f hij, mul_zero]
  · refine Submodule.span_mono (Set.image_mono hs) ?_
    rw [span_gramSchmidtNormed]
    exact mem_span_gramSchmidt 𝕜 f le_rfl

omit [WellFoundedLT ι] in
/-- **Parseval's identity** for the normalised Gram-Schmidt vectors. -/
theorem sum_inner_gramSchmidtNormed_mul_inner {k : ι} {s : Finset ι} (hs : Set.Iic k ⊆ s)
    (l : ι) :
    ∑ j ∈ s, ⟪f k, gramSchmidtNormed 𝕜 f j⟫_𝕜 * ⟪gramSchmidtNormed 𝕜 f j, f l⟫_𝕜 =
      ⟪f k, f l⟫_𝕜 := by
  have h := congrArg (fun x => ⟪x, f l⟫_𝕜) (sum_inner_gramSchmidtNormed_smul (𝕜 := 𝕜) (f := f) hs)
  simpa only [sum_inner, inner_smul_left, inner_conj_symm] using h

omit [WellFoundedLT ι] in
/-- A linear combination of vectors of the family written in their orthonormalisation. -/
theorem sum_smul_eq_sum_gramSchmidtNormed {κ : Type*} [Fintype κ] (τ : κ → ι) (b : κ → 𝕜)
    {s : Finset ι} (hs : ∀ j, Set.Iic (τ j) ⊆ s) :
    ∑ j, b j • f (τ j) = ∑ i ∈ s,
      (∑ j, b j * ⟪gramSchmidtNormed 𝕜 f i, f (τ j)⟫_𝕜) • gramSchmidtNormed 𝕜 f i := by
  have h (j : κ) : b j • f (τ j) = ∑ i ∈ s,
      (b j * ⟪gramSchmidtNormed 𝕜 f i, f (τ j)⟫_𝕜) • gramSchmidtNormed 𝕜 f i := by
    conv_lhs => rw [← sum_inner_gramSchmidtNormed_smul (𝕜 := 𝕜) (f := f) (hs j)]
    rw [smul_sum]
    exact sum_congr rfl fun i _ => smul_smul _ _ _
  simp only [h, sum_smul]
  exact sum_comm

end InnerProductSpace

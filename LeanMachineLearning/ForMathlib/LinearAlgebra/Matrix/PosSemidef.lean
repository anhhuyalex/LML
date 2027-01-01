/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-!
# Positive semidefinite matrices: dot-product Gram matrices and infinite arrays

Closedness of the positive semidefinite cone is Mathlib's `isClosed_setOfPred_posSemidef`.

* `Matrix.PosSemidef.trace_mul_nonneg`: the trace of a product of positive semidefinite matrices
  is nonnegative.
* `Matrix.PosDef.diag_smul_sub_vecMulVec_posSemidef`: `Gᵢᵢ G - gᵢ gᵢᵀ ≥ 0`, `gᵢ` a column of `G`.
* `Matrix.PosDef.two_mul_abs_trace_mul_single_kronecker_le`: a bound on the traces of
  `(G Eᵢⱼ G) ⊗ L` against positive semidefinite matrices by those of `G ⊗ L`.
* `Matrix.PosDef.inv_sub_inv_posSemidef`: inversion is antitone on positive definite matrices.
* `Matrix.PosSemidef.sub_mul_inv_add_mul`: the parallel sum of positive semidefinite matrices
  is positive semidefinite.
* `Matrix.PosSemidef.sum_mul_mul_nonneg`: the quadratic form as a double sum `∑ᵢ ∑ⱼ vᵢ vⱼ Mᵢⱼ ≥ 0`.
* `Matrix.PosSemidef.add_mul_sub_add_sq_mul_nonneg_of_three_groups`: the quadratic form of a matrix
  whose indices are divided into three groups.
* `Matrix.posSemidef_symm`: an infinite array all of whose finite principal submatrices are
  positive semidefinite is symmetric.
* `Matrix.posSemidef_comp`: if every finite principal submatrix of an infinite array is
  positive semidefinite, so is the array `(A (f l) (f l'))_{l, l'}` for any `f : ℕ → ℕ`.
* `Matrix.posSemidef_of_const_mul_dotProduct`: the matrix `(c ⬝ᵥ-Gram of v)`
  `(l, l') ↦ c * (v l ⬝ᵥ v l')` is positive semidefinite for `c ≥ 0`.  For the overlaps of
  spin configurations `c = N⁻¹`. `Matrix.posSemidef_of_const_add_const_mul_dotProduct` is the same
  for `b + c * (v l ⬝ᵥ v l')` with `b ≥ 0`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {n : Type*}

open scoped MatrixOrder ComplexOrder in
/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem PosSemidef.trace_mul_nonneg {𝕜 : Type*} [RCLike 𝕜] [Fintype n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hS : (CFC.sqrt B)ᴴ = CFC.sqrt B := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  rw [← CFC.sqrt_mul_sqrt_self B hB.nonneg, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  simpa [hS] using (hA.mul_mul_conjTranspose_same (CFC.sqrt B)).trace_nonneg

open scoped ComplexOrder in
/-- **Cauchy-Schwarz for a column**: `Gᵢᵢ G - gᵢ gᵢᴴ` is positive semidefinite, where `gᵢ` is
the `i`-th column of the positive definite matrix `G`. -/
theorem PosDef.diag_smul_sub_vecMulVec_posSemidef {𝕜 : Type*} [RCLike 𝕜] [Finite n]
    {G : Matrix n n 𝕜} (hG : G.PosDef) (i : n) :
    (G i i • G - vecMulVec (G.col i) (star (G.col i))).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have hrow : star (G.col i) = G.row i := by
    ext k
    exact hG.isHermitian.apply i k
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ (posSemidef_vecMulVec_self_star _).isHermitian
    rw [IsHermitian, conjTranspose_smul, hG.isHermitian.eq, hG.isHermitian.apply]
  · have h := star_dotProduct_mulVec_mul_le hG (Pi.single i 1) x
    have h1 : star (Pi.single i 1 : n → 𝕜) = Pi.single i 1 := by
      rw [← Pi.single_star, star_one]
    rw [h1, single_one_dotProduct, single_one_dotProduct, mulVec_single_one] at h
    have h2 : star x ⬝ᵥ G.col i = star ((G *ᵥ x) i) := by
      rw [show G.col i = star (G.row i) by rw [← hrow, star_star], star_dotProduct_star]
      rfl
    rw [sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, dotProduct_smul, smul_eq_mul,
      vecMulVec_mulVec, dotProduct_smul, hrow, op_smul_eq_smul, smul_eq_mul, h2, mul_comm]
    exact h

open scoped Kronecker in
/-- For `G` positive definite, `L` and `P` positive semidefinite, and `Eᵢⱼ` a matrix unit,
`2 |tr (P ((G Eᵢⱼ G) ⊗ L))| ≤ (Gᵢᵢ + Gⱼⱼ) tr (P (G ⊗ L))`. -/
theorem PosDef.two_mul_abs_trace_mul_single_kronecker_le {m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {G : Matrix n n ℝ} (hG : G.PosDef) {L : Matrix m m ℝ} (hL : L.PosSemidef)
    {P : Matrix (n × m) (n × m) ℝ} (hP : P.PosSemidef) (i j : n) :
    2 * |(P * ((G * single i j 1 * G) ⊗ₖ L)).trace| ≤
      (G i i + G j j) * (P * (G ⊗ₖ L)).trace := by
  have hGT : Gᵀ = G := by simpa using hG.isHermitian.eq
  have hLT : Lᵀ = L := by simpa using hL.isHermitian.eq
  have hPT : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hunit : G * single i j 1 * G = vecMulVec (G.col i) (G.col j) := by
    rw [single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul, mulVec_single_one,
      single_one_vecMul]
    exact congrArg _ (funext fun k => congrFun (congrFun hGT k) j)
  set N := vecMulVec (G.col i) (G.col j) ⊗ₖ L with hN
  have hNT : (P * (vecMulVec (G.col j) (G.col i) ⊗ₖ L)).trace = (P * N).trace := by
    have h : vecMulVec (G.col j) (G.col i) ⊗ₖ L = Nᵀ := by
      rw [hN, ← kroneckerMap_transpose, transpose_vecMulVec, hLT]
    rw [h, ← trace_transpose, transpose_mul, transpose_transpose, hPT, trace_mul_comm]
  have hdiag (k : n) : 0 ≤
      (P * ((G k k • G - vecMulVec (G.col k) (G.col k)) ⊗ₖ L)).trace :=
    hP.trace_mul_nonneg ((by simpa using hG.diag_smul_sub_vecMulVec_posSemidef k :
      (G k k • G - vecMulVec (G.col k) (G.col k)).PosSemidef).kronecker hL)
  have hcross (t : ℝ) : 0 ≤
      (P * (vecMulVec (G.col i + t • G.col j) (G.col i + t • G.col j) ⊗ₖ L)).trace :=
    hP.trace_mul_nonneg ((by simpa using posSemidef_vecMulVec_self_star (G.col i + t • G.col j) :
      (vecMulVec (G.col i + t • G.col j) (G.col i + t • G.col j)).PosSemidef).kronecker hL)
  have key (t : ℝ) (ht : t * t = 1) :
      0 ≤ (G i i + G j j) * (P * (G ⊗ₖ L)).trace + 2 * t * (P * N).trace := by
    have h : (G i i • G - vecMulVec (G.col i) (G.col i)) ⊗ₖ L +
          (G j j • G - vecMulVec (G.col j) (G.col j)) ⊗ₖ L +
          vecMulVec (G.col i + t • G.col j) (G.col i + t • G.col j) ⊗ₖ L =
        (G i i + G j j) • (G ⊗ₖ L) + t • (N + vecMulVec (G.col j) (G.col i) ⊗ₖ L) := by
      ext a b
      simp only [hN, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply,
        vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (G.col j a.1 * G.col j b.1 * L a.2 b.2) * ht
    have h0 := add_nonneg (add_nonneg (hdiag i) (hdiag j)) (hcross t)
    rw [← trace_add, ← trace_add, ← Matrix.mul_add, ← Matrix.mul_add, h, Matrix.mul_add,
      trace_add, Matrix.mul_smul, trace_smul, Matrix.mul_smul, trace_smul, Matrix.mul_add,
      trace_add, hNT, smul_eq_mul, smul_eq_mul] at h0
    linear_combination h0
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  rw [hunit, ← hN]
  rcases abs_cases (P * N).trace with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

open scoped ComplexOrder in
/-- **Inversion is antitone**: `A⁻¹ - (A + E)⁻¹` is positive semidefinite for `A` positive definite
and `E` positive semidefinite, since it equals `B⁻¹ E B⁻¹ + (E B⁻¹)ᴴ A⁻¹ (E B⁻¹)`, `B = A + E`. -/
theorem PosDef.inv_sub_inv_posSemidef {𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A E : Matrix n n 𝕜} (hA : A.PosDef) (hE : E.PosSemidef) : (A⁻¹ - (A + E)⁻¹).PosSemidef := by
  have hB := hA.add_posSemidef hE
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  have hBu : IsUnit (A + E).det := (Matrix.isUnit_iff_isUnit_det _).1 hB.isUnit
  set B := A + E with hBdef
  have hEB : E = B - A := by rw [hBdef, add_sub_cancel_left]
  have h1 : A⁻¹ - B⁻¹ = B⁻¹ * E * A⁻¹ := by
    simp only [hEB, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hBu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hAu, Matrix.mul_one]
  have h2 : A⁻¹ - B⁻¹ = A⁻¹ * E * B⁻¹ := by
    simp only [hEB, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hAu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hBu, Matrix.mul_one]
  have h3 : A⁻¹ - B⁻¹ = B⁻¹ᴴ * E * B⁻¹ + (E * B⁻¹)ᴴ * A⁻¹ * (E * B⁻¹) := by
    have hA' : A⁻¹ = B⁻¹ + A⁻¹ * E * B⁻¹ := by rw [← h2, add_sub_cancel]
    rw [h1, conjTranspose_mul, hB.inv.isHermitian.eq, hE.isHermitian.eq]
    conv_lhs => rw [hA']
    simp only [Matrix.mul_add, Matrix.mul_assoc]
  rw [h3]
  exact (hE.conjTranspose_mul_mul_same _).add (hA.inv.posSemidef.conjTranspose_mul_mul_same _)

open scoped ComplexOrder in
/-- **The parallel sum of two positive semidefinite matrices is positive semidefinite:**
`X - X (X + W)⁻¹ X = X (X + W)⁻¹ W` when `X + W` is positive definite. -/
theorem PosSemidef.sub_mul_inv_add_mul {𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {X W : Matrix n n 𝕜} (hX : X.PosSemidef) (hW : W.PosSemidef) (hpd : (X + W).PosDef) :
    (X - X * (X + W)⁻¹ * X).PosSemidef := by
  have hu : IsUnit (X + W).det := (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  set T := (X + W)⁻¹ with hT
  have h1 : X * T * (X + W) = X := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have h2 : (X + W) * T * X = X := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have h3 : W * T * X = X * T * W := by
    have h := h2.trans h1.symm
    rw [add_mul, add_mul, mul_add] at h
    exact add_left_cancel h
  have h4 : X - X * T * X = X * T * W := by
    rw [mul_add] at h1
    exact sub_eq_of_eq_add' h1.symm
  have h5 : X * T * W = X * T * W * (T * X) + W * T * X * (T * W) := by
    calc X * T * W = X * T * W * (T * (X + W)) := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
      _ = X * T * W * (T * X) + X * T * W * (T * W) := by rw [mul_add, mul_add]
      _ = X * T * W * (T * X) + W * T * X * (T * W) := by rw [h3]
  have hTH : T.conjTranspose = T := hpd.isHermitian.inv.eq
  rw [h4, h5]
  refine PosSemidef.add ?_ ?_
  · have h := hW.mul_mul_conjTranspose_same (X * T)
    rwa [conjTranspose_mul, hTH, hX.isHermitian.eq] at h
  · have h := hX.mul_mul_conjTranspose_same (W * T)
    rwa [conjTranspose_mul, hTH, hW.isHermitian.eq] at h

/-- A positive semidefinite matrix over a commutative ring with trivial star (e.g. `ℝ`) has a
nonnegative quadratic form in the double-sum shape `∑ᵢ ∑ⱼ vᵢ vⱼ Mᵢⱼ`. -/
theorem PosSemidef.sum_mul_mul_nonneg {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] [Fintype n] {M : Matrix n n R} (hM : M.PosSemidef)
    (v : n → R) : 0 ≤ ∑ i, ∑ j, v i * v j * M i j := by
  have h := hM.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  refine le_of_le_of_eq h (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- **Three groups of indices in a positive semidefinite matrix.**  Let the indices be in three
groups of size `m`.  Suppose that the entries between the groups `0` and `1` are at most `a`, those
between `0` and `2` at least `b`, those between `1` and `2` at least `c`, all entries inside a group
at most `C`, and those off the diagonal at most `d`.  The inequality is the positivity of the
quadratic form at the vector with the values `1 / m`, `s / m`, `- s / m` on the three groups.  If
`d = c` and `m` is large, it shows `b ≤ a`. -/
theorem PosSemidef.add_mul_sub_add_sq_mul_nonneg_of_three_groups {m : ℕ} (hm : m ≠ 0)
    {R : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℝ} (hR : R.PosSemidef) {a b c d C : ℝ}
    (h01 : ∀ i j, R (0, i) (1, j) ≤ a) (h02 : ∀ i j, b ≤ R (0, i) (2, j))
    (h12 : ∀ i j, c ≤ R (1, i) (2, j)) (hC : ∀ g i j, R (g, i) (g, j) ≤ C)
    (hd : ∀ g i j, i ≠ j → R (g, i) (g, j) ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ C + 2 * s * (a - b) + s ^ 2 * (2 * (d - c) + 2 * (C - d) / m) := by
  let T : Fin 3 → Fin 3 → ℝ := fun g g' => ∑ i, ∑ j, R (g, i) (g', j)
  have hT : ∀ g g', T g g' = T g' g := fun g g' => by
    simp only [T]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simpa using hR.isHermitian.apply (g', i) (g, j)
  have hsum : ∀ e : ℝ, ∑ _i : Fin m, ∑ _j : Fin m, e = m ^ 2 * e := fun e => by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hle : ∀ {g g' : Fin 3} {e : ℝ}, (∀ i j, R (g, i) (g', j) ≤ e) → T g g' ≤ m ^ 2 * e :=
    fun h => (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq (hsum _)
  have hge : ∀ {g g' : Fin 3} {e : ℝ}, (∀ i j, e ≤ R (g, i) (g', j)) → m ^ 2 * e ≤ T g g' :=
    fun h => (hsum _).symm.trans_le
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j)
  have hdiag : ∀ g, T g g ≤ m ^ 2 * d + m * (C - d) := fun g => by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (show R (g, i) (g, j) ≤
      d + if i = j then C - d else 0 from ?_)).trans_eq ?_
    · split_ifs with hij
      · linarith [hC g i j]
      · linarith [hd g i j hij]
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hq := hR.sum_mul_mul_nonneg fun p => (![1, s, -s] : Fin 3 → ℝ) p.1
  have hq' : 0 ≤ T 0 0 + 2 * s * (T 0 1 - T 0 2) + s ^ 2 * (T 1 1 - 2 * T 1 2 + T 2 2) := by
    refine hq.trans_eq ?_
    have h1 : ∑ p : Fin 3 × Fin m, ∑ q : Fin 3 × Fin m, (![1, s, -s] : Fin 3 → ℝ) p.1 *
        (![1, s, -s] : Fin 3 → ℝ) q.1 * R p q = ∑ g, ∑ g', (![1, s, -s] : Fin 3 → ℝ) g *
          (![1, s, -s] : Fin 3 → ℝ) g' * T g g' := by
      simp only [Fintype.sum_prod_type, T, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
    rw [h1]
    simp only [Fin.sum_univ_three, hT 1 0, hT 2 0, hT 2 1]
    simp
    ring
  have h2 : 0 ≤ (m : ℝ) ^ 2 * (C + 2 * s * (a - b) + s ^ 2 * (2 * (d - c) + 2 * (C - d) / m)) := by
    have e1 : (m : ℝ) ^ 2 * (C + 2 * s * (a - b) + s ^ 2 * (2 * (d - c) + 2 * (C - d) / m)) =
        m ^ 2 * C + 2 * s * (m ^ 2 * a - m ^ 2 * b) +
          s ^ 2 * ((m ^ 2 * d + m * (C - d)) - 2 * (m ^ 2 * c) + (m ^ 2 * d + m * (C - d))) := by
      field_simp
      ring
    rw [e1]
    refine hq'.trans (add_le_add (add_le_add (hle fun i j => hC 0 i j) ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (sub_le_sub (hle h01) (hge h02)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (by linarith [hdiag 1, hdiag 2, hge h12]) (sq_nonneg s)
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

/-- **Dot-product Gram matrices are positive semidefinite:** the matrix with entries
`c * (v l ⬝ᵥ v l')` is positive semidefinite whenever `0 ≤ c` (over any star-ordered commutative
ring with trivial star, e.g. `ℝ` or `ℚ`). -/
theorem posSemidef_of_const_mul_dotProduct {R : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [TrivialStar R] {κ : Type*} [Fintype κ]
    (v : n → κ → R) {c : R} (hc : 0 ≤ c) :
    (Matrix.of fun l l' => c * (v l ⬝ᵥ v l')).PosSemidef := by
  have h := (posSemidef_self_mul_conjTranspose (Matrix.of v)).smul hc
  convert h using 1
  ext l l'
  simp [Matrix.mul_apply, dotProduct]

/-- A nonnegative constant plus a nonnegative multiple of a Gram matrix is positive semidefinite. -/
theorem posSemidef_of_const_add_const_mul_dotProduct {R : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [TrivialStar R] {κ : Type*} [Fintype κ] (v : n → κ → R)
    {b c : R} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (Matrix.of fun l l' => b + c * (v l ⬝ᵥ v l')).PosSemidef := by
  convert (posSemidef_of_const_mul_dotProduct (fun (_ : n) (_ : Unit) => (1 : R)) hb).add
    (posSemidef_of_const_mul_dotProduct v hc) using 1
  ext l l'
  simp [dotProduct]

/-- An infinite array all of whose finite principal submatrices are positive semidefinite is
symmetric (over any commutative ring with trivial star). -/
theorem posSemidef_symm {R : Type*} [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R]
    {A : ℕ → ℕ → R}
    (hA : ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef) (a b : ℕ) :
    A a b = A b a := by
  simpa using (hA (max a b + 1)).isHermitian.apply ⟨b, by omega⟩ ⟨a, by omega⟩

/-- **Reindexing an infinite array** along any `f : ℕ → ℕ` (e.g. a permutation) preserves the
positive semidefiniteness of all finite principal submatrices (over any star ring). -/
theorem posSemidef_comp {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    {A : ℕ → ℕ → R}
    (hA : ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef) (f : ℕ → ℕ) (k : ℕ) :
    (Matrix.of fun l l' : Fin k => A (f l) (f l')).PosSemidef := by
  set N := (Finset.univ.sup fun l : Fin k => f l) + 1 with hN
  have hlt : ∀ l : Fin k, f l < N := fun l =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun l : Fin k => f l) (Finset.mem_univ l))
  exact (hA N).submatrix (fun l : Fin k => (⟨f l, hlt l⟩ : Fin N))

end Matrix

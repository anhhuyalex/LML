/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairMoments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianClassRecurrence
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
public import LeanMachineLearning.ForMathlib.Data.Sym.Sym2

/-!
# Proposition 1.10.4: peeling the pair factors `T_{ℓℓ'}`

The pair recurrence (1.313), divided by `1 - β²(1 - 2q + q̂)`, has the coefficient
`A² = (1 - 2q + q̂) / (1 - β²(1 - 2q + q̂))`, which is bounded on a
uniformly replica symmetric set. The generic Gaussian
reference `exists_gaussian_class_moment_error_smul` therefore gives Proposition 1.10.4: every mixed
`T`-moment equals the product, over classes of equal ordered replica pairs, of the Gaussian
moments of variance `A² / (N+1)` of the class sizes, times the moment of the factors that are
not pair factors, up to `O(k+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- **The pair recurrence (1.313) of Talagrand, Section 1.10, divided by `1 - β²α`.** With
`α = 1 - 2q + q̂`, the mixed moment `νT s` equals `α / (1 - β²α) / (N + 1)` times the number of
other factors with the label of `p` times the moment without `p` and `u₀`, up to `O(k+1)`. -/
theorem sk_T_pair_recurrence_div_uniform {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R] [DecidableEq J]
    (s : Finset J) (L S : J → Bool) (p : J) (hp : p ∈ s) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hord : ∀ j ∈ s, L j = true → S j = true → a j < b j)
    (u₀ : J) (hu₀ : u₀ ∈ s)
    (href : ((s.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p).Nonempty →
      u₀ ∈ (s.filter fun u =>
        L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ)
      (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ) (νT : Finset J → ℝ) (α : ℝ),
      E = skEnergy% N β h →
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted (E g))) →
      (∀ t, νT t = ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j ∈ t, (((N + 1 : ℝ)⁻¹ * ∑ i,
          (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
          (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) - (if L j || S j then 0 else q))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      α = (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1 →
      |νT s - α / (1 - β ^ 2 * α) / (N + 1 : ℝ) *
          (((s.filter fun u => L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p).card - 1 : ℕ) *
            νT ((s.erase p).erase u₀))| ≤
        C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  obtain ⟨C, hC0, hC⟩ :=
    sk_T_pair_recurrence_finset_uniform hΘ s L S p hp hLp hSp a b hord u₀ hu₀ href
  refine ⟨A₀ * C, by positivity, fun β h q hx N E bmean νT α hE hb hν hα => ?_⟩
  subst hE
  obtain rfl : bmean = _ := funext₂ hb
  have hD : A₀⁻¹ ≤ 1 - β ^ 2 * α := hα ▸ (hbd hx).2
  have hD0 : 1 - β ^ 2 * α ≠ 0 := ((inv_pos.2 hA₀0).trans_le hD).ne'
  have h1 := hC β h q hx N
  dsimp only at h1
  rw [← hν, ← hν, ← hα] at h1
  rw [mul_div_assoc]
  refine (congrArg abs ?_).trans_le (abs_div_le_mul_of_inv_le hA₀0 hD h1)
  generalize 1 - β ^ 2 * α = D at hD0
  field_simp

/-- **Proposition 1.10.4 (Eq. (1.303)), enumerated form.** Each factor `j` of the finite family
is a `T`-basis variable with flags `L j`, `S j` (pair if both are set, single if exactly one,
global if none) built from replicas `a j`, `b j`; pair factors have ordered labels. Then, with
`A² = (1 - 2q + q̂) / (1 - β²(1 - 2q + q̂))`, the mixed moment `νT s` of a factor set `s`
differs from the product over ordered pairs `k` of the Gaussian moments
`𝔼 (A (N+1)^(-1/2) g)^(#pair factors of s labelled k)` times the moment of the non-pair factors
of `s` by at most `C / (N+1)^((card s + 1)/2)`. The constant is uniform
on `Θ` and in `N`. The Gaussian moments vanish for odd class sizes and satisfy
`a(k) = (k - 1) a(k - 2)`; this is the content of the book's `a(k) A^k`. -/
theorem sk_T_pair_gaussian_moment_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R]
    (L S : J → Bool) (a b : J → R) (s : Finset J)
    (hord : ∀ j ∈ s, L j = true → S j = true → a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let T : J → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ :=
      fun j g ρ => ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
        (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) -
          (if L j || S j then 0 else q)
    let νT : Finset J → ℝ := fun s => ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
      ∏ j ∈ s, T j g ρ ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let α : ℝ := (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4
      ∂gaussianReal 0 1) - 2 * q + 1
    |νT s - (∏ k : R × R, ∫ x : ℝ,
        (Real.sqrt (α / (1 - β ^ 2 * α) / (N + 1 : ℝ)) * x) ^
          (s.filter fun j => (L j = true ∧ S j = true) ∧ (a j, b j) = k).card
          ∂gaussianReal 0 1) *
      νT (s.filter fun j => ¬(L j = true ∧ S j = true))| ≤
      C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  classical
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  let P : J → Prop := fun j => L j = true ∧ S j = true
  have hcls : ∀ (s : Finset J) (p : J), (s.filter fun j => P j ∧ (a j, b j) = (a p, b p)) =
      s.filter fun u => L u = true ∧ S u = true ∧ a u = a p ∧ b u = b p := fun s p =>
    Finset.filter_congr fun j _ => by simp [P, and_assoc]
  let αf : ℝ × ℝ × ℝ → ℝ := fun θ =>
    (∫ t : ℝ, Real.tanh (θ.1 * t * Real.sqrt θ.2.2 + θ.2.1) ^ 4 ∂gaussianReal 0 1) - 2 * θ.2.2 + 1
  have hα : ∀ θ ∈ Θ, αf θ ∈ Set.Icc (0 : ℝ) 1 := fun θ hθ =>
    tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint (hΘ.fixedPoint hθ)
  have hq : ∀ θ ∈ Θ, αf θ / (1 - θ.1 ^ 2 * αf θ) ∈ Set.Icc 0 A₀ := fun θ hθ =>
    div_mem_Icc_of_inv_le hA₀0 (hbd hθ).2 (hα θ hθ)
  let m : ℝ × ℝ × ℝ → (N : ℕ) → (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun θ N g i =>
    ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted ((skEnergy% N θ.1 θ.2.1) g))
  let F : ℝ × ℝ × ℝ → ℕ → Finset J → ℝ := fun θ N s =>
    ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j ∈ s, (((N + 1 : ℝ)⁻¹ * ∑ i,
        (if L j then (ρ (a j) i : ℝ) - m θ N g i else m θ N g i) *
        (if S j then (ρ (b j) i : ℝ) - m θ N g i else m θ N g i)) -
          (if L j || S j then 0 else θ.2.2))
      ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N θ.1 θ.2.1) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  obtain ⟨K, hK, hK'⟩ := exists_gaussian_class_moment_error_smul (J := J) (ι := R × R) P
    (fun j => (a j, b j)) (· ∈ Θ) F (fun θ => αf θ / (1 - θ.1 ^ 2 * αf θ)) A₀
    (fun θ hθ => (hq θ hθ).1) (fun θ hθ => (abs_of_nonneg (hq θ hθ).1).trans_le (hq θ hθ).2) s
    (fun s hs p u hps hP hus href => by
      rw [hcls] at href ⊢
      obtain ⟨C₀, hC₀, hC⟩ := sk_T_pair_recurrence_div_uniform hΘ s L S p hps hP.1 hP.2
        a b (fun j hj => hord j (hs hj)) u hus href
      refine ⟨C₀, hC₀.le, ?_⟩
      rintro ⟨β, h, q⟩ hθ N
      refine (congrArg abs ?_).trans_le
        (hC β h q hθ N _ _ (F (β, h, q) N) (αf (β, h, q)) rfl (fun _ _ => rfl) (fun _ => rfl) rfl)
      rw [smul_eq_mul]; ring)
  exact ⟨K, hK, fun β h q hx N => hK' (β, h, q) hx N⟩

/-- **A T-moment with an odd pair class is of lower order.** If some ordered pair label occurs an
odd number of times among the pair factors of `s`, then `νT s = O(k+1)`: the Gaussian reference of
Proposition 1.10.4 vanishes, because odd Gaussian moments are zero. -/
theorem sk_T_pair_odd_class_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R]
    (L S : J → Bool) (a b : J → R) (s : Finset J)
    (hord : ∀ j ∈ s, L j = true → S j = true → a j < b j) (k : R × R)
    (hodd : Odd (s.filter fun j => (L j = true ∧ S j = true) ∧ (a j, b j) = k).card) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let T : J → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ :=
      fun j g ρ => ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
        (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) -
          (if L j || S j then 0 else q)
    let νT : Finset J → ℝ := fun s => ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
      ∏ j ∈ s, T j g ρ ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    |νT s| ≤ C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_T_pair_gaussian_moment_uniform hΘ L S a b s hord
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  intro E bmean T νT
  have h1 := hC β h q hx N
  have hz : (∏ k' : R × R, ∫ x : ℝ,
      (Real.sqrt ((∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 - 2 * q + 1) /
        (1 - β ^ 2 * (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 -
          2 * q + 1)) / (N + 1 : ℝ)) * x) ^
        (s.filter fun j => (L j = true ∧ S j = true) ∧ (a j, b j) = k').card
        ∂gaussianReal 0 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k)
      (integral_pow_scaled_gaussianReal_of_odd _ hodd)
  simp only [hz, zero_mul, sub_zero] at h1
  exact h1

/-- A product of two flagged factors does not change if the labels are put in increasing order
whenever both flags are set. -/
theorem flagged_mul_min_max {R : Type*} [LinearOrder R] (f : R → ℝ) (c : ℝ) (l s : Bool)
    (x y : R) :
    (if l then f (if l = true ∧ s = true then min x y else x) - c else c) *
        (if s then f (if l = true ∧ s = true then max x y else y) - c else c) =
      (if l then f x - c else c) * (if s then f y - c else c) := by
  cases l <;> cases s <;> simp
  rcases le_total x y with h | h <;> simp [h, mul_comm]

/-- **The divided pair recurrence for unordered labels.** The factor `T(1,1;x,y)` is symmetric in
`x` and `y`, so two pair factors belong to the same class if their unordered labels agree. -/
theorem sk_T_pair_recurrence_unordered_uniform {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R] [DecidableEq J]
    (s : Finset J) (L S : J → Bool) (p : J) (hp : p ∈ s) (hLp : L p = true) (hSp : S p = true)
    (a b : J → R) (hab : ∀ j ∈ s, L j = true → S j = true → a j ≠ b j)
    (u₀ : J) (hu₀ : u₀ ∈ s)
    (href : ((s.filter fun j => (L j = true ∧ S j = true) ∧ s(a j, b j) = s(a p, b p)).erase
        p).Nonempty →
      u₀ ∈ (s.filter fun j => (L j = true ∧ S j = true) ∧ s(a j, b j) = s(a p, b p)).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ)
      (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ) (νT : Finset J → ℝ) (α : ℝ),
      E = skEnergy% N β h →
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      (∀ t, νT t = ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j ∈ t, (((N + 1 : ℝ)⁻¹ * ∑ i,
          (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
          (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) - (if L j || S j then 0 else q))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      α = (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1 →
      |νT s - α / (1 - β ^ 2 * α) / (N + 1 : ℝ) *
          (((s.filter fun j => (L j = true ∧ S j = true) ∧ s(a j, b j) = s(a p, b p)).card - 1 : ℕ)
            * νT ((s.erase p).erase u₀))| ≤
        C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  let lo : J → R := fun j => if L j = true ∧ S j = true then min (a j) (b j) else a j
  let hi : J → R := fun j => if L j = true ∧ S j = true then max (a j) (b j) else b j
  have hcls : (s.filter fun j => (L j = true ∧ S j = true) ∧ s(a j, b j) = s(a p, b p)) =
      s.filter fun j => L j = true ∧ S j = true ∧ lo j = lo p ∧ hi j = hi p :=
    filter_congr fun j _ => and_assoc.trans <| and_congr_right fun hl =>
      and_congr_right fun hs => by
      rw [Sym2.eq_iff, ← minmax_pair_eq_iff, Prod.mk.injEq]
      simp only [lo, hi, hl, hs, hLp, hSp, and_self, ite_true]
  rw [hcls] at href ⊢
  obtain ⟨C, hC0, hC⟩ := sk_T_pair_recurrence_div_uniform hΘ s L S p hp hLp hSp lo hi
    (fun j hj hl hs => by
      simp only [lo, hi, hl, hs, and_self, ite_true]
      exact min_lt_max.2 (hab j hj hl hs)) u₀ hu₀ href
  refine ⟨C, hC0, fun β h q hx N E bmean νT α hE hb hν hα =>
    hC β h q hx N E bmean νT α hE hb (fun t => (hν t).trans ?_) hα⟩
  refine integral_congr_ae (ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun ρ =>
    prod_congr rfl fun j _ => ?_))
  congr 2
  exact sum_congr rfl fun i _ =>
    (flagged_mul_min_max (fun x => (ρ x i : ℝ)) (bmean g i) (L j) (S j) (a j) (b j)).symm

/-- **A pair factor is contracted with the pair factors of the same label.** For a pair factor
`T(1,1;u,v)` and a product of `T`-factors over `s`,
`ν(T(1,1;u,v) ∏_{j ∈ s} T_j) = α / (1 - β²α) / (N + 1) * ∑_j ν(∏_{i ≠ j} T_i) + O(k+1)`,
where `j` runs over the pair factors of `s` with the unordered label `{u, v}`. This is the pair
recurrence (1.313) of Talagrand, Section 1.10, in the form of Gaussian integration by parts. -/
theorem sk_T_pair_contraction_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R] [DecidableEq J]
    (L S : J → Bool) (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j)
    (u v : R) (huv : u ≠ v) (s : Finset J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ)
      (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ)
      (T : Bool → Bool → R → R → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ) (α : ℝ),
      E = skEnergy% N β h →
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted (E g))) →
      (∀ l s x y g ρ, T l s x y g ρ = ((N + 1 : ℝ)⁻¹ * ∑ i,
        (if l then (ρ x i : ℝ) - bmean g i else bmean g i) *
        (if s then (ρ y i : ℝ) - bmean g i else bmean g i)) - (if l || s then 0 else q)) →
      α = (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1 →
      |(∫ g, ∫ ρ, T true true u v g ρ * ∏ j ∈ s, T (L j) (S j) (a j) (b j) g ρ
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        α / (1 - β ^ 2 * α) / (N + 1 : ℝ) *
          ∑ j ∈ s, if (L j = true ∧ S j = true) ∧ s(a j, b j) = s(u, v) then
            ∫ g, ∫ ρ, ∏ i ∈ s.erase j, T (L i) (S i) (a i) (b i) g ρ
              ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
              ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) else 0| ≤
        C / ((N : ℝ) + 1) ^ (((s.card + 2 : ℕ) : ℝ) / 2) := by
  let L' : Option J → Bool := fun o => o.elim true L
  let S' : Option J → Bool := fun o => o.elim true S
  let a' : Option J → R := fun o => o.elim u a
  let b' : Option J → R := fun o => o.elim v b
  let P : J → Prop := fun j => (L j = true ∧ S j = true) ∧ s(a j, b j) = s(u, v)
  have hcls : ((insertNone s).filter fun o =>
      (L' o = true ∧ S' o = true) ∧ s(a' o, b' o) = s(a' none, b' none)) =
      insertNone (s.filter P) := by
    ext o
    cases o <;> simp [L', S', a', b', P]
  have herase : ∀ t : Finset J, (insertNone t).erase none = t.map .some := fun t => by
    ext o; cases o <;> simp
  obtain ⟨j₀, hj₀s, hj₀⟩ : ∃ o ∈ insertNone s, ((s.filter P).Nonempty →
      ∃ j ∈ s.filter P, o = some j) := by
    obtain hP | ⟨j, hj⟩ := (s.filter P).eq_empty_or_nonempty
    · exact ⟨none, none_mem_insertNone, fun h => absurd hP h.ne_empty⟩
    · exact ⟨some j, some_mem_insertNone.2 (mem_filter.1 hj).1, fun _ => ⟨j, hj, rfl⟩⟩
  obtain ⟨C, hC0, hC⟩ := sk_T_pair_recurrence_unordered_uniform hΘ (insertNone s) L' S' none
    none_mem_insertNone rfl rfl a' b' (fun o _ => by cases o; exacts [fun _ _ => huv, hab _])
    j₀ hj₀s
    (by
      rw [hcls, herase, map_nonempty]
      intro hne
      obtain ⟨j, hj, rfl⟩ := hj₀ hne
      exact mem_map_of_mem _ hj)
  refine ⟨C, hC0, fun β h q hx N E bmean T α hE hb hT hα => ?_⟩
  have h1 := hC β h q hx N E bmean (fun t => ∫ g, ∫ ρ, ∏ o ∈ t, T (L' o) (S' o) (a' o) (b' o) g ρ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) α hE hb
    (fun t => by simp only [hT]) hα
  rw [hcls, card_insertNone, card_insertNone, Nat.add_sub_cancel] at h1
  simp only [prod_insertNone, herase] at h1
  convert h1 using 3
  · rfl
  congr 1
  rw [← nsmul_eq_mul, ← sum_filter]
  refine sum_eq_card_nsmul fun j hj => ?_
  obtain ⟨j₁, hj₁, rfl⟩ := hj₀ ⟨j, hj⟩
  simp only [show (s.map .some).erase (some j₁) = (s.erase j₁).map .some from
    (Finset.map_erase Function.Embedding.some s j₁).symm, prod_map]
  obtain ⟨hjs, ⟨hl, hs⟩, he⟩ := mem_filter.1 hj
  obtain ⟨hjs₁, ⟨hl₁, hs₁⟩, he₁⟩ := mem_filter.1 hj₁
  refine integral_congr_ae (ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun ρ =>
    prod_erase_eq_prod_erase hjs hjs₁ ?_))
  have hsymm : ∀ x y, T true true x y g ρ = T true true y x g ρ := fun x y => by
    simp only [hT, ite_true, mul_comm]
  rw [hl, hs, hl₁, hs₁]
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 (he.trans he₁.symm)
  · rw [h1, h2]
  · rw [h1, h2, hsymm]

end SpinGlasses

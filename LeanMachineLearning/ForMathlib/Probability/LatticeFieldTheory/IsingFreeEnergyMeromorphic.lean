/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/

module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.Algebraization
public import LeanMachineLearning.ForMathlib.Analysis.Complex.LogCoeffBound
public import LeanMachineLearning.ForMathlib.Combinatorics.ParityCheckGas
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingEvenSubgraphCluster
public import TauCeti.NumberTheory.LcmUpto

/-!
# The logarithm of the free energy per site is not algebraic over the meromorphic functions

For the series `G` of `Ising.exists_torus_free_energy` and `f = log G`:

* `Ising.exists_summable_log_torus_free_energy`: `f` has a positive radius of convergence, because
  the torus polynomials have no zeros on a disk which does not depend on the side.
* `Ising.not_meromorphic_relation_log_torus_free_energy`: in dimension at least two, `f` satisfies
  no polynomial equation whose coefficients are meromorphic functions on the plane.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Theorem 4.6 (for `log G`).
-/

public section

open Finset Filter Polynomial Topology TauCeti.RiemannSurface

open scoped PowerSeries LaurentSeries RatFunc

namespace Ising

/-- The even subgraph polynomial of a finite Cayley multigraph with nonzero steps `s i`, `i : ι`,
has no zero for `‖z‖ ≤ t`, `16 (4 |ι| + 1)² t ≤ 1`, and is at most `exp (4 t |ι| |Γ|)` there. -/
theorem norm_sum_pow_card_even_cayley {Γ ι : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype ι] (s : ι → Γ) (hs : ∀ i, s i ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 16 * (4 * (Fintype.card ι : ℝ) + 1) ^ 2 * t ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ t) :
    let Z := ∑ B : Finset (Γ × ι) with
      ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + s e.2 = v}), z ^ #B
    Z ≠ 0 ∧ ‖Z‖ ≤ Real.exp (4 * t * (Fintype.card ι * Fintype.card Γ : ℕ)) := by
  classical
  intro Z
  set star : Γ → Finset (Γ × ι) := fun v => {e | e.1 = v ∨ e.1 + s e.2 = v} with hstar
  set Q := univ.image star with hQ
  have hcard (v : Γ) (B : Finset (Γ × ι)) :
      #(star v ∩ B) = #{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + s e.2 = v} := by
    rw [← card_union_of_disjoint, ← filter_or]
    · congr 1
      ext e
      simp [hstar, and_comm]
    refine disjoint_filter.2 fun e _ h1 h2 => hs e.2 ?_
    rwa [← h1, add_eq_left] at h2
  have hZ : Z = ∑ B : Finset (Γ × ι) with ∀ q ∈ Q, Even #(q ∩ B), ∏ _e ∈ B, z := by
    refine sum_congr (filter_congr fun B _ => ?_) fun B _ => (prod_const z).symm
    simp only [hQ, forall_mem_image, mem_univ, true_imp_iff, hcard]
  have hdeg : ∀ e, (SimpleGraph.fromRel fun e e' : Γ × ι => ∃ q ∈ Q, e ∈ q ∧ e' ∈ q).degree e
      ≤ 4 * Fintype.card ι := by
    intro e
    have hstarcard (v : Γ) : #(star v) ≤ 2 * Fintype.card ι := by
      have : star v ⊆ univ.image (fun i => (v, i)) ∪ univ.image fun i => (v - s i, i) :=
        fun f hf => by
          rcases (mem_filter.1 hf).2 with h | h
          · exact mem_union_left _ (mem_image.2 ⟨f.2, mem_univ _, by rw [← h]⟩)
          · exact mem_union_right _
              (mem_image.2 ⟨f.2, mem_univ _, by rw [← h, add_sub_cancel_right]⟩)
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      exact (Nat.add_le_add card_image_le card_image_le).trans (by simp [two_mul])
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (card_le_card (t := star e.1 ∪ star (e.1 + s e.2)) fun f hf => ?_).trans
      ((card_union_le _ _).trans ((Nat.add_le_add (hstarcard _) (hstarcard _)).trans_eq (by ring)))
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj] at hf
    obtain ⟨v, he, hf'⟩ : ∃ v, e ∈ star v ∧ f ∈ star v := by
      obtain ⟨-, ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩⟩ := hf <;>
        obtain ⟨v, -, rfl⟩ := mem_image.1 hq
      exacts [⟨v, h1, h2⟩, ⟨v, h2, h1⟩]
    rcases (mem_filter.1 he).2 with h | h
    · exact mem_union_left _ (h ▸ hf')
    · exact mem_union_right _ (h ▸ hf')
  have hb := norm_sum_prod_even_bounds (Q := Q) (fun _ => z) hdeg ht0 (by push_cast; linarith)
    fun _ => hz
  rw [← hZ] at hb
  refine ⟨norm_pos_iff.1 ((Real.exp_pos _).trans_le hb.1), hb.2.trans (Real.exp_le_exp.2 ?_)⟩
  gcongr
  refine (card_le_univ _).trans_eq ?_
  simp [mul_comm]

/-- The finite volume data behind the convergence of `log G`: for every `N` there is a torus
polynomial which is zero free on the disk of radius `t` and agrees with `G ^ V` below degree `N`. -/
theorem exists_zero_free_polynomial_torus (d : ℕ) {G : ℤ⟦X⟧}
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → PowerSeries.X ^ N ∣
      (∑ B : Finset ((Fin d → ZMod L) × Fin d) with
        ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}),
          (PowerSeries.X : ℤ⟦X⟧) ^ #B) - G ^ (L ^ d))
    {t : ℝ} (ht0 : 0 < t) (ht : 16 * (4 * (d : ℝ) + 1) ^ 2 * t ≤ 1) (N : ℕ) :
    ∃ V : ℕ, 0 < V ∧ ∃ E : ℂ[X], E.eval 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) t, E.eval z ≠ 0 ∧ ‖E.eval z‖ ≤ Real.exp ((4 * t * d + 1) * V)) ∧
      PowerSeries.X ^ N ∣ (E : ℂ⟦X⟧) - PowerSeries.map (Int.castRingHom ℂ) G ^ V := by
  set L := 2 * N + 3 with hL
  have : NeZero L := ⟨by lia⟩
  set E : ℂ[X] := ∑ B : Finset ((Fin d → ZMod L) × Fin d) with
    ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}), Polynomial.X ^ #B with hE
  have heval (z : ℂ) : E.eval z = ∑ B : Finset ((Fin d → ZMod L) × Fin d) with
      ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}), z ^ #B := by
    simp [hE, eval_finsetSum]
  refine ⟨L ^ d, pow_pos (by lia) d, E, ?_, fun z hz => ?_, ?_⟩
  · rw [heval, sum_eq_single ∅]
    · simp
    · intro B _ hB
      exact zero_pow (card_ne_zero.2 (ne_empty_iff_nonempty.1 hB))
    · simp
  · have : Fact (1 < L) := ⟨by lia⟩
    have h := norm_sum_pow_card_even_cayley (fun i => (Pi.single i 1 : Fin d → ZMod L))
      (fun i h => one_ne_zero (Pi.single_eq_zero_iff.1 h)) ht0.le (by simpa using ht)
      (mem_ball_zero_iff.1 hz).le
    rw [heval]
    refine ⟨h.1, h.2.trans (Real.exp_le_exp.2 ?_)⟩
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) d]
  · have h := map_dvd (PowerSeries.map (Int.castRingHom ℂ)) (hG N L (by lia))
    rw [map_sub, map_sum] at h
    simp only [map_pow, PowerSeries.map_X] at h
    have e : (E : ℂ⟦X⟧) = ∑ B : Finset ((Fin d → ZMod L) × Fin d) with
        ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}),
          PowerSeries.X ^ #B := by
      rw [hE, ← coeToPowerSeries.ringHom_apply, map_sum]
      simp only [coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
    rwa [e]

/-- **The logarithm of the free energy per site converges**: its coefficients grow at most
geometrically. -/
theorem exists_norm_coeff_log_torus_free_energy_le (d : ℕ) {G : ℤ⟦X⟧}
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → PowerSeries.X ^ N ∣
      (∑ B : Finset ((Fin d → ZMod L) × Fin d) with
        ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}),
          (PowerSeries.X : ℤ⟦X⟧) ^ #B) - G ^ (L ^ d))
    {f : ℚ⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : PowerSeries.derivative (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) G) =
      PowerSeries.map (Int.castRingHom ℚ) G * PowerSeries.derivative (R := ℚ) f) :
    ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ n, ‖((PowerSeries.coeff n f : ℚ) : ℂ)‖ * r ^ n ≤ C * (1 / 2) ^ n := by
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ 16 * (4 * (d : ℝ) + 1) ^ 2 * t ≤ 1 :=
    ⟨1 / (16 * (4 * (d : ℝ) + 1) ^ 2), by positivity, (mul_one_div_cancel (by positivity)).le⟩
  set φ := algebraMap ℚ ℂ with hφ
  have hder (p : ℚ⟦X⟧) : PowerSeries.derivative (R := ℂ) (PowerSeries.map φ p)
      = PowerSeries.map φ (PowerSeries.derivative (R := ℚ) p) := by
    ext n
    simp [PowerSeries.coeff_derivative]
  have hGC : PowerSeries.map φ (PowerSeries.map (Int.castRingHom ℚ) G)
      = PowerSeries.map (Int.castRingHom ℂ) G := by
    ext n
    simp
  have hfC := congrArg (PowerSeries.map φ) hf
  rw [map_mul, ← hder, ← hder, hGC] at hfC
  have key := PowerSeries.norm_coeff_le_of_zero_free_pow
    (g := PowerSeries.map (Int.castRingHom ℂ) G) (f := PowerSeries.map φ f)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, map_zero]) hfC ht0
    (a := 4 * t * d + 1) (by positivity) fun N => ?_
  · refine ⟨t / 4, by positivity, 2 * (4 * t * d + 1), fun n => ?_⟩
    have h := key n
    rw [PowerSeries.coeff_map] at h
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
    ring
  exact exists_zero_free_polynomial_torus d hG ht0 ht N

/-- The coefficients of `log G` up to degree `N` are cleared by `lcm (1, …, N)`. -/
theorem exists_intCast_eq_lcmUpto_mul_coeff_log {G : ℤ⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 1)
    {f : ℚ⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : PowerSeries.derivative (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) G) =
      PowerSeries.map (Int.castRingHom ℚ) G * PowerSeries.derivative (R := ℚ) f) {N n : ℕ} (hn
        : n ≤ N) :
    ∃ k : ℤ, (Nat.lcmUpto N : ℚ) * PowerSeries.coeff n f = k := by
  rcases n.eq_zero_or_pos with rfl | hn0
  · exact ⟨0, by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero, Int.cast_zero]⟩
  set φ := Int.castRingHom ℚ with hφ
  set H := PowerSeries.derivative (R := ℤ) G * PowerSeries.invOfUnit G 1 with hH
  have hGH : G * H = PowerSeries.derivative (R := ℤ) G := by
    rw [hH, mul_left_comm, PowerSeries.mul_invOfUnit G 1 (by rw [hG0, Units.val_one]), mul_one]
  have hder : PowerSeries.derivative (R := ℚ) f = PowerSeries.map φ H := by
    have hG : PowerSeries.map φ G ≠ 0 := fun h => by
      have := congrArg PowerSeries.constantCoeff h
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one, map_zero] at this
      exact one_ne_zero this
    refine mul_left_cancel₀ hG ?_
    rw [← hf, ← map_mul, hGH]
    ext m
    simp [PowerSeries.coeff_derivative]
  have hco : PowerSeries.coeff n f * n = ((PowerSeries.coeff (n - 1) H : ℤ) : ℚ) := by
    have := congrArg (PowerSeries.coeff (n - 1)) hder
    rwa [PowerSeries.coeff_derivative, PowerSeries.coeff_map, Nat.sub_add_cancel hn0,
      ← Nat.cast_add_one, Nat.sub_add_cancel hn0] at this
  obtain ⟨m, hm⟩ : n ∣ Nat.lcmUpto N := Finset.dvd_lcm (mem_Icc.2 ⟨hn0, hn⟩)
  refine ⟨m * PowerSeries.coeff (n - 1) H, ?_⟩
  rw [hm, Int.cast_mul, ← hco]
  push_cast
  ring

/-- **The logarithm of the free energy per site is not algebraic over the meromorphic functions**
(Li–Li–Qi–Sun, Theorem 4.6, for `log G`): in every dimension at least two, no nonzero polynomial
with meromorphic coefficients vanishes on the germ of `log G` at `0`. -/
theorem not_meromorphic_relation_log_torus_free_energy {d : ℕ} (hd : 2 ≤ d) {G : ℤ⟦X⟧}
    (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → PowerSeries.X ^ N ∣
      (∑ B : Finset ((Fin d → ZMod L) × Fin d) with
        ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}),
          (PowerSeries.X : ℤ⟦X⟧) ^ #B) - G ^ (L ^ d))
    {f : ℚ⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : PowerSeries.derivative (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) G) =
      PowerSeries.map (Int.castRingHom ℚ) G * PowerSeries.derivative (R := ℚ) f)
    {P : (MeromorphicFunction ℂ)[X]} (hP : P ≠ 0) :
    ¬∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ range (P.natDegree + 1),
      (P.coeff j).finitePart z * PowerSeries.sumComplex f z ^ j = 0 := by
  intro h
  obtain ⟨r, hr, C, hC⟩ := exists_norm_coeff_log_torus_free_energy_le d hG hf0 hf
  have hsum : Summable fun n => ‖((PowerSeries.coeff n f : ℚ) : ℂ)‖ * r ^ n :=
    .of_nonneg_of_le (fun n => by positivity) hC (summable_geometric_two.mul_left C)
  have halg : IsAlgebraic ℚ[X] f := PowerSeries.isAlgebraic_of_meromorphic_relation f hr hsum
    (D := 4) (by norm_num) Nat.lcmUpto (fun N => ⟨Nat.lcmUpto_pos N,
      (Nat.lcmUpto_le_four_pow N).trans (Nat.pow_le_pow_right (by norm_num) N.le_succ)⟩)
    (fun N n hn => exists_intCast_eq_lcmUpto_mul_coeff_log hG0 hf0 hf hn) hP h
  refine transcendental_log_torus_free_energy hd hG0 hG hf0 hf ?_
  obtain ⟨Q, hQ0, hQ⟩ := halg
  refine ⟨Q.map (algebraMap ℚ[X] ℚ⟮X⟯),
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective _ _)).2 hQ0, ?_⟩
  rw [aeval_map_algebraMap, show (f : ℚ⸨X⸩) = algebraMap ℚ⟦X⟧ ℚ⸨X⸩ f from rfl,
    aeval_algebraMap_apply, hQ, map_zero]

/-- **The free energy per site is not algebraic over the meromorphic functions, if its reduction
modulo two is transcendental** (towards Li–Li–Qi–Sun, Theorem 4.6, for `G`): in every dimension,
transcendence of `G mod 2` over `𝔽₂[X]` excludes every relation with meromorphic coefficients.
The transcendence is proved in the paper through modular forms and is not formalized. -/
theorem not_meromorphic_relation_torus_free_energy_of_transcendental {d : ℕ} {G : ℤ⟦X⟧}
    (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → PowerSeries.X ^ N ∣
      (∑ B : Finset ((Fin d → ZMod L) × Fin d) with
        ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}),
          (PowerSeries.X : ℤ⟦X⟧) ^ #B) - G ^ (L ^ d))
    (htr : Transcendental (ZMod 2)[X] (G.map (Int.castRingHom (ZMod 2))))
    {P : (MeromorphicFunction ℂ)[X]} (hP : P ≠ 0) :
    ¬∀ᶠ z in 𝓝[≠] 0, ∑ j ∈ range (P.natDegree + 1),
      (P.coeff j).finitePart z *
        PowerSeries.sumComplex (G.map (Int.castRingHom ℚ)) z ^ j = 0 := by
  set g := G.map (Int.castRingHom ℚ) with hg
  have hg0 : PowerSeries.constantCoeff g = 1 := by
    rw [hg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one]
  have hode : PowerSeries.derivative (R := ℚ) g =
      g * PowerSeries.derivative (R := ℚ) (PowerSeries.logOf g) :=
    PowerSeries.derivative_eq_mul_derivative_logOf hg0
  obtain ⟨r, hr, C, hC⟩ := exists_norm_coeff_log_torus_free_energy_le d hG
    (PowerSeries.constantCoeff_logOf hg0) hode
  obtain ⟨s, hs, hsum⟩ := PowerSeries.exists_summable_norm_coeff_intCast_of_logOf hG0 hr
    (.of_nonneg_of_le (fun n => by positivity) hC (summable_geometric_two.mul_left C))
  exact PowerSeries.not_meromorphic_relation_of_transcendental_intCast hs hsum
    (PowerSeries.transcendental_of_transcendental_map_zmod 2 htr) hP

end Ising

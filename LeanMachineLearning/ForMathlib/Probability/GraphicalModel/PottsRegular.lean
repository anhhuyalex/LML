/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RegularZeroField
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsIsing
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsTransition

/-!
# The free entropy of the two-color ferromagnet on random regular graphs

For two colors the Potts ferromagnet is an Ising ferromagnet, so the theorem of Dembo and Montanari
gives Krzakala–Zdeborová (6.14) on uniform random `d`-regular graphs: the free entropy per vertex
converges to the Bethe free entropy (6.12) at a fixed point of belief propagation.

## Main results

* `Potts.ferromagnetFreeEntropy_two`: (6.12) for two colors is the Ising Bethe free entropy;
* `SimpleGraph.sum_potts_weight_eq_exp_mul_sum_isingEnergy`: the Potts partition function of two
  colors is an Ising one;
* `SimpleGraph.tendsto_sum_isRegularOfDegree_log_potts_two_div`: (6.14).
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace Potts

/-- **The free entropy (6.12) for two colors** is the Bethe free entropy of the Ising ferromagnet
of coupling `-β/2`, shifted by `-β d/4`: here `a = (1 + tanh h)/2` for a cavity field `h`. -/
theorem ferromagnetFreeEntropy_two (β h : ℝ) (d : ℕ) :
    ferromagnetFreeEntropy 2 (1 - exp (-β)) d ((1 + tanh h) / 2) =
      regularBethe (-β / 2) d 0 h - β * d / 4 := by
  set J := -β / 2 with hJ
  set m := tanh h with hm
  set t := tanh J * m with ht
  have ht1 : |t| < 1 := by
    rw [ht, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le).trans_lt
      (abs_tanh_lt_one _)
  set u := artanh t with hu
  have htu : tanh u = t := tanh_artanh (abs_lt.1 ht1)
  set c := exp J * cosh J with hc
  have hc0 : 0 < c := mul_pos (exp_pos _) (cosh_pos _)
  have hedge (x : ℝ) : 1 - (1 - exp (-β)) * ((1 + x) / 2) = c * (1 + tanh J * x) := by
    rw [one_sub_mul_eq_exp_mul_cosh_sinh, show -(β / 2) = J by rw [hJ]; ring,
      show β / 2 = -J by rw [hJ]; ring, cosh_neg, sinh_neg, hc, tanh_eq_sinh_div_cosh]
    have := (cosh_pos J).ne'
    field_simp
    ring
  have hpm (s : ℝ) (hs : tanh s = t ∨ tanh s = -t) :
      1 + tanh s = exp s / cosh s := by
    rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh]
    have := (cosh_pos s).ne'
    field_simp
  have hA : 1 - (1 - exp (-β)) * ((1 + m) / 2) = c / cosh u * exp u := by
    rw [hedge, ← ht, ← htu, hpm u (.inl htu)]
    ring
  have hB : 1 - (1 - exp (-β)) * ((1 - (1 + m) / 2) / (2 - 1)) = c / cosh u * exp (-u) := by
    have h1 : (1 - (1 + m) / 2) / (2 - 1) = (1 + -m) / 2 := by ring
    have h2 : 1 + tanh J * -m = 1 + tanh (-u) := by rw [tanh_neg, htu, ht, mul_neg]
    rw [h1, hedge, h2, hpm (-u) (.inr (by rw [tanh_neg, htu])), cosh_neg]
    ring
  have hC : 1 - (1 - exp (-β)) * (((1 + m) / 2) ^ 2 + (1 - (1 + m) / 2) ^ 2 / (2 - 1)) =
      c * (1 + tanh J * m ^ 2) := by
    rw [show ((1 + m) / 2) ^ 2 + (1 - (1 + m) / 2) ^ 2 / (2 - 1) = (1 + m ^ 2) / 2 by ring,
      hedge]
  have hC0 : 0 < 1 + tanh J * m ^ 2 := by
    have h1 : |tanh J * m ^ 2| < 1 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (abs_tanh_lt_one _).le)).trans_lt (abs_tanh_lt_one _)
    linarith [(abs_lt.1 h1).1]
  have hK : 0 < c / cosh u := div_pos hc0 (cosh_pos _)
  have hsum : (c / cosh u * exp u) ^ d + (2 - 1) * (c / cosh u * exp (-u)) ^ d =
      (c / cosh u) ^ d * (2 * cosh (d * u)) := by
    have h2 : 2 * cosh (d * u) = exp (d * u) + exp (-(d * u)) := by rw [cosh_eq]; ring
    rw [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul, h2, mul_neg]
    ring
  have hlogc : log c = J + log (cosh J) := by
    rw [hc, log_mul (exp_pos _).ne' (cosh_pos _).ne', log_exp]
  rw [ferromagnetFreeEntropy, regularBethe, hA, hB, hC, hsum,
    log_mul (pow_ne_zero _ hK.ne') (mul_pos two_pos (cosh_pos _)).ne', log_pow,
    log_div hc0.ne' (cosh_pos _).ne', log_mul hc0.ne' hC0.ne', hlogc, zero_add, ← hm, ← ht, ← hu]
  have hβ : β = -(2 * J) := by rw [hJ]; ring
  have htm : tanh J * m ^ 2 = t * m := by rw [ht]; ring
  rw [hβ, htm]
  ring

end Potts

namespace SimpleGraph

variable {κ : Type*} {l : Filter κ} {V : κ → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **The Potts partition function of two colors** is an Ising partition function of coupling
`-β/2`, up to the factor `exp (-β |E| / 2)`. -/
theorem sum_potts_weight_eq_exp_mul_sum_isingEnergy {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hΛ : Fintype.card Λ = 2) (β : ℝ) :
    ∑ s : W → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => exp (-(β *
        if s i = s j then 1 else 0)), fun i j => by simp only [eq_comm]⟩ e =
      exp (-β / 2 * #G.edgeFinset) *
        ∑ x, exp (G.isingEnergy (fun _ => 0) (fun _ => -β / 2) x) := by
  obtain ⟨f⟩ : Nonempty (Λ ≃ ℤˣ) := Fintype.card_eq.1 (by rw [hΛ, Fintype.card_units_int])
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (.refl W) f) _ _ fun s => ?_
  have h : -β / 2 * #G.edgeFinset = ∑ _e ∈ G.edgeFinset, -β / 2 := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  simp only [isingEnergy_apply, zero_mul, sum_const_zero, zero_add, h]
  rw [← exp_add, ← sum_add_distrib, exp_sum]
  refine prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk, Sym2.map_mk, Sym2.mul_mk, Equiv.arrowCongr_apply, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_apply, id_eq]
    refine congrArg exp ?_
    have hf : s i = s j ↔ f (s i) = f (s j) := f.injective.eq_iff.symm
    simp only [hf]
    rcases Int.units_eq_one_or (f (s i)) with hi | hi <;>
      rcases Int.units_eq_one_or (f (s j)) with hj | hj <;>
      norm_num [hi, hj]

/-- `log Z` of the two-color Potts model on a `d`-regular graph is the Ising one shifted by
`-β d |V| / 4`. -/
private theorem log_sum_potts_weight_of_isRegularOfDegree {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {G : SimpleGraph W} [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (hΛ : Fintype.card Λ = 2) (β : ℝ) :
    log (∑ s : W → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v =>
        exp (-(β * if s u = s v then 1 else 0)), fun u v => by simp only [eq_comm]⟩ e) =
      -(β * d / 4) * Fintype.card W +
        log (∑ x, exp (G.isingEnergy (fun _ => 0) (fun _ => -β / 2) x)) := by
  have hE : (2 : ℝ) * #G.edgeFinset = Fintype.card W * d := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => hG v, sum_const, card_univ, smul_eq_mul] at h1
    exact_mod_cast h1.symm
  rw [sum_potts_weight_eq_exp_mul_sum_isingEnergy G hΛ,
    log_mul (exp_pos _).ne' (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne', log_exp]
  congr 1
  linear_combination -(β / 4) * hE

/-- The largest cavity field of the ferromagnet gives a belief propagation fixed point (6.11) of
the two-color Potts model. -/
private theorem ising_cavity_fixedPt {d : ℕ} (hd1 : 1 ≤ d) {β u : ℝ} (hβ : β < 0)
    (hu : artanh (tanh (-β / 2) * tanh (((d : ℝ) - 1) * u)) = u) :
    let a := (1 + tanh (((d : ℝ) - 1) * u)) / 2
    (1 - (1 - exp (-β)) * a) ^ (d - 1) / ((1 - (1 - exp (-β)) * a) ^ (d - 1) +
      (1 - (1 - exp (-β)) * (1 - a)) ^ (d - 1)) = a := by
  intro a
  set h := ((d : ℝ) - 1) * u with hh
  have hm : |tanh h| ≤ 1 := (abs_tanh_lt_one h).le
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hfix : tanh h = -tanh (((d - 1 : ℕ) : ℝ) * artanh (tanh h * tanh (β / 2))) := by
    have h1 : tanh h * tanh (β / 2) = -(tanh (-β / 2) * tanh h) := by
      rw [show β / 2 = -(-β / 2) by ring, tanh_neg]
      ring
    rw [h1, artanh_neg_eq_neg_artanh, hu, mul_neg, tanh_neg, neg_neg, hcast]
  have h2 := (Potts.ising_bp_iff β (tanh h) hm (d - 1)).2 hfix
  have hθ : 1 - exp (-β) ≤ 0 := sub_nonpos.2 (one_le_exp (neg_nonneg.2 hβ.le))
  have hlt := abs_lt.1 (abs_tanh_lt_one h)
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < 1 - (1 - exp (-β)) * x := by
    linarith only [mul_nonpos_of_nonpos_of_nonneg hθ hx]
  have hA : 0 < 1 - (1 - exp (-β)) * a := hpos a (by simp only [a]; linarith only [hlt.1])
  have hB : 0 < 1 - (1 - exp (-β)) * (1 - a) :=
    hpos (1 - a) (by simp only [a]; linarith only [hlt.2])
  rw [div_eq_iff (add_pos (pow_pos hA _) (pow_pos hB _)).ne']
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, div_one] at h2
  exact h2.symm

open Classical in
/-- **The Bethe free entropy of the two-color ferromagnet is exact** on uniform random `d`-regular
graphs (6.14): the average of `log Z / n` tends to (6.12) at a fixed point `a` of belief
propagation (6.11). -/
theorem tendsto_sum_isRegularOfDegree_log_potts_two_div [l.IsCountablyGenerated] {d : ℕ}
    (hd1 : 1 ≤ d) (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) (hΛ : Fintype.card Λ = 2) {β : ℝ}
    (hβ : β < 0) :
    ∃ a : ℝ, (1 - (1 - exp (-β)) * a) ^ (d - 1) / ((1 - (1 - exp (-β)) * a) ^ (d - 1) +
          (1 - (1 - exp (-β)) * (1 - a)) ^ (d - 1)) = a ∧
      Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d,
          log (∑ s : V i → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => exp (-(β *
            if s u = s v then 1 else 0)), fun u v => by simp only [eq_comm]⟩ e)) /
        (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i)))
        l (𝓝 (Potts.ferromagnetFreeEntropy 2 (1 - exp (-β)) d a)) := by
  set J := -β / 2 with hJdef
  have hJ : 0 < J := by rw [hJdef]; linarith
  obtain ⟨u, hu, hlim⟩ :=
    exists_tendsto_sum_isRegularOfDegree_log_partition_zero_field hd1 hn hev hJ
  set h := ((d : ℝ) - 1) * u
  refine ⟨(1 + tanh h) / 2, ?_, ?_⟩
  · exact ising_cavity_fixedPt hd1 hβ (hJdef ▸ hu.1.2)
  · have hH : ∀ᶠ i in l, Even (Fintype.card (V i × Fin d)) := by simpa using hev
    have hdeg (i : κ) (v : V i) : #{x : V i × Fin d | x.1 = v} = d := by
      rw [card_filter_univ_fst_eq, Fintype.card_fin]
    obtain ⟨c, hc, hS⟩ := Finpartition.Pairing.exists_mul_card_le_card_filter_isRegularOfDegree
      (l := l) (fun i => (Prod.fst : V i × Fin d → V i)) hdeg hd1 hn hH
    have hpos := Finpartition.Pairing.eventually_card_pos (H := fun i => V i × Fin d) hn hH
    rw [Potts.ferromagnetFreeEntropy_two, ← hJdef, sub_eq_neg_add]
    refine (hlim.const_add _).congr' ?_
    filter_upwards [hS, hpos] with i hi hp
    have hne : 0 < #{G : SimpleGraph (V i) | G.IsRegularOfDegree d} := by
      have h1 := (mul_pos hc hp.1).trans_le hi
      obtain ⟨P, hP⟩ := card_pos.1 (Nat.cast_pos.1 h1)
      exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, by convert (mem_filter.1 hP).2⟩⟩
    set R := ({G : SimpleGraph (V i) | G.IsRegularOfDegree d} : Finset (SimpleGraph (V i)))
    have hN := hp.2
    have hR : (0 : ℝ) < #R := Nat.cast_pos.2 hne
    have : Nonempty (V i) := Fintype.card_pos_iff.1 (Nat.cast_pos.1 hN)
    have hterm : ∀ G ∈ R, log (∑ s : V i → Λ, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v =>
          exp (-(β * if s u = s v then 1 else 0)), fun u v => by simp only [eq_comm]⟩ e) =
        -(β * d / 4) * Fintype.card (V i) +
          log (∑ x, exp (G.isingEnergy (fun _ => 0) (fun _ => J) x)) := fun G hG =>
      log_sum_potts_weight_of_isRegularOfDegree (mem_filter.1 hG).2 hΛ β
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    field_simp

end SimpleGraph

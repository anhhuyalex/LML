/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsOverlapFluctuation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProductObservable
public import LeanMachineLearning.ForMathlib.Probability.Moments.QuenchedProductConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsAverageMeasurability

/-!
# Asymptotic independence of the spins for product observables (Theorem 6.7.8, core step)

Talagrand's Theorem 6.7.8 says that, for the diluted model with unbounded concave marks, finitely
many spins can be treated as independent both for the Gibbs measure and for the disorder. After
the reductions to a monomial `V` (6.194) and to observables `U_j = ∏_s f_{s,j}(σ_s)` (6.198), the
proof rewrites the quenched product `E ∏_j ⟨U_j⟩^{m_j}` as an expectation for `m = ∑ m_j` replicas
(`integral_prod_replicas_eq_prod_pow`, from the independence of the replicas), averages over the
sites to get the product `⟨∏_s R_s⟩` of the overlaps `R_s = N⁻¹ ∑_i ∏_ℓ g_{s,ℓ}(σ_i^ℓ)`
(`integral_prod_overlaps_eq`, (6.199)-(6.200)) and replaces each `R_s` by `E ⟨R_s⟩` by
Proposition 6.7.5 (`abs_integral_integral_prod_sub_prod_le`), which gives (6.201)-(6.202) with the
rate `N^{-1/4}` (`exists_abs_avg_prod_sub_prod_le`).

The statement here is the version averaged over the sites: the book's "by symmetry among sites,
for any distinct indices `i_1, ..., i_n` ..." is replaced by the average over all tuples of sites.
For tuples with repeated sites the identity (6.199) is true as well (the replicas are independent
for any sites), so neither the counting of coinciding indices (6.200) nor any invariance of the
mark law is needed; the symmetric form is a corollary under exchangeability of the sites.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function

universe u1 u2 u3 v

namespace SpinGlasses

variable {ι : Type u1} {T : Type v} [Fintype ι] [LinearOrder ι]

open scoped NNReal

section Fixed

variable {J S : Type*} [Fintype J] (m : J → ℕ)

/-- **Product of the Gibbs averages of the replicas.** For the Gibbs measure of `κ = Σ_j Fin (m j)`
replicas and the sites `i : S → ι`, the expectation of the product over replicas and slots of
`f ℓ.1 s (σ_{i s}^ℓ)` is the product over `j` of `(∫ ∏_s f j s (τ_{i s}) d G¹)^{m j}`, with `G¹`
the one-replica Gibbs measure. -/
theorem integral_prod_replicas_eq_prod_pow [Fintype S] {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    (f : J → S → ℝ → ℝ) (i : S → ι) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    ∫ σ : ι → (Σ j, Fin (m j)) → ℝ, ∏ l, ∏ s, f l.1 s (σ (i s) l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : (Σ j, Fin (m j)) => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω) =
      ∏ j, (∫ τ : ι → ℝ, ∏ s, f j s (τ (i s))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j := by
  have h := integral_prod_comp_transpose_tilted (ι := ι) (κ := Σ j, Fin (m j)) (gaussianReal 0 w)
    (E := dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))
    (fun l τ => ∏ s, f l.1 s (τ (i s)))
  rw [Fintype.prod_sigma] at h
  rw [show replicaEnergy p θ ω = fun σ : ι → (Σ j, Fin (m j)) → ℝ => ∑ l,
    dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l from rfl]
  simpa [Finset.prod_const] using h

omit [LinearOrder ι] in
/-- The overlap of the product observables is bounded and measurable. -/
theorem measurable_abs_overlap_prod {f : J → S → ℝ → ℝ} (hfm : ∀ j s, Measurable (f j s))
    (s : S) :
    Measurable (fun σ : ι → (Σ j, Fin (m j)) → ℝ =>
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l.1 s (σ i l)) := by
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_prod _ fun l _ =>
    (hfm _ _).comp ((measurable_pi_apply l).comp (measurable_pi_apply i))).const_mul _

/-- The product over replicas and slots of the observables is bounded by `(D ^ |S|) ^ |κ|` and
integrable for the replica Gibbs measure. -/
theorem integrable_prod_replicas [Fintype S] {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    [MeasurableSpace T] (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    {f : J → S → ℝ → ℝ} {D : ℝ} (hfm : ∀ j s, Measurable (f j s)) (hb : ∀ j s x, |f j s x| ≤ D)
    (i : S → ι) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    Integrable (fun σ : ι → (Σ j, Fin (m j)) → ℝ => ∏ l, ∏ s, f l.1 s (σ (i s) l))
      ((Measure.pi fun _ : ι => Measure.pi fun _ : (Σ j, Fin (m j)) => gaussianReal 0 w).tilted
        (replicaEnergy p θ ω)) := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : ι => Measure.pi fun _ :
      (Σ j, Fin (m j)) => gaussianReal 0 w).tilted (replicaEnergy p θ ω)) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_replicaEnergy hθm' ω).aemeasurable
      (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
  refine Integrable.of_bound (Finset.measurable_prod _ fun l _ => Finset.measurable_prod _
    fun s _ => (hfm _ _).comp ((measurable_pi_apply l).comp (measurable_pi_apply (i s)))
      ).aestronglyMeasurable ((D ^ Fintype.card S) ^ Fintype.card (Σ j, Fin (m j)))
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ l, |∏ s, f l.1 s (σ (i s) l)| ≤ ∏ _l : (Σ j, Fin (m j)), D ^ Fintype.card S :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => by
          rw [Finset.abs_prod]
          calc ∏ s, |f l.1 s (σ (i s) l)| ≤ ∏ _s : S, D :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => hb _ _ _
            _ = _ := by simp
    _ = _ := by simp

/-- **The product of the overlaps `R_s` is the average over the site tuples (6.199)-(6.200).**
`⟨∏_s R_s⟩ = N^{-|S|} ∑_{i : S → ι} ∏_j (∫ ∏_s f j s (τ_{i s}) d G¹)^{m j}` for
`R_s σ = N⁻¹ ∑_i ∏_ℓ f ℓ.1 s (σ_i^ℓ)`: expand the product of sums over the site tuples and use
the independence of the replicas. -/
theorem integral_prod_overlaps_eq [Fintype S] [DecidableEq S] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    [MeasurableSpace T] (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    {f : J → S → ℝ → ℝ} {D : ℝ} (hfm : ∀ j s, Measurable (f j s)) (hb : ∀ j s x, |f j s x| ≤ D)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    ∫ σ : ι → (Σ j, Fin (m j)) → ℝ, ∏ s, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l.1 s (σ i l))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : (Σ j, Fin (m j)) => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω) =
      ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ i : S → ι,
        ∏ j, (∫ τ : ι → ℝ, ∏ s, f j s (τ (i s))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j := by
  have e : ∀ σ : ι → (Σ j, Fin (m j)) → ℝ,
      ∏ s, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l.1 s (σ i l)) =
        ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S *
          ∑ i : S → ι, ∏ l, ∏ s, f l.1 s (σ (i s) l) := fun σ => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.prod_comm
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_prod_replicas_eq_prod_pow m f i ω
  · exact fun i _ => integrable_prod_replicas m hθm hθ0 hfm hb i ω

/-- **The Gibbs average of one overlap (end of the proof of Theorem 6.7.8).**
`⟨R_s⟩ = N⁻¹ ∑_i ∏_j (∫ f j s (τ_i) d G¹)^{m j}`. -/
theorem integral_overlap_eq {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    [MeasurableSpace T] (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    {f : J → S → ℝ → ℝ} {D : ℝ} (hfm : ∀ j s, Measurable (f j s)) (hb : ∀ j s x, |f j s x| ≤ D)
    (s : S) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    ∫ σ : ι → (Σ j, Fin (m j)) → ℝ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l.1 s (σ i l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : (Σ j, Fin (m j)) => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ∏ j, (∫ τ : ι → ℝ, f j s (τ i)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j := by
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := integral_prod_replicas_eq_prod_pow (S := Unit) (θ := θ) (w := w) m
      (fun j _ => f j s) (fun _ => i) ω
    simpa using h
  · intro i _
    have h := integrable_prod_replicas (S := Unit) (w := w) m hθm hθ0 (f := fun j _ => f j s)
      (fun j _ => hfm j s) (fun j _ x => hb j s x) (fun _ => i) ω
    simpa using h

/-- The quenched product of powers of Gibbs averages of bounded observables is integrable in the
disorder. -/
theorem integrable_prod_pow_integral {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    [MeasurableSpace T] (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    {F : J → (ι → ℝ) → ℝ} {B : ℝ} (hFm : ∀ j, Measurable (F j)) (hFb : ∀ j τ, |F j τ| ≤ B)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsFiniteMeasure P] :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∏ j, (∫ τ : ι → ℝ, F j τ ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j) P := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  refine Integrable.of_bound (Finset.measurable_prod _ fun j _ =>
    (measurable_integral_tilted_dilutedEnergy p hθm (hFm j) _).pow_const _).aestronglyMeasurable
    (∏ j, |B| ^ m j) (ae_of_all _ fun ω => ?_)
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : ι => gaussianReal 0 w).tilted
      (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm' _ _).aemeasurable
      (C := 0) (ae_of_all _ fun σ => Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ =>
        hθ0 _ _)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have := norm_integral_le_of_norm_le_const (μ := (Measure.pi fun _ : ι => gaussianReal 0 w).tilted
    (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) (f := F j) (C := B)
    (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact hFb j τ)
  have h2 : ‖∫ τ : ι → ℝ, F j τ ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
      (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))‖ ≤ B := by simpa using this
  exact h2.trans (le_abs_self B) |> fun h => by simpa using h

end Fixed

section Main

variable {J : Type u2} {S : Type*} [Fintype J] [Fintype S] [DecidableEq S]

/-- **Theorem 6.7.8 for monomials of products (6.194)-(6.202), averaged over the sites.**
Let `f j s` be `C²` with `|f j s^{(k)}| ≤ D` for `k ≤ 2`, and `m : J → ℕ`. For site tuples
`i : S → ι` let `a_j(ω, i) = ⟨∏_s f j s (σ_{i s})⟩_ω`. Then the average over `i` of the disorder
average
`E ∏_j a_j(ω, i)^{m j}` is `K / N^{1/4}`-close to
`∏_s (N⁻¹ ∑_i E ∏_j ⟨f j s (σ_i)⟩_ω^{m j})`, the decoupled quantity of (6.202), where every slot has
its own disorder and its own uniformly chosen site. -/
theorem exists_abs_avg_prod_sub_prod_le {p : ℕ} (hp : 1 ≤ p) [MeasurableSpace T]
    {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) (m : J → ℕ)
    {f : J → S → ℝ → ℝ} {D : ℝ} (hf : ∀ j s, ContDiff ℝ 2 (f j s)) (hb : ∀ j s x, |f j s x| ≤ D)
    (hd : ∀ j s x, |deriv (f j s) x| ≤ D) (hdd : ∀ j s x, |deriv (deriv (f j s)) x| ≤ D)
    {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      abs (((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ i : S → ι,
          ∫ ω, ∏ j, (∫ τ : ι → ℝ, ∏ s, f j s (τ (i s))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j
            ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
        ∏ s, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ∫ ω, ∏ j, (∫ τ : ι → ℝ, f j s (τ i)
            ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j
            ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)))) ≤
        K / √(√(Fintype.card ι : ℝ)) := by
  have hfm : ∀ j s, Measurable (f j s) := fun j s => (hf j s).continuous.measurable
  have hK := fun s => exists_integral_integral_sq_sub_integral_overlap_le_div_sqrt.{u1, u2, v} hp
    hθm hθc hA hθ0 ν hM hw (f := fun l : Σ j, Fin (m j) => f l.1 s) (D := D)
    (fun l => hf _ _) (fun l x => hb _ _ x) (fun l x => hd _ _ x) (fun l x => hdd _ _ x) hγ₀
  choose K hK0 hK using hK
  set Cb : ℝ := |D| ^ Fintype.card (Σ j, Fin (m j)) with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨Cb ^ (Fintype.card S - 1) * ∑ s, √(K s), by positivity, fun ι _ _ hN lam hlam => ?_⟩
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hP
  set G : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → Measure (ι → (Σ j, Fin (m j)) → ℝ) :=
    fun ω => (Measure.pi fun _ : ι => Measure.pi fun _ : (Σ j, Fin (m j)) =>
      gaussianReal 0 w).tilted (replicaEnergy p θ ω) with hG
  have hGp : ∀ ω, IsProbabilityMeasure (G ω) := fun ω =>
    isProbabilityMeasure_tilted_of_ae_le (measurable_replicaEnergy hθm' ω).aemeasurable
      (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
  set R : S → (ι → (Σ j, Fin (m j)) → ℝ) → ℝ := fun s σ =>
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l.1 s (σ i l) with hR
  have hRm : ∀ s, Measurable (R s) := fun s => measurable_abs_overlap_prod m hfm s
  have hRb : ∀ s σ, |R s σ| ≤ Cb := fun s σ => by
    rw [hR]
    simp only
    rw [abs_mul, abs_inv, abs_of_pos hNr]
    calc (Fintype.card ι : ℝ)⁻¹ * |∑ i, ∏ l, f l.1 s (σ i l)|
        ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * Cb) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |∑ i, ∏ l, f l.1 s (σ i l)| ≤ ∑ i, |∏ l, f l.1 s (σ i l)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : ι, Cb := Finset.sum_le_sum fun i _ => by
              have h1 := abs_prod_le_pow_card_of_abs_le (f := fun l : Σ j, Fin (m j) => f l.1 s)
                (D := D) (fun l x => hb _ _ x) (σ i)
              refine h1.trans ?_
              have h2 : 0 ≤ D ^ Fintype.card (Σ j, Fin (m j)) := (abs_nonneg _).trans h1
              calc D ^ Fintype.card (Σ j, Fin (m j)) ≤ |D ^ Fintype.card (Σ j, Fin (m j))| :=
                    le_abs_self _
                _ = Cb := by rw [hCb, abs_pow]
            _ = _ := by simp
      _ = Cb := by field_simp
  have hmain := abs_integral_integral_prod_sub_prod_le (P := P) (G := G)
    (fun g hg => measurable_integral_tilted_disorder (measurable_replicaEnergy_uncurry hθm) hg)
    (X := R) (C := Cb) hRm hRb (v := fun s => K s / √(Fintype.card ι : ℝ))
    (fun s => hK s ι hN lam hlam)
  have hfi : ∀ (i : S → ι), Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∏ j, (∫ τ : ι → ℝ, ∏ s, f j s (τ (i s))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j) P := fun i =>
    integrable_prod_pow_integral m hθm hθ0 (B := D ^ Fintype.card S)
      (F := fun j τ => ∏ s, f j s (τ (i s)))
      (fun j => Finset.measurable_prod _ fun s _ => (hfm j s).comp (measurable_pi_apply (i s)))
      (fun j τ => abs_prod_le_pow_card_of_abs_le (f := f j) (D := D) (fun s x => hb j s x)
        (fun s => τ (i s))) P
  have h1 : ∫ ω, ∫ σ, ∏ s, R s σ ∂G ω ∂P = ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S *
      ∑ i : S → ι, ∫ ω, ∏ j, (∫ τ : ι → ℝ, ∏ s, f j s (τ (i s))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j ∂P := by
    have e : ∀ ω, ∫ σ, ∏ s, R s σ ∂G ω = ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S *
        ∑ i : S → ι, ∏ j, (∫ τ : ι → ℝ, ∏ s, f j s (τ (i s))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j := fun ω =>
      integral_prod_overlaps_eq m hθm hθ0 hfm hb ω
    simp_rw [e]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hfi i]
  have hsi : ∀ (s : S), ∀ i : ι, Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∏ j, (∫ τ : ι → ℝ, f j s (τ i)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j) P := fun s i =>
    integrable_prod_pow_integral m hθm hθ0 (B := D) (F := fun j τ => f j s (τ i))
      (fun j => (hfm j s).comp (measurable_pi_apply i)) (fun j τ => hb j s _) P
  have h2 : ∀ s, ∫ ω, ∫ σ, R s σ ∂G ω ∂P = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ∫ ω, ∏ j, (∫ τ : ι → ℝ, f j s (τ i)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j ∂P := fun s => by
    have e : ∀ ω, ∫ σ, R s σ ∂G ω = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ∏ j, (∫ τ : ι → ℝ, f j s (τ i)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 w).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) ^ m j := fun ω =>
      integral_overlap_eq m hθm hθ0 hfm hb s ω
    simp_rw [e]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hsi s i]
  rw [h1] at hmain
  simp_rw [h2] at hmain
  refine hmain.trans (le_of_eq ?_)
  have e3 : ∀ s, √(K s / √(Fintype.card ι : ℝ)) = √(K s) / √(√(Fintype.card ι : ℝ)) :=
    fun s => Real.sqrt_div (hK0 s) _
  simp_rw [e3]
  rw [← Finset.sum_div, ← mul_div_assoc]


end Main

end SpinGlasses

# Literature

Downloaded 17 December 2026 for the plan "Plan for M14 and M12: Ising perceptron and AT line".
arXiv identifiers are in the file names.

## M12_AT_line

| File | Why it is here |
| --- | --- |
| Lopatto_2026_RS_up_to_AT_line_2604.11921.pdf | The M12 target: RS for alpha(beta,h) <= 1, h > 0, via the Parisi measure (14 pp.) |
| Kusuoka_Nakajima_2026_quantitative_RS_AT_region_2608.23413.pdf | Quantitative RS on compact subsets of the strict AT region; already formalized in Lean (njimaMath/research_public/RSAT) |
| Jagannath_Tobasco_2017_phase_diagram_mixed_pspin_1504.02731.pdf | First-order optimality conditions for Parisi measures (Lopatto's Prop. 2.3) |
| Jagannath_Tobasco_2016_dynamic_programming_Parisi_functional_1502.04398.pdf | Weak solutions of the Parisi PDE (Lopatto's Prop. 2.1) |
| Auffinger_Chen_2015_Parisi_formula_unique_minimizer_1402.5132.pdf | Strict convexity and uniqueness of the Parisi minimizer; stochastic-control representation |
| Auffinger_Chen_2015_properties_of_Parisi_measures_1303.3573.pdf | Parisi PDE regularity, properties of Parisi measures |
| Chen_2021_AT_line_centered_Gaussian_field_2103.04802.pdf | AT line is sharp for a centred Gaussian field |
| Guerra_2006_RS_region_AT_line_cond-mat_0604674.pdf | Quadratic replica coupling; RS up to the AT line conditionally |
| Brennecke_Yau_2022_RS_formula_revisited_2109.07354.pdf | RS in a region strictly inside the AT region |
| Mourrat_Schertzer_2026_local_nature_AT_line_2602.04383.pdf | Generalized AT criterion fails for mixed p-spin |
| Lopatto_2026_full_RSB_SK_2607.11756.pdf | Follow-on target: full RSB at h = 0 |
| Lopatto_2026_Parisi_measure_external_field_2610.00127.pdf | Follow-on: structure of the Parisi measure with h > 0 |

## M14_Ising_perceptron

| File | Why it is here |
| --- | --- |
| OpenAI_2026_free_energy_Ising_random_perceptron.pdf | The M14 target: Parisi-type formula for every bounded Borel log-potential |
| OpenAI_2026_free_energy_spherical_random_perceptron.pdf | Companion paper; its main theorem is Lean-formalized in openai/math |
| OpenAI_222_perceptron_lean_scope.md | OpenAI's statement of what their Lean code covers |
| OpenAI_IsingFiniteness_comparator.lean.txt | OpenAI's Lean statement of finiteness of the Ising variational value (renamed .txt so Lake never builds it) |
| Chen_Mourrat_2026_HJ_equations_perceptron_models_2611.20870.pdf | Hopf-type formula; proves the limit for Gaussian-mixture activations |
| Bolthausen_Nakajima_Sun_Xu_2022_Gardner_formula_small_densities_2111.02855.pdf | RS formula at small density, via AMP |
| Nakajima_2025_uniqueness_RS_saddle_Ising_perceptron_2512.23195.pdf | RS saddle point uniqueness; Lean-formalized (njimaMath/research_public/perceptronFixed) |
| Ding_Sun_2019_capacity_lower_bound_Ising_perceptron_1809.07742.pdf | Capacity lower bound |
| Huang_2024_capacity_threshold_Ising_perceptron_2404.18902.pdf | Capacity upper bound |
| Shmalo_2026_Ising_perceptron_capacity_numerical_conditions_2607.11010.pdf | Computer-assisted check of the numerical conditions |
| Franchini_Concetti_Bardella_2026_constructive_cavity_Ising_perceptron_2610.39141.pdf | Formal cavity derivation of the same functional |
| Panchenko_2018_vector_spins_synchronization_1512.04441.pdf | Synchronization, used in the OpenAI upper bound |
| Panchenko_2014_Parisi_formula_mixed_pspin_1112.4409.pdf | Template proof already formalized in LML |
| FuSohn_2026_Parisi_formula_Ising_spherical_perceptrons_hexagon2610.00154.pdf | Second M14 proof (70 pp., AI-assisted): Guerra-interpolation upper bound, cavity in M and N, Lipschitz random potentials, synchronization |
| Mourrat_2020_nonconvex_interactions_2004.01679.pdf | Contact-point supersolution strategy, used in the OpenAI upper bound |

Fu & Sohn's preprint (hexagonmath.org/2610.00154v1) was added by hand on 17 December 2026; hexagonmath.org is not on the session's network allowlist.

## Zdeborova_ch9

Downloaded 22 December 2026 for the proof plans in the blueprint remarks
`rem:inference-zk:plan-overlap` and `rem:inference-zk:plan-state-evolution`.

| File | Why it is here |
| --- | --- |
| Barbier_2020_overlap_concentration_1904.02808.pdf | Overlap concentration in Bayesian inference by a Gaussian side channel |
| Lelarge_Miolane_2019_symmetric_lowrank_1611.03888.pdf | Symmetric low-rank estimation; overlap concentration by revealed coordinates |
| Feng_Venkataramanan_Rush_Samworth_2022_unifying_tutorial_AMP_2105.02180.pdf | State evolution with a complete proof by Gaussian conditioning (Theorem 2.1) |
| Montanari_Venkataramanan_2021_lowrank_AMP_1711.01682.pdf | AMP for spiked matrices |
| Berthier_Montanari_Nguyen_2019_state_evolution_nonseparable_1708.03950.pdf | State evolution for non-separable denoisers |

## Gardner_Hopfield

For the plan `docs/Gardner_Hopfield_plan.md`.

| File | Why it is here |
| --- | --- |
| Agliari_Barra_Bianco_Fachechi_Pallara_2026_Hopfield_infinite_volume_limit_RS_s00023-026-01770-4.pdf | Replica-symmetric free energy of the Hopfield model for all loads and temperatures, conditional on fourth-moment self-averaging of the overlaps; compare with stage H2 (Ann. Henri Poincaré, open access, added 23 December 2026) |

## Particle_systems

Added 23 December 2026. Sources of the chapter "Interacting Particle Systems" of the blueprint
(`blueprint/src/chapters/particle_systems.tex`) and of `ForMathlib/Dynamics/MeanField`.

| File | Why it is here |
| --- | --- |
| Sznitman_1991_topics_in_propagation_of_chaos_LNM1464.pdf | The standard lecture notes (Saint-Flour XIX, Lecture Notes in Math. 1464, pp. 165-251), added by hand. Chapter I: coupling (Theorem 1.4), definition of chaos (Definition 2.1), equivalence with convergence of the empirical measures (Proposition 2.2), images of chaotic laws (Proposition 2.4) |
| Golse_2013_mean_field_limit_large_particle_systems_1301.5494.pdf | Mean-field flow (Theorem 1.3.2), Dobrushin's estimate (Theorem 1.4.3), chaos (Theorems 1.6.2, 1.6.3) |
| Chaintron_Diez_2022_propagation_of_chaos_review_I_2203.00446.pdf | Definition of chaos (3.18), tuples (Lemma 3.11), Sznitman's characterization (Lemma 3.19) |
| Chaintron_Diez_2022_propagation_of_chaos_review_II_2106.14812.pdf | Coupling methods (Theorem 3.1) |
| Geshkovski_Letrouit_Polyanskiy_Rigollet_2025_transformers_2312.10794.pdf | Self-attention dynamics on the sphere, clustering in a hemisphere (Lemma 6.4) |

Original papers that are **not** here and were not read; the results are quoted through the reviews above:

- R. L. Dobrushin, *Vlasov equations*, Funktsional. Anal. i Prilozhen. 13:2 (1979), 48-58; English translation Funct.
  Anal. Appl. 13 (1979), 115-123, doi:10.1007/BF01077243. Russian text: https://www.mathnet.ru/eng/faa1898
- M. Kac, *Foundations of kinetic theory*, Proc. Third Berkeley Symposium, vol. III (1956), 171-197.

## Associative_memories

Added 23 December 2026. Sources of the section on dense associative memories in
`blueprint/src/chapters/spinglasses_talagrand_hopfield.tex`.

| File | Why it is here |
| --- | --- |
| Demircigil_et_al_2017_associative_memory_huge_storage_1702.01929.pdf | Polynomial and exponential interactions, Theorems 1.1 to 1.3 |
| Lucibello_Mezard_2024_dense_associative_memories_2304.14964.pdf | Random energy model with a general large deviation function, retrieval thresholds |

Ramsauer et al., *Hopfield networks is all you need*, arXiv:2008.02217 (energy, update rule, Theorems 1 and 2), was
read but is not stored here because the file has 16 MB.

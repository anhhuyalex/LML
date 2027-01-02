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
| Auffinger_Chen_2017_Parisi_formula_ground_state_energy_1606.05335.pdf | Parisi formula for the ground-state energy of the mixed p-spin model |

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
| Stojnic_2023_binary_perceptrons_capacity_fl_RDT_2312.00073.pdf | Capacity 0.8330786 from a Gaussian comparison method, with a numerical evaluation; cited in `rem:pp:certified-novelty` |
| Stojnic_2013_discrete_perceptrons_1306.4375.pdf | The replica-symmetric prediction is an upper bound for ±1 perceptrons; cited in `rem:pp:certified-novelty` |
| Franchini_Concetti_Bardella_2026_constructive_cavity_Ising_perceptron_2610.39141.pdf | Formal cavity derivation of the same functional |
| Panchenko_2018_vector_spins_synchronization_1512.04441.pdf | Synchronization, used in the OpenAI upper bound |
| Panchenko_2014_Parisi_formula_mixed_pspin_1112.4409.pdf | Template proof already formalized in LML |
| FuSohn_2026_Parisi_formula_Ising_spherical_perceptrons_hexagon2610.00154.pdf | Second M14 proof (70 pp., AI-assisted): Guerra-interpolation upper bound, cavity in M and N, Lipschitz random potentials, synchronization |
| Mourrat_2020_nonconvex_interactions_2004.01679.pdf | Contact-point supersolution strategy, used in the OpenAI upper bound |
| Obuchi_Kabashima_2009_weight_space_structure_Ising_perceptron_0910.2281.pdf | Finite replica number in the Ising perceptron; (34) with n = 0 is cited in the perceptron chapter |
| Zhao_Qiu_Xie_Huang_2022_algorithmic_instability_and_RSB_2111.13302.pdf | Physics paper: an algorithmic instability equals the RS instability of the binary perceptron |
| Chen_Mourrat_2026_free_energy_nonconvex_vector_spin_glasses_2311.08980.pdf | Free energy of vector spin glasses with non-convex interactions |
| Issa_2024_permutation_invariant_optimizers_Parisi_formula_2407.13846.pdf | Uniqueness of optimizers for permutation-invariant models; listed in `docs/Gardner_G4_second_reading.md`, not read in full |
| Montanari_Zhou_2026_RSB_algorithmic_thresholds_ERM_multi_index_2606.28573.pdf | Replica symmetry breaking in empirical risk minimization; for comparison with the exactness criterion for convex activations |
| Huang_Sellke_Sun_2026_algorithmic_threshold_projection_pursuit_I_2608.29416.pdf | Algorithmic thresholds; listed in `docs/Gardner_G4_second_reading.md`, not read in full |
| Du_Gong_Huang_Li_2026_free_energy_fluctuations_symmetric_perceptron_2610.31736.pdf | Fluctuations of the free energy for even activations; listed in `docs/Gardner_G4_second_reading.md`, not read in full |
| Aronow_Lopatto_2026_overlap_structure_mixed_even_pspin_2609.17442.pdf | Added 29 December, preprint: the limit law of all overlaps for SK and mixed even p-spin models without a perturbation (roadmap step 62; M14/M12 plan, item K). Statements and part of Section 3 read, not the proofs |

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
| Dembo_Montanari_2010_Ising_locally_tree_like_graphs_0804.4726.pdf | Ising models on locally tree-like graphs; compared in the blueprint chapters on Zdeborova |
| Bayati_Montanari_2011_dynamics_of_message_passing_1001.3448.pdf | The original proof of state evolution for AMP |
| Miolane_2018_low_rank_nonsymmetric_1702.00473.pdf | Limits of low-rank matrix estimation, non-symmetric case |
| Barbier_Macris_2019_adaptive_interpolation_1705.02780.pdf | The adaptive interpolation method; also cited in the Shcherbina-Tirozzi chapter |
| Barbier_Krzakala_Macris_Miolane_Zdeborova_2019_optimal_errors_GLM_1708.03395.pdf | Free energy and overlap for generalized linear models with a planted signal |
| Guntuboyina_Leeb_2009_concentration_spectral_measure_Wishart_0810.2753.pdf | Concentration of the spectral measure of Wishart matrices |
| Aldous_Bandyopadhyay_2005_max_type_recursive_distributional_equations_math_0401388.pdf | Recursive distributional equations; the contraction method (Lemma 5) |

## Gardner_Hopfield

For the plan `docs/Gardner_Hopfield_plan.md`.

| File | Why it is here |
| --- | --- |
| Agliari_Barra_Bianco_Fachechi_Pallara_2026_Hopfield_infinite_volume_limit_RS_s00023-026-01770-4.pdf | Replica-symmetric free energy of the Hopfield model for all loads and temperatures, conditional on fourth-moment self-averaging of the overlaps; compare with stage H2 (Ann. Henri Poincaré, open access, added 23 December 2026) |
| Ali_et_al_2026_free_energy_Hopfield_model_2611.03306.pdf | Added 29 December, preprint, unrefereed: the limit for random signs at every temperature and load; Corollary 1.5 reduces it to Gaussian patterns with a uniform field, with equality for β ≤ 1, and Proposition 1.6 separates the two limits (roadmap steps 57 and 65). Statements and outline read, not the proofs |
| Shcherbina_Tirozzi_2003_rigorous_solution_Gardner_problem_math-ph_0112003.pdf | The original proof of the Gardner formula on the sphere |
| Chen_ElAlaoui_2026_how_abundant_are_good_interpolators_2606.06469.pdf | Volume of good interpolators; cited in the Shcherbina-Tirozzi chapter |
| Zhu_et_al_2026_high_dimensional_interpolators_can_be_fragile_2607.09547.pdf | Large deviations for interpolators; read for the source tags |
| Camilli_Contucci_Mingione_2026_RS_formula_Shcherbina_Tirozzi_model_2612.04291.pdf | Replica-symmetric formula for the Shcherbina-Tirozzi model; (3.13)-(3.14) are cited |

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
| Motsch_Tadmor_2014_heterophilious_dynamics_consensus_1301.4123.pdf | Convergence to consensus; the rate of Theorem 2.2 is cited |
| Geshkovski_Letrouit_Polyanskiy_Rigollet_2024_emergence_of_clusters_self_attention_2305.05465.pdf | Well-posedness and clustering of the self-attention dynamics without projection |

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
| George_Veiga_Macris_2025_diffusion_manifold_data_2502.04339.pdf | Collapse time of diffusion models on manifold data through the GLM formula (step 92); the concentration is expected, not proved |
| Achilli_et_al_2025_modern_Hopfield_capacity_manifold_2503.09518.pdf | Capacity for hidden-manifold patterns with the replica method (steps 91 and 95) |
| Achilli_et_al_2025_memorization_diffusion_manifold_2502.09578.pdf | Memorization and collapse under the manifold hypothesis (step 92) |
| Hunt_Kamb_Ganguli_2026_information_theory_diffusion_2607.08041.pdf | Memorization when the information exceeds log of the number of data, Theorem D.1 (steps 50 and 90) |

The last four files were added on 2 January 2027 for `Structured_memory_capacity_plan.md`. Their statements were read, and not the
proofs.

Ramsauer et al., *Hopfield networks is all you need*, arXiv:2008.02217 (energy, update rule, Theorems 1 and 2), was
read but is not stored here because the file has 16 MB.

## Loureiro_HDR

Added 23 December 2026. Papers cited by the thesis in `docs/SpinGlasses_Loureiro_HDR_source_text.md`, used by the blueprint
chapter `blueprint/src/chapters/hdr_loureiro.tex`. The arXiv titles were checked against the bibliography.

| File | Why it is here |
| --- | --- |
| Bach_2024_double_descent_random_projections_2303.01372.pdf | [Bac24]: ridge risk at proportional size with a general covariance (Proposition 2.1.1, Section 2.2) |
| Defilippis_Loureiro_Misiakiewicz_2024_dimension_free_random_features_2405.15699.pdf | [DLM24]: Theorem 2.1.1, deterministic equivalents for random feature ridge regression |
| Cheng_Montanari_2022_dimension_free_ridge_regression_2210.08571.pdf | Not in the list above from the thesis; non-asymptotic ridge risk in any dimension |
| Bartlett_Mendelson_2002_Rademacher_Gaussian_complexities.pdf | [BM02]: Rademacher complexity bounds (from jmlr.org) |
| Cui_et_al_2021_kernel_regression_rates_2105.15004.pdf | [Cui+21]: rates of Theorems 2.3.1 and 2.3.2 |
| Loureiro_et_al_2021_teacher_student_learning_curves_2102.08127.pdf | [Lou+21a]: Theorems 2.5.1, 2.5.2 (convex losses, Gaussian covariate model) |
| Mei_Misiakiewicz_Montanari_2022_hypercontractivity_kernel_concentration_2101.10588.pdf | [MMM22]: Theorem 2.4.1 |
| Goldt_et_al_2022_Gaussian_equivalence_2006.14709.pdf | [Gol+22]: Gaussian equivalence of generative models |
| Hu_Lu_2022_universality_random_features_2009.07669.pdf | [HL22]: universality for random features |
| Montanari_Saeed_2022_universality_empirical_risk_2202.08832.pdf | [MS22]: universality of empirical risk minimisation |
| Schroder_et_al_2023_deep_random_features_2302.00401.pdf | [Sch+23]: deep random features |
| Schroder_et_al_2024_deep_structured_features_2402.13999.pdf | [Sch+24b]: Conjecture 2.7.1 and Theorem 2.7.1 |
| Dandi_et_al_2024_one_giant_step_2305.18270.pdf | [Dan+24a]: Theorems 3.2.1, 3.2.2, 3.3.1 |
| Cui_et_al_2024_one_gradient_step_2402.04980.pdf | [Cui+24]: Theorems 3.4.1, 3.4.2 |
| Dandi_et_al_2025_spectrum_learned_features_2410.18938.pdf | [Dan+25]: spectrum of the features after one step |
| Troiani_et_al_2025_weak_learnability_multi_index_2405.15480.pdf | [Tro+25]: Theorems 4.2.1, 4.2.2 |
| Defilippis_et_al_2025_spectral_transitions_multi_index_2502.02545.pdf | [Def+25]: Theorem 4.4.1 |
| Aubin_et_al_2018_committee_machine_1806.05451.pdf | [Aub+18]: committee machine, state evolution with matrix iterates |
| Gerbelot_Berthier_2023_graph_based_AMP_2109.11905.pdf | [GB23]: state evolution for graph-based, matrix-valued, non-separable AMP (Lemma 4.1.1) |

Related papers already stored elsewhere: Javanmard-Montanari state evolution is cited by the AMP files, and
Berthier-Montanari-Nguyen (1708.03950) is in `Zdeborova_ch9`.

**Not** here: A. Tsybakov, *Introduction to Nonparametric Estimation*, Springer 2008 (Theorem 1.2.1), a book.

## Random_perceptrons

Added 24 December 2026. Background for the random perceptron roadmap. These papers are not sources of finished blueprint chapters.

| File | Why it is here |
| --- | --- |
| Aubin_Perkins_Zdeborova_2019_capacity_symmetric_binary_perceptrons_1901.00314.pdf | Storage capacity of symmetric binary perceptrons |
| Montanari_Ruan_Sohn_Yan_2023_max_margin_classifiers_1911.01544.pdf | Generalization error of max-margin linear classifiers |
| Perkins_Xu_2021_frozen_1RSB_symmetric_Ising_perceptron_2102.05163.pdf | Frozen one-step structure of the symmetric Ising perceptron |
| Abbe_Li_Sly_2021_contiguity_symmetric_perceptron_2102.13069.pdf | Contiguity and the lognormal limit for the symmetric perceptron |
| Montanari_Zhong_Zhou_2023_negative_perceptron_2110.15824.pdf | Tractability of the negative perceptron (third version) |
| Abbe_Li_Sly_2021_binary_perceptron_well_connected_cluster_2111.03084.pdf | Efficient algorithms and a rare well-connected cluster |
| Gamarnik_Kizildag_Perkins_Xu_2022_algorithms_barriers_symmetric_binary_perceptron_2203.15667.pdf | Algorithms and barriers for the symmetric binary perceptron |
| Altschuler_2023_critical_window_symmetric_perceptron_2205.02319.pdf | Critical window of the symmetric perceptron |
| Sah_Sawhney_2023_threshold_distribution_symmetric_perceptron_2301.10701.pdf | Distribution of the threshold of the symmetric perceptron |
| Gamarnik_Kizildag_Perkins_Xu_2023_geometric_barriers_discrepancy_2302.06485.pdf | Geometric barriers for stable and online algorithms |
| Li_Schramm_Zhou_2025_discrepancy_algorithms_binary_perceptron_2408.00796.pdf | Discrepancy algorithms for the binary perceptron |
| Aronow_Lopatto_2026_negative_spherical_perceptron_hexagon2610.00019.pdf | The negative spherical perceptron: capacity, jamming and full RSB (357 pp.) |

## Concentration

Added 24 December 2026. Sources for the convex-distance inequality.

| File | Why it is here |
| --- | --- |
| Talagrand_1995_concentration_isoperimetric_inequalities_product_spaces_math_9406212.pdf | The convex-distance inequality (Theorem 4.1.1), cited in the Hopfield chapter |
| Pollard_2006_note_on_Talagrand_convex_hull_concentration_math_0611770.pdf | A short proof of the convex-distance inequality |
| Klein_Rio_2005_concentration_maxima_empirical_processes_math_0506594.pdf | Both tails of the supremum of a bounded process (Theorems 1.1 and 1.2), which are Theorems 12.9 and 12.10 of Boucheron, Lugosi and Massart. Added 1 January 2027 |
| Samson_2007_infimum_convolution_product_measures.pdf | The lower tail of the supremum of a process with values in intervals (Theorem 3.4, Corollary 3.6), which is Theorem 12.11 of Boucheron, Lugosi and Massart. Added 1 January 2027 |
| Boissard_LeGouic_2014_empirical_measures_Wasserstein_1105.5263.pdf | Rate of the Wasserstein law of large numbers from covering numbers (Proposition 1.1, Corollary 1.2); compare with van Handel, Problem 5.11. Added 26 December 2026 |
| vanHandel_2016_probability_in_high_dimension_APC550.pdf | R. van Handel, *Probability in High Dimension*, version of 21 December 2016 (326 pp.); the source of the van Handel chapter. The text version is `docs/SpinGlasses_vanHandel_source_text.md`. Added 29 December 2026 |

## Neural_networks

Added 24 December 2026. Sources of the chapters on the neural tangent kernel, feature learning, depth, renormalization and the Lasso.

| File | Why it is here |
| --- | --- |
| Li_2026_lecture_notes_neural_network_scaling_limits_draft.pdf | Main source of the NTK chapters (draft of 5 September 2026) |
| Telgarsky_2016_benefits_of_depth_1602.04485.pdf | Depth separation; cited in the chapter on depth |
| Bordelon_Pehlevan_2025_deep_linear_training_dynamics_2502.02531.pdf | Depth-free exponent for the training time, equation (21); read for `docs/Deep_linear_depth_training_time_plan.md` (CC BY 4.0) |
| Lee_et_al_2018_deep_networks_as_Gaussian_processes_1711.00165.pdf | Gaussian-process limit of deep networks |
| Pennington_Schoenholz_Ganguli_2017_dynamical_isometry_1711.04735.pdf | Dynamical isometry; read for the source tags |
| Mei_Montanari_Nguyen_2018_mean_field_two_layer_networks_1804.06561.pdf | Mean-field limit of two-layer networks |
| Chizat_Bach_2018_global_convergence_optimal_transport_1805.09545.pdf | Global convergence of gradient flow on measures |
| Jacot_Gabriel_Hongler_2018_neural_tangent_kernel_1806.07572.pdf | The neural tangent kernel |
| Lee_et_al_2019_wide_networks_linear_models_1902.06720.pdf | Wide networks evolve as linear models |
| Arora_et_al_2019_exact_computation_infinitely_wide_net_1904.11955.pdf | Quantitative convergence of the tangent kernel |
| Ji_Telgarsky_2020_polylogarithmic_width_1909.12292.pdf | Polylogarithmic width for shallow ReLU networks; read for the source tags |
| Bai_Lee_2020_beyond_linearization_1910.01619.pdf | Quadratic and higher-order approximations of wide networks; read for the source tags |
| Yang_Hu_2022_feature_learning_infinite_width_2011.14522.pdf | Feature learning in infinite-width networks |
| Roberts_Yaida_2021_principles_of_deep_learning_theory_2106.10165.pdf | Source of the chapter on renormalization; equation numbers there are those of this version |
| Berthier_2026_diagonal_linear_networks_lasso_path_2509.18766.pdf | Source of the Lasso chapter |

## Restricted_Boltzmann_machines

Added 27 December 2026 for Phase 5d of the roadmap. The statements of the results named below were read, and not the
proofs. The rest are reviews and physics papers, read for their claims.

| File | Why it is here |
| --- | --- |
| Alberici_Contucci_Mingione_2020_deep_Boltzmann_machines_arbitrary_depth_2004.04495.pdf | Bounds for deep Boltzmann machines of any depth |
| Alberici_et_al_2021_deep_Boltzmann_machine_Nishimori_line_2012.13987.pdf | The formula for deep machines on the Nishimori line (Theorem 1), by adaptive interpolation |
| Bachtis_et_al_2024_cascade_phase_transitions_training_EBM_2405.14689.pdf | Training as a cascade of phase transitions |
| Barra_Genovese_Guerra_2011_bipartite_spin_systems_1012.1261.pdf | The annealed phase of the bipartite SK model (Theorem 3); step 30 |
| Barra_Guerra_2008_ergodic_regime_analogical_Hopfield_0911.3515.pdf | The annealed value for the Hopfield model with Gaussian patterns at small β (Theorem 1); step 57 |
| Barra_et_al_2017_phase_transitions_RBM_generic_priors_1612.03132.pdf | Replica-symmetric phase diagram for general units and weights, short version |
| Barra_et_al_2018_phase_diagram_RBM_Hopfield_arbitrary_priors_1702.05882.pdf | The same, long version, with the link to generalized Hopfield networks |
| Boursier_Mourrat_2026_nonconvex_multispecies_Ising_external_fields_2610.18350.pdf | The formula for ±1 units of several species with external fields; preprint, unrefereed; step 36 |
| Boursier_et_al_2026_free_energy_nonconvex_vector_spin_glasses_2610.18744.pdf | The formula for bounded units of several species (version of 23 December 2026); unrefereed; step 36 |
| Bresler_Koehler_Moitra_Mossel_2018_learning_RBM_influence_maximization_1805.10262.pdf | Learning ferromagnetic machines from the GHS inequality; hardness in general; step 35 |
| Camilli_Contucci_Mingione_2026_solution_Hopfield_model_Gaussian_patterns_2610.32618.pdf | The limit of the free energy for all α and β, and the annealed region T ≥ 1 + √α; a letter, with the detailed proofs announced for a later paper; unrefereed; step 57 |
| Feng_Guo_Yang_2026_rapid_mixing_positive_RBM_2604.00963.pdf | Rapid mixing for positive weights (Theorem 1); quotes Tosh’s contraction bound |
| Franchini_2026_constructive_cavity_RBM_DBM_2610.36505.pdf | Formal cavity derivation for random restricted and deep machines |
| Genovese_2022_minimax_RS_free_energy_deep_RBM_2005.09424.pdf | Min–max form of the replica-symmetric formula for deep machines; Conjecture 1.3 |
| Goel_Klivans_Koehler_2020_Boltzmann_machines_to_neural_networks_2007.12815.pdf | Learning general machines, and the link to two-layer networks |
| Hartnett_Parker_Geist_2018_RSB_bipartite_spin_glasses_1803.06442.pdf | Full replica symmetry breaking in the bipartite model, by the replica method |
| Kwon_et_al_2024_phase_transition_sampling_RBM_2410.08423.pdf | Mixing time of the Gibbs sampler in a one-parameter machine |
| Manzan_Tantari_2026_effect_of_priors_learning_RBM_2412.02623.pdf | Teacher and student machines with general priors; replica method |
| Montufar_2018_RBM_introduction_review_1806.07066.pdf | Review; the best bounds for the number of hidden units, and open problems |
| Montufar_Ay_2010_universal_approximation_RBM_DBN_1005.1593.pdf | Universal approximation with 2^(n-1) - 1 hidden units (Theorem 1) |
| Montufar_Rauh_Ay_2014_expressive_power_RBM_1406.3140.pdf | Approximation error as a function of the number of hidden units |
| Tubiana_Monasson_2017_compositional_representations_RBM_1611.06759.pdf | The compositional phase with sparse weights |
| Xu_Krzakala_Zdeborova_2025_learning_with_RBM_AMP_GD_2505.18046.pdf | Likelihood with few hidden units (Theorem 1), message passing, gradient descent; step 34 |

Related papers in other folders: Chen, Issa and Mourrat (2606.16636), Mourrat (2004.01679) and Fu and Sohn (Corollary
1.3) in `M14_Ising_perceptron`.

## Two_layer_networks

Added 27 December 2026 for Phase 5e of the roadmap. The statements of the results named below were read, and not the
proofs.

| File | Why it is here |
| --- | --- |
| Bubeck_et_al_2020_memorization_two_layers_2006.02855.pdf | Two-layer ReLU networks fit n points with about 4n/d units (step 96); added 2 January 2027 |
| Vardi_Yehudai_Shamir_2021_optimal_memorization_ReLU_2110.03187.pdf | Deep ReLU networks fit N points with about √N weights (steps 31 and 97); added 2 January 2027 |
| Yang_Yang_2026_memorization_width_depth_2603.09589.pdf | Trade-off between width and depth for memorization (step 97); added 2 January 2027 |
| Abbe_BoixAdsera_Misiakiewicz_2023_leap_complexity_2302.11055.pdf | Leap complexity (Conjecture 1 and Theorem 1) |
| Bach_Chizat_2021_infinitely_wide_networks_review_2110.08084.pdf | Review of global convergence at infinite width, with open problems |
| Baldassi_Malatesta_Zecchina_2019_geometry_capacity_ReLU_committee_1907.07578.pdf | Replica capacity of wide networks with ReLU units |
| Barbier_2020_overlap_matrix_concentration_1904.02808.pdf | Concentration of the overlap matrix; needed for step 33 |
| Barbier_et_al_2025_extensive_width_Bayesian_networks_2505.24849.pdf | Effective theory for general units at extensive width |
| BenArous_et_al_2025_quadratic_networks_SGD_scaling_laws_2508.03688.pdf | SGD and scaling laws for quadratic networks |
| Bruna_Hsu_2025_survey_multi_index_models_2504.05426.pdf | Survey of algorithms for multi-index models |
| Chizat_2022_mean_field_Langevin_annealing_2202.01009.pdf | Exponential convergence of mean-field Langevin dynamics (Theorem 3.2) |
| Damian_Lee_Bruna_2025_generative_leap_2506.05500.pdf | The generative leap exponent |
| Damian_Lee_Soltanolkotabi_2022_learn_representations_gradient_descent_2206.15144.pdf | Networks learn representations by gradient descent |
| Du_Lee_2018_overparametrization_quadratic_activation_1803.01206.pdf | All local minima are global for wide quadratic networks (Theorem 3.1); step 32 |
| Erba_et_al_2025_nuclear_route_quadratic_networks_2505.17958.pdf | Regularized empirical risk of wide quadratic networks |
| Goel_et_al_2020_superpolynomial_lower_bounds_one_layer_2006.12011.pdf | Lower bounds for learning one-layer networks by gradient methods |
| Goldt_et_al_2019_SGD_two_layer_teacher_student_1906.08632.pdf | Online SGD for a teacher and a student with two layers |
| Maillard_et_al_2024_extensive_width_quadratic_samples_2408.03733.pdf | Prediction of the optimal error for quadratic units and order N² samples |
| Martin_Biroli_Bach_2026_gradient_flow_extensive_width_quadratic_2601.10483.pdf | Gradient flow of quadratic networks at extensive width |
| Mei_Misiakiewicz_Montanari_2019_dimension_free_mean_field_1902.06015.pdf | Dimension-free error of the mean-field limit (Theorem 1); step 10 |
| Montanari_Urbani_2025_decoupling_generalization_overfitting_2502.21269.pdf | Dynamical mean-field theory of feature learning and overfitting |
| Nitanda_Wu_Suzuki_2022_mean_field_Langevin_convex_analysis_2201.10469.pdf | The same, by convex analysis |
| Safran_Shamir_2018_spurious_local_minima_ReLU_1712.08968.pdf | Computer-assisted proof of bad local minima for ReLU networks |
| Soltanolkotabi_Javanmard_Lee_2018_landscape_shallow_networks_1707.04926.pdf | The same without a penalty, for output weights of both signs (Theorem 2.1) |
| Stojnic_2023_treelike_sign_perceptrons_capacity_2312.08244.pdf | Upper bounds for the capacity of tree committee machines (Table 1); step 31 |
| Stojnic_2023_treelike_sign_perceptrons_lifted_2312.08257.pdf | Sharper upper bounds for the same capacity (Table 1) |
| Stojnic_2024_wide_treelike_networks_capacity_2402.05719.pdf | Capacity of wide trees for general units |
| Suzuki_Wu_Nitanda_2023_mean_field_Langevin_discretization_2306.07221.pdf | Finite width and discrete time for mean-field Langevin dynamics |
| Veiga_et_al_2022_phase_diagram_SGD_two_layer_2202.00293.pdf | Convergence rate to the Saad–Solla equations (Theorem 3.1); step 37 |
| Venturi_Bandeira_Bruna_2018_spurious_valleys_1802.06384.pdf | Networks without spurious valleys |
| Xu_et_al_2025_matrix_sensing_limits_2503.14121.pdf | Proof of that prediction (Theorem 2.10), through matrix sensing |
| Zhang_et_al_2026_networks_learn_multi_index_near_optimal_2511.15120.pdf | Two-layer networks learn multi-index targets from nearly optimal samples |

Related papers in other folders: Aubin et al., *The committee machine* (1806.05451), and Troiani et al. (2405.15480) in
`Loureiro_HDR`; Mei, Montanari and Nguyen (1804.06561) and Chizat and Bach (1805.09545) in `Neural_networks`.

## Ridge_and_double_descent

Added 24 December 2026. Sources of the chapters on double descent and on deterministic equivalents for ridge regression.

| File | Why it is here |
| --- | --- |
| Belkin_Hsu_Xu_2020_two_models_of_double_descent_1903.07571.pdf | Double descent for weak features |
| Hastie_Montanari_Rosset_Tibshirani_2020_ridgeless_least_squares_1903.08560.pdf | Ridgeless least squares; theorem numbers in the blueprint are those of this version |
| Mei_Montanari_2020_random_features_regression_1908.05355.pdf | Precise asymptotics for random-features regression |
| Misiakiewicz_Saeed_2024_nonasymptotic_kernel_ridge_regression_2403.08938.pdf | Deterministic equivalents for kernel ridge regression |

Three more sources of these chapters are in `Loureiro_HDR`: Bach (2303.01372), Cheng and Montanari (2210.08571), and
Defilippis, Loureiro and Misiakiewicz (2405.15699). The theorem numbers in the blueprint are those of the stored versions.

## Learning_mechanics

Added 29 December 2026. Papers behind the essay *Reflections on one year of learning mechanics*
(<https://learningmechanics.pub/reflections-2026/>), with a few on trees and on learning in stages that the essay does
not cite. The roadmap has the map from its questions to LML (Phase 6) and the steps 42-54. The theorem numbers are those
of the stored versions.

The site also has a page for each of its twelve open directions (<https://learningmechanics.pub/openquestions>); the main
sources of those pages are stored here too.

| File | Why it is here |
| --- | --- |
| Balestriero_2026_platonic_representation_JEPAs_2610.39302.pdf | Rotation alignment of representations, under strong assumptions |
| Barkeshli_Alfarano_Gromov_2026_origin_of_neural_scaling_laws_2601.10684.pdf | Scaling laws for random walks on graphs; no theorems |
| BenArous_Gheissari_Jagannath_2020_online_SGD_information_exponent_2003.10409.pdf | Samples needed by online SGD (Theorems 1.3 and 1.4); step 53 |
| Berthier_2022_incremental_learning_diagonal_linear_networks_2208.14673.pdf | Learning in stages, proved for positive diagonal networks (Theorem 1); step 46 |
| Bordelon_Canatar_Pehlevan_2020_spectrum_dependent_learning_curves_2002.02561.pdf | Learning curves of kernel regression by the replica method |
| Brill_Carlson_2026_critical_percolation_synthetic_data_2606.20347.pdf | Hierarchical synthetic data with known critical exponents |
| Bruna_2026_multiscale_single_index_model_2607.03347.pdf | A hierarchical extension of single-index models, with a depth separation |
| Cagnetta_et_al_2023_random_hierarchy_model_2307.02129.pdf | Defines the random hierarchy model; conjectures m^L samples for deep and m^(s^L) for shallow networks; step 45 |
| Cagnetta_et_al_2026_scaling_laws_from_language_statistics_2602.07488.pdf | Exponents from correlation and entropy decay in text; no theorems |
| Cagnetta_Kang_Wyart_2025_learning_curves_hierarchical_power_law_2505.07067.pdf | Learning curves when the production rules have power-law frequencies |
| Chen_et_al_2026_superposition_training_dynamics_2602.01045.pdf | Exponent near 1 in training time under superposition |
| Dandi_et_al_2025_computational_advantage_of_depth_2502.13961.pdf | Three-layer networks reduce the dimension of hierarchical targets step by step |
| Dandi_et_al_2026_neural_LoFi_backward_coupling_2610.32849.pdf | Neural LoFi with feedback between layers |
| Dandi_et_al_2026_neural_low_degree_filtering_2605.13612.pdf | Neural LoFi: features by an iterated spectral procedure; after step 18 |
| Daniely_2026_deep_networks_learn_deep_hierarchical_models_2601.00455.pdf | Layerwise SGD on residual networks learns another class of hierarchical models |
| Defilippis_et_al_2025_scaling_laws_spectra_shallow_networks_2509.24882.pdf | Quadratic and diagonal networks through message passing; rests on two conjectures; step 22 |
| Domine_et_al_2025_exact_dynamics_lazy_to_rich_2409.14623.pdf | Exact solution of two-layer linear networks from balanced weights |
| Doshi_et_al_2026_theory_platonic_representations_language_models_2610.07168.pdf | Similar representations explained by belief propagation on grammars; a calculation |
| Furman_et_al_2026_benign_landscapes_worst_case_hardness_2609.13057.pdf | Tree tensor networks: local minima of minimum norm are global (Theorem 4.3); step 48 |
| GarnierBrun_et_al_2025_transformers_hierarchical_filtering_2408.15138.pdf | Transformers approach belief propagation on filtered hierarchical data; Phase 7, item 7 |
| GarnierBrun_Kulka_Lucibello_2026_linear_classification_hierarchical_tree_data_2611.28824.pdf | Replica learning curves of a linear classifier on data from a tree; step 44 |
| Hsu_2025_dimension_lower_bounds_linear_approaches_2508.13346.pdf | Lower bound for kernel methods (Theorem 1); step 52 |
| Hunt_Kamb_Ganguli_2026_information_theory_diffusion_models_2607.08041.pdf | Memorization when log N is below an information (Appendix D); step 50 |
| Jacot_2025_deep_learning_convex_paradigm_computation_2511.20888.pdf | The HTMC norm (Theorem 4); step 49 |
| Jacot_et_al_2021_saddle_to_saddle_deep_linear_networks_2106.15933.pdf | First escape from the saddle at zero (Theorem 2) and Conjecture 3; step 54 |
| Karkada_et_al_2025_kernel_learning_curves_raw_data_statistics_2510.14878.pdf | The Hermite eigenstructure ansatz, with theorems for Gaussian data; step 47 |
| Karkada_et_al_2026_symmetry_in_language_statistics_2602.15029.pdf | Fourier structure of embeddings from translation-symmetric statistics |
| Lauditi_Pehlevan_Bordelon_2026_spectral_dynamics_deep_networks_2605.07870.pdf | Spectral outliers by dynamical mean-field theory |
| Liu_et_al_2026_universal_one_third_time_scaling_2602.03685.pdf | The t^(-1/3) law of softmax and cross-entropy; its Appendix A names the condition on the gap; step 42 |
| Liu_Gore_2026_neural_scaling_universality_2606.25008.pdf | Position paper on universal exponents |
| Liu_Liu_Gore_2025_superposition_robust_neural_scaling_2505.10465.pdf | Loss like 1/m from overlaps of features; to-do list 5 |
| Maloney_Roberts_Sully_2022_solvable_model_neural_scaling_laws_2210.16859.pdf | Scaling laws of random features with a power-law spectrum; not a proof |
| Marchetti_et_al_2026_sequential_group_composition_2602.03655.pdf | Networks learn group composition one irreducible representation at a time |
| Mei_2024_UNets_as_belief_propagation_2404.18444.pdf | U-Nets approximate belief propagation in hierarchical models |
| Mezard_Montanari_2005_reconstruction_on_trees_spin_glass_transition_cond-mat_0512295.pdf | Reconstruction and the dynamical transition of spin glasses |
| Michaud_et_al_2023_quantization_model_neural_scaling_2303.13506.pdf | Units learned in order of use frequency; step 51 |
| Mossel_2004_survey_information_flow_on_trees_math_0406446.pdf | Reconstruction and census thresholds on trees; step 44 |
| Mossel_2018_deep_learning_hierarchical_generative_models_1612.09057.pdf | A labelling task on trees where methods with low-order moments fail |
| Musat_et_al_2026_invariant_learning_dynamics_transformers_2607.11875.pdf | Invariant manifolds of attention models |
| Nam_et_al_2024_exactly_solvable_multitask_parity_2404.17563.pdf | Solvable model of skills learned in turn |
| Pesme_Flammarion_2023_saddle_to_saddle_diagonal_linear_networks_2304.00488.pdf | The same for regression with almost no condition on the data; step 46 |
| Radhakrishnan_et_al_2022_mechanism_of_feature_learning_2212.13881.pdf | Recursive feature machines |
| Ren_Dandi_Krzakala_Lee_2026_provable_learning_random_hierarchy_2601.19756.pdf | Proof that a deep network trained layer by layer needs about m^L samples (Theorem 4.1); step 45 |
| Ren_Nichani_Wu_Lee_2025_emergence_scaling_laws_SGD_2504.19983.pdf | Power-law loss from many directions learned in turn (Proposition 2.2); step 53 |
| Saxe_McClelland_Ganguli_2013_exact_solutions_deep_linear_networks_1312.6120.pdf | Logistic dynamics of the modes; step 54 |
| Schaeffer_et_al_2025_large_language_monkeys_power_laws_2502.17578.pdf | The power law of repeated attempts (Theorems E.1 and E.2); step 43 |
| Sclocchi_Favero_Wyart_2024_phase_transition_diffusion_hierarchical_data_2402.16991.pdf | Diffusion on hierarchical data has a phase transition in the noise |
| Simon_et_al_2026_scientific_theory_of_deep_learning_2604.21691.pdf | The programme behind the essay |
| Town_Boursier_2026_ReLU_orthogonal_data_incremental_learning_2605.27097.pdf | Learning in stages, proved for two-layer ReLU networks on orthogonal data |
| Tsiolis_et_al_2026_SGD_multiclass_logistic_regression_2609.07868.pdf | Proved scaling laws for logistic regression with power-law classes |
| Turnbull_Ottlik_Simon_2026_feature_ODE_shallow_MLP_2610.25652.pdf | Deep polynomial regression and its differential equations; no theorems |
| Urfin_Bonnaire_Biroli_Mezard_2026_first_learn_then_memorize_2609.35377.pdf | Spectral bias of diffusion models; Phase 7, item 5 |
| Wortsman_Loureiro_2025_kernel_ridge_regression_power_law_data_2510.04780.pdf | Kernel spectrum from the input covariance (Proposition 1); step 47 |
| Yamins_Nayebi_2026_contravariance_theory_2607.08561.pdf | Conditions under which alignment of layers propagates |
| Zhang_Saxe_Latham_2025_saddle_to_saddle_simplicity_bias_2512.20607.pdf | Embedded fixed points and invariant manifolds (Theorems 1 and 3); step 48 |

Related papers in other folders: Berthier 2026 (2509.18766) in `Neural_networks`; Ben Arous et al. (2508.03688) and Bruna
and Hsu (2504.05426) in `Two_layer_networks`.

## Formalization

Added 24 December 2026. Related Lean formalizations.

| File | Why it is here |
| --- | --- |
| Degenne_Ledvinka_Marion_Pfaffelhuber_2025_Brownian_motion_in_Lean_2511.20118.pdf | Construction of Brownian motion in Lean; cited in the AT-line plan |
| Coelho_2026_machine_checked_Ito_calculus_2606.15089.pdf | Ito calculus in Lean; cited in the AT-line plan |

## Ising

Added 25 December 2026. Sources for the 2D and 3D Ising solutions (`docs/Ising_solutions_plan.md`, blueprint chapter
`blueprint/src/chapters/ising.tex`). Titles were checked on the first page of each file.

| File | Why it is here |
| --- | --- |
| Li_Li_Qi_Sun_2026_differential_transcendence_3D_Ising_2612.02396.pdf | First paper behind the 3D Ising formalization repository |
| Li_Li_Qi_Sun_2026_exact_solution_3D_Ising_arithmetic_2612.31314.pdf | Second paper: the field series (Stage 2); its Appendix G cites Onsager's formula |
| Kastening_2001_pedestrian_solution_2D_Ising_cond-mat_0104398.pdf | Self-contained transfer-matrix and fermion solution on the torus, two couplings |
| Hucht_2017_square_lattice_Ising_on_the_rectangle_I_1609.01963.pdf | Exact partition function with open boundaries and two couplings |
| Baxter_2016_bulk_surface_corner_free_energies_square_Ising_1606.02029.pdf | Bulk, surface and corner free energies by Kaufman's spinor method |
| Okuyama_Ohzeki_2026_spin_glass_phase_long_range_2612.40486.pdf | Added 26 December: spin-glass order at low temperature with long-range couplings (roadmap step 26, Phase 3d) |
| Marinari_Mourrat_Parisi_2026_Edwards_Anderson_large_dimension_2612.39737.pdf | Added 29 December, preprint, unrefereed: the free energy of the Edwards–Anderson model on a torus of dimension D differs from that of SK by at most (3/2 + 6β²)√(log D / D), without a field; a matrix bound for the fluctuations of the overlaps. Read in full. The authors link a Lean formalization, https://doi.org/10.5281/zenodo.25575328, checked on 30 December: it passes (`Marinari_Mourrat_Parisi_2026_Lean_audit.md`, with the check file `Marinari_Mourrat_Parisi_2026_Lean_audit_Check.lean`) |
| Aronow_Lopatto_2026_quantitative_Parisi_formulas_SK_fluctuations_2609.09103.pdf | Added 29 December, preprint, unrefereed: rates for the Parisi formula of SK without a field; the source of the method in 2612.39737. Abstract and introduction read |
| Chatterjee_2005_simple_invariance_theorem_math_0508213.pdf | Added 29 December: replacing the couplings one at a time, used for couplings that are not Gaussian in 2612.39737 |
| Timar_2007_boundary_connectivity_via_graph_theory_0711.1713.pdf | Added 26 December: connected boundaries without topology; source of `EdgeBoundaryConnected.lean` (Peierls) |
| Scott_Sokal_2005_repulsive_lattice_gas_independent_set_polynomial_cond-mat0309352.pdf | Added 29 December: Theorem 5.1 (Dobrushin) is the source of `SimpleGraph/IndependencePolynomial.lean` |
| Clisby_Jensen_2011_enumeration_self_avoiding_polygons_square_lattice_1111.5877.pdf | Added 26 December: exact numbers of contours, and the growth rate 2.638 that limits Peierls' argument |
| Couronne_2022_upper_bound_connective_constant_square_lattice_2211.16146.pdf | Added 26 December: numerical upper bound 2.6623 for the growth rate of self-avoiding walks, by automata |

## Edwards_Anderson

Added 30 December 2026 for the chapter on the Edwards–Anderson model. The paper of Marinari, Mourrat
and Parisi is in the folder `Ising`.

| File | Why it is here |
| --- | --- |
| Contucci_Graffi_2003_monotonicity_thermodynamic_limit_math-ph_0302013.pdf | The mean pressure is monotone in the interaction and superadditive in the volume; existence of the limit |
| Contucci_Giardina_2004_stochastic_stability_math-ph_0408002.pdf | Stochastic stability in the mean over β, for the overlap of the bonds |
| Contucci_Giardina_2005_Ghirlanda_Guerra_identities_math-ph_0505055.pdf | Ghirlanda–Guerra identities if the variance of the energy grows like the volume |
| Contucci_Giardina_Giberti_2008_interaction_flip_identities_0811.2472.pdf | Identities from flipping the couplings in a part of the volume |
| Chatterjee_2009_disorder_chaos_multiple_valleys_0907.3381.pdf | The overlap of the bonds is not chaotic under a perturbation of the couplings |
| Arguin_Hanson_2019_absence_disorder_chaos_1909.09860.pdf | The same for other laws of the couplings |
| Chatterjee_2023_spin_glass_phase_zero_temperature_EA_2301.04112.pdf | Sensitivity of the ground state to the disorder; critical droplets |
| Mori_2011_long_range_mean_field_instability_1106.4920.pdf | Conjectures that long-range spin glasses with slowly decaying couplings have the free energy of SK (added 31 December, step 75 of the roadmap) |
| Okuyama_Ohzeki_2023_mean_field_exact_Kac_non_additive_2301.13051.pdf | Proves this on the Nishimori line, and in part for symmetric couplings (added 31 December) |
| Franz_Toninelli_2004_Kac_limit_free_energy_local_observables_cond-mat_0404132.pdf | The limit of long-range Kac couplings, for the free energy and for local observables (added 31 December) |
| Aronow_Lopatto_Marinari_Parisi_2026_local_overlap_law_EA_high_dimension_2612.47098.pdf | Theorem 3.1: every variance matrix with small entries and row sums near 1 has the free energy of SK; the law of the local overlaps in a Gaussian field (added 31 December, steps 75 and 76) |
| Wittmann_Young_2012_spin_glasses_non_extensive_regime_1201.1955.pdf | Simulations that test Mori's conjecture in one dimension (added 31 December) |

## Cited but not stored

- P. M. Long and R. A. Servedio, *Restricted Boltzmann machines are hard to approximately evaluate or simulate* (ICML
  2010), and C. Tosh, *Mixing rates for the alternating Gibbs sampler over restricted Boltzmann machines and friends*
  (ICML 2016): on the pages of the conference. Tosh's bound is quoted through Feng, Guo and Yang (2604.00963).
- G. J. Mitchison and R. M. Durbin, *Bounds on the learning capacity of some multi-layer networks* (Biol. Cybern. 60,
  1989): publisher copy; quoted through later papers. The bounds of step 31 were computed again.
- Barbier et al., *Statistical physics of deep learning* (arXiv:2510.24616), 17 MB, and Ben Arous, Gheissari and
  Jagannath, *High-dimensional limit theorems for SGD* (arXiv:2206.04030), 16 MB.
- J. A. Zavatone-Veth and C. Pehlevan, *Activation function dependence of the storage capacity of treelike neural
  networks* (arXiv:2007.11136), 7 MB.
- Ramsauer et al., *Hopfield networks is all you need*, arXiv:2008.02217: the file has 16 MB.
- T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities* (IEEE Trans. Electronic
  Computers, 1965) and *The number of linearly inducible orderings of points in d-space* (SIAM J. Appl. Math., 1967):
  publisher copies.
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, chapter 3 (Peierls' argument; Exercise 3.21 has
  the bounds 0.88 and 0.493): on the web page of the authors, https://www.unige.ch/math/folks/velenik/smbook/
- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in Z^d* (Electron. J. Combin. 7, 2000, R21):
  open access at the journal.
- R. Vershynin, *High-Dimensional Probability*: a book, available from the web page of the author.
- Cited by the learning mechanics essay, files over 11 MB: Wang, Zavatone-Veth and Pehlevan, consistency of diffusion
  models by random matrix theory (arXiv:2602.02908); Bhalla et al., sparse autoencoders and concept manifolds
  (arXiv:2604.28119); Shai et al., factored representations (arXiv:2602.02385); Cohen, Damian et al., central flows
  (arXiv:2410.24206, 42 MB). Experimental, or not used here:
  arXiv:2512.08296, 2604.00208, 2604.20817, 2606.03990, 2609.24209, 1611.00740 and 1708.06633.

## STAT260_Mei2021

Lecture slides and scribe notes of S. Mei, *Mean Field Asymptotics in High-Dimensional Statistics*
(STAT 260, UC Berkeley, Spring 2021), from
<https://www.stat.berkeley.edu/~songmei/Teaching/STAT260_Spring2021/schedule.html>. Not committed
(about 205 MB). Plan: [`docs/STAT260_plan.md`](../STAT260_plan.md).

## Deep_linear_learning_curves

For Part IV of the Zavatone-Veth thesis (learning curves of deep linear feature models).

| File | What it gives |
|---|---|
| `ZavatoneVeth_Pehlevan_2023_..._2303.00564.pdf` | The paper behind Chapter 12. Replica method, not rigorous. |
| `Schroder_Cui_Dmitriev_Loureiro_2023_..._2302.00401.pdf` | Rigorous deterministic equivalents for deep random features with ridge penalty `λ > 0`. |
| `Hanin_Zlokapa_2023_..._2212.14457.pdf` | Exact Bayesian posterior of deep linear networks (Meijer G-functions). |

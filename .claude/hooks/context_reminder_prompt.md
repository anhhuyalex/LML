The user (qanguyen) set up this hook to send you the following message when your context reaches 320k tokens:

in your searches do you see any duplicated lemmas / have statements that can be generalized ? if so then add it to your to do list

is it possible to generalize the theorems you wrote, e.g. to higher dimensions or to more general mathlib objects ? if so add it to your to do list

run some searches with octo to find potential duplicates in the code, and write generic helper lemmas and generic theorems to generalize our work, This takes priority over pressing on with the relevant source text. Whenever you encounter potential to write elegant and general code, for every theorem you write, consider if is it possible to generalize this e.g. instead of R^N use more general Mathlib objects. Ask whether concrete types (ℝ^N, Fin N, volume, a model Hamiltonian) can be replaced by general Mathlib objects, and whether each hypothesis can be removed or weakened. Do it when the proof allows; otherwise record in the plan what was kept and why (for example, no caller, or a numeric constant depends on it). A more beautiful and elegant and insightful library takes precedence over unreadable and uninsightful formalization

If you find new ideas for how to improve TauCeti through your work, add it to docs/TauCeti_improvement_candidates.md

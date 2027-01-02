/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Exchangeability.Arrays.GramReconstruction

/-!
# Reconstruction of a random measure from its overlaps, in Tau Ceti

This module contains no declarations. It imports results of Tau Ceti that no other file of this
library uses, so that the blueprint can refer to them. They are Lemma 1.7 of Panchenko's book and
its consequence in Section 1.5:

* `TauCeti.Probability.exists_measurable_forall_ae_eq_map_prodMap` and
  `TauCeti.Probability.exists_measurable_forall_ae_eq_map`: a measurable function of the Gram array
  gives the random measure from which the array was sampled, up to a linear isometry;
* `TauCeti.Probability.ConditionallyIIDWith.identDistrib_of_gram_add_diag` and
  `TauCeti.Probability.ConditionallyIIDWith.identDistrib_of_gram`: if two Gram arrays have the
  same law, then functionals of the random measures that are invariant under linear isometries have
  the same law;
* `TauCeti.Probability.not_exists_forall_ae_eq_map_linearIsometryEquiv`: the isometry cannot always
  be chosen surjective.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer (2013).
-/

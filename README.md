# A One-Vertex Threshold for Rounding Clique Partitions of Split Graphs

Lean 4.35.0 · Juan Pablo Traverso Gianini

The theorem Rounding.threshold constructs one sequence of connected split graphs. Allowing extra subcliques of size at least R costs a vanishing fraction of the edge count. Increasing R by one raises that fraction to one half. The theorem includes the bound at every fixed positive offset, the limit for every diverging offset, and the integer square root case.

## Verification

~~~sh
lake exe cache get
lake build RoundingSolution
lake build RoundingChallenge
~~~

The [solution](RoundingSolution.lean) ends with the axiom query. The [challenge](RoundingChallenge.lean) states the comparison problem independently. Its sole placeholder is the target theorem. The solution does not import the challenge.

[Split Gap I](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000012&version=1) supplies exact integral and fractional clique partition definitions and counting lemmas through the pinned Lake dependency. The challenge mirrors the public definitions. [PNT+](PNT-SOURCE.md) provides the analytic input.

See [formalization.yaml](formalization.yaml) for the correspondence to Theorem 1.1 and Corollary 6.1.

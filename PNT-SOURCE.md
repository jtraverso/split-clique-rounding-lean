# Prime Number Theorem and More

Six files under PrimeNumberTheoremAnd come from [PNT+, revision 127b50e33f6033e2147921167a117af96d9ba4ea](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea). Alex Kontorovich and Terence Tao organized the collaborative project. The upstream license is reproduced as LICENSE-PNT. Source authorship stays with the contributors of the original repository.

The local copy uses the six-module dependency closure of WeakPNT. The adaptation drops the Architect dependency and blueprint annotations. Wiener.lean retains the material up to WeakPNT and omits the unused decay statements and the alternative proof on original lines 313–387. The path via the W21 decay bounds is proved in the source. Every retained import was built against the same Mathlib revision as the rest of the note. The modular port exposes imports and imports SpecificAsymptotics explicitly.

Only the ratio of the summatory von Mangoldt function to its argument is used. The Lean function cumsum uses a strict upper limit. At parameters p+1 and u these are respectively the two sums through p and u−1 in the manuscript. The paper's parameter π can be a prime power of arbitrary positive exponent.

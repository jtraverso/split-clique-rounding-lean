module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.ConditionallyCompleteLattice.Basic



@[expose] public section

open Finset
namespace SimpleGraph
variable {V : Type*}

/-- A family of cliques of order at least two containing each edge exactly once. -/
structure IsCliquePartition (G : SimpleGraph V) (P : Finset (Finset V)) : Prop where
  two_le : ∀ B ∈ P, 2 ≤ B.card
  isClique : ∀ B ∈ P, G.IsClique (B : Set V)
  existsUnique : ∀ u v, G.Adj u v → ∃! B, B ∈ P ∧ u ∈ B ∧ v ∈ B


/-- The least size of an exact clique partition. -/
noncomputable def cliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ P, G.IsCliquePartition P ∧ P.card = k}


variable [Fintype V]
open Classical in
/-- The cliques of `G` of order at least two, as a `Finset`. -/
noncomputable def cliqueSets (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun Q => 2 ≤ Q.card ∧ G.IsClique (Q : Set V)

/-- Nonnegative weights on cliques of order at least two with total weight one on every edge. -/
structure IsFracCliquePartition [DecidableEq V] (G : SimpleGraph V) (x : Finset V → ℝ) : Prop where
  nonneg : ∀ Q, 0 ≤ x Q
  support : ∀ Q, x Q ≠ 0 → 2 ≤ Q.card ∧ G.IsClique (Q : Set V)
  edge : ∀ u v, G.Adj u v → ∑ Q ∈ univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q), x Q = 1


/-- The infimum of total weight over fractional clique partitions. -/
noncomputable def fracCliquePartitionNumber [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sInf {r | ∃ x, G.IsFracCliquePartition x ∧ ∑ Q, x Q = r}

end SimpleGraph



namespace GapExtremal

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- Number of edges, counted as two-element cliques. -/
noncomputable def E2 : ℕ := ((G.cliqueSets).filter (fun Q => Q.card = 2)).card
end GapExtremal

namespace Note
noncomputable def optimal {W : Type} [Fintype W] [DecidableEq W] (g : SimpleGraph W) (Q : Finset W) :=
  ∃ y, g.IsFracCliquePartition y ∧ (∑ A, y A) = g.fracCliquePartitionNumber ∧ 0 < y Q
def Split {X : Type} (g : SimpleGraph X) :=
  ∃ K : Set X, g.IsClique K ∧ ∀ u, u ∉ K → ∀ v, v ∉ K → ¬g.Adj u v
end Note

open Finset Note
open scoped Classical
noncomputable section
namespace Transition
variable {X : Type} [Fintype X] [DecidableEq X]
def allow (g : SimpleGraph X) (k : ℕ) (Q : Finset X) :=
  Q.card = 2 ∨ optimal g Q ∨ (k ≤ Q.card ∧ ∃ D, optimal g D ∧ Q ⊆ D)
def legal (g : SimpleGraph X) (k : ℕ) (P : Finset (Finset X)) :=
  g.IsCliquePartition P ∧ ∀ Q ∈ P, allow g k Q
def price (g : SimpleGraph X) (k : ℕ) := sInf {n | ∃ P, legal g k P ∧ P.card = n}
end Transition
end

open Filter
open scoped Topology Classical
namespace Rounding

/-- The same split graphs exhibit all three limits, the jump, and the fixed-offset estimate. -/
theorem threshold :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, DecidableEq (V n))
      (G : ∀ n, SimpleGraph (V n)) (R : ℕ → ℕ),
    let edges (n : ℕ) : ℝ := GapExtremal.E2 (G n)
    let cp (n : ℕ) : ℝ := (G n).cliquePartitionNumber
    let frac (n : ℕ) := (G n).fracCliquePartitionNumber
    let pk (n k : ℕ) : ℝ := Transition.price (G n) k
    ((∀ᶠ n in atTop, Fintype.card (V n) = n ∧ Note.Split (G n) ∧
      (G n).Connected) ∧
    Tendsto (fun n => (R n:ℝ)^2/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => edges n/(n:ℝ)^2) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n => cp n/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (cp n-frac n)/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => pk n (R n)/edges n) atTop (𝓝 0) ∧
    Tendsto (fun n => pk n (R n+1)/edges n) atTop (𝓝 (1/2:ℝ)) ∧
    ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
      Tendsto (fun n => pk n (R n+t n)/edges n) atTop (𝓝 1)) ∧
    Tendsto (fun n => (pk n (R n+1)-pk n (R n))/(n:ℝ)^2) atTop (𝓝 (1/4:ℝ)) ∧
    Tendsto (fun n => pk n (Nat.sqrt n)/edges n) atTop (𝓝 1) ∧
    ∀ t : ℕ, 1 ≤ t → ∀ y : ℝ, y < 1-1/(2*t:ℝ) →
      ∀ᶠ n in atTop, y < pk n (R n+t)/edges n := by
  sorry

end Rounding

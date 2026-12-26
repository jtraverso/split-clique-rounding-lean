module
public import GraphBase.Clique.Partition
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


open Finset
noncomputable section
namespace Note
abbrev V (s q : ℕ) := (Fin s × Fin q) ⊕ Fin s
variable {s q : ℕ}
def adj : V s q → V s q → Prop
  | .inl u, .inl v => u ≠ v
  | .inl u, .inr i => u.1 = i
  | .inr i, .inl u => u.1 = i
  | .inr _, .inr _ => False

def G (s q : ℕ) : SimpleGraph (V s q) where
  Adj := adj
  symm := ⟨by rintro (x|x) (y|y) <;> simp [adj, ne_comm]⟩
  loopless := ⟨by rintro (x|x) <;> simp [adj]⟩

abbrev c (i : Fin s) (a : Fin q) : V s q := .inl (i,a)
abbrev h (i : Fin s) : V s q := .inr i
def H (q : ℕ) (i : Fin s) : Finset (V s q) := insert (h i) (univ.image (c i))
def T (f : Fin s → Fin q) : Finset (V s q) := univ.image fun i => c i (f i)
@[simp] lemma mh (i j : Fin s) : h j ∈ H q i ↔ j = i := by simp [h,H,c]
@[simp] lemma mc (i j : Fin s) (a : Fin q) : c j a ∈ H q i ↔ i = j := by simp [h,H,c]
@[simp] lemma th (f : Fin s → Fin q) (i : Fin s) : h i ∉ T f := by simp [T,h,c]
@[simp] lemma tc (f : Fin s → Fin q) (i : Fin s) (a : Fin q) : c i a ∈ T f ↔ f i = a := by simp [T,c]
lemma hc (i : Fin s) : (H q i).card = q+1 := by
  rw [H, card_insert_of_notMem (by simp [h,c]),card_image_of_injective _ (by intro a b; simp [c])]
  simp
lemma tcard (f : Fin s → Fin q) : (T f).card = s := by
  rw [T,card_image_of_injective _ (by intro a b; simp [c]; tauto)]
  simp
lemma Hcl (i : Fin s) : (G s q).IsClique (H q i : Set (V s q)) := by
  rintro (⟨j,a⟩|j) hu (⟨k,b⟩|k) hv <;> simp [G,adj,H,h,c] at * <;> grind
lemma Tcl (f : Fin s → Fin q) : (G s q).IsClique (T f : Set (V s q)) := by
  rintro (⟨j,a⟩|j) hu (⟨k,b⟩|k) hv <;> simp [G,adj,T,c] at *

def I (Q : Finset (V s q)) (v : V s q) : ℝ := if v ∈ Q then 1 else 0
def n (Q : Finset (V s q)) (i : Fin s) : ℝ := ∑ a, I Q (c i a)
lemma occ (Q : Finset (V s q)) (i : Fin s) :
    n Q i = ((univ.filter fun a => c i a ∈ Q).card : ℝ) := by simp [n,I]
lemma low (Q : Finset (V s q)) (i : Fin s) : 0 ≤ n Q i := by rw [occ]; positivity
lemma high (Q : Finset (V s q)) (i : Fin s) : n Q i ≤ q := by
  rw [occ]; exact_mod_cast (card_filter_le _ _).trans (by simp)
lemma exactEdge {x : Finset (V s q) → ℝ} (hx : (G s q).IsFracCliquePartition x)
    {u v} (e : (G s q).Adj u v) : ∑ Q, x Q * (I Q u * I Q v) = 1 := by
  rw [← hx.edge u v e, sum_filter]
  apply sum_congr rfl
  intro Q _
  simp [I]; split_ifs <;> simp_all

def cross (Q : Finset (V s q)) : ℝ := ∑ i, ∑ j ∈ univ.erase i, n Q i * n Q j
def rep (Q : Finset (V s q)) : ℝ := ∑ i, n Q i * (n Q i - 1)
def legs (Q : Finset (V s q)) : ℝ := ∑ i, I Q (h i) * n Q i

lemma moments {x : Finset (V s q) → ℝ} (hx : (G s q).IsFracCliquePartition x) :
    (∑ Q, x Q * cross Q) = (s:ℝ)*(s-1:ℝ)*q^2 ∧
    (∑ Q, x Q * rep Q) = (s:ℝ)*q*(q-1:ℝ) ∧
    (∑ Q, x Q * legs Q) = (s:ℝ)*q := by
  have erase (m : ℕ) (i : Fin m) : (∑ _j ∈ univ.erase i, (1:ℝ)) = m-1 := by
    rw [sum_erase_eq_sub (mem_univ _)]; simp
  have E (i j : Fin s) (ij : j ≠ i) : ∑ Q, x Q * (n Q i * n Q j) = (q:ℝ)^2 := by
    simp only [n,sum_mul,mul_sum]
    rw [sum_comm]; apply Eq.trans (b := ∑ _a : Fin q, ∑ _b : Fin q, (1:ℝ))
    · apply sum_congr rfl; intro a _; rw [sum_comm]
      exact sum_congr rfl fun b _ => exactEdge hx (by simp [c,G,adj,Ne.symm ij])
    simp [sq]
  have D (Q : Finset (V s q)) (i : Fin s) : n Q i * (n Q i - 1) =
      ∑ a, ∑ b ∈ univ.erase a, I Q (c i a) * I Q (c i b) := by
    unfold n
    rw [sum_mul]; apply sum_congr rfl; intro a _
    rw [← mul_sum, sum_erase_eq_sub (mem_univ _)]
    by_cases ha : c i a ∈ Q <;> simp [I,ha]
  refine ⟨?_,?_,?_⟩
  · simp only [cross,mul_sum]; rw [sum_comm]
    apply Eq.trans (b := ∑ i : Fin s, (s-1:ℝ)*(q:ℝ)^2)
    · apply sum_congr rfl; intro i _; rw [sum_comm, ← erase s i,sum_mul]
      exact sum_congr rfl fun j hj => (E i j (mem_erase.mp hj).1).trans (one_mul _).symm
    simp; ring
  · simp only [rep,D,mul_sum]; rw [sum_comm]
    apply Eq.trans (b := ∑ _i : Fin s, ∑ _a : Fin q, (q-1:ℝ))
    · apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro a _
      rw [sum_comm, ← erase q a]
      exact sum_congr rfl fun b hb => exactEdge hx (by simp [G,adj,c,Ne.symm (mem_erase.mp hb).1])
    simp; ring
  · simp only [legs,n,mul_sum]; rw [sum_comm]
    apply Eq.trans (b := ∑ _i : Fin s, ∑ _a : Fin q, (1:ℝ))
    · apply sum_congr rfl; intro i _; rw [sum_comm]
      exact sum_congr rfl fun a _ => exactEdge hx (by simp [G,adj,c,h])
    simp


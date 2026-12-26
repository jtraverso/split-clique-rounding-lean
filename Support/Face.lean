module
public import Support.Primal
public import Support.Dual

@[expose] public section

open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

def optimal {W : Type} [Fintype W] [DecidableEq W] (g : SimpleGraph W) (Q : Finset W) :=
  ∃ y, g.IsFracCliquePartition y ∧ (∑ A, y A) = g.fracCliquePartitionNumber ∧ 0 < y Q

theorem fractional (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) :
    (G s q).fracCliquePartitionNumber = (s:ℝ)+q^2 :=
  SimpleGraph.fracCliquePartitionNumber_eq_of (fun _ hy => (optimum hq hs hy).1)
    (primal hq hs) (total hq)

theorem support_iff (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (Q : Finset (V s q)) :
    optimal (G s q) Q ↔ face Q := by
  unfold optimal; rw [fractional hq hs]
  constructor
  · rintro ⟨y,hy,eq,p⟩; exact (optimum hq hs hy).2 eq Q p
  intro f
  refine ⟨x,primal hq hs,total hq,?_⟩
  have an {α : Type} [DecidableEq α] (A B : α) : 0 ≤ atom A B := by unfold atom; split <;> simp
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have wp : 0 < w s q := by unfold w; positivity
  unfold x
  rcases f with ⟨i,rfl⟩|⟨g,rfl⟩
  · exact add_pos_of_pos_of_nonneg (sum_pos' (fun _ _ => an _ _) ⟨i,mem_univ _,by simp [atom]⟩)
      (sum_nonneg fun _ _ => mul_nonneg wp.le (an _ _))
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => an _ _)
    (sum_pos' (fun _ _ => mul_nonneg wp.le (an _ _)) ⟨g,mem_univ _,by simpa [atom]⟩)

def restricted {W : Type} [Fintype W] [DecidableEq W] (g : SimpleGraph W) (P : Finset (Finset W)) :=
  g.IsCliquePartition P ∧ ∀ Q ∈ P, Q.card = 2 ∨ optimal g Q
def sop {W : Type} [Fintype W] [DecidableEq W] (g : SimpleGraph W) :=
  sInf {k | ∃ P, restricted g P ∧ P.card = k}

lemma uniquePair {P} (p : (G s q).IsCliquePartition P)
    {Q R} (a : Q ∈ P) (b : R ∈ P) {u v} (ne : u ≠ v)
    (d : u ∈ Q) (e : v ∈ Q) (f : u ∈ R) (g : v ∈ R) : Q = R :=
  (p.existsUnique _ _ (p.isClique _ a d e ne)).unique ⟨a,d,e⟩ ⟨b,f,g⟩

lemma code (hs : 2*q^2 ≤ s) (hq : 2 ≤ q) {P} (p : (G s q).IsCliquePartition P)
    (A : Finset (Finset (V s q))) (sub : A ⊆ P) (ht : ∀ Q ∈ A, ∃ f, Q = T f) :
    A.card ≤ q := by
  by_contra! lt
  obtain ⟨B,hB,eB⟩ := exists_subset_card_eq (show q+1 ≤ A.card from lt)
  choose f hf using fun Q : B => ht _ (hB Q.property)
  have choosePair (i : Fin s) : ∃ x y : B, x ≠ y ∧ f x i = f y i :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : B => f x i) (by simp [eB])
  choose r t he using choosePair
  have inj : Function.Injective (fun i => (r i,t i)) := by
    intro i j eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    by_contra ne
    have cj := he j
    rw [← a,← b] at cj
    apply (he i).1
    exact Subtype.ext (uniquePair p (sub (hB (r i).property)) (sub (hB (t i).property))
      (show c i (f (r i) i) ≠ c j (f (r i) j) by simp [c,ne])
      (by rw [hf]; simp) (by rw [hf]; simp)
      (by rw [hf]; simp [(he i).2]) (by rw [hf]; simp [cj.2]))
  have nondiag : Set.MapsTo (fun i => (r i,t i)) (↑(univ : Finset (Fin s)))
      (↑(univ.offDiag : Finset (B × B))) := fun i _ => by simp [(he i).1]
  have a := card_le_card_of_injOn _ nondiag inj.injOn
  simp [eB] at a
  have b : (q+1)*(q+1) = (q*q+q)+(q+1) := by ring
  rw [b,Nat.add_sub_cancel] at a
  nlinarith


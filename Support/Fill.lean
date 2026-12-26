module
public import Support.Base

@[expose] public section

open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

def core (s q : ℕ) : Finset (V s q) := univ.image Sum.inl
lemma coreCard : (core s q).card = s*q := by
  rw [core,card_image_of_injective _ Sum.inl_injective];simp
def stars (s q : ℕ) : Finset (Finset (V s q)) :=
  univ.image fun u : Fin s × Fin q => {Sum.inl u,h u.1}
def big (s q : ℕ) := insert (core s q) (stars s q)
lemma starprop (x : Fin s × Fin q) (Q : Finset (V s q)) (e : Q ∈ stars s q)
    (m : Sum.inl x ∈ Q) : Q = {Sum.inl x,h x.1} := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp e
  simp [h] at m; subst u; rfl

lemma bigPart (hq : 2 ≤ q) (hs : 2 ≤ s) : (G s q).IsCliquePartition (big s q) := by
  constructor
  · intro Q hQ; rcases mem_insert.mp hQ with rfl|b
    · rw [coreCard];nlinarith
    obtain ⟨u,_,rfl⟩ := mem_image.mp b; rw [card_pair (by simp [h])]
  · intro Q hQ; rcases mem_insert.mp hQ with rfl|b
    · rintro (x|x) a (y|y) b <;> simp [core,G,adj] at *
    obtain ⟨u,_,rfl⟩ := mem_image.mp b
    rw [coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => rfl
  have L (x : Fin s × Fin q) : ∃! B, B ∈ big s q ∧ Sum.inl x ∈ B ∧ h x.1 ∈ B := by
    refine ⟨{Sum.inl x,h x.1},⟨mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,rfl⟩),by simp,by simp⟩,?_⟩
    rintro Q ⟨hQ,a,b⟩
    rcases mem_insert.mp hQ with rfl|m
    · simp [core,h] at b
    exact starprop _ _ m a
  rintro (x|x) (y|y) e
  · refine ⟨core s q,⟨by simp [big],by simp [core],by simp [core]⟩,?_⟩
    rintro Q ⟨hQ,a,b⟩
    rcases mem_insert.mp hQ with rfl|m
    · rfl
    rw [starprop x Q m a] at b; simp [h] at b
    exact absurd b.symm (show x ≠ y from e)
  · change x.1 = y at e; subst y; exact L x
  · change y.1 = x at e; subst x
    simpa only [and_comm (a := h y.1 ∈ _)] using L y
  exact False.elim e

lemma bigCard : (big s q).card = s*q+1 := by
  have a : core s q ∉ stars s q := by
    intro m; obtain ⟨u,_,e⟩ := mem_image.mp m
    have : h u.1 ∈ core s q := by rw [← e];simp
    simp [core,h] at this
  rw [big,card_insert_of_notMem a,stars,card_image_of_injective]
  · simp
  intro u v eq
  dsimp only at eq
  have e : Sum.inl u ∈ ({Sum.inl v,h v.1} : Finset (V s q)) := by rw [← eq];simp
  simpa [h] using e

lemma complete {A : Finset (Finset (V s q))}
    (cl : ∀ Q ∈ A, 2 ≤ Q.card ∧ (G s q).IsClique (Q : Set (V s q)))
    (unique : ∀ Q ∈ A, ∀ R ∈ A, ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → u ∈ R → v ∈ R → Q = R) :
    ∃ P, (G s q).IsCliquePartition P ∧ A ⊆ P ∧ ∀ Q ∈ P, Q ∉ A → Q.card = 2 := by
  classical
  let D := (G s q).cliqueSets.filter fun B => B.card = 2 ∧ ∀ Q ∈ A, ¬ B ⊆ Q
  have dc (Q) (e : Q ∈ D) := SimpleGraph.mem_cliqueSets.mp (mem_filter.mp e).1
  refine ⟨A ∪ D,⟨?_,?_,?_⟩,subset_union_left,?_⟩
  · intro Q m; exact (mem_union.mp m).elim (fun a => (cl Q a).1) (fun d => (dc Q d).1)
  · intro Q m; exact (mem_union.mp m).elim (fun a => (cl Q a).2) (fun d => (dc Q d).2)
  · intro u v e
    have sub (Q : Finset (V s q)) (a : u ∈ Q) (b : v ∈ Q) : ({u,v} : Finset _) ⊆ Q := by
      intro w hw; simp at hw; rcases hw with rfl|rfl <;> assumption
    have eq (Q) (d : Q ∈ D) (a : u ∈ Q) (b : v ∈ Q) : Q = {u,v} :=
      (eq_of_subset_of_card_le (sub Q a b) (by rw [(mem_filter.mp d).2.1,card_pair e.ne])).symm
    by_cases z : ∃ Q ∈ A, u ∈ Q ∧ v ∈ Q
    · obtain ⟨Q,m,a,b⟩ := z
      refine ⟨Q,⟨mem_union_left _ m,a,b⟩,?_⟩
      rintro R ⟨r,g,l⟩
      rcases mem_union.mp r with r|r
      · exact unique R r Q m u g v l e.ne a b
      exact ((mem_filter.mp r).2.2 Q m (by rw [eq R r g l]; exact sub Q a b)).elim
    have d : ({u,v} : Finset _) ∈ D := by
      apply mem_filter.mpr
      refine ⟨SimpleGraph.mem_cliqueSets.mpr ⟨by rw [card_pair e.ne],?_⟩,card_pair e.ne,?_⟩
      · rw [coe_pair];exact SimpleGraph.isClique_pair.mpr fun _ => e
      intro Q m a; exact z ⟨Q,m,a (by simp),a (by simp)⟩
    refine ⟨{u,v},⟨mem_union_right _ d,by simp,by simp⟩,?_⟩
    rintro R ⟨r,a,b⟩; exact eq R ((mem_union.mp r).resolve_left fun m => z ⟨R,m,a,b⟩) a b
  intro Q m a; exact (mem_filter.mp ((mem_union.mp m).resolve_left a)).2.1

def A (s q : ℕ) : Finset (Finset (V s q)) :=
  (univ.image (H q)) ∪ (univ.image (fun a : Fin q => T (fun _ : Fin s => a)))
lemma aForm (Q : Finset (V s q)) : Q ∈ A s q ↔
    (∃ i, Q = H q i) ∨ (∃ a, Q = T fun _ => a) := by simp [A,eq_comm]
lemma aPack (hq : 2 ≤ q) (hs : 2 ≤ s) :
    ∃ P, (G s q).IsCliquePartition P ∧ A s q ⊆ P ∧ ∀ Q ∈ P, Q ∉ A s q → Q.card = 2 := by
  apply complete
  · intro Q m; rcases (aForm Q).mp m with ⟨i,rfl⟩|⟨a,rfl⟩
    · exact ⟨by rw [hc];omega,Hcl _⟩
    exact ⟨by rw [tcard];omega,Tcl _⟩
  intro Q m R l u a v b ne d e
  rcases (aForm Q).mp m with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases (aForm R).mp l with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    rcases u with ⟨x,y⟩|x <;> rcases v with ⟨z,w⟩|z <;>
    simp [H,T,c,h] at a b ne d e <;> grind


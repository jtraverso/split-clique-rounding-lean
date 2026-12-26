module
public import Support.Face

@[expose] public section

open Finset
noncomputable section
namespace Note.Pad
variable {W : Type} [DecidableEq W] {r : ℕ} {g : SimpleGraph W} {o : W}
def rel (g : SimpleGraph W) (o : W) : W ⊕ Fin r → W ⊕ Fin r → Prop
  | .inl a,.inl b => g.Adj a b
  | .inl a,.inr _ => a = o
  | .inr _,.inl a => a = o
  | .inr _,.inr _ => False
def pad (g : SimpleGraph W) (o : W) (r : ℕ) : SimpleGraph (W ⊕ Fin r) where
  Adj := rel g o
  symm := ⟨by rintro (a|a) (b|b) <;> simp [rel,g.adj_comm]⟩
  loopless := ⟨by rintro (a|a) <;> simp [rel]⟩
def old (r : ℕ) (B : Finset W) : Finset (W ⊕ Fin r) := B.image Sum.inl
def leaf (o : W) (i : Fin r) : Finset (W ⊕ Fin r) := {Sum.inl o,Sum.inr i}
@[simp] lemma mo (B : Finset W) (u : W) : Sum.inl u ∈ old r B ↔ u ∈ B := by simp [old]
@[simp] lemma no (B : Finset W) (i : Fin r) : Sum.inr i ∉ old r B := by simp [old]
@[simp] lemma co (B : Finset W) : (old r B).card = B.card := card_image_of_injective _ Sum.inl_injective
@[simp] lemma lc (i : Fin r) : (leaf o i).card = 2 := card_pair (by simp)
lemma oi : Function.Injective (old (W := W) r) := by
  intro B C e;ext u;rw [← mo (r:=r),e,mo]
lemma li : Function.Injective (leaf (r := r) o) := by
  intro i j e; have : Sum.inr i ∈ leaf o j := by rw [← e];simp [leaf]
  simpa [leaf] using this
lemma sep (B : Finset W) (i : Fin r) : old r B ≠ leaf o i := by
  intro e;exact no B i (by rw [e];simp [leaf])
lemma eqLeaf {Q : Finset (W ⊕ Fin r)} (d : 2 ≤ Q.card)
    (cl : (pad g o r).IsClique (Q : Set _)) {i : Fin r} (m : Sum.inr i ∈ Q) :
    Q = leaf o i := by
  apply eq_of_subset_of_card_le _ (by simpa)
  rintro (a|j) u
  · have e : a = o := cl u m (by simp)
    simp [leaf,e]
  by_cases e : j=i
  · simp [leaf,e]
  exact False.elim (cl u m (by simp [e]))
variable [Fintype W]
lemma toOld {Q : Finset (W ⊕ Fin r)} (m : ∀ i, Sum.inr i ∉ Q) : ∃ B, Q = old r B := by
  refine ⟨univ.filter fun u => Sum.inl u ∈ Q,?_⟩; ext v;rcases v with u|i <;> simp [m]

def lift (r : ℕ) (o : W) (y : Finset W → ℝ) (Q : Finset (W ⊕ Fin r)) :=
  (∑ B, if old r B = Q then y B else 0) + ∑ i, if leaf o i = Q then (1:ℝ) else 0
@[simp] lemma atOld (y : Finset W → ℝ) (B : Finset W) : lift r o y (old r B) = y B := by
  simp [lift,oi.eq_iff,fun i => (sep (o:=o) B i).symm]
@[simp] lemma atLeaf (y : Finset W → ℝ) (i : Fin r) : lift r o y (leaf o i) = 1 := by
  simp [lift,li.eq_iff,fun B => sep (o:=o) B i]
lemma other (y : Finset W → ℝ) {Q : Finset (W ⊕ Fin r)}
    (a : ¬∃ B, Q = old r B) (b : ¬∃ i, Q = leaf o i) : lift r o y Q = 0 := by
  simp [lift,-sum_boole,fun B => Ne.symm (not_exists.mp a B),fun i => Ne.symm (not_exists.mp b i)]
lemma mass (y : Finset W → ℝ) (F : Finset (W ⊕ Fin r) → ℝ) :
    ∑ Q, lift r o y Q * F Q = (∑ B, y B * F (old r B)) + ∑ i, F (leaf o i) := by
  simp only [lift,add_mul,sum_mul,ite_mul,zero_mul,one_mul,sum_add_distrib]
  rw [sum_comm,sum_comm (t := (univ : Finset (Fin r)))]
  simp
lemma cost (y : Finset W → ℝ) : ∑ Q, lift r o y Q = (∑ B,y B) + r := by
  simpa using mass (o:=o) (r:=r) y (fun _ => 1)

lemma atPair (y : Finset W → ℝ) {u v : W} (ne : u ≠ v) :
    ∑ Q ∈ univ.filter (fun Q : Finset (W ⊕ Fin r) => Sum.inl u ∈ Q ∧ Sum.inl v ∈ Q), lift r o y Q =
    ∑ B ∈ univ.filter (fun B : Finset W => u ∈ B ∧ v ∈ B), y B := by
  have z := mass (r:=r) (o:=o) y (fun Q => if Sum.inl u ∈ Q ∧ Sum.inl v ∈ Q then 1 else 0)
  have t : ¬(u=o ∧ v=o) := by grind
  simpa [sum_filter,mul_ite,leaf,t] using z

lemma liftOK {y} (p : g.IsFracCliquePartition y) : (pad g o r).IsFracCliquePartition (lift r o y) := by
  have L (i : Fin r) :
      ∑ Q ∈ univ.filter (fun Q : Finset (W ⊕ Fin r) => Sum.inl o ∈ Q ∧ Sum.inr i ∈ Q), lift r o y Q = 1 := by
    have z := mass (r:=r) (o:=o) y (fun Q => if Sum.inl o ∈ Q ∧ Sum.inr i ∈ Q then 1 else 0)
    simpa [sum_filter,mul_ite,leaf] using z
  constructor
  · intro Q;unfold lift; exact add_nonneg (sum_nonneg fun B _ => by split;exact p.nonneg _;simp)
      (sum_nonneg fun i _ => by split <;> simp)
  · intro Q nz
    by_cases a : ∃ B, Q = old r B
    · obtain ⟨B,rfl⟩ := a; rw [atOld] at nz
      refine ⟨by simpa using (p.support B nz).1,?_⟩
      rintro (u|u) hu (v|v) hv ne <;> simp [pad,rel] at *
      exact (p.support B nz).2 hu hv ne
    by_cases b : ∃ i, Q = leaf o i
    · obtain ⟨i,rfl⟩ := b
      refine ⟨by simp,?_⟩;rw [leaf,coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => rfl
    exact absurd (other _ a b) nz
  rintro (u|u) (v|v) e
  · change g.Adj u v at e;rw [atPair _ e.ne]; exact p.edge _ _ e
  · change u = o at e;subst u;exact L v
  · change v = o at e;subst v;simpa only [and_comm] using L u
  exact False.elim e

lemma pull {z} (p : (pad g o r).IsFracCliquePartition z) :
    z = lift r o (z ∘ old r) ∧ g.IsFracCliquePartition (z ∘ old r) := by
  have one (i : Fin r) : z (leaf o i) = 1 := by
    have z' := p.edge (.inl o) (.inr i) rfl
    rw [sum_eq_single_of_mem (leaf o i) (by simp [leaf])] at z'
    · exact z'
    intro Q m ne;by_contra b;exact ne (eqLeaf (p.support Q b).1 (p.support Q b).2 (mem_filter.mp m).2.2)
  have e : z = lift r o (z ∘ old r) := by
    funext Q
    by_cases a : ∃ B, Q = old r B
    · obtain ⟨B,rfl⟩ := a;simp
    by_cases b : ∃ i, Q = leaf o i
    · obtain ⟨i,rfl⟩ := b;simp [one]
    rw [other _ a b];by_contra nz
    exact a (toOld fun i hi => b ⟨i,eqLeaf (p.support Q nz).1 (p.support Q nz).2 hi⟩)
  refine ⟨e,fun B => p.nonneg _,?_,?_⟩
  · intro B nz;obtain ⟨d,cl⟩ := p.support (old r B) nz
    exact ⟨by simpa using d,fun u hu v hv ne => cl ((mo B u).mpr hu) ((mo B v).mpr hv) (by simp [ne])⟩
  intro u v a
  have t := p.edge (.inl u) (.inl v) a
  rw [e,atPair _ a.ne] at t;exact t

def plus (r : ℕ) (o : W) (P : Finset (Finset W)) :=
  P.image (old r) ∪ univ.image (leaf (r:=r) o)
omit [Fintype W] in
lemma dis (P : Finset (Finset W)) :
    Disjoint (P.image (old r)) (univ.image (leaf (r:=r) o)) := by
  rw [disjoint_left];intro Q a b
  obtain ⟨B,_,rfl⟩ := mem_image.mp a
  obtain ⟨i,_,e⟩ := mem_image.mp b;exact sep B i e.symm
omit [Fintype W] in
lemma size (P : Finset (Finset W)) : (plus r o P).card = P.card+r := by
  rw [plus,card_union_of_disjoint (dis _),card_image_of_injective _ oi,card_image_of_injective _ li];simp

omit [Fintype W] in
lemma parts {P} : (pad g o r).IsCliquePartition (plus r o P) ↔ g.IsCliquePartition P := by
  have mem (B : Finset W) (e : B ∈ P) : old r B ∈ plus r o P :=
    mem_union_left _ (mem_image.mpr ⟨B,e,rfl⟩)
  constructor
  · intro p
    refine ⟨fun B m => by simpa using p.two_le _ (mem B m),?_,?_⟩
    · intro B m u a v b ne
      exact p.isClique _ (mem B m) ((mo _ _).mpr a) ((mo _ _).mpr b) (by simp [ne])
    intro u v e
    obtain ⟨Q,⟨z,a,b⟩,t⟩ := p.existsUnique (.inl u) (.inl v) e
    rcases mem_union.mp z with d|d
    · obtain ⟨B,m,rfl⟩ := mem_image.mp d
      refine ⟨B,⟨m,(mo _ _).mp a,(mo _ _).mp b⟩,?_⟩
      rintro R ⟨k,f,l⟩
      exact oi (t _ ⟨mem R k,(mo _ _).mpr f,(mo _ _).mpr l⟩)
    obtain ⟨i,_,rfl⟩ := mem_image.mp d
    simp [leaf] at a b;exact (e.ne (a.trans b.symm)).elim
  intro p
  have leg (i : Fin r) : ∃! Q, Q ∈ plus r o P ∧ Sum.inl o ∈ Q ∧ Sum.inr i ∈ Q := by
    refine ⟨leaf o i,⟨mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩),by simp [leaf],by simp [leaf]⟩,?_⟩
    rintro Q ⟨z,_,b⟩
    rcases mem_union.mp z with d|d
    · obtain ⟨B,_,rfl⟩ := mem_image.mp d;exact (no _ _ b).elim
    obtain ⟨j,_,rfl⟩ := mem_image.mp d;simp [leaf] at b;rw [b]
  constructor
  · intro Q root;rcases mem_union.mp root with d|d
    · obtain ⟨B,m,rfl⟩ := mem_image.mp d;simpa using p.two_le _ m
    obtain ⟨i,_,rfl⟩ := mem_image.mp d;simp
  · intro Q root;rcases mem_union.mp root with d|d
    · obtain ⟨B,m,rfl⟩ := mem_image.mp d
      rintro (u|u) a (v|v) b ne <;> simp [pad,rel] at *
      exact p.isClique _ m a b ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp d
    rw [leaf,coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => rfl
  rintro (u|u) (v|v) e
  · change g.Adj u v at e
    obtain ⟨B,⟨m,a,b⟩,t⟩ := p.existsUnique u v e
    refine ⟨old r B,⟨mem B m,(mo _ _).mpr a,(mo _ _).mpr b⟩,?_⟩
    rintro Q ⟨z,c,d⟩
    rcases mem_union.mp z with k|k
    · obtain ⟨R,m',rfl⟩ := mem_image.mp k
      rw [t R ⟨m',(mo _ _).mp c,(mo _ _).mp d⟩]
    obtain ⟨i,_,rfl⟩ := mem_image.mp k
    simp [leaf] at c d;exact (e.ne (c.trans d.symm)).elim
  · change u = o at e;subst u;exact leg v
  · change v = o at e;subst v;simpa only [and_comm] using leg u
  exact False.elim e

lemma exhaust {R} (p : (pad g o r).IsCliquePartition R) : ∃ P, R = plus r o P := by
  refine ⟨univ.filter fun B => old r B ∈ R,?_⟩
  ext Q;constructor
  · intro m
    by_cases e : ∃ i, Sum.inr i ∈ Q
    · obtain ⟨i,a⟩ := e
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,(eqLeaf (p.two_le _ m) (p.isClique _ m) a).symm⟩)
    obtain ⟨B,rfl⟩ := toOld (not_exists.mp e)
    exact mem_union_left _ (mem_image.mpr ⟨B,by simp [m],rfl⟩)
  intro m
  rcases mem_union.mp m with a|a
  · obtain ⟨B,t,rfl⟩ := mem_image.mp a;exact (mem_filter.mp t).2
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨B,⟨t,_,b⟩,_⟩ := p.existsUnique (.inl o) (.inr i) rfl
  rwa [← eqLeaf (p.two_le _ t) (p.isClique _ t) b]

theorem padCP : (pad g o r).cliquePartitionNumber = g.cliquePartitionNumber + r := by
  apply SimpleGraph.cliquePartitionNumber_eq_of
  · intro R p; obtain ⟨P,rfl⟩ := exhaust p;rw [size]
    exact Nat.add_le_add_right (SimpleGraph.cliquePartitionNumber_le (parts.mp p)) _
  obtain ⟨P,p,e⟩ := g.exists_isCliquePartition_card_eq
  exact ⟨_,parts.mpr p,by rw [size,e]⟩

theorem padFrac {y} (p : g.IsFracCliquePartition y) (v : ∑ Q, y Q = g.fracCliquePartitionNumber) :
    (pad g o r).fracCliquePartitionNumber = g.fracCliquePartitionNumber + r := by
  refine SimpleGraph.fracCliquePartitionNumber_eq_of ?_ (liftOK p) (by rw [cost,v])
  intro z a;obtain ⟨e,b⟩ := pull a;rw [e,cost]
  exact add_le_add_left (SimpleGraph.fracCliquePartitionNumber_le b) _

lemma oldOpt (e : (pad g o r).fracCliquePartitionNumber = g.fracCliquePartitionNumber + r)
    (B : Finset W) : optimal (pad g o r) (old r B) ↔ optimal g B := by
  constructor
  · rintro ⟨z,a,t,u⟩;obtain ⟨eq,b⟩ := pull a
    rw [eq,cost,e] at t;exact ⟨_,b,add_right_cancel t,u⟩
  rintro ⟨y,b,t,u⟩
  exact ⟨_,liftOK b,by rw [cost,e,t],by rw [atOld];exact u⟩

lemma padRes (e : (pad g o r).fracCliquePartitionNumber = g.fracCliquePartitionNumber + r)
    (P : Finset (Finset W)) : restricted (pad g o r) (plus r o P) ↔ restricted g P := by
  unfold restricted;rw [parts];apply and_congr_right;intro _
  constructor
  · intro t Q a;simpa only [co,oldOpt e] using t (old r Q) (mem_union_left _ (mem_image.mpr ⟨Q,a,rfl⟩))
  intro t Q m;rcases mem_union.mp m with a|b
  · obtain ⟨B,k,rfl⟩ := mem_image.mp a;rw [co,oldOpt e];exact t _ k
  obtain ⟨i,_,rfl⟩ := mem_image.mp b;exact Or.inl (lc i)

theorem padSop (e : (pad g o r).fracCliquePartitionNumber = g.fracCliquePartitionNumber + r)
    {P} (p : restricted g P) (v : ∀ D, restricted g D → P.card ≤ D.card) :
    sop (pad g o r) = P.card + r := by
  have t : IsLeast {k | ∃ D, restricted (pad g o r) D ∧ D.card = k} (P.card + r) := by
    refine ⟨⟨_,(padRes e P).mpr p,size _⟩,?_⟩
    rintro _ ⟨D,d,rfl⟩;obtain ⟨B,rfl⟩ := exhaust d.1; rw [size]
    exact Nat.add_le_add_right (v B ((padRes e B).mp d)) _
  exact t.csInf_eq



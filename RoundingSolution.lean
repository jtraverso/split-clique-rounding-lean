module
public import GapExtremal.Completion
public import Support.Face
public import Support.Fill
public import Support.Rank
public import Support.Pad
public import Transition.Words
public import Transition.Mixed
public import Transition.Orders

@[expose] public section

section

/-! ## Support/Cost -/
open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

open scoped Classical

def B (n : ℕ) : ℝ := (n:ℝ)*(n-1:ℝ)/2
def save (Q : Finset (V s q)) := B Q.card - 1
lemma posB {k : ℕ} (hk : 2 ≤ k) : 0 ≤ B k - 1 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold B; nlinarith

theorem integral (hq : 2 ≤ q) (hs : 2 ≤ s) :
    (G s q).cliquePartitionNumber = s*q+1 :=
  SimpleGraph.cliquePartitionNumber_eq_of (fun _ p => rankBound hq hs p)
    ⟨_,bigPart hq hs,bigCard.le⟩

lemma count {P} (p : (G s q).IsCliquePartition P) :
    (P.card : ℝ) + ∑ Q ∈ P, save Q = GapExtremal.E2 (G s q) := by
  simp only [save,B,← Nat.cast_choose_two,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum,GapExtremal.sum_choose_of_partition (G s q) p]
  ring

theorem edgeCount (hq : 2 ≤ q) (hs : 2 ≤ s) :
    (GapExtremal.E2 (G s q) : ℝ) = B (s*q)+(s:ℝ)*q := by
  rw [← count (bigPart hq hs),bigCard,sum_eq_single_of_mem (core s q) (by simp [big])]
  · rw [save,coreCard];push_cast;ring
  intro Q m ne
  obtain ⟨u,_,rfl⟩ := mem_image.mp ((mem_insert.mp m).resolve_left ne)
  rw [save,card_pair (by simp [h])];norm_num [B]

def target (s q : ℕ) := (s:ℝ) + q + ((q:ℝ)^2-q)*B s

lemma identity : B (s*q)+(s:ℝ)*q =
    target s q + ((s:ℝ)*(B (q+1)-1) + q*(B s-1)) := by
  unfold target B;push_cast;ring

lemma Hsum : ∑ Q ∈ univ.image (H q : Fin s → _), save Q = (s:ℝ)*(B (q+1)-1) := by
  rw [sum_image]
  · simp [save,hc];ring
  intro i _ j _ e
  have a : h i ∈ H q j := by rw [← e]; simp
  simpa using a

theorem lowRestricted (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) {P} (p : restricted (G s q) P) :
    target s q ≤ P.card := by
  have sp : 2 ≤ s := by nlinarith
  let D := P.filter fun Q => ∃ f, Q = T f
  let L := univ.image (H q : Fin s → _)
  have d : D.card ≤ q := code hs hq p.1 D (filter_subset _ _) fun _ m => (mem_filter.mp m).2
  have dis : Disjoint L D := by
    rw [disjoint_left]; intro Q m a
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨f,e⟩ := (mem_filter.mp a).2
    exact th f i (by rw [← e];simp)
  have z : ∑ Q ∈ P, save Q ≤ ∑ Q ∈ L ∪ D, save Q := by
    have aux : ∑ Q ∈ P ∪ (L ∪ D), save Q = ∑ Q ∈ L ∪ D, save Q := by
      symm; apply sum_subset subset_union_right
      intro Q m a
      have t := (mem_union.mp m).resolve_right a
      rcases p.2 Q t with e|e
      · simp [save,e,B];norm_num
      rcases (support_iff hq hs Q).mp e with ⟨i,rfl⟩|e
      · exact (a (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))).elim
      exact (a (mem_union_right _ (mem_filter.mpr ⟨t,e⟩))).elim
    rw [← aux]; apply sum_le_sum_of_subset_of_nonneg subset_union_left
    intro Q m bad; apply posB
    rcases mem_union.mp ((mem_union.mp m).resolve_left bad) with a|b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a; rw [hc];omega
    exact p.1.two_le Q (mem_filter.mp b).1
  have t : ∑ Q ∈ D, save Q = (D.card:ℝ)*(B s-1) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl;intro Q m
    obtain ⟨f,rfl⟩ := (mem_filter.mp m).2; rw [save,tcard]
  rw [sum_union dis,t,Hsum] at z
  have e := count p.1
  rw [edgeCount hq sp,identity] at e
  linarith [mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ q by exact_mod_cast d) (posB sp)]

theorem witness (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) :
    ∃ P, restricted (G s q) P ∧ (P.card : ℝ) ≤ target s q := by
  have sp : 2 ≤ s := by nlinarith
  obtain ⟨P,p,sub,l⟩ := aPack hq sp
  refine ⟨P,⟨p,?_⟩,?_⟩
  · intro Q m
    by_cases a : Q ∈ A s q
    · right; rw [support_iff hq hs];rcases (aForm Q).mp a with e|⟨i,e⟩
      · exact Or.inl e
      exact Or.inr ⟨_,e⟩
    exact Or.inl (l Q m a)
  let F := fun a : Fin q => T (fun _ : Fin s => a)
  have e : ∑ Q ∈ P, save Q = ∑ Q ∈ A s q, save Q := by
    symm;apply sum_subset sub
    intro Q m a;rw [save,l Q m a];norm_num [B]
  have dis : Disjoint (univ.image (H q : Fin s → _)) (univ.image F) := by
    rw [disjoint_left];intro Q m a
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨b,_,z⟩ := mem_image.mp a
    exact th (fun _ : Fin s => b) i (by change h i ∈ F b;rw [z];simp)
  have t : ∑ Q ∈ univ.image F, save Q = (q:ℝ)*(B s-1) := by
    rw [sum_image]
    · simp [F,save,tcard];ring
    intro a _ b _ eq
    let i : Fin s := ⟨0,by omega⟩
    have j : c i a ∈ F b := by rw [← eq];simp [F]
    simpa [F,eq_comm] using j
  have g := count p
  rw [edgeCount hq sp,identity,e,A,sum_union dis,Hsum,t] at g
  linarith

theorem restrictedValue (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) :
    (sop (G s q) : ℝ) = target s q := by
  obtain ⟨P,p,e⟩ := witness hq hs
  have l : IsLeast {k | ∃ D, restricted (G s q) D ∧ D.card = k} P.card := by
    refine ⟨⟨P,p,rfl⟩,?_⟩;rintro _ ⟨D,d,rfl⟩
    exact_mod_cast e.trans (lowRestricted hq hs d)
  rw [sop,l.csInf_eq];exact le_antisymm e (lowRestricted hq hs p)
end Note
end
end

section

/-! ## Support -/
open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

open Pad
open scoped Classical
def N (a : ℕ) := 2*a^2*(a+1)
lemma step {k n : ℕ} (hk : 2 ≤ k) (hn : N k ≤ n) :
    ∃ q r : ℕ, k ≤ q ∧ n = N q + r ∧ r ≤ 12*q^2 := by
  have lower (a : ℕ) : a ≤ N a := by unfold N;nlinarith [Nat.zero_le (a^3)]
  let P := fun a => N a ≤ n
  let q := Nat.findGreatest P n
  have t : k ≤ q := Nat.le_findGreatest ((lower _).trans hn) (show P k from hn)
  have u : N q ≤ n := Nat.findGreatest_spec ((lower _).trans hn) (show P k from hn)
  have v : n < N (q+1) := by
    by_contra! l
    exact Nat.findGreatest_is_greatest (P:=P) (n:=n) (Nat.lt_succ_self q) ((lower _).trans l) l
  refine ⟨q,n-N q,t,by omega,?_⟩
  have e : N (q+1) ≤ N q + 12*q^2 := by unfold N;nlinarith [show 2 ≤ q by omega]
  omega

def E (q r : ℕ) := B (2*q^2*q) + ((2*q^2:ℕ):ℝ)*q+r
def J (q r : ℕ) := target (2*q^2) q + r
def D (q : ℕ) := ((2*q^2*q+1:ℕ):ℝ) - (((2*q^2:ℕ):ℝ)+(q:ℝ)^2)
lemma rates (hq : 2 ≤ q) {r : ℕ} (hr : r ≤ 12*q^2) :
    0 < E q r ∧ 0 ≤ E q r - J q r ∧ (q:ℝ)*(E q r-J q r) ≤ 2*E q r ∧
    0 ≤ ((N q:ℝ)+r)-D q ∧ (q:ℝ)*(((N q:ℝ)+r)-D q) ≤ 9*((N q:ℝ)+r) := by
  have a : (2:ℝ) ≤ q := by exact_mod_cast hq
  have b : (r:ℝ) ≤ 12*(q:ℝ)^2 := by exact_mod_cast hr
  have t : 0 ≤ (r:ℝ) := by positivity
  have p : 0 < (q:ℝ) := by linarith
  have l (i : ℕ) : 2*(q:ℝ)^i ≤ (q:ℝ)^(i+1) := by rw [pow_succ,mul_comm];exact mul_le_mul_of_nonneg_left a (by positivity)
  unfold E J D target B N
  push_cast
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    (have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5
     norm_num at l1 l2 l3 l4 l5
     linarith only [l1,l2,l3,l4,l5,a,t,p,mul_le_mul_of_nonneg_left b p.le,mul_nonneg p.le t])

abbrev W (q r : ℕ) := V (2*q^2) q ⊕ Fin r
def root (hq : 2 ≤ q) : V (2*q^2) q := c ⟨0,by nlinarith⟩ ⟨0,by omega⟩
def graph (hq : 2 ≤ q) (r : ℕ) := pad (G (2*q^2) q) (root hq) r

def Split {X : Type} (g : SimpleGraph X) :=
  ∃ K : Set X, g.IsClique K ∧ ∀ u, u ∉ K → ∀ v, v ∉ K → ¬g.Adj u v

theorem splitConnected (hq : 2 ≤ q) (r : ℕ) : Split (graph hq r) ∧ (graph hq r).Connected := by
  let k (x : U (2*q^2) q) : W q r := Sum.inl (.inl x)
  let K := Set.range k
  have a : (graph hq r).IsClique K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne;exact (show x ≠ y from fun e => ne (congrArg k e))
  refine ⟨⟨K,a,?_⟩,?_⟩
  · rintro ((x|x)|x) u ((y|y)|y) v <;> simp [K,k,graph,pad,G,rel,adj,root,c] at *
  let z : W q r := Sum.inl (root hq)
  have all (x : U (2*q^2) q) : (graph hq r).Reachable (k x) z := by
    by_cases e : k x = z
    · rw [e]
    exact (a ⟨x,rfl⟩ ⟨_,rfl⟩ e).reachable
  have reach (v : W q r) : (graph hq r).Reachable v z := by
    rcases v with (x|i)|l
    · exact all x
    · let x : U (2*q^2) q := (i,⟨0,by omega⟩)
      exact (show (graph hq r).Adj (.inl (.inr i)) (k x) from rfl).reachable.trans (all x)
    exact (show (graph hq r).Adj (.inr l) z from rfl).reachable
  let inst : Nonempty (W q r) := ⟨z⟩
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩

theorem formulas (hq : 2 ≤ q) (r : ℕ) :
    Fintype.card (W q r) = N q+r ∧
    ((GapExtremal.E2 (graph hq r)):ℝ) = E q r ∧
    (sop (graph hq r):ℝ) = J q r ∧
    ((graph hq r).cliquePartitionNumber:ℝ) - (graph hq r).fracCliquePartitionNumber = D q := by
  have sp : 2 ≤ 2*q^2 := by nlinarith
  have e : (graph hq r).fracCliquePartitionNumber =
      (G (2*q^2) q).fracCliquePartitionNumber + r :=
    padFrac (primal hq le_rfl) ((total hq).trans (fractional hq le_rfl).symm)
  refine ⟨by simp [W,V,N];ring,?_,?_,?_⟩
  · let P := big (2*q^2) q
    have p : (G (2*q^2) q).IsCliquePartition P := bigPart hq sp
    have id := GapExtremal.sum_choose_of_partition (graph hq r)
      ((parts (o:=root hq) (r:=r)).mpr p)
    rw [plus,sum_union (dis _),sum_image oi.injOn,sum_image li.injOn] at id
    simp only [co,lc,Nat.choose_self,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      GapExtremal.sum_choose_of_partition _ p] at id
    rw [← id,Nat.cast_add,edgeCount hq sp];rfl
  · obtain ⟨P,p,b⟩ := witness hq (le_refl (2*q^2))
    have m (D) (d : restricted (G (2*q^2) q) D) : P.card ≤ D.card := by
      exact_mod_cast b.trans (lowRestricted hq le_rfl d)
    rw [graph,padSop e p m,Nat.cast_add,le_antisymm b (lowRestricted hq le_rfl p)];rfl
  rw [e,graph,padCP,integral hq sp,fractional hq le_rfl,Nat.cast_add];unfold D;ring

theorem allOrders {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (q r : ℕ) (hq : 2 ≤ q),
      Fintype.card (W q r) = n ∧ Split (graph hq r) ∧ (graph hq r).Connected ∧
      |(sop (graph hq r):ℝ) / (GapExtremal.E2 (graph hq r):ℝ) - 1| < ε ∧
      |(((graph hq r).cliquePartitionNumber:ℝ) - (graph hq r).fracCliquePartitionNumber) / n - 1| < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (9/ε)
  refine ⟨N (k+2),fun n hn => ?_⟩
  obtain ⟨q,r,le,rfl,hr⟩ := step (show 2 ≤ k+2 by omega) hn
  have hq : 2 ≤ q := by omega
  obtain ⟨a,b,c,d⟩ := formulas hq r
  obtain ⟨ep,x,y,z,t⟩ := rates hq hr
  have u : 9 < (q:ℝ)*ε := (div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast (show k ≤ q by omega)))
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have aux (A B : ℝ) (p : 0 < B) (d : 0 ≤ B-A) (v : (q:ℝ)*(B-A) ≤ 9*B) : |A/B-1| < ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one p).mpr (by linarith))),neg_sub]
    rw [sub_lt_comm, lt_div_iff₀ p]
    apply lt_of_mul_lt_mul_left _ qp.le
    linarith [mul_lt_mul_of_pos_right u p]
  refine ⟨q,r,hq,a,(splitConnected hq r).1,(splitConnected hq r).2,?_⟩
  rw [b,c,d,Nat.cast_add]
  exact ⟨aux _ _ ep x (by linarith),aux _ _ (by unfold N;positivity) z t⟩
end Note
end
end

section

/-! ## Transition/Blocks -/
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
lemma upper {g : SimpleGraph X} {k P} (p : legal g k P) : price g k ≤ P.card :=
  Nat.sInf_le (show P.card ∈ {n | ∃ D, legal g k D ∧ D.card = n} from ⟨P,p,rfl⟩)

open Note.Pad
lemma pricePad {g : SimpleGraph X} (o : X) {r : ℕ}
    (e : (pad g o r).fracCliquePartitionNumber = g.fracCliquePartitionNumber + r)
    {k : ℕ} (hk : 3 ≤ k) {P} (p : legal g k P) :
    price (pad g o r) k = price g k + r := by
  have liftP (A) : legal (pad g o r) k (plus r o A) ↔ legal g k A := by
    unfold legal
    rw [parts]
    apply and_congr_right
    intro _
    have sub (B D : Finset X) : old r B ⊆ old r D ↔ B ⊆ D := by
      constructor
      · intro h x a
        have := h (show Sum.inl x ∈ old r B by simp [old,a])
        simpa [old] using this
      intro u; exact image_mono _ u
    constructor
    · intro h B m
      have t := h (old r B) (mem_union_left _ (mem_image.mpr ⟨B,m,rfl⟩))
      unfold allow at *
      rw [co,oldOpt e] at t
      rcases t with a|a|⟨a,D,d,u⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      right; right; refine ⟨a,?_⟩
      by_cases ex : ∃ C, D = old r C
      · obtain ⟨C,rfl⟩ := ex
        exact ⟨C,(oldOpt e C).mp d,(sub _ _).mp u⟩
      have l : k ≤ D.card := a.trans (by rw [← co (r:=r) B]; exact card_le_card u)
      obtain ⟨z,zp,_,hz⟩ := d
      obtain ⟨ez,_⟩ := pull zp
      have z0 : ¬∃ i, D = leaf o i := by
        rintro ⟨i,rfl⟩;rw [lc] at l;omega
      rw [ez,other _ ex z0] at hz
      exact (lt_irrefl _ hz).elim
    intro h Q m
    rcases mem_union.mp m with a|a
    · obtain ⟨B,mb,rfl⟩ := mem_image.mp a
      unfold allow;rw [co,oldOpt e]
      exact (h B mb).imp_right (Or.imp_right (fun ⟨l,D,d,u⟩ => ⟨l,old r D,(oldOpt e D).mpr d,(sub _ _).mpr u⟩))
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact Or.inl (lc _)
  obtain ⟨A,a,t⟩ : ∃ A, legal g k A ∧ A.card = price g k :=
    Nat.sInf_mem (show {n | ∃ D, legal g k D ∧ D.card = n}.Nonempty from ⟨_,P,p,rfl⟩)
  have l : IsLeast {n | ∃ D, legal (pad g o r) k D ∧ D.card = n} (price g k+r) := by
    refine ⟨⟨_,(liftP A).mpr a,by rw [size,t]⟩,?_⟩
    rintro _ ⟨D,d,rfl⟩;obtain ⟨B,rfl⟩ := exhaust d.1
    rw [size];exact Nat.add_le_add_right (upper ((liftP B).mp d)) _
  exact l.csInf_eq

variable {s q k : ℕ}
def start (s q : ℕ) : ℝ := s + (q:ℝ)^2 * B s
lemma start_eq (s q : ℕ) : start s q = B (s*q)+(s:ℝ)*q-s*(B (q+1)-1) := by
  unfold start B;push_cast;ring

def packing (k : ℕ) (A : Finset (Finset (V s q))) :=
  (∀ Q ∈ A, k ≤ Q.card ∧ ∃ f, Q ⊆ T f) ∧
  (∀ Q ∈ A, ∀ R ∈ A, Q ≠ R → (Q ∩ R).card ≤ 1)

lemma feasible (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : 3 ≤ k)
    {D : Finset (Finset (V s q))} (d : packing k D) :
    ∃ P, legal (G s q) k P ∧ (P.card : ℝ) + ∑ Q ∈ D, save Q = start s q := by
  let L := univ.image (H q : Fin s → _)
  have l (Q) (m : Q ∈ L) : ∃ i, Q = H q i := by simpa [L,eq_comm] using m
  have mixed {Q} (a : Q ∈ D) (i : Fin s) {x y : V s q}
      (u : x ∈ Q) (v : y ∈ Q) (g : x ∈ H q i) (j : y ∈ H q i) : x = y := by
    obtain ⟨f,h⟩ := (d.1 Q a).2
    have b := h u;have c := h v
    rcases x with ⟨x,w⟩|x <;> rcases y with ⟨y,z⟩|y <;>
      simp [H,T,Note.c,Note.h] at b c g j ⊢; grind
  have dis : Disjoint L D := by
    rw [disjoint_left];intro Q m a
    obtain ⟨i,rfl⟩ := l Q m
    obtain ⟨f,hf⟩ := (d.1 _ a).2
    exact th f i (hf (by simp))
  have cl : ∀ Q ∈ L ∪ D, 2 ≤ Q.card ∧ (G s q).IsClique (Q : Set _) := by
    intro Q m
    rcases mem_union.mp m with a|a
    · obtain ⟨i,rfl⟩ := l Q a;exact ⟨by rw [hc];omega,Hcl _⟩
    obtain ⟨b,f,h⟩ := d.1 Q a
    exact ⟨by omega,(Tcl f).subset (fun _ m => h m)⟩
  obtain ⟨P,p,sub,rest⟩ := complete cl (by
    intro Q m R n x a y b ne u v
    rcases mem_union.mp m with c|c <;> rcases mem_union.mp n with e|e
    · obtain ⟨i,rfl⟩ := l Q c;obtain ⟨j,rfl⟩ := l R e
      rcases x with ⟨x,w⟩|x <;> simp [H,Note.c,Note.h] at a u ⊢ <;> grind
    · obtain ⟨i,rfl⟩ := l Q c; exact (ne (mixed e i u v a b)).elim
    · obtain ⟨i,rfl⟩ := l R e; exact (ne (mixed c i a b u v)).elim
    by_contra z
    exact ne (card_le_one.mp (d.2 Q c R e z) _ (mem_inter.mpr ⟨a,u⟩) _ (mem_inter.mpr ⟨b,v⟩)))
  refine ⟨P,⟨p,?_⟩,?_⟩
  · intro Q m
    by_cases z : Q ∈ L ∪ D
    · rcases mem_union.mp z with a|a
      · exact Or.inr (Or.inl ((support_iff hq hs _).mpr (Or.inl (l Q a))))
      obtain ⟨b,f,h⟩ := d.1 Q a
      exact Or.inr (Or.inr ⟨b,T f,(support_iff hq hs _).mpr (Or.inr ⟨f,rfl⟩),h⟩)
    exact Or.inl (rest Q m z)
  have g := count p
  have t : ∑ Q ∈ L ∪ D, save Q = ∑ Q ∈ P, save Q := by
    apply sum_subset sub; intro Q m a;rw [save,rest Q m a];norm_num [B]
  rw [← t,sum_union dis,Hsum,edgeCount hq (by nlinarith)] at g
  rw [start_eq];linarith

lemma extract (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : q+2 ≤ k) (ks : k ≤ s) :
    ∃ D : Finset (Finset (V s q)), packing k D ∧
      start s q ≤ (price (G s q) k : ℝ) + ∑ Q ∈ D, save Q := by
  obtain ⟨A,a,_⟩ := feasible hq hs (k:=k) (by omega) (D:=∅) (by simp [packing])
  obtain ⟨P,p,e⟩ : ∃ P, legal (G s q) k P ∧ P.card = price (G s q) k :=
    Nat.sInf_mem (show {n | ∃ D, legal (G s q) k D ∧ D.card = n}.Nonempty from ⟨_,A,a,rfl⟩)
  let D := P.filter fun Q => k ≤ Q.card
  let L := univ.image (H q : Fin s → _)
  have pack : packing k D := by
    constructor
    · intro Q m
      obtain ⟨u,v⟩ := mem_filter.mp m
      refine ⟨v,?_⟩
      obtain ⟨R,r,h⟩ : ∃ R, optimal (G s q) R ∧ Q ⊆ R := by
        rcases p.2 Q u with b|b|b
        · omega
        · exact ⟨Q,b,Subset.rfl⟩
        exact b.2
      rcases (support_iff hq hs _).mp r with ⟨i,rfl⟩|⟨f,rfl⟩
      · have t := card_le_card h;rw [hc] at t;omega
      exact ⟨f,h⟩
    intro Q m R n z
    rw [card_le_one]
    intro x u y v;by_contra ne
    exact z (uniquePair p.1 (mem_filter.mp m).1 (mem_filter.mp n).1 ne
      (mem_inter.mp u).1 (mem_inter.mp v).1 (mem_inter.mp u).2 (mem_inter.mp v).2)
  refine ⟨D,pack,?_⟩
  have dis : Disjoint L D := by
    rw [disjoint_left];intro Q m b
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have h := (mem_filter.mp b).2;rw [hc] at h;omega
  have t : ∑ Q ∈ P, save Q ≤ ∑ Q ∈ L ∪ D, save Q := by
    have z : ∑ Q ∈ L ∪ D, save Q = ∑ Q ∈ P ∪ (L ∪ D), save Q := by
      apply sum_subset subset_union_right
      intro Q m b
      have u := (mem_union.mp m).resolve_right b
      have w : ¬ k ≤ Q.card := fun i => b (mem_union_right _ (mem_filter.mpr ⟨u,i⟩))
      rcases p.2 Q u with h|h|h
      · rw [save,h];norm_num [B]
      · rcases (support_iff hq hs _).mp h with ⟨i,rfl⟩|⟨f,rfl⟩
        · exact (b (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))).elim
        rw [tcard] at w;omega
      exact (w h.1).elim
    rw [z];apply sum_le_sum_of_subset_of_nonneg subset_union_left
    intro Q m b;apply posB
    rcases mem_union.mp ((mem_union.mp m).resolve_left b) with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h;rw [hc];omega
    exact p.1.two_le Q (mem_filter.mp h).1
  rw [sum_union dis,Hsum] at t
  have g := count p.1
  rw [edgeCount hq (by omega),e] at g
  rw [start_eq];linarith
end Transition
end
end

section

/-! ## Transition/Design -/
open Finset Note
open scoped Classical
noncomputable section
namespace Transition
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {s q k : ℕ}
lemma design (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : 3 ≤ k)
    (d : F) (A : Finset (F × F)) (len : ∀ w ∈ A, (word d w).card = k)
    (m : ℕ) (hm : Fintype.card F - 1 = m*q) (sm : (Fintype.card F + 1)*m = s) :
    (price (G s q) k : ℝ) + A.card * (B k - 1) ≤ start s q := by
  let e : {y : F // y ≠ 0} ≃ Fin m × Fin q :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun x : F => x = 0),Fintype.card_subtype_eq]
      simpa using hm)
  let a : Option F × Fin m ≃ Fin s := Fintype.equivOfCardEq (by simpa using sm)
  let row := fun x : Pt F => a (x.1,(e x.2).1)
  let col := fun x : Pt F => (e x.2).2
  let f := fun x : Pt F => c (row x) (col x)
  have first {x y : Pt F} (h : row x = row y) : x.1 = y.1 :=
    (Prod.mk.inj (a.injective h)).1
  have inj : Function.Injective f := by
    intro x y h
    have h' : row x = row y ∧ col x = col y := Prod.mk.inj (Sum.inl.inj h)
    exact Prod.ext (first h'.1) (e.injective (Prod.ext (Prod.mk.inj (a.injective h'.1)).2 h'.2))
  let C := fun w => (word d w).image f
  have size (w) (hw : w ∈ A) : (C w).card = k :=
    (card_image_of_injective _ inj).trans (len w hw)
  have recov {w u} {x y : V s q} (ne : x ≠ y) (xm : x ∈ C w) (ym : y ∈ C w)
      (xn : x ∈ C u) (yn : y ∈ C u) : w = u := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ym
    have ii : i ∈ word d u := by
      obtain ⟨z,hz,e⟩ := mem_image.mp xn
      exact inj e ▸ hz
    have jj : j ∈ word d u := by
      obtain ⟨z,hz,e⟩ := mem_image.mp yn
      exact inj e ▸ hz
    exact recover (fun eq => ne (congrArg f (oneCol hi hj eq)))
      ((mem_word.mp hi).trans (mem_word.mp ii).symm) ((mem_word.mp hj).trans (mem_word.mp jj).symm)
  have pk : packing k (A.image C) := by
    constructor
    · intro Q h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      refine ⟨(size w hw).ge,?_⟩
      have ext (i : Fin s) : ∃ z : Fin q, ∀ x ∈ word d w, row x = i → z = col x := by
        by_cases h : ∃ x ∈ word d w, row x = i
        · obtain ⟨x,hx,rfl⟩ := h
          exact ⟨col x,fun y hy t => congrArg col (oneCol hx hy (first t.symm))⟩
        exact ⟨⟨0,by omega⟩,fun y hy t => (h ⟨y,hy,t⟩).elim⟩
      choose g hg using ext
      refine ⟨g,?_⟩
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact (tc _ _ _).mpr (hg _ x hx rfl)
    intro Q h R b ne
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    obtain ⟨u,_,rfl⟩ := mem_image.mp b
    rw [card_le_one];intro x hx y hy;by_contra z
    exact ne (congrArg C (recov z (mem_inter.mp hx).1 (mem_inter.mp hy).1
      (mem_inter.mp hx).2 (mem_inter.mp hy).2))
  have ci : Set.InjOn C A := by
    intro w hw u _ eq
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (C w).card by rw [size w hw];omega)
    exact recov ne hx hy (eq ▸ hx) (eq ▸ hy)
  obtain ⟨P,hP,tot⟩ := feasible hq hs hk pk
  rw [sum_image ci] at tot
  have id : ∑ w ∈ A, save (C w) = A.card * (B k-1) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun w hw => by rw [save,size w hw])
  rw [id] at tot
  exact (add_le_add_left (show (price (G s q) k : ℝ) ≤ P.card by exact_mod_cast upper hP) _).trans_eq tot

def classes (p : ℕ) := (p^2+1)*(p+1)
lemma paramEq {p : ℕ} (hp : 4 ≤ p) :
    2*(p-1)^2 ≤ classes p ∧
    classes p * (p-1) + 1 = p^4 ∧
    p^2-1 = (p+1)*(p-1) ∧ p^2+1 ≤ classes p ∧
    3 * classes p + 1 ≤ p^4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold classes
  rw [show 4+a-1 = 3+a by omega]
  refine ⟨?_,by ring,?_,?_,?_⟩
  · nlinarith [Nat.zero_le (a^3)]
  · have : (4+a)^2 = (4+a+1)*(3+a)+1 := by ring
    omega
  · nlinarith [Nat.zero_le (a^3)]
  nlinarith [Nat.zero_le (a^4),Nat.zero_le (a^3)]

def cost (p k : ℕ) : ℝ := price (G (classes p) (p-1)) k
def base (p : ℕ) := start (classes p) (p-1)
lemma both {p : ℕ} (hp : 4 ≤ p) (hF : Fintype.card F = p^2) (e : ℕ)
    (he : e = 1 ∨ (∀ x : F, x+x = 0)) :
    cost p (p^2) + ((p:ℝ)^4-1)*(B (p^2)-1) ≤ base p ∧
    cost p (p^2+1) + (((p:ℝ)^2-1)*((p:ℝ)^2-e)/2)*(B (p^2+1)-1) ≤ base p := by
  obtain ⟨hs,_,hm,_,_⟩ := paramEq hp
  have h : 3 ≤ p^2 := by nlinarith
  have m : Fintype.card F - 1 = (p+1)*(p-1) := by rw [hF];exact hm
  have s : (Fintype.card F+1)*(p+1) = classes p := by rw [hF];rfl
  constructor
  · have t := design (by omega : 2 ≤ p-1) hs h (0:F) (univ.erase (0,0))
      (fun w hw => (linearSize w (mem_erase.mp hw).1).trans hF) _ m s
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod,hF,
      Nat.cast_sub (by nlinarith : 1 ≤ p^2*p^2)] at t
    push_cast at t
    unfold cost base
    convert t using 2; ring
  have t := design (by omega : 2 ≤ p-1) hs (by omega : 3 ≤ p^2+1) (1:F) (good F)
    (fun w hw => by rw [quadSize hw,hF]) _ m s
  have b := goodCount e he
  rw [hF] at b
  have l : ((p:ℝ)^2-1)*((p:ℝ)^2-e)/2 ≤ (good F).card := by
    have g : ((p^2-1:ℕ):ℝ)*((p^2-e:ℕ):ℝ) ≤ 2*(good F).card := by exact_mod_cast b
    rw [Nat.cast_sub (by omega : 1 ≤ p^2)] at g
    push_cast at g
    by_cases z : e ≤ p^2
    · rw [Nat.cast_sub z] at g;push_cast at g; linarith
    have z' : (p:ℝ)^2 ≤ e := by exact_mod_cast (lt_of_not_ge z).le
    have p' : (4:ℝ) ≤ p := by exact_mod_cast hp
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by nlinarith) (by linarith)) (by norm_num)) (by positivity)
  exact (add_le_add_right (mul_le_mul_of_nonneg_right l (posB (by omega : 2 ≤ p^2+1))) _).trans t

theorem attainable {p : ℕ} (hp : 4 ≤ p) (pp : IsPrimePow p) :
    cost p (p^2) + ((p:ℝ)^4-1)*(B (p^2)-1) ≤ base p ∧
    cost p (p^2+1) + (((p:ℝ)^2-1)^2/2)*(B (p^2+1)-1) ≤ base p := by
  obtain ⟨b,j,hb,hj,rfl⟩ := (isPrimePow_nat_iff p).mp pp
  let _ : Fact b.Prime := ⟨hb⟩
  let _ : Fintype (GaloisField b (j*2)) := Fintype.ofFinite _
  have h : Fintype.card (GaloisField b (j*2)) = (b^j)^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card b (n:=j*2) (by omega),pow_mul]
  have t := both hp h 1 (.inl rfl)
  rw [Nat.cast_one,← sq ((↑(b^j : ℕ) : ℝ)^2-1)] at t
  exact t
end Transition
end
end

section

/-! ## Transition/Net -/
open Finset Note Note.Pad
open scoped Classical
noncomputable section
namespace Transition
variable {s q : ℕ}
abbrev Y (s q r : ℕ) := V s q ⊕ Fin r
def center (hs : 2 ≤ s) (hq : 2 ≤ q) : V s q := c ⟨0,by omega⟩ ⟨0,by omega⟩
def net (hs : 2 ≤ s) (hq : 2 ≤ q) (r : ℕ) := pad (G s q) (center hs hq) r

theorem splitConnected (hs : 2 ≤ s) (hq : 2 ≤ q) (r : ℕ) : Split (net hs hq r) ∧ (net hs hq r).Connected := by
  let k (x : U s q) : Y s q r := Sum.inl (.inl x)
  let K := Set.range k
  have a : (net hs hq r).IsClique K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne;exact (show x ≠ y from fun e => ne (congrArg k e))
  refine ⟨⟨K,a,?_⟩,?_⟩
  · rintro ((x|x)|x) u ((y|y)|y) v <;> simp [K,k,net,pad,G,rel,adj,center,c] at *
  let z : Y s q r := Sum.inl (center hs hq)
  have all (x : U s q) : (net hs hq r).Reachable (k x) z := by
    by_cases e : k x = z
    · rw [e]
    exact (a ⟨x,rfl⟩ ⟨_,rfl⟩ e).reachable
  have reach (v : Y s q r) : (net hs hq r).Reachable v z := by
    rcases v with (x|i)|l
    · exact all x
    · let x : U s q := (i,⟨0,by omega⟩)
      exact (show (net hs hq r).Adj (.inl (.inr i)) (k x) from rfl).reachable.trans (all x)
    exact (show (net hs hq r).Adj (.inr l) z from rfl).reachable
  let inst : Nonempty (Y s q r) := ⟨z⟩
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩


theorem graphData (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (sp : 2 ≤ s) (r : ℕ) :
    Fintype.card (Y s q r) = s*q+s+r ∧
    (GapExtremal.E2 (net sp hq r):ℝ) = B (s*q)+(s:ℝ)*q+r ∧
    (net sp hq r).cliquePartitionNumber = s*q+1+r ∧
    (net sp hq r).fracCliquePartitionNumber = (s:ℝ)+(q:ℝ)^2+r ∧
    ∀ k ≥ 3, price (net sp hq r) k = price (G s q) k+r := by
  have e : (net sp hq r).fracCliquePartitionNumber =
      (G s q).fracCliquePartitionNumber + r :=
    padFrac (primal hq hs) ((total hq).trans (fractional hq hs).symm)
  refine ⟨by simp [Y,V],?_,by rw [net,padCP,integral hq sp],by rw [e,fractional hq hs],?_⟩
  · have p := bigPart hq sp
    have id := GapExtremal.sum_choose_of_partition (net sp hq r)
      ((parts (o:=center sp hq) (r:=r)).mpr p)
    rw [plus,sum_union (dis _),sum_image oi.injOn,sum_image li.injOn] at id
    simp only [co,lc,Nat.choose_self,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      GapExtremal.sum_choose_of_partition _ p] at id
    rw [← id,Nat.cast_add,edgeCount hq sp]
  intro k hk
  obtain ⟨P,p,_⟩ := feasible hq hs hk (D:=∅) (by simp [packing])
  exact pricePad _ e hk p
end Transition
end
end

section

/-! ## Transition/Lower -/
open Finset Note
open scoped Classical
noncomputable section
namespace Transition

variable {s q k : ℕ} {D : Finset (Finset (V s q))}
lemma propD (d : packing k D) :
    (∀ Q ∈ D, Q ⊆ core s q) ∧ (∀ Q ∈ D, k ≤ (Q.card : ℝ) ∧ (Q.card : ℝ) ≤ s) := by
  constructor
  · intro Q m x hx
    obtain ⟨f,h⟩ := (d.1 Q m).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp (h hx)
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  intro Q m
  obtain ⟨l,f,h⟩ := d.1 Q m
  have u := card_le_card h
  rw [tcard] at u
  exact_mod_cast And.intro l u

lemma essential (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : q+2 ≤ k) (ks : k ≤ s)
    (hv : (s:ℝ)*q ≤ (k:ℝ)*(k-2:ℝ))
    (sl : (s:ℝ)+k-1 ≤ B k-1) :
    start s q ≤ (price (G s q) k : ℝ) + ((k:ℝ)-1)*(k-2:ℝ)/2*(B k-1) := by
  obtain ⟨D,d,z⟩ := extract hq hs hk ks
  obtain ⟨c,u⟩ := propD d
  have v : ((core s q).card:ℝ) ≤ (k:ℝ)*(k-2:ℝ) := by rw [coreCard,Nat.cast_mul];exact hv
  exact z.trans (add_le_add_right (SplitSupport.critical _ _ c d.2 k s
    (by exact_mod_cast (show 3 ≤ k by omega)) v u sl) _)

lemma tailBound (d : packing k D) (R t : ℝ) (hr : 0 < R) (ht : 0 < t)
    (hv : (s:ℝ)*q ≤ R^2) (hk : R+t = k) (ks : k ≤ s) :
    ∑ Q ∈ D, save Q ≤ R^2 * (R^2/t+4*s) := by
  obtain ⟨sub,sz⟩ := propD d
  let b : ℝ := D.card
  let A : ℝ := ∑ Q ∈ D, (Q.card:ℝ)
  have hk0 : 0 < (k:ℝ) := by linarith
  have ks' : (k:ℝ) ≤ s := by exact_mod_cast ks
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hA : b*k ≤ A := by
    have hu := sum_le_sum (s:=D) (f:=fun _ => (k:ℝ)) (g:=fun Q => (Q.card:ℝ))
      (fun Q m => (sz Q m).1)
    simpa [b,A] using hu
  have key : A ≤ R^2+b*R := by
    by_cases h : D.Nonempty
    · have hb1 : 1 ≤ b := by unfold b;exact_mod_cast card_pos.mpr h
      have ha : 0 < A := by nlinarith
      have z := SplitSupport.incidence _ _ sub d.2
      rw [coreCard,Nat.cast_mul] at z
      have zz : A^2 ≤ R^2*(A+b*(b-1)) :=
        z.trans (mul_le_mul_of_nonneg_right hv (by change 0 ≤ A+b*(b-1);nlinarith))
      apply le_of_mul_le_mul_left _ ha
      have u : b*R ≤ A := by nlinarith
      nlinarith only [zz,mul_le_mul_of_nonneg_right u (mul_nonneg hb hr.le),mul_nonneg (sq_nonneg R) hb]
    simp [A,b,not_nonempty_iff_eq_empty.mp h,sq_nonneg]
  have tb : b*t ≤ R^2 := by nlinarith
  have bp : b ≤ R^2/t := (le_div_iff₀ ht).mpr tb
  calc
    _ ≤ ∑ Q ∈ D, ((k:ℝ)^2 + (s:ℝ)*(Q.card-k:ℝ)) := by
      apply sum_le_sum
      intro Q m
      obtain ⟨hl,hu⟩ := sz Q m
      unfold save B
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2*(s:ℝ)-Q.card-k by linarith)]
    _ = b*(k:ℝ)^2+s*(A-b*k) := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
      simp [A,b]
    _ ≤ _ := by
      have h1 : A-b*k ≤ R^2 := by nlinarith
      have h2 : 2*R+t ≤ 3*s := by linarith
      rw [← hk] at h1 ⊢
      nlinarith only [mul_le_mul_of_nonneg_right bp (sq_nonneg R),
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s),
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hb ht.le),
        mul_le_mul_of_nonneg_right tb (Nat.cast_nonneg s)]
end Transition
end
end

section

/-! ## Transition/Bounds -/
open Note Finset
open scoped Classical
noncomputable section
namespace Transition

theorem lower {p : ℕ} (hp : 4 ≤ p) :
    base p ≤ cost p (p^2+1) + ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1) := by
  obtain ⟨hs,eq,_,ks,small⟩ := paramEq hp
  have v : (classes p:ℝ)*(↑(p-1:ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast eq
  have w : 3*(classes p:ℝ)+1 ≤ (p:ℝ)^4 := by exact_mod_cast small
  have u : (4:ℝ) ≤ p := by exact_mod_cast hp
  have sq : 16 ≤ (p:ℝ)^2 := by nlinarith
  have t := essential (by omega : 2 ≤ p-1) hs (by nlinarith : p-1+2 ≤ p^2+1) ks
    (by push_cast;linarith) (by unfold B;push_cast;nlinarith [sq_nonneg ((p:ℝ)^2-8)])
  unfold base cost
  convert t using 2
  push_cast;ring

theorem exactEven {p : ℕ} (hp : 4 ≤ p) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F = p^2) (ch : ∀ x : F, x+x = 0) :
    cost p (p^2+1) + ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1) = base p := by
  have a := (both hp h 0 (.inr ch)).2
  rw [Nat.cast_zero,sub_zero,mul_comm ((p:ℝ)^2-1)] at a
  exact le_antisymm a (lower hp)

theorem exactFour {a : ℕ} (ha : 2 ≤ a) :
    let p := 2^a
    cost p (p^2+1) + ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1) = base p := by
  let _ : Fintype (GaloisField 2 (a*2)) := Fintype.ofFinite _
  have h : Fintype.card (GaloisField 2 (a*2)) = (2^a)^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 (n:=a*2) (by omega),pow_mul]
  apply exactEven (show 2^2 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha) h
  intro x
  rw [← two_mul,show (2 : GaloisField 2 (a*2)) = 0 by
    simpa using (CharP.cast_eq_zero (GaloisField 2 (a*2)) 2),zero_mul]

lemma bounded {p k : ℕ} (hp : 4 ≤ p) (hk : 3 ≤ k) : cost p k ≤ base p := by
  obtain ⟨P,pP,eq⟩ := feasible (by omega : 2 ≤ p-1) (paramEq hp).1 hk (D:=∅) (by simp [packing])
  rw [sum_empty,add_zero] at eq
  unfold cost base;rw [← eq];exact_mod_cast upper pP

lemma tails {p t : ℕ} (hp : 4 ≤ p) (ht : 1 ≤ t) :
    base p ≤ cost p (p^2+t) + (p:ℝ)^4 * ((p:ℝ)^4/(↑(min t p):ℝ)+4*classes p) := by
  obtain ⟨hs,eq,_,_,_⟩ := paramEq hp
  let k := p^2 + min t p
  have kl : p-1+2 ≤ k := by
    have : p+2 ≤ p^2 := by nlinarith
    unfold k;omega
  have ks : k ≤ classes p := by
    unfold k classes;nlinarith [min_le_right t p,Nat.zero_le (p^3)]
  obtain ⟨D,d,z⟩ := extract (by omega : 2 ≤ p-1) hs kl ks
  have v : (classes p:ℝ)*(↑(p-1:ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast eq
  have b := tailBound d ((p:ℝ)^2) (↑(min t p):ℝ) (by positivity)
    (by exact_mod_cast (show 0 < min t p by omega)) (by linarith)
    (by unfold k;push_cast;rfl) ks
  rw [← pow_mul] at b
  obtain ⟨P,pP,_⟩ := feasible (by omega : 2 ≤ p-1) hs (k:=p^2+t) (by nlinarith) (D:=∅) (by simp [packing])
  obtain ⟨A,hA,e⟩ : ∃ A, legal (G (classes p) (p-1)) (p^2+t) A ∧
      A.card = price (G (classes p) (p-1)) (p^2+t) :=
    Nat.sInf_mem (show {n | ∃ D, legal (G (classes p) (p-1)) (p^2+t) D ∧ D.card = n}.Nonempty from
      ⟨_,P,pP,rfl⟩)
  have h : legal (G (classes p) (p-1)) k A := by
    refine ⟨hA.1,fun Q m => ?_⟩
    exact (hA.2 Q m).imp_right (Or.imp_right (fun ⟨l,u⟩ => ⟨le_trans (by unfold k;omega) l,u⟩))
  exact z.trans (add_le_add (by unfold cost;rw [← e];exact_mod_cast upper h) b)
end Transition
end
end

section

/-! ## Transition/Limits -/
open Filter Note
open scoped Topology
noncomputable section
namespace Transition

def C (n : ℕ) : ℝ := (parameter n : ℝ)^4
lemma cPos : ∀ᶠ n in atTop, 0 < C n := by
  filter_upwards [parTop.eventually (eventually_ge_atTop 4)] with n hn
  unfold C;positivity

lemma poly (f : ℕ → ℝ) (P : ℝ → ℝ) (c : ℝ)
    (cont : Continuous P) (v : P 0 = c)
    (eq : ∀ p : ℕ, 4 ≤ p → P (p:ℝ)⁻¹ = f p) :
    Tendsto (fun n => f (parameter n)) atTop (𝓝 c) := by
  rw [← v]
  apply (cont.continuousAt.tendsto.comp invTop).congr'
  filter_upwards [parTop.eventually (eventually_ge_atTop 4)] with n hn
  exact eq _ hn

lemma invC : Tendsto (fun n => (C n)⁻¹) atTop (𝓝 0) := by
  simpa [C] using invTop.pow 4

lemma classSmall : Tendsto (fun n => (classes (parameter n):ℝ)/C n) atTop (𝓝 0) := by
  apply poly (fun p => (classes p:ℝ)/(p:ℝ)^4) (fun x => x*(1+x^2)*(1+x)) 0 (by fun_prop) (by norm_num)
  intro p hp;unfold classes;push_cast;field_simp

lemma fracSmall : Tendsto (fun n => ((↑(parameter n-1:ℕ):ℝ)^2)/C n) atTop (𝓝 0) := by
  apply poly (fun p => ((↑(p-1:ℕ):ℝ)^2)/(p:ℝ)^4) (fun x => x^2*(1-x)^2) 0 (by fun_prop) (by norm_num)
  intro p hp;rw [Nat.cast_sub (by omega : 1 ≤ p)];push_cast;field_simp

lemma leading : Tendsto (fun n => base (parameter n)/C n^2) atTop (𝓝 (1/2:ℝ)) := by
  apply poly (fun p => base p/((p:ℝ)^4)^2)
    (fun x => (1-x^4)/2 - x*(1+x^2)*(1+x)*(x^2*(1-x)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp
  have t := (paramEq hp).2.1
  have a : (↑(classes p*(p-1):ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast t
  unfold base
  rw [start_eq,← Nat.cast_mul,show (↑(classes p*(p-1):ℕ):ℝ) = (p:ℝ)^4-1 by linarith,
    Nat.sub_add_cancel (by omega : 1 ≤ p)]
  unfold B;rw [show (↑(classes p*(p-1):ℕ):ℝ) = (p:ℝ)^4-1 by linarith];unfold classes;push_cast;field_simp;ring

def linSave (p : ℕ) := ((p:ℝ)^4-1)*(B (p^2)-1)
def quadSave (p : ℕ) := (((p:ℝ)^2-1)^2/2)*(B (p^2+1)-1)
def capSave (p : ℕ) := ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1)
lemma linLimit : Tendsto (fun n => linSave (parameter n)/C n^2) atTop (𝓝 (1/2:ℝ)) := by
  apply poly (fun p => linSave p/((p:ℝ)^4)^2)
    (fun x => (1-x^4)*((1-x^2)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp;unfold linSave B;push_cast;field_simp
lemma quadLimit : Tendsto (fun n => quadSave (parameter n)/C n^2) atTop (𝓝 (1/4:ℝ)) := by
  apply poly (fun p => quadSave p/((p:ℝ)^4)^2)
    (fun x => (1-x^2)^2/2*((1+x^2)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp;unfold quadSave B;push_cast;field_simp;ring
lemma capLimit : Tendsto (fun n => capSave (parameter n)/C n^2) atTop (𝓝 (1/4:ℝ)) := by
  apply poly (fun p => capSave p/((p:ℝ)^4)^2)
    (fun x => (1-x^2)/2*((1+x^2)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp;unfold capSave B;push_cast;field_simp;ring

def R (n : ℕ) := parameter n ^ 2
lemma goodPar : ∀ᶠ n in atTop, 4 ≤ parameter n ∧ IsPrimePow (parameter n) :=
  (parTop.eventually (eventually_ge_atTop 4)).and (parSpec.mono fun _ h => h.1)

theorem lowCost : Tendsto (fun n => cost (parameter n) (R n) / C n^2) atTop (𝓝 0) := by
  have u := leading.sub linLimit
  rw [sub_self] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) u
  · filter_upwards with n;unfold cost;positivity
  filter_upwards [goodPar] with n h
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (attainable h.1 h.2).1) (sq_nonneg _)

end Transition
end
end

section

/-! ## Transition/Rigidity -/
open Finset
noncomputable section
namespace SplitSupport
variable {α : Type*} [DecidableEq α] (V : Finset α) (B : Finset (Finset α))
def excess (k : ℝ) := ∑ A ∈ B, ((A.card:ℝ) - k)

theorem mixedSavings (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1)
    (k s : ℝ) (hk : 3 ≤ k)
    (sizes : ∀ A ∈ B, k ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ s) :
    (k^2 - V.card)*B.card + k*excess B k ≤ (V.card:ℝ)*(k-1) ∧
    ∑ A ∈ B, save A.card ≤ B.card * save k + (s+k-1)/2 * excess B k := by
  constructor
  · let b : ℝ := B.card
    let D : ℝ := ∑ A ∈ B, (A.card:ℝ)
    have eq : excess B k = D - b*k := by simp [excess,D,b,sum_sub_distrib]
    by_cases h : B.Nonempty
    · have hb : 1 ≤ b := by unfold b;exact_mod_cast card_pos.mpr h
      have lo : b*k ≤ D := by
        rw [← sub_nonneg,← eq]
        exact sum_nonneg (fun A a => sub_nonneg.mpr (sizes A a).1)
      have pos : 0 < D := by nlinarith
      have t : D^2 ≤ (V.card:ℝ)*(D+b*(b-1)) := incidence V B sub lin
      rw [eq]
      change (k^2 - V.card)*b + k*(D-b*k) ≤ _
      apply le_of_mul_le_mul_left _ pos
      have hp := mul_le_mul_of_nonneg_right lo (mul_nonneg (Nat.cast_nonneg (α:=ℝ) V.card) (sub_nonneg.mpr hb))
      nlinarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ k by linarith),hp]
    rw [not_nonempty_iff_eq_empty.mp h]
    simpa [excess] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) V.card) (show 0 ≤ k-1 by linarith)
  rw [excess,← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro A h
  obtain ⟨a,c⟩ := sizes A h
  unfold save
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]

theorem rigidSizes (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1)
    (R s : ℝ) (hr : 2 ≤ R) (hv : (V.card:ℝ) = R^2-1)
    (sizes : ∀ A ∈ B, R+1 ≤ (A.card:ℝ) ∧ (A.card:ℝ) ≤ s)
    (strict : s+R < save (R+1))
    (hit : ∑ A ∈ B, save A.card = R*(R-1)/2 * save (R+1)) :
    (B.card:ℝ) = R*(R-1)/2 ∧ ∀ A ∈ B, (A.card:ℝ) = R+1 := by
  obtain ⟨a,b⟩ := mixedSavings V B sub lin _ _ (by linarith) sizes
  rw [hv] at a
  rw [hit] at b
  have z : 0 ≤ excess B (R+1) := sum_nonneg (fun A h => sub_nonneg.mpr (sizes A h).1)
  have t : 2*(B.card:ℝ)+excess B (R+1) ≤ R*(R-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < R+1 by linarith)
    nlinarith only [a]
  have pos : 0 ≤ save (R+1) := by unfold save;nlinarith
  have eq : (B.card:ℝ) = R*(R-1)/2 := by
    by_contra ne
    have l : 0 < R*(R-1)/2 - B.card := by rcases lt_or_gt_of_ne ne with h|h <;> linarith
    have pp : 0 < s+R := by
      by_cases h : B.Nonempty
      · obtain ⟨A,hA⟩ := h
        linarith [(sizes A hA).1,(sizes A hA).2]
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hit
      unfold save at hit
      nlinarith [show 0 < R*(R-1)/2*((R+1)*(R+1-1)/2-1) by
        apply mul_pos <;> nlinarith]
    nlinarith only [b,mul_pos l (sub_pos.mpr strict),mul_le_mul_of_nonneg_right t pp.le]
  refine ⟨eq,?_⟩
  have ex : excess B (R+1) = 0 := by linarith
  exact fun A h => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (s:=B) (fun C u => show 0 ≤ (C.card:ℝ)-(R+1) from sub_nonneg.mpr (sizes C u).1)).mp ex A h)

def deg (x : α) : ℝ := ∑ A ∈ B, if x ∈ A then (1:ℝ) else 0
theorem rigidIncidence (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1)
    (R : ℝ) (hv : (V.card:ℝ) = R^2-1) (b : (B.card:ℝ) = R*(R-1)/2)
    (sz : ∀ A ∈ B, (A.card:ℝ) = R+1) :
    (∀ x ∈ V, deg B x = R/2) ∧ ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = 1 := by
  let f := fun (A : Finset α) x => if x ∈ A then (1:ℝ) else 0
  have sumf (A) (u : A ⊆ V) : ∑ x ∈ V, f A x = (A.card:ℝ) := by
    simp [f, inter_eq_right.mpr u]
  have mass : ∑ x ∈ V, deg B x = (B.card:ℝ)*(R+1) := by
    unfold deg
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun A h => (sumf A (sub A h)).trans (sz A h)
  let g := fun (A C : Finset α) => (if A = C then R else 0) + 1 - (↑(A ∩ C).card:ℝ)
  have pos : ∀ A ∈ B, ∀ C ∈ B, 0 ≤ g A C := by
    intro A a C c
    by_cases n : A = C
    · subst C;simp [g,sz A a]
    simp only [g,ite_eq_right n,zero_add,sub_nonneg]
    exact_mod_cast lin A a C c n
  have row (A) (a : A ∈ B) : ∑ C ∈ B, g A C = R+B.card - ∑ x ∈ V, f A x * deg B x := by
    have i (C : Finset α) : ∑ x ∈ V, f A x*f C x = (↑(A ∩ C).card:ℝ) := by
      rw [← sumf _ (Subset.trans inter_subset_left (sub A a))]
      apply sum_congr rfl;intro x _;by_cases hx : x ∈ A <;> simp [f,hx]
    change _ = R+B.card - ∑ x ∈ V, f A x * ∑ C ∈ B, f C x
    simp_rw [mul_sum]
    rw [sum_comm (s:=V)]
    simp [g,sum_sub_distrib,sum_add_distrib,a,i]
  have eq : (∑ A ∈ B, ∑ C ∈ B, g A C) + (∑ x ∈ V, (deg B x - R/2)^2) = 0 := by
    have rw1 : (∑ A ∈ B, ∑ x ∈ V, f A x * deg B x) = ∑ x ∈ V, deg B x ^ 2 := by
      rw [sum_comm];simp_rw [← sum_mul,sq];rfl
    rw [sum_congr rfl row,sum_sub_distrib,rw1]
    simp_rw [sub_sq]
    simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,mass,sum_const,
      nsmul_eq_mul,b,hv]
    ring
  have v0 := sum_nonneg (s:=V) (fun x _ => sq_nonneg (deg B x-R/2))
  have q0 := fun A a => sum_nonneg (s:=B) (pos A a)
  have w0 := sum_nonneg (s:=B) q0
  constructor
  · intro x h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (s:=V) (fun y _ => sq_nonneg (deg B y-R/2))).mp (by linarith) x h))
  intro A a C c ne
  have d := (sum_eq_zero_iff_of_nonneg q0).mp (by linarith) A a
  have u := (sum_eq_zero_iff_of_nonneg (pos A a)).mp d C c
  simp only [g,ite_eq_right ne,zero_add,sub_eq_zero] at u
  exact_mod_cast u.symm
end SplitSupport
end
end

section

/-! ## Transition/Physical -/
open Note Filter
open scoped Classical Topology
noncomputable section
namespace Transition

def remain (n : ℕ) := n - (classes (parameter n) * (parameter n-1) + classes (parameter n))
abbrev Vert (n : ℕ) := Y (classes (parameter n)) (parameter n-1) (remain n)
def witnessGraph (n : ℕ) : SimpleGraph (Vert n) :=
  if h : 4 ≤ parameter n then
    net (s:=classes (parameter n)) (by have := (paramEq h).2.2.2.1; nlinarith)
      (q:=parameter n-1) (by omega) (remain n)
  else ⊥
def edges (n : ℕ) : ℝ := GapExtremal.E2 (witnessGraph n)
def cp (n : ℕ) : ℝ := (witnessGraph n).cliquePartitionNumber
def frac (n : ℕ) := (witnessGraph n).fracCliquePartitionNumber
def pk (n k : ℕ) : ℝ := price (witnessGraph n) k

theorem data : ∀ᶠ n in atTop,
    Fintype.card (Vert n) = n ∧ Note.Split (witnessGraph n) ∧ (witnessGraph n).Connected ∧
    (n:ℝ) = C n - 1 + classes (parameter n) + remain n ∧
    edges n = C n * (C n - 1)/2 + remain n ∧ cp n = C n + remain n ∧
    frac n = (classes (parameter n):ℝ) + (↑(parameter n-1:ℕ):ℝ)^2 + remain n ∧
    ∀ k ≥ 3, pk n k = cost (parameter n) k + remain n := by
  filter_upwards [goodPar,parSpec] with n hn h
  have hp := hn.1
  obtain ⟨hs,v,_,l,_⟩ := paramEq hp
  have sp : 2 ≤ classes (parameter n) := by nlinarith
  have fits := (Nat.pow_le_pow_left h.2 4).trans (root_spec n).1
  have fit : classes (parameter n)*(parameter n-1)+classes (parameter n) ≤ n := by
    apply le_trans _ fits
    rw [show classes (parameter n)*(parameter n-1) = parameter n^4-1 by omega]
    apply le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
    unfold classes;nlinarith [Nat.zero_le (parameter n^3),Nat.zero_le (parameter n^2)]
  have eq := Nat.add_sub_of_le fit
  have g := graphData (by omega : 2 ≤ parameter n-1) hs sp (remain n)
  obtain ⟨size,e,i,f,t⟩ := g
  have x : (↑(classes (parameter n)*(parameter n-1):ℕ):ℝ) + 1 = C n := by
    unfold C;exact_mod_cast v
  unfold edges cp frac pk witnessGraph
  rw [dite_eq_left hp]
  refine ⟨size.trans eq,(splitConnected _ _ _).1,(splitConnected _ _ _).2,?_,?_,?_,f,?_⟩
  · rw [← x];simp only [add_sub_cancel_right]
    exact_mod_cast eq.symm
  · rw [e,← Nat.cast_mul,← x];unfold B;ring
  · rw [i,v,Nat.cast_add,Nat.cast_pow];rfl
  intro k hk
  rw [t k hk,Nat.cast_add];rfl

theorem leaves : Tendsto (fun n => (remain n:ℝ)/C n) atTop (𝓝 0) := by
  have h := ((scale.sub (tendsto_const_nhds (x:=(1:ℝ)))).add invC).sub classSmall
  norm_num at h
  apply h.congr'
  filter_upwards [data,cPos] with n h p
  change (n:ℝ)/C n - 1 + (C n)⁻¹ - (classes (parameter n):ℝ)/C n = _
  rw [h.2.2.2.1]
  field_simp
  ring

lemma leafSq : Tendsto (fun n => (remain n:ℝ)/(C n)^2) atTop (𝓝 0) := by
  simpa only [mul_zero,sq,div_eq_mul_inv,mul_inv_rev,← mul_assoc] using leaves.mul invC

lemma edgeLimit : Tendsto (fun n => edges n / C n^2) atTop (𝓝 (1/2:ℝ)) := by
  have h := (((tendsto_const_nhds (x:=(1:ℝ))).sub invC).div_const 2).add leafSq
  norm_num at h
  apply h.congr'
  filter_upwards [data,cPos] with n h p
  rw [h.2.2.2.2.1]
  field_simp

lemma cpLimit : Tendsto (fun n => cp n / C n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add leaves
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [data,cPos] with n h p
  rw [h.2.2.2.2.2.1,add_div,div_self p.ne']

lemma gapLimit : Tendsto (fun n => (cp n - frac n) / C n) atTop (𝓝 1) := by
  have h := cpLimit.sub ((classSmall.add fracSmall).add leaves)
  norm_num at h
  apply h.congr'
  filter_upwards [data] with n h
  rw [h.2.2.2.2.2.2.1,sub_div,add_div,add_div]
end Transition
end
end

section

/-! ## Transition/Profile -/
open Filter Note
open scoped Topology
noncomputable section
namespace Transition
theorem midCost : Tendsto (fun n => cost (parameter n) (R n+1) / C n^2) atTop (𝓝 (1/4:ℝ)) := by
  have a := leading.sub capLimit
  have b := leading.sub quadLimit
  rw [show (1:ℝ)/2-1/4=1/4 by norm_num] at a b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [goodPar] with n h
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (lower h.1)) (sq_nonneg _)
  filter_upwards [goodPar] with n h
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (attainable h.1 h.2).2) (sq_nonneg _)

theorem highCost {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => cost (parameter n) (R n+t n) / C n^2) atTop (𝓝 (1/2:ℝ)) := by
  have h : Tendsto (fun n => min (t n) (parameter n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop b),parTop.eventually (eventually_ge_atTop b)]
      with n a c using le_min a c
  have z : Tendsto (fun n => (↑(min (t n) (parameter n)):ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp h).inv_tendsto_atTop
  have g := leading.sub (z.add (classSmall.const_mul 4))
  rw [mul_zero,add_zero,sub_zero] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g leading
  · filter_upwards [goodPar,ht.eventually (eventually_ge_atTop 1),cPos] with n hn h1 pos
    have b := tails hn.1 h1
    change base (parameter n) ≤ cost (parameter n) (R n+t n) +
      C n*(C n/(↑(min (t n) (parameter n)):ℝ)+4*classes (parameter n)) at b
    have e : (↑(min (t n) (parameter n)):ℝ)⁻¹ + 4*((classes (parameter n):ℝ)/C n) =
        C n*(C n/(↑(min (t n) (parameter n)):ℝ)+4*classes (parameter n))/C n^2 := by
      rw [div_eq_mul_inv (C n)];field_simp
    rw [e,← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr b) (sq_nonneg _)
  filter_upwards [goodPar] with n hn
  exact div_le_div_of_nonneg_right (bounded hn.1 (by unfold R;have := hn.1;nlinarith)) (sq_nonneg _)

end Transition
end
end

section

/-! ## Transition/Identity -/
open Note Finset
open scoped Classical
noncomputable section
namespace Transition
variable {s q k : ℕ}

lemma coreCross (Q : Finset (V s q)) (hn : ∀ i, h i ∉ Q) :
    cross Q / 2 ≤ B Q.card := by
  have total : ∑ i, n Q i = (Q.card:ℝ) := by
    have a : ∑ x : V s q, I Q x = (Q.card:ℝ) := by simp [I]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at a
    have z : ∑ i : Fin s, I Q (Sum.inr i) = 0 := by
      apply sum_eq_zero; intro i _
      change I Q (h i) = 0; simp [I,hn]
    rw [z,add_zero] at a
    exact a
  have u (i : Fin s) : ∑ j ∈ univ.erase i, n Q i*n Q j ≤ n Q i*(Q.card-1:ℝ) := by
    rw [← mul_sum,sum_erase_eq_sub (mem_univ _),total]
    by_cases l : n Q i = 0
    · simp [l]
    apply mul_le_mul_of_nonneg_left _ (low Q i)
    apply sub_le_sub_left
    rw [occ] at l ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp l)
  have g := sum_le_sum (s:=univ) (fun i _ => u i)
  rw [← sum_mul,total] at g
  exact div_le_div_of_nonneg_right g (by norm_num)

theorem packingIdentity (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : 3 ≤ k) (ks : k ≤ s) :
    IsGreatest {w : ℝ | ∃ D : Finset (Finset (V s q)), packing k D ∧
      w = ∑ Q ∈ D, save Q} (start s q - price (G s q) k) := by
  have up : ∀ w ∈ {w : ℝ | ∃ D : Finset (Finset (V s q)), packing k D ∧
      w = ∑ Q ∈ D, save Q}, w ≤ start s q - price (G s q) k := by
    rintro _ ⟨D,d,rfl⟩
    obtain ⟨P,p,eq⟩ := feasible hq hs hk d
    have u : (price (G s q) k : ℝ) ≤ P.card := by exact_mod_cast upper p
    linarith
  obtain ⟨A,a,_⟩ := feasible hq hs hk (D:=∅) (by simp [packing])
  obtain ⟨P,p,e⟩ : ∃ P, legal (G s q) k P ∧ P.card = price (G s q) k :=
    Nat.sInf_mem (show {n | ∃ D, legal (G s q) k D ∧ D.card = n}.Nonempty from ⟨_,A,a,rfl⟩)
  let t := fun Q : Finset (V s q) => k ≤ Q.card ∧ ∃ f, Q ⊆ T f
  let D := P.filter t
  have pack : packing k D := by
    refine ⟨fun _ m => (mem_filter.mp m).2,?_⟩
    intro Q m R l ne; rw [card_le_one]
    intro x u y v;by_contra z
    exact ne (uniquePair p.1 (mem_filter.mp m).1 (mem_filter.mp l).1 z
      (mem_inter.mp u).1 (mem_inter.mp v).1 (mem_inter.mp u).2 (mem_inter.mp v).2)
  refine ⟨⟨D,pack,le_antisymm ?_ (up _ ⟨D,pack,rfl⟩)⟩,fun _ m => up _ m⟩
  have qp : 0 < (q:ℝ) := by positivity
  have row (Q) (m : Q ∈ P) :
      cross Q / 2 + legs Q / q ≤ 1 + if t Q then save Q else 0 := by
    have g : 0 ≤ if t Q then save Q else 0 := by
      split
      · exact posB (p.1.two_le _ m)
      exact le_rfl
    by_cases a : ∃ i, h i ∈ Q
    · obtain ⟨i,u⟩ := a
      obtain ⟨z,_,l,_⟩ := hostStats (p.1.isClique Q m) u
      rw [z,l,zero_div,zero_add]
      exact ((div_le_one qp).mpr (high Q i)).trans (le_add_of_nonneg_right g)
    push Not at a
    have z : legs Q = 0 := by simp [legs,I,a]
    rw [z,zero_div,add_zero]
    by_cases tv : t Q
    · rw [ite_eq_left tv,save];linarith [coreCross Q a]
    rw [ite_eq_right tv,add_zero]
    have ok : Q.card = 2 ∨ ∃ i, Q ⊆ H q i := by
      rcases p.2 _ m with l|l|⟨u,C,c,d⟩
      · exact Or.inl l
      · rcases (support_iff hq hs Q).mp l with ⟨i,rfl⟩|⟨f,rfl⟩
        · exact Or.inr ⟨i,Subset.rfl⟩
        exact (tv ⟨by rw [tcard];omega, f,Subset.rfl⟩).elim
      rcases (support_iff hq hs C).mp c with ⟨i,rfl⟩|⟨f,rfl⟩
      · exact Or.inr ⟨i,d⟩
      exact (tv ⟨u,f,d⟩).elim
    rcases ok with l|⟨i,sub⟩
    · have tt := coreCross Q a;norm_num [l,B] at tt;exact tt
    have u : cross Q = 0 := by
      have single (j) (ne : j ≠ i) : n Q j = 0 := by
        unfold n;apply sum_eq_zero;intro x _
        have no : c j x ∉ Q := fun m => ne ((mc i j x).mp (sub m)).symm
        simp [I,no]
      apply sum_eq_zero;intro j _
      apply sum_eq_zero;intro l h
      by_cases eq : j = i
      · subst j;rw [single l (mem_erase.mp h).1,mul_zero]
      rw [single j eq,zero_mul]
    rw [u];norm_num
  have z := sum_le_sum row
  have pair := moments p.1.isFracCliquePartition
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] at pair
  rw [sum_add_distrib,← sum_div,← sum_div,sum_add_distrib,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one,e,pair.1,pair.2.2] at z
  rw [mul_div_cancel_right₀ _ qp.ne'] at z
  unfold start B D
  linarith
end Transition
end
end

section

/-! ## Transition -/
open Filter Note
open scoped Topology Classical
noncomputable section
namespace Transition

lemma rescale {a b c : ℕ → ℝ} {u v : ℝ}
    (ha : Tendsto (fun n => a n / c n) atTop (𝓝 u))
    (hb : Tendsto (fun n => b n / c n) atTop (𝓝 v))
    (hc : ∀ᶠ n in atTop, 0 < c n) (hv : v ≠ 0) :
    Tendsto (fun n => a n / b n) atTop (𝓝 (u/v)) := by
  apply (ha.div hb hv).congr'
  filter_upwards [hc] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

lemma scale' : Tendsto (fun n : ℕ => (n:ℝ)/C n) atTop (𝓝 1) := scale

lemma squareScale : Tendsto (fun n : ℕ => (n:ℝ)^2/C n^2) atTop (𝓝 1) := by
  simpa [div_pow] using scale'.pow 2

lemma c2Pos : ∀ᶠ n in atTop, 0 < C n^2 :=
  cPos.mono fun _ h => pow_pos h _

lemma normPrice (t : ℕ → ℕ) {a : ℝ}
    (h : Tendsto (fun n => cost (parameter n) (R n+t n) / C n^2) atTop (𝓝 a)) :
    Tendsto (fun n => pk n (R n+t n) / C n^2) atTop (𝓝 a) := by
  have z := h.add leafSq
  rw [add_zero] at z
  apply z.congr'
  filter_upwards [goodPar,data] with n hp hd
  have k : 3 ≤ R n+t n := by unfold R;have := hp.1;nlinarith
  rw [hd.2.2.2.2.2.2.2 _ k,add_div]

theorem jump : Tendsto (fun n => (pk n (R n+1)-pk n (R n))/(n:ℝ)^2)
    atTop (𝓝 (1/4:ℝ)) := by
  have h := (normPrice (fun _ => 1) midCost).sub (normPrice (fun _ => 0) lowCost)
  simp only [sub_zero,Nat.add_zero,← sub_div] at h
  simpa only [div_one] using rescale h squareScale c2Pos one_ne_zero

theorem transition :
    (∀ᶠ n in atTop, Fintype.card (Vert n) = n ∧ Note.Split (witnessGraph n) ∧
      (witnessGraph n).Connected) ∧
    Tendsto (fun n => (R n:ℝ)^2/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => edges n/(n:ℝ)^2) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n => cp n/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (cp n-frac n)/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => pk n (R n)/edges n) atTop (𝓝 0) ∧
    Tendsto (fun n => pk n (R n+1)/edges n) atTop (𝓝 (1/2:ℝ)) ∧
    ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
      Tendsto (fun n => pk n (R n+t n)/edges n) atTop (𝓝 1) := by
  refine ⟨data.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩),?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [R,C,← pow_mul] using scale'.inv₀ one_ne_zero
  · simpa only [div_one] using rescale edgeLimit squareScale c2Pos one_ne_zero
  · simpa only [div_one] using rescale cpLimit scale' cPos one_ne_zero
  · simpa only [div_one] using rescale gapLimit scale' cPos one_ne_zero
  · simpa only [zero_div,Nat.add_zero] using rescale (normPrice (fun _ => 0) lowCost)
      edgeLimit c2Pos (by norm_num)
  · have h := rescale (normPrice (fun _ => 1) midCost) edgeLimit c2Pos (by norm_num)
    rw [show (1:ℝ)/4/(1/2)=1/2 by norm_num] at h
    exact h
  intro t ht
  have h := rescale (normPrice t (highCost ht)) edgeLimit c2Pos (by norm_num)
  rw [div_self (by norm_num : (1:ℝ)/2 ≠ 0)] at h
  exact h

end Transition
end
end

section

/-! ## Consequences -/
open Filter Note Finset
open scoped Topology Classical
noncomputable section
namespace Transition

private lemma algebra {r t s b x w : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h1 : 1 ≤ t) (tr : t ≤ r) (rs : r+t ≤ s) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (a : ((r+t)^2 - (r^2-1))*b+(r+t)*x ≤ (r^2-1)*(r+t-1))
    (c : w ≤ b*SplitSupport.save (r+t)+(s+(r+t)-1)/2*x) :
    w ≤ r^2*(r^2/(4*t)+3*s) := by
  have h : 2*t*r*b+(r+t)*x ≤ r^2*(r+t) := by
    nlinarith only [a, mul_nonneg (show 0 ≤ t^2+1 by positivity) hb,
      show 0 ≤ r^2+r+t-1 by nlinarith]
  have bx : 2*t*b ≤ r*(r+t) := by
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [h,mul_nonneg (add_pos hr ht).le hx]
  have xx : x ≤ r^2 := by
    apply le_of_mul_le_mul_left _ (add_pos hr ht)
    nlinarith only [h,show 0 ≤ 2*t*r*b by positivity]
  have xw : (s+(r+t)-1)/2*x ≤ s*r^2 :=
    mul_le_mul (by linarith) xx hx (by linarith)
  have bw : b*SplitSupport.save (r+t) ≤ r^4/(4*t)+2*r^3 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < 4*t)]
    have k3 : (r+t)^3 ≤ r^3+7*t*r^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ t*(4*r+t) by positivity) (sub_nonneg.mpr tr)]
    unfold SplitSupport.save
    nlinarith only [mul_le_mul_of_nonneg_right bx (sq_nonneg (r+t)),
      mul_le_mul_of_nonneg_left k3 hr.le, show 0 ≤ t*b*(r+t) by positivity,mul_nonneg hb ht.le, show 0 ≤ t*r^3 by positivity]
  have ss := mul_le_mul_of_nonneg_right (show r ≤ s by linarith) (sq_nonneg r)
  rw [mul_add,← mul_div_assoc,← pow_add]
  linarith only [c,bw,xw,ss]

theorem fixedFinite {p t : ℕ} (hp : 4 ≤ p) (ht : 1 ≤ t) (tp : t ≤ p) :
    base p ≤ cost p (p^2+t) + (p:ℝ)^4*((p:ℝ)^4/(4*t)+3*classes p) := by
  obtain ⟨hs,eq,_,_,_⟩ := paramEq hp
  have ks : p^2+t ≤ classes p := by unfold classes;nlinarith [Nat.zero_le (p^3)]
  have hq : 2 ≤ p-1 := by omega
  have hk : 3 ≤ p^2+t := by nlinarith
  obtain ⟨D,d,e⟩ := (packingIdentity hq hs hk ks).1
  obtain ⟨sub,sz⟩ := propD d
  obtain ⟨a,c⟩ := SplitSupport.mixedSavings _ _ sub d.2 _ _ (by exact_mod_cast hk) sz
  have v : ((core (classes p) (p-1)).card:ℝ) = ((p:ℝ)^2)^2-1 := by
    rw [coreCard]
    have z : (↑(classes p*(p-1):ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast eq
    linarith
  have xx : 0 ≤ SplitSupport.excess D (↑(p^2+t:ℕ):ℝ) :=
    sum_nonneg fun Q m => sub_nonneg.mpr (sz Q m).1
  rw [v] at a
  push_cast at a c xx
  have f := algebra (r:=(p:ℝ)^2) (t:=t) (s:=classes p) (by positivity)
    (by positivity) (by exact_mod_cast ht) (by exact_mod_cast (show t ≤ p^2 by nlinarith)) (by exact_mod_cast ks)
    (Nat.cast_nonneg _) xx a c
  have g : ∑ Q ∈ D, SplitSupport.save Q.card = base p - cost p (p^2+t) := by
    rw [show base p - cost p (p^2+t) = ∑ Q ∈ D, save Q from e]
    apply sum_congr rfl
    intro Q _
    unfold SplitSupport.save Note.save B
    rfl
  rw [g,← pow_mul] at f
  linarith


theorem fixedOffset (t : ℕ) (ht : 1 ≤ t) :
    ∀ y : ℝ, y < 1-1/(2*t:ℝ) → ∀ᶠ n in atTop, y < pk n (R n+t)/edges n := by
  intro y hy
  have small := classSmall.const_mul 3
  have l := leading.sub (small.const_add (1/(4*t:ℝ)))
  have z := l.div edgeLimit (by norm_num)
  have t0 : 0 < (t:ℝ) := by positivity
  rw [show ((1:ℝ)/2-(1/(4*t:ℝ)+3*0))/(1/2)=1-1/(2*t:ℝ) by field_simp;ring] at z
  filter_upwards [z.eventually (Ioi_mem_nhds hy), goodPar, data,
    parTop.eventually (eventually_ge_atTop t),cPos,edgeLimit.eventually (Ioi_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with n e h hd htp pos ed
  change 0 < edges n / C n^2 at ed
  change y < (base (parameter n)/C n^2-(1/(4*t:ℝ)+3*((classes (parameter n):ℝ)/C n))) /
    (edges n/C n^2) at e
  have k : 3 ≤ R n+t := by unfold R;have := h.1;nlinarith
  rw [hd.2.2.2.2.2.2.2 _ k]
  apply lt_of_lt_of_le e
  rw [← div_div_div_cancel_right₀ (show C n^2 ≠ 0 by positivity)
    (cost (parameter n) (R n+t) + (remain n:ℝ)) (edges n)]
  apply div_le_div_of_nonneg_right _ ed.le
  have f := fixedFinite h.1 ht htp
  change base (parameter n) ≤ cost (parameter n) (R n+t) +
    C n*(C n/(4*t:ℝ)+3*classes (parameter n)) at f
  have eq : 1/(4*t:ℝ)+3*((classes (parameter n):ℝ)/C n) =
    C n*(C n/(4*t:ℝ)+3*classes (parameter n))/C n^2 := by field_simp
  rw [eq,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (remain n)]) (sq_nonneg _)

theorem floorRoot :
    Tendsto (fun n => pk n (Nat.sqrt n)/edges n) atTop (𝓝 1) := by
  have step : ∀ᶠ n in atTop, R n + (2*parameter n+1) ≤ Nat.sqrt n := by
    filter_upwards [parSpec] with n h
    apply Nat.le_sqrt.mpr
    rw [← pow_two]
    rw [show R n + (2*parameter n+1) = (parameter n+1)^2 by unfold R;ring,← pow_mul]
    exact (Nat.pow_le_pow_left h.2 4).trans (root_spec n).1
  have ht : Tendsto (fun n => Nat.sqrt n - R n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [step,parTop.eventually (eventually_ge_atTop b)] with n h k
    omega
  apply (transition.2.2.2.2.2.2.2 _ ht).congr'
  filter_upwards [step] with n h
  rw [Nat.add_sub_of_le (show R n ≤ Nat.sqrt n by omega)]

theorem supportLimit :
    Tendsto (fun n => (Note.sop (witnessGraph n) : ℝ)/edges n) atTop (𝓝 1) := by
  apply (transition.2.2.2.2.2.2.2 _ (show Tendsto (fun n : ℕ => n+1) atTop atTop from tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)).congr'
  filter_upwards [data] with n h
  have e : price (witnessGraph n) (R n+(n+1)) = Note.sop (witnessGraph n) := by
    have he (Q : Finset (Vert n)) :
        allow (witnessGraph n) (R n+(n+1)) Q ↔ Q.card = 2 ∨ optimal (witnessGraph n) Q := by
      have le := Q.card_le_univ
      rw [h.1] at le
      simp [allow,show ¬ R n+(n+1) ≤ Q.card by omega]
    simp only [price,legal,he,Note.sop,Note.restricted]
  change (price (witnessGraph n) (R n+(n+1)) : ℝ)/edges n = _
  rw [e]
end Transition
end
end

section

/-! ## RoundingSolution -/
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
  exact ⟨Transition.Vert, fun n => inferInstance, fun n => inferInstance,
    Transition.witnessGraph, Transition.R, Transition.transition, Transition.jump,
    Transition.floorRoot, Transition.fixedOffset⟩

end Rounding

#print axioms Rounding.threshold
end

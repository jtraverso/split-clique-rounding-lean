module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section


open Finset
noncomputable section
namespace Transition
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Pt (F : Type) [Zero F] := Option F × {y : F // y ≠ 0}
def val (d : F) (w : F × F) : Option F → F
  | none => w.1
  | some t => d*t^2 + w.1*t + w.2

def word (d : F) (w : F × F) : Finset (Pt F) :=
  univ.filter fun x => val d w x.1 = x.2.val
@[simp] lemma mem_word {d : F} {w : F × F} {x : Pt F} :
    x ∈ word d w ↔ val d w x.1 = x.2.val := by simp [word]

lemma oneCol {d : F} {w : F × F} {x y : Pt F} (hx : x ∈ word d w)
    (hy : y ∈ word d w) (e : x.1 = y.1) : x = y := by
  apply Prod.ext e
  exact Subtype.ext ((mem_word.mp hx).symm.trans ((congrArg (val d w) e).trans (mem_word.mp hy)))

omit [Fintype F] [DecidableEq F] in
lemma recover {d : F} {w u : F × F} {i j : Option F} (h : i ≠ j)
    (a : val d w i = val d u i) (b : val d w j = val d u j) : w = u := by
  have t : w.1 = u.1 := by
    cases i <;> cases j
    · contradiction
    · exact a
    · exact b
    rename_i x y
    have e : (w.1-u.1)*(x-y) = 0 := by unfold val at a b; linear_combination a - b
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (by simpa using h)))
  apply Prod.ext t
  cases i <;> cases j <;> simp [val,t] at a b h <;> assumption

lemma wordSize (d : F) (w : F × F) :
    (word d w).card = (univ.filter fun i => val d w i ≠ 0).card := by
  apply card_bij (fun x _ => x.1)
  · intro x hx; simp [mem_word.mp hx, x.2.property]
  · exact fun _ hx _ hy => oneCol hx hy
  intro i hi
  exact ⟨(i,⟨_,(mem_filter.mp hi).2⟩),mem_word.mpr rfl,rfl⟩

lemma linearSize (w : F × F) (h : w ≠ (0,0)) :
    (word 0 w).card = Fintype.card F := by
  have z : ∃ i, ∀ j, val 0 w j = 0 ↔ j = i := by
    by_cases a : w.1 = 0
    · have b : w.2 ≠ 0 := fun e => h (Prod.ext a e)
      refine ⟨none,?_⟩
      rintro (_|t) <;> simp [val,a,b]
    refine ⟨some (-w.2/w.1),?_⟩
    rintro (_|t)
    · simp [val,a]
    simp only [val,zero_mul,zero_add,Option.some.injEq,eq_div_iff a]
    rw [mul_comm,add_eq_zero_iff_eq_neg]
  obtain ⟨i,hi⟩ := z
  rw [wordSize,show (univ.filter fun j => val 0 w j ≠ 0) = univ.erase i by
    ext j; simp [Ne,hi],card_erase_of_mem (mem_univ _)]
  simp

def good (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  (univ : Finset (F × F)).filter fun w => ∀ i, val 1 w i ≠ 0

lemma quadSize {w : F × F} (h : w ∈ good F) :
    (word 1 w).card = Fintype.card F + 1 := by
  rw [wordSize,filter_true_of_mem (fun i _ => (mem_filter.mp h).2 i)]
  simp


def bad (a t : F) := -(t^2 + a*t)

lemma badCount (a : F) (ha : a ≠ 0) (e : ℕ)
    (he : e = 1 ∨ (∀ x : F, x+x = 0)) :
    2 * (univ.image (bad a)).card ≤ Fintype.card F + e := by
  let I := univ.image (bad a)
  let L := fun b => univ.filter fun t => bad a t = b
  let D := I.filter fun b => (L b).card < 2
  have fix : ∀ b ∈ D, ∃ t, bad a t = b ∧ t+t = -a := by
    intro b hb
    obtain ⟨m,u⟩ := mem_filter.mp hb
    obtain ⟨t,_,rfl⟩ := mem_image.mp m
    have h : -a-t = t := by
      apply card_le_one.mp (show (L (bad a t)).card ≤ 1 from Nat.le_of_lt_succ u)
      · simp [L,bad]; ring
      simp [L]
    exact ⟨t,rfl,by linear_combination -h⟩
  have low : D.card ≤ e := by
    by_cases n : D.Nonempty
    · obtain ⟨b,hb⟩ := n
      obtain ⟨t,ht,et⟩ := fix b hb
      have ne : (2:F) ≠ 0 := by
        intro z; apply ha
        linear_combination et - t*z
      have he1 : e = 1 := he.resolve_right (fun h => ha (by linear_combination et - h t))
      rw [he1,card_le_one]
      intro i hi j hj
      obtain ⟨x,rfl,ex⟩ := fix i hi
      obtain ⟨y,rfl,ey⟩ := fix j hj
      have z : (2:F)*(x-y) = 0 := by linear_combination ex - ey
      rw [sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ne)]
    simp [not_nonempty_iff_eq_empty.mp n]
  have tot : ∑ b ∈ I, (L b).card = Fintype.card F := by
    unfold L
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun i hi => mem_image_of_mem _ hi),card_univ]
  have h : ∑ _b ∈ I, 2 ≤ ∑ b ∈ I, ((L b).card + if (L b).card < 2 then 1 else 0) := by
    apply sum_le_sum
    intro b m
    obtain ⟨t,_,rfl⟩ := mem_image.mp m
    have l : 0 < (L (bad a t)).card := card_pos.mpr ⟨t,by simp [L]⟩
    split <;> omega
  rw [sum_add_distrib,tot,← sum_filter,sum_const,sum_const] at h
  simp only [smul_eq_mul,mul_one] at h
  change 2 * I.card ≤ _
  rw [mul_comm]
  exact h.trans (Nat.add_le_add_left low _)

lemma goodCount (e : ℕ) (he : e = 1 ∨ (∀ x : F, x+x = 0)) :
    (Fintype.card F-1)*(Fintype.card F-e) ≤ 2*(good F).card := by
  let A := (univ : Finset F).erase 0
  let f := fun w : F × F => w.1
  have t : ∑ a ∈ A, ((good F).filter fun w => f w = a).card = (good F).card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    intro w hw
    exact mem_erase.mpr ⟨(mem_filter.mp hw).2 none,mem_univ _⟩
  rw [← t,mul_sum,show Fintype.card F - 1 = A.card by simp [A],← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  have h := (mem_erase.mp ha).1
  let S := (univ : Finset F) \ univ.image (bad a)
  have hs : S.card = Fintype.card F - (univ.image (bad a)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have g : S.card ≤ ((good F).filter fun w => f w = a).card := by
    apply card_le_card_of_injOn (fun b => (a,b))
    · intro b hb
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      rintro (_|t)
      · exact h
      intro eq
      apply (mem_sdiff.mp hb).2
      refine mem_image.mpr ⟨t,mem_univ _,?_⟩
      simp only [val,one_mul] at eq
      unfold bad
      linear_combination -eq
    intro x _ y _ eq
    exact (Prod.mk.inj eq).2
  have := badCount a h e he
  omega

end Transition

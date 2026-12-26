module
public import Support.Base

@[expose] public section

open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

def face (Q : Finset (V s q)) := (∃ i, Q = H q i) ∨ (∃ f, Q = T f)

lemma allOnes (Q : Finset (V s q)) (hn : ∀ i, h i ∉ Q) (o : ∀ i, n Q i = 1) :
    ∃ f, Q = T f := by
  have one (i : Fin s) : ∃ a, ∀ b, c i b ∈ Q ↔ a = b := by
    have z := o i
    rw [occ, Nat.cast_eq_one,card_eq_one] at z
    obtain ⟨a,ha⟩ := z
    exact ⟨a,fun b => by simpa [eq_comm] using Finset.ext_iff.mp ha b⟩
  choose f hf using one
  refine ⟨f,?_⟩
  ext v
  rcases v with ⟨i,a⟩|i
  · exact (hf i a).trans (tc f i a).symm
  · exact iff_of_false (hn i) (th f i)

lemma pairCost (a b : ℝ) (ha : ∃ k : ℕ, a = k) (hb : ∃ k : ℕ, b = k) :
    0 ≤ 1 + a*(a-1) + b*(b-1) - a*b ∧
    (1 + a*(a-1) + b*(b-1) - a*b = 0 → a = 1) := by
  obtain ⟨k,rfl⟩ := ha
  obtain ⟨l,rfl⟩ := hb
  constructor
  · nlinarith [sq_nonneg ((k:ℝ)-l),sq_nonneg ((k:ℝ)-1),sq_nonneg ((l:ℝ)-1)]
  intro e
  nlinarith [sq_nonneg ((k:ℝ)-l),sq_nonneg ((k:ℝ)-1),sq_nonneg ((l:ℝ)-1)]

def price (Q : Finset (V s q)) : ℝ :=
  cross Q - 2*(s-1:ℝ)*rep Q + ((s:ℝ)/q + 2*(q-1:ℝ))*(s-1:ℝ)*legs Q

lemma coreBound (hs : 2 ≤ s) (Q : Finset (V s q)) (hn : ∀ i, h i ∉ Q) :
    price Q ≤ (s:ℝ)*(s-1:ℝ) ∧ (price Q = (s:ℝ)*(s-1:ℝ) → face Q) := by
  let f := fun i => n Q i*(n Q i-1)
  let d := fun i j => 1 + f i + f j - n Q i*n Q j
  have D (i j) : 0 ≤ d i j ∧ (d i j = 0 → n Q i = 1) :=
    pairCost _ _ ⟨_,occ Q i⟩ ⟨_,occ Q j⟩
  have legs0 : legs Q = 0 := by simp [legs,I,hn]
  have identity : ∑ i, ∑ j ∈ univ.erase i, d i j = (s:ℝ)*(s-1:ℝ) - price Q := by
    have more (i : Fin s) : ∑ j ∈ univ.erase i, (1 + f i + f j) =
        (s:ℝ)*(1+f i) + rep Q - (1+f i + f i) := by
      rw [sum_erase_eq_sub (mem_univ _),sum_add_distrib]
      simp [f,rep]
    simp only [d,sum_sub_distrib, more, sum_add_distrib, ← mul_sum, price,legs0,cross]
    simp [f,rep]; ring
  have D' (i) (_ : i ∈ univ) : 0 ≤ ∑ j ∈ univ.erase i, d i j :=
    sum_nonneg fun j _ => (D i j).1
  refine ⟨by linarith [sum_nonneg D'],fun e => Or.inr (allOnes _ hn fun i => ?_)⟩
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  obtain ⟨j,hj⟩ := exists_ne i
  exact (D i j).2 ((sum_eq_zero_iff_of_nonneg (fun k _ => (D i k).1)).mp
    ((sum_eq_zero_iff_of_nonneg D').mp (by linarith) i (mem_univ _)) j (by simp [hj]))

lemma hostStats {Q : Finset (V s q)} (cl : (G s q).IsClique (Q : Set (V s q)))
    {i : Fin s} (hi : h i ∈ Q) :
    cross Q = 0 ∧ rep Q = n Q i*(n Q i-1) ∧ legs Q = n Q i ∧
    (n Q i = q → Q = H q i) := by
  have v (j : Fin s) (a : Fin q) (hv : c j a ∈ Q) : j = i := cl hv hi (by simp [c,h])
  have w (j : Fin s) (hj : h j ∈ Q) : j = i := by
    by_contra hj'
    exact (show False from cl hj hi (by simp [h,hj']))
  have z (j) (ne : j ≠ i) : n Q j = 0 := by
    simp [n,I, fun a => mt (v j a) ne]
  refine ⟨sum_eq_zero fun j _ => sum_eq_zero fun k hk => ?_,?_,?_,?_⟩
  · by_cases e : j = i
    · subst j; rw [z k (mem_erase.mp hk).1,mul_zero]
    rw [z j e,zero_mul]
  · unfold rep; exact sum_eq_single_of_mem i (mem_univ _) fun j _ ne => by rw [z j ne,zero_mul]
  · unfold legs; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [I,hi]
    intro j _ ne; simp [I,mt (w j) ne]
  · rw [occ]; intro e
    have t : univ.filter (fun a => c i a ∈ Q) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp; exact le_of_eq (by exact_mod_cast e.symm))
    ext u
    rcases u with ⟨j,a⟩|j
    · change c j a ∈ Q ↔ _
      rw [mc]; exact ⟨fun hx => (v j a hx).symm,by rintro rfl; simpa using (show a ∈ univ.filter (fun a => c i a ∈ Q) by rw [t]; simp)⟩
    · change h j ∈ Q ↔ _
      rw [mh]; exact ⟨w j,by rintro rfl; assumption⟩

lemma bound (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) {Q : Finset (V s q)}
    (cl : (G s q).IsClique (Q : Set (V s q))) :
    price Q ≤ (s:ℝ)*(s-1:ℝ) ∧ (price Q = (s:ℝ)*(s-1:ℝ) → face Q) := by
  by_cases e : ∃ i, h i ∈ Q
  · obtain ⟨i,hi⟩ := e
    obtain ⟨a,b,l,t⟩ := hostStats cl hi
    have sq : 2*(q:ℝ)^2 ≤ s := by exact_mod_cast hs
    have qp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have sp : (0:ℝ) < s-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s by nlinarith))
    have id : (s:ℝ)*(s-1:ℝ) - price Q = (s-1:ℝ)*(q-n Q i)*((s:ℝ)/q-2*n Q i) := by
      unfold price; rw [a,b,l]; field_simp; ring
    rcases (high Q i).eq_or_lt with eq|lt
    · exact ⟨by rw [eq] at id; linarith,fun _ => Or.inl ⟨i,t eq⟩⟩
    have r : 0 < (s:ℝ)/q-2*n Q i := sub_pos.mpr ((lt_div_iff₀ qp).mpr (by nlinarith))
    have pos := mul_pos (mul_pos sp (sub_pos.mpr lt)) r
    exact ⟨by linarith,by intro; exfalso; linarith⟩
  exact coreBound (by nlinarith) Q (not_exists.mp e)

theorem optimum (hq : 2 ≤ q) (hs : 2*q^2 ≤ s)
    {y : Finset (V s q) → ℝ} (hy : (G s q).IsFracCliquePartition y) :
    (s:ℝ)+q^2 ≤ ∑ Q, y Q ∧
    ((∑ Q, y Q) = (s:ℝ)+q^2 → ∀ Q, 0 < y Q → face Q) := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have sp : (1:ℝ) < s := by exact_mod_cast (show 1 < s by nlinarith)
  let D := (s:ℝ)*(s-1:ℝ)
  have dp : 0 < D := mul_pos (by linarith) (by linarith)
  have Z : ∑ Q, y Q * (D - price Q) = D * ((∑ Q, y Q) - ((s:ℝ)+q^2)) := by
    obtain ⟨a,b,l⟩ := moments hy
    have aux (u : ℝ) (f : Finset (V s q) → ℝ) : ∑ Q, y Q * (u*f Q) = u * ∑ Q, y Q * f Q := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp only [price,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,aux,← sum_mul,a,b,l]
    unfold D; field_simp; ring
  have pos (Q) (_ : Q ∈ univ) : 0 ≤ y Q * (D-price Q) := by
    by_cases z : y Q = 0
    · simp [z]
    exact mul_nonneg (hy.nonneg _) (sub_nonneg.mpr (bound hq hs (hy.support Q z).2).1)
  refine ⟨le_of_sub_nonneg (nonneg_of_mul_nonneg_right (Z ▸ sum_nonneg pos) dp),?_⟩
  intro e Q pq
  rw [e,sub_self,mul_zero] at Z
  exact (bound hq hs (hy.support Q pq.ne').2).2 (sub_eq_zero.mp
    ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg pos).mp Z Q (mem_univ _))).resolve_left pq.ne')).symm


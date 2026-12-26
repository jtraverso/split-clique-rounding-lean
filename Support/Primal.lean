module
public import Support.Base

@[expose] public section

open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

def atom {α : Type} [DecidableEq α] (A B : α) : ℝ := if A = B then 1 else 0
def w (s q : ℕ) : ℝ := (q:ℝ)^2/q^s
def x (Q : Finset (V s q)) := (∑ i, atom (H q i) Q) + (∑ f, w s q * atom (T f) Q)

lemma marg (hq : 2 ≤ q) {i j : Fin s} (ne : i ≠ j) (a b : Fin q) :
    (∑ f : Fin s → Fin q, if f i = a ∧ f j = b then w s q else 0) = 1 := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let r (k : Fin s) (u : Fin q) := (if i = k then atom u a else 1) *
    (if j = k then atom u b else 1)
  have d (k) : ∑ u, r k u = (q:ℝ) * (if i = k then (q:ℝ)⁻¹ else 1) *
      (if j = k then (q:ℝ)⁻¹ else 1) := by
    by_cases h : i = k
    · subst k; simp [r,ne.symm,atom,qp.ne']
    by_cases e : j = k
    · subst k; simp [r,ne,atom,qp.ne']
    simp [r,h,e]
  have e := Fintype.prod_sum r
  simp only [d,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Fintype.prod_ite_eq] at e
  have z (f : Fin s → Fin q) : ∏ k, r k (f k) = atom (f i) a * atom (f j) b := by
    unfold r; rw [prod_mul_distrib,Fintype.prod_ite_eq,Fintype.prod_ite_eq]
  apply Eq.trans (b := w s q * ∑ f : Fin s → Fin q, ∏ k, r k (f k))
  · rw [mul_sum]; apply sum_congr rfl; intro f _
    rw [z]; unfold atom; split_ifs <;> simp_all
  rw [← e]; unfold w; field_simp

lemma total (hq : 2 ≤ q) : ∑ Q : Finset (V s q), x Q = (s:ℝ)+q^2 := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold x; rw [sum_add_distrib,sum_comm,sum_comm (s := univ) (t := (univ : Finset (Fin s → Fin q)))]
  simp [atom,w]; field_simp

lemma xn (Q : Finset (V s q)) : 0 ≤ x Q := by
  have an {α : Type} [DecidableEq α] (A B : α) : 0 ≤ atom A B := by unfold atom; split <;> simp
  exact add_nonneg (sum_nonneg fun _ _ => an _ _) (sum_nonneg fun _ _ =>
    mul_nonneg (by unfold w; positivity) (an _ _))

lemma primal (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) : (G s q).IsFracCliquePartition x := by
  refine ⟨xn,?_,?_⟩
  · intro Q nz
    by_cases e : ∃ i, H q i = Q
    · obtain ⟨i,rfl⟩ := e; exact ⟨by rw [hc];omega,Hcl i⟩
    by_cases t : ∃ f, T f = Q
    · obtain ⟨f,rfl⟩ := t; exact ⟨by rw [tcard];nlinarith,Tcl f⟩
    exact absurd (by simp [x,atom,not_exists.mp e,not_exists.mp t] : x Q = 0) nz
  intro u v edge
  unfold x
  rw [sum_add_distrib,sum_comm,sum_comm (t := (univ : Finset (Fin s → Fin q)))]
  simp only [atom,sum_ite_eq,mem_filter,mem_univ,true_and,mul_ite,mul_one,mul_zero]
  rcases u with ⟨i,a⟩|i <;> rcases v with ⟨j,b⟩|j
  · change (i,a) ≠ (j,b) at edge
    change (∑ k, if c i a ∈ H q k ∧ c j b ∈ H q k then (1:ℝ) else 0) +
      (∑ f, if c i a ∈ T f ∧ c j b ∈ T f then w s q else 0) = 1
    by_cases e : i = j
    · subst j; have e' : a ≠ b := by simpa using edge
      simp [show ∀ z : Fin q, ¬(z = a ∧ z = b) by grind]
    simp only [mc,tc,marg hq e a b,show ∀ k, ¬(k=i ∧ k=j) by grind, ite_false,sum_const_zero,zero_add]
  · change i = j at edge; subst j; simp [H,T,h,c,show ∀ x, i = x ↔ x = i from fun _ => eq_comm]
  · change j = i at edge; subst j; simp [H,T,h,c,show ∀ x, i = x ↔ x = i from fun _ => eq_comm]
  exact False.elim edge


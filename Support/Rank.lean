module
public import Support.Base
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

abbrev U (s q : ℕ) := Fin s × Fin q
lemma signs {a : Fin q → ℝ} (qp : 0 < q) (z : ∑ i, a i = 0) (C : ℝ)
    (e : ∀ i, ∃ d : ℝ, 0 < d ∧ d * a i + C = 0) : C = 0 := by
  let : Nonempty (Fin q) := ⟨⟨0,qp⟩⟩
  rcases lt_trichotomy C 0 with lt|eq|gt
  · have pos (i) (_ : i ∈ univ) : 0 < a i := by
      obtain ⟨d,p,v⟩ := e i; exact pos_of_mul_pos_right (by linarith : 0 < d * a i) p.le
    exact ((sum_pos pos univ_nonempty).ne' z).elim
  · exact eq
  have neg (i) (_ : i ∈ univ) : a i < 0 := by
    obtain ⟨d,p,v⟩ := e i
    exact lt_of_not_ge fun r => by linarith [mul_nonneg p.le r]
  exact ((sum_neg neg univ_nonempty).ne z).elim

theorem rankBound (hq : 2 ≤ q) (hs : 2 ≤ s)
    {P} (p : (G s q).IsCliquePartition P) : s*q+1 ≤ P.card := by
  let i₀ : Fin s := ⟨0,by omega⟩
  let i₁ : Fin s := ⟨1,by omega⟩
  have ne : i₁ ≠ i₀ := by simp [i₁,i₀]
  let r (v : V s q) (Q : P) := I Q.val v
  let m (u v : V s q) := ∑ Q : P, r u Q * r v Q
  have edge (u v) (e : (G s q).Adj u v) : m u v = 1 := by
    obtain ⟨Q,⟨a,b,d⟩,z⟩ := p.existsUnique u v e
    unfold m; rw [sum_eq_single_of_mem (⟨Q,a⟩ : P) (mem_univ _)]
    · simp [r,I,b,d]
    intro R _ ne'
    by_cases t : u ∈ R.val ∧ v ∈ R.val
    · exact (ne' (Subtype.ext (z _ ⟨R.property,t⟩))).elim
    simp [r,I]; grind
  have deg (x : U s q) : 1 < m (.inl x) (.inl x) := by
    have inst : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
    obtain ⟨j,hj⟩ := exists_ne x.1
    obtain ⟨Q,⟨a,b,d⟩,_⟩ := p.existsUnique (.inl x) (h x.1) rfl
    obtain ⟨R,⟨f,hR,g⟩,_⟩ := p.existsUnique (.inl x) (c j x.2) (fun e => hj (congrArg Prod.fst e.symm))
    have ne' : (⟨Q,a⟩ : P) ≠ ⟨R,f⟩ := by
      intro l; have : Q = R := congrArg Subtype.val l
      rw [← this] at g
      exact hj (p.isClique Q a g d (by simp [c,h]))
    let J : Finset P := {⟨Q,a⟩,⟨R,f⟩}
    have z : 2 ≤ (univ.filter fun A : P => Sum.inl x ∈ A.val).card := by
      apply le_trans (b := J.card) (by rw [show J.card = 2 from card_pair ne'])
      apply card_le_card; intro y hy; simp [J] at hy; rcases hy with rfl|rfl <;> simp [b,hR]
    have t : m (.inl x) (.inl x) = ((univ.filter fun A : P => Sum.inl x ∈ A.val).card : ℝ) := by
      rw [← sum_boole]; apply sum_congr rfl; intro A _; simp [r,I]
    rw [t]; exact_mod_cast (show 1 < _ from z)
  have leg (x : U s q) (i) : m (.inl x) (h i) = if x.1 = i then 1 else 0 := by
    split
    · exact edge _ _ (by assumption)
    next hne =>
      apply sum_eq_zero; intro Q _
      have t : ¬(Sum.inl x ∈ Q.val ∧ h i ∈ Q.val) :=
        fun a => hne (p.isClique _ Q.property a.1 a.2 (by simp [h]))
      simp [r,I]; grind
  let v : Unit ⊕ U s q → V s q := Sum.elim (fun _ => h i₀) Sum.inl
  have ind : LinearIndependent ℝ (fun j => r (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro b rel
    let a (x : U s q) := b (.inr x)
    let t := b (.inl ())
    let S := ∑ x, a x
    have R (y) : t*m (h i₀) y + ∑ x : U s q, a x*m (.inl x) y = 0 := by
      have claim : ∑ j, b j * m (v j) y = 0 := by
        simp only [m,mul_sum,← mul_assoc]; rw [sum_comm]
        apply sum_eq_zero; intro Q _
        rw [← sum_mul]
        have z := congrFun rel Q
        simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at z
        rw [z,zero_mul]
      simpa [Fintype.sum_sum_type,v,a,t] using claim
    have eq (x : U s q) :
        (m (.inl x) (.inl x)-1)*a x + (S + if x.1 = i₀ then t else 0) = 0 := by
      have l (u : U s q) : a u*m (.inl u) (.inl x) =
          a u + if x = u then a x*(m (.inl x) (.inl x)-1) else 0 := by
        split
        · subst u; ring
        next ne' => rw [edge (.inl u) (.inl x) (Ne.symm ne')]; ring
      have z := R (.inl x)
      have f : m (h i₀) (.inl x) = m (.inl x) (h i₀) := sum_congr rfl fun _ _ => mul_comm _ _
      simp only [l,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,f,leg] at z
      unfold S; split_ifs at * <;> linarith
    have hh : m (h i₀) (h i₁) = 0 := by
      apply sum_eq_zero; intro Q _
      have z : ¬(h i₀ ∈ Q.val ∧ h i₁ ∈ Q.val) :=
        fun u => p.isClique _ Q.property u.1 u.2 (by simp [h,ne.symm])
      simp [r,I]; grind
    have classSum (i : Fin s) : (∑ x : U s q, a x*m (.inl x) (h i)) = ∑ u, a (i,u) := by
      rw [Fintype.sum_prod_type,sum_comm]; simp [leg]
    have z := R (h i₁); rw [hh,mul_zero,zero_add,classSum] at z
    have s0 : S = 0 := signs (by omega) z S fun u =>
      ⟨_,sub_pos.mpr (deg (i₁,u)),by simpa [ne] using eq (i₁,u)⟩
    have outside (x : U s q) (ne' : x.1 ≠ i₀) : a x = 0 := by
      have e := eq x; simp [s0,ne'] at e
      exact e.resolve_left (ne_of_gt (sub_pos.mpr (deg x)))
    have inside : ∑ u, a (i₀,u) = 0 := by
      unfold S at s0; rw [Fintype.sum_prod_type,sum_eq_single_of_mem i₀ (mem_univ _)] at s0
      · exact s0
      · intro j _ jn; exact sum_eq_zero fun u _ => outside _ jn
    have t0 : t = 0 := signs (by omega) inside t fun u =>
      ⟨_,sub_pos.mpr (deg (i₀,u)),by simpa [s0] using eq (i₀,u)⟩
    rintro (⟨⟩|x)
    · exact t0
    have e := eq x; simp [s0,t0] at e
    exact e.resolve_left (ne_of_gt (sub_pos.mpr (deg x)))
  have b := ind.fintype_card_le_finrank
  simpa [U,Module.finrank_pi,Nat.add_comm] using b


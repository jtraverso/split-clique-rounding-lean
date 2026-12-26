module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


open Finset
namespace SplitSupport
variable {α : Type*} [DecidableEq α] (V : Finset α) (B : Finset (Finset α))

theorem incidence (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1) :
    (∑ A ∈ B, (A.card : ℝ)) ^ 2 ≤ (V.card : ℝ) *
      ((∑ A ∈ B, (A.card : ℝ)) + (B.card : ℝ) * (B.card - 1 : ℝ)) := by
  let f := fun (A : Finset α) (x : α) => if x ∈ A then (1 : ℝ) else 0
  let d := fun x => ∑ A ∈ B, f A x
  have count : ∀ A : Finset α, A ⊆ V → ∑ x ∈ V, f A x = (A.card : ℝ) := by
    intro A h
    simp [f, inter_eq_right.mpr h]
  have total : ∑ x ∈ V, d x = ∑ A ∈ B, (A.card : ℝ) := by
    unfold d
    rw [sum_comm]
    exact sum_congr rfl fun A ha => count A (sub A ha)
  have row : ∀ A ∈ B, ∑ x ∈ V, f A x * d x ≤ (A.card : ℝ) + (B.card - 1 : ℝ) := by
    intro A ha
    unfold d
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ C ∈ B, ((if A = C then (A.card : ℝ) - 1 else 0) + 1) := by
        apply sum_le_sum
        intro C hc
        have h : ∀ x, f A x * f C x = f (A ∩ C) x := by
          intro x
          by_cases hx : x ∈ A <;> simp [f, hx]
        simp_rw [h]
        rw [count _ (Subset.trans inter_subset_left (sub A ha))]
        by_cases e : A = C
        · subst C
          simp
        · simp only [ite_eq_right e, zero_add]
          exact_mod_cast lin A ha C hc e
      _ = _ := by rw [sum_add_distrib]; simp [ha]; ring
  have sumsq : ∑ x ∈ V, d x ^ 2 ≤ (∑ A ∈ B, (A.card : ℝ)) + (B.card : ℝ) * (B.card - 1 : ℝ) := by
    calc
      _ = ∑ x ∈ V, ∑ A ∈ B, f A x * d x := by simp_rw [← sum_mul, sq]; rfl
      _ = ∑ A ∈ B, ∑ x ∈ V, f A x * d x := sum_comm
      _ ≤ ∑ A ∈ B, ((A.card : ℝ) + (B.card - 1 : ℝ)) := sum_le_sum row
      _ = _ := by simp [sum_add_distrib]; ring
  have h := sq_sum_le_card_mul_sum_sq (s := V) (f := d)
  rw [total] at h
  exact h.trans (mul_le_mul_of_nonneg_left sumsq (Nat.cast_nonneg _))

noncomputable def save (x : ℝ) := x * (x - 1) / 2 - 1

theorem critical (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1)
    (k s : ℝ) (hk : 3 ≤ k) (hv : (V.card : ℝ) ≤ k * (k - 2))
    (sizes : ∀ A ∈ B, k ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ s)
    (slope : s + k - 1 ≤ save k) :
    ∑ A ∈ B, save A.card ≤ (k - 1) * (k - 2) / 2 * save k := by
  let b : ℝ := B.card
  let D : ℝ := ∑ A ∈ B, (A.card : ℝ)
  have hW : 0 ≤ save k := by unfold save; nlinarith
  by_cases h : B.Nonempty
  · have hb : 1 ≤ b := by unfold b; exact_mod_cast card_pos.mpr h
    have hd : b * k ≤ D := by
      have hi := sum_le_sum (s := B) (f := fun _ => k) (g := fun A => (A.card : ℝ))
        fun A ha => (sizes A ha).1
      simpa [D,b] using hi
    have hd0 : 0 < D := by nlinarith
    have hc : D ^ 2 ≤ k * (k - 2) * (D + b * (b - 1)) :=
      (incidence V B sub lin).trans (mul_le_mul_of_nonneg_right hv (by change 0 ≤ D + b * (b - 1); nlinarith))
    have hd1 : D ≤ (k - 2) * (k + b - 1) := by
      have hp := mul_le_mul_of_nonneg_right hd (show 0 ≤ (k - 2) * (b - 1) by nlinarith)
      apply le_of_mul_le_mul_left _ hd0
      nlinarith only [hc,hp]
    calc
      _ ≤ ∑ A ∈ B, (save k + ((A.card : ℝ) - k) * (save k / 2)) := by
        apply sum_le_sum
        intro A ha
        obtain ⟨hl,hu⟩ := sizes A ha
        have hp := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ save k - (A.card + k - 1) by linarith)
        unfold save at *
        nlinarith only [hp]
      _ = b * save k + (D - b * k) * (save k / 2) := by
        rw [sum_add_distrib, ← sum_mul, sum_sub_distrib]
        simp [D,b]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hd1 hW]
  · simp [not_nonempty_iff_eq_empty.mp h]
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) hW

#print axioms incidence
#print axioms critical
end SplitSupport

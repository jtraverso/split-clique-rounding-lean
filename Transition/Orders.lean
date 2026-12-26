module
public import PrimeNumberTheoremAnd.Wiener
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

open Filter Finset ArithmeticFunction
open scoped Topology Classical
noncomputable section
namespace Transition

def root4 (n : ℕ) := Nat.findGreatest (fun i => i^4 ≤ n) n
def parameter (n : ℕ) := Nat.findGreatest IsPrimePow (root4 n - 1)

lemma root_spec (n : ℕ) : root4 n ^ 4 ≤ n ∧ n < (root4 n + 1)^4 := by
  refine ⟨Nat.findGreatest_spec (P:=fun i => i^4 ≤ n) (Nat.zero_le _) (by simp),?_⟩
  by_contra! h
  have t : root4 n + 1 ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h
  exact Nat.findGreatest_is_greatest (P:=fun i => i^4 ≤ n) (Nat.lt_succ_self (root4 n)) t h

lemma rootTop : Tendsto root4 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^4)] with n hn
  exact Nat.le_findGreatest (P:=fun i => i^4 ≤ n)
    ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hn) hn

lemma parTop : Tendsto parameter atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨p,bp,hp⟩ := Nat.exists_infinite_primes b
  filter_upwards [rootTop.eventually (eventually_ge_atTop (p+1))] with n hn
  exact bp.trans (Nat.le_findGreatest (P:=IsPrimePow) (by omega : p ≤ root4 n-1) hp.isPrimePow)

lemma parSpec : ∀ᶠ n in atTop, IsPrimePow (parameter n) ∧ parameter n+1 ≤ root4 n := by
  filter_upwards [parTop.eventually (eventually_ge_atTop 1)] with n hn
  have h : parameter n ≤ root4 n-1 := Nat.findGreatest_le _
  exact ⟨Nat.findGreatest_of_ne_zero (P:=IsPrimePow) (n:=root4 n-1) rfl (by omega),by omega⟩

lemma equalSum : ∀ᶠ n in atTop, cumsum Λ (parameter n+1) = cumsum Λ (root4 n) := by
  filter_upwards [parSpec] with n hn
  apply sum_subset (range_mono hn.2)
  intro i hi ni
  rw [mem_range] at hi ni
  apply vonMangoldt_eq_zero_iff.mpr
  exact Nat.findGreatest_is_greatest (P:=IsPrimePow) (n:=root4 n-1)
    (by omega : parameter n < i) (by omega)

lemma invTop : Tendsto (fun n => (parameter n : ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp parTop).inv_tendsto_atTop

lemma rootRatio : Tendsto (fun n => (root4 n : ℝ) / parameter n) atTop (𝓝 1) := by
  have a : Tendsto (fun n => parameter n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) parTop
  have t := ((WeakPNT.comp a).div (WeakPNT.comp rootTop) (by norm_num : (1:ℝ) ≠ 0)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add invTop)
  norm_num at t
  apply t.congr'
  have nz : ∀ᶠ n in atTop, (cumsum Λ (root4 n) / (root4 n:ℝ)) ≠ 0 :=
    (WeakPNT.comp rootTop).eventually (eventually_ne_nhds (by norm_num : (1:ℝ) ≠ 0))
  filter_upwards [equalSum,nz,parSpec,parTop.eventually (eventually_ge_atTop 1)] with n e z h hp
  have h0 : (parameter n:ℝ) ≠ 0 := by positivity
  have h1 : (root4 n:ℝ) ≠ 0 := by exact_mod_cast (show root4 n ≠ 0 by have := h.2;omega)
  have h2 : cumsum Λ (root4 n) ≠ 0 := fun w => z (by rw [w,zero_div])
  simp only [e]
  have h3 : (parameter n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem scale : Tendsto (fun n : ℕ => (n:ℝ) / (parameter n:ℝ)^4) atTop (𝓝 1) := by
  have t := (rootRatio.add invTop).pow 4
  norm_num at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(1:ℝ))) t
  · filter_upwards [parSpec,parTop.eventually (eventually_ge_atTop 1)] with n h hp
    rw [one_le_div (by positivity : (0:ℝ) < (parameter n:ℝ)^4)]
    exact_mod_cast (Nat.pow_le_pow_left (show parameter n ≤ root4 n by have := h.2;omega) 4).trans (root_spec n).1
  filter_upwards with n
  rw [← one_div (parameter n:ℝ),← add_div,div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (root_spec n).2.le) (by positivity)

#print axioms WeakPNT
#print axioms scale
end Transition

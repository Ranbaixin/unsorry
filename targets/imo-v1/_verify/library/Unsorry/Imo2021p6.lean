import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Indexes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open scoped Finset

theorem imo2021p6 {m : ℕ} (hm : 2 ≤ m) (A : Finset ℤ) (B : Fin m → Finset ℤ) (hBA : ∀ i, B i ⊆ A)
    (hB : ∀ k, ∑ i ∈ B k, i = m ^ ((k : ℕ) + 1)) : (m : ℚ) / 2 ≤ #A := by
  classical
  have hm0 : 0 < m := by omega
  -- A digit vector assigns each element of A a total multiplicity < m².
  let count (x : Fin m → Fin m) (i : ℤ) : ℕ :=
    ∑ k, if i ∈ B k then (x k).val else 0
  have bound (x : Fin m → Fin m) (i : ℤ) : count x i < m^2 := by
    calc
      count x i ≤ ∑ _k : Fin m, (m-1) := by
        apply Finset.sum_le_sum
        intro k _
        split
        · have := (x k).isLt; omega
        · exact Nat.zero_le _
      _ = m * (m-1) := by simp
      _ < m^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hm0
  let code (x : Fin m → Fin m) (i : ↥A) : Fin (m^2) := ⟨count x i.val, bound x _⟩
  let value (x : Fin m → Fin m) := ∑ k : Fin m, (x k).val * m ^ k.val
  -- Transpose the incidence sum. The weighted total recovers m times
  -- the original base-m numeral, even when A contains negative integers.
  have recover (x : Fin m → Fin m) :
      (∑ i ∈ A, (count x i : ℤ) * i) = (value x : ℤ) * m := by
    simp only [count, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [value, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = ∑ i ∈ A, if i ∈ B k then ((x k).val : ℤ) * i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ B k <;> simp [h]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hBA k), ← Finset.mul_sum, hB, pow_succ, mul_assoc]
  have digits (x : Fin m → Fin m) :
      Nat.ofDigits m (List.ofFn fun k => (x k).val) = value x := by
    simp only [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn,
      List.length_ofFn, Fin.val_cast, List.sum_ofFn, value]
    rfl
  have small (x : Fin m → Fin m) :
      ∀ a ∈ List.ofFn (fun k => (x k).val), a < m := by
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact (x k).isLt
  have inj : Function.Injective code := by
    intro x y h
    have he : (value x : ℤ) * m = (value y : ℤ) * m := by
      rw [← recover, ← recover]
      apply Finset.sum_congr rfl
      intro i hi
      have ht : count x i = count y i := congrArg Fin.val (congrFun h ⟨i, hi⟩)
      rw [ht]
    have eq : value x = value y := by
      exact_mod_cast mul_right_cancel₀ (show (m : ℤ) ≠ 0 by omega) he
    have dl := Nat.ofDigits_inj_of_len_eq hm (by simp) (small x) (small y)
      (by rw [digits, digits, eq])
    funext i
    exact Fin.ext (congrFun (List.ofFn_inj.mp dl) i)
  have size := Fintype.card_le_of_injective code inj
  have hp : m^m ≤ m^(2 * #A) := by
    rw [pow_mul]
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using size
  have le : m ≤ 2 * #A := by
    by_contra! h
    exact hp.not_gt (Nat.pow_lt_pow_right hm h)
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]
  exact_mod_cast le

import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

theorem putnam_1972_b3 (G : Type*) [Group G]
(A B : G)
(hab : A * B * A = B * A^2 * B ∧ A^3 = 1 ∧ (∃ n : ℤ, n > 0 ∧ B^(2*n - 1) = 1))
: B = 1 := by
  obtain ⟨h, ha, n, _, hn⟩ := hab
  -- With C = A⁻¹B the relation becomes ACA = C², hence B² = C³.
  have ha2 : A ^ 2 = A⁻¹ := by
    apply mul_right_cancel (b := A)
    rw [← pow_succ, ha, inv_mul_cancel]
  let C := A⁻¹ * B
  have hac : A * C = B := by simp [C]
  have hc : A * C * A = C ^ 2 := by
    apply mul_left_cancel (a := A)
    rw [← mul_assoc, ← mul_assoc, mul_assoc A A C, hac, h, ha2, sq, ← mul_assoc, hac]
    rw [mul_assoc]
  have hsq : B ^ 2 = C ^ 3 := by
    calc
      B ^ 2 = (A * C * A) * C := by rw [mul_assoc (A * C) A C, hac, sq]
      _ = C ^ 3 := by rw [hc, ← pow_succ]
  have hcb : Commute (B ^ 2) C := by rw [hsq]; exact (Commute.refl C).pow_left 3
  have hb : (B ^ 2) ^ n = B := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num
    rw [← sub_add_cancel (2 * n) 1, zpow_add, hn, one_mul, zpow_one]
  have hbc := hcb.zpow_left n
  rw [hb] at hbc
  have hcomm : Commute B A := by
    have hA : A = B * C⁻¹ := by rw [← hac, mul_inv_cancel_right]
    rw [hA]
    exact (Commute.refl B).mul_right hbc.inv_right
  have he : B * A ^ 2 = B * A ^ 2 * B := by
    rw [← h, ← hcomm.eq, sq, mul_assoc]
  exact (mul_left_cancel (show (B * A ^ 2) * B = (B * A ^ 2) * 1 by rw [← he, mul_one]))

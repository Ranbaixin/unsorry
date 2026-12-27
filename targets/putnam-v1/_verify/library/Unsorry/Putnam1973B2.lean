import Mathlib

open Nat Set MeasureTheory Topology Filter

theorem putnam_1973_b2 (z : ℂ)
(hzrat : ∃ q1 q2 : ℚ, z.re = q1 ∧ z.im = q2)
(hznorm : ‖z‖ = 1)
: ∀ n : ℤ, ∃ q : ℚ, ‖z^(2*n) - 1‖ = q := by
  -- Gaussian rationals are closed under products and conjugation.
  let rat := fun w : ℂ => ∃ a b : ℚ, w.re = a ∧ w.im = b
  have mul : ∀ v w : ℂ, rat v → rat w → rat (v*w) := by
    rintro v w ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    exact ⟨a*c-b*d, a*d+b*c, by simp [Complex.mul_re, ha, hb, hc, hd],
      by simp [Complex.mul_im, ha, hb, hc, hd]⟩
  have power (k : ℕ) : rat (z^k) := by
    induction k with
    | zero => exact ⟨1, 0, by simp, by simp⟩
    | succ k ih => rw [pow_succ]; exact mul _ _ ih hzrat
  have unit (w : ℂ) (hw : ‖w‖ = 1) : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have all (n : ℤ) : rat (z^n) := by
    cases n with
    | ofNat n => simpa using power n
    | negSucc n =>
      obtain ⟨a,b,ha,hb⟩ := power (n+1)
      rw [zpow_negSucc, inv_eq_of_mul_eq_one_right (unit _ (by rw [norm_pow, hznorm, one_pow]))]
      exact ⟨a,-b, by rw [Complex.conj_re, ha], by rw [Complex.conj_im, hb, Rat.cast_neg]⟩
  intro n
  let w := z^n
  have hw : ‖w‖ = 1 := by simp [w, norm_zpow, hznorm]
  obtain ⟨_, b, _, hb⟩ := all n
  change w.im = b at hb
  have chord : z^(2*n) - 1 = w * (2 * w.im * Complex.I) := by
    have hsub : 2 * (w.im : ℂ) * Complex.I = w - (starRingEnd ℂ) w := by
      simpa using (Complex.sub_conj w).symm
    rw [hsub, mul_sub, unit w hw, mul_comm (2 : ℤ), zpow_mul, zpow_ofNat, sq]
  refine ⟨2 * |b|, ?_⟩
  rw [chord]
  simp [hw, hb]

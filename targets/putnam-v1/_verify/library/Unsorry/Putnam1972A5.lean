import Mathlib

open EuclideanGeometry Filter Topology Set

theorem putnam_1972_a5 (n : ℕ)
(hn : n > 1)
: ¬((n : ℤ) ∣ 2^n - 1) := by
  intro h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hpow : (2 : ZMod p) ^ n = 1 := by
    have hg : (p : ℤ) ∣ 2^n - 1 :=
      dvd_trans (by exact_mod_cast Nat.minFac_dvd n : (p : ℤ) ∣ (n : ℤ)) h
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hg
    push_cast at hh
    exact sub_eq_zero.mp hh
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : n ≠ 0)] at hpow
    exact zero_ne_one hpow
  -- The order is a divisor of n strictly below its least prime factor.
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hd' := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hlt := (Nat.le_of_dvd hpos hd').trans_lt (Nat.sub_lt hp.pos Nat.one_pos)
  have hne : orderOf (2 : ZMod p) ≠ 1 := by
    rw [Ne, orderOf_eq_one_iff]
    intro he
    apply one_ne_zero (α := ZMod p)
    exact add_left_cancel (a := (1 : ZMod p)) (by rw [one_add_one_eq_two, he, add_zero])
  exact hlt.not_ge (Nat.minFac_le_of_dvd (by have := Nat.pos_of_dvd_of_pos hd' hpos; omega) hd)

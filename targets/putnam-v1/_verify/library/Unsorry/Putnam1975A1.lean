import Mathlib

open Polynomial
abbrev putnam_1975_a1_solution : ((ℤ × ℤ) → ℤ) × ((ℤ × ℤ) → ℤ) := (fun (a, b) => a + b + 1, fun (a, b) => a - b)

theorem putnam_1975_a1 (nab nxy : (ℤ × ℤ × ℤ) → Prop)
(hnab : nab = fun (n, a, b) => n = (a^2 + (a : ℚ))/2 + (b^2 + (b : ℚ))/2)
(hnxy : nxy = fun (n, x, y) => 4*n + 1 = x^2 + y^2)
: (∀ n a b : ℤ, nab (n, a, b) → nxy (n, putnam_1975_a1_solution.1 (a, b), putnam_1975_a1_solution.2 (a, b))) ∧
∀ n : ℤ, (∃ x y : ℤ, nxy (n, x, y)) → ∃ a b : ℤ, nab (n, a, b) := by
  subst nab
  subst nxy
  constructor
  · intro n a b h
    have h' : (4 : ℚ) * n + 1 = (a + (b : ℚ) + 1)^2 + (a - (b : ℚ))^2 := by
      linarith
    exact_mod_cast h'
  · rintro n ⟨x, y, h⟩
    have hp : (x + y) % 2 = 1 := by
      have hmod := congrArg (fun z : ℤ => z % 2) h
      dsimp at hmod
      rw [Int.add_emod, Int.mul_emod, Int.add_emod (x ^ 2), sq x, sq y,
        Int.mul_emod x x, Int.mul_emod y y] at hmod
      rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
        rcases Int.emod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy] at hmod <;> omega
    let a := (x + y - 1) / 2
    let b := (x - y - 1) / 2
    have hx : x = a + b + 1 := by unfold a b; omega
    have hy : y = a - b := by unfold a b; omega
    rw [hx, hy] at h
    have h' := congrArg (fun z : ℤ => (z : ℚ)) h
    dsimp at h'
    push_cast at h'
    exact ⟨a, b, by linarith⟩

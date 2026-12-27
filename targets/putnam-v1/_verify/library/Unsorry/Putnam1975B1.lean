import Mathlib

open Polynomial Real Complex
abbrev putnam_1975_b1_solution : ℤ := 7

theorem putnam_1975_b1 (H : Set (ℤ × ℤ))
(hH : H = {(x, y) : (ℤ × ℤ) | ∃ u v w : ℤ, (x, y) = (u*3 + v*4 + w*5, u*8 + v*(-1) + w*4)})
: (∃ b : ℤ, H = {(x, y) : (ℤ × ℤ) | ∃ u v : ℤ, (x, y) = (u, u*b + v*putnam_1975_b1_solution)}) ∧ putnam_1975_b1_solution > 0 := by
  subst H
  refine ⟨⟨5, ?_⟩, by decide⟩
  -- The generators (1,5) and (0,7) are integral combinations of the old ones.
  ext ⟨x, y⟩
  change (∃ u v w : ℤ, (x, y) = (u*3 + v*4 + w*5, u*8 + v*(-1) + w*4)) ↔
    ∃ s t : ℤ, (x, y) = (s, s*5 + t*7)
  constructor
  · rintro ⟨u, v, w, he⟩
    simp only [Prod.mk.injEq] at he
    exact ⟨x, -u - 3*v - 3*w, Prod.ext rfl (by dsimp; omega)⟩
  · rintro ⟨s, t, he⟩
    simp only [Prod.mk.injEq] at he
    exact ⟨2*t, t-s, s-2*t, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

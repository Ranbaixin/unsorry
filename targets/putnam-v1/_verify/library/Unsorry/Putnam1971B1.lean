import Std

universe u

theorem putnam_1971_b1 (S : Type u) [Mul S]
(hself : ∀ x : S, x * x = x)
(h2 : ∀ x y z : S, (x * y) * z = (y * z) * x)
: (∀ x y z : S, (x * y) * z = x * (y * z)) ∧ (∀ x y : S, x * y = y * x) := by
  have right : ∀ x y : S, (x * y) * y = y * x := by
    intro x y
    rw [h2 x y y, hself]
  have left : ∀ x y : S, (x * y) * x = x * y := by
    intro x y
    rw [h2 x y x, right]
  have comm : ∀ x y : S, x * y = y * x := by
    intro x y
    calc
      x * y = (x * y) * (x * y) := (hself _).symm
      _ = (y * (x * y)) * x := h2 _ _ _
      _ = ((x * y) * x) * y := h2 _ _ _
      _ = y * x := by rw [left, right]
  exact ⟨fun x y z => (h2 x y z).trans (comm _ _), comm⟩

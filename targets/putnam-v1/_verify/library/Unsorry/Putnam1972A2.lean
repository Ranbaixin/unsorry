import Std

universe u v

theorem putnam_1972_a2 : (∀ (S : Type u) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) → (∀ x y : S, x * y = y * x)) ∧ ∃ (S : Type v) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) ∧ ¬(∀ x y z : S, x * (y * z) = (x * y) * z) := by
  constructor
  · intro S inst h x y
    have h₁ : y * (x * y) = x := by
      calc
        _ = (x * (x * y)) * (x * y) := by rw [(h x y).1]
        _ = x := (h (x * y) x).2
    exact ((h y (x * y)).1.symm.trans (congrArg (y * ·) h₁))
  · -- On the integers the operation taking a pair to minus its sum
    -- is involutive in each variable, but the two associations differ.
    let op : Mul (ULift.{v} Int) := ⟨fun x y => ⟨-x.down - y.down⟩⟩
    refine ⟨ULift.{v} Int, op, ?_, ?_⟩
    · rintro ⟨x⟩ ⟨y⟩
      constructor <;> apply congrArg (ULift.up : Int → ULift.{v} Int)
      · change -x - (-x - y) = y
        omega
      · change -(-y - x) - x = y
        omega
    · intro h
      have hn := congrArg ULift.down (h ⟨0⟩ ⟨0⟩ ⟨1⟩)
      change (1 : Int) = -1 at hn
      exact absurd hn (by decide)

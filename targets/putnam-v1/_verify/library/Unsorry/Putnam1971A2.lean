import Mathlib

open Set
abbrev putnam_1971_a2_solution : Set (Polynomial ℝ) := {Polynomial.X}

theorem putnam_1971_a2 (P : Polynomial ℝ) :
    (P.eval 0 = 0 ∧ (∀ x : ℝ, P.eval (x^2 + 1) = (P.eval x)^2 + 1)) ↔ P ∈ putnam_1971_a2_solution := by
  constructor
  · rintro ⟨hzero, hstep⟩
    -- A fixed point produces a strictly larger one by x ↦ x² + 1.
    let F := {x : ℝ | P.eval x = x}
    have hinf : F.Infinite := by
      intro hfin
      obtain ⟨x, hx, hmax⟩ := Set.exists_max_image F id hfin ⟨0, hzero⟩
      have hnext : x ^ 2 + 1 ∈ F := (hstep x).trans (by rw [show P.eval x = x from hx])
      have hlt : x < x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1/2)]
      exact hlt.not_ge (hmax _ hnext)
    change P = Polynomial.X
    apply Polynomial.eq_of_infinite_eval_eq
    simpa only [Polynomial.eval_X] using hinf
  · rintro (rfl : P = Polynomial.X)
    simp

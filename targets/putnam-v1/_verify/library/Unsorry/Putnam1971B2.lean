import Mathlib

open Set MvPolynomial
abbrev putnam_1971_b2_solution : Set (ℝ → ℝ) := {fun x : ℝ => (x^3 - x^2 - 1)/(2 * x * (x - 1))}

theorem putnam_1971_b2 (S : Set ℝ)
(hS : S = univ \ {0, 1})
(P : (ℝ → ℝ) → Prop)
(hP : P = fun (F : ℝ → ℝ) => ∀ x ∈ S, F x + F ((x - 1)/x) = 1 + x)
: (∀ F ∈ putnam_1971_b2_solution, P F) ∧ ∀ f : ℝ → ℝ, P f → ∃ F ∈ putnam_1971_b2_solution, (∀ x ∈ S, f x = F x) := by
  subst P
  subst S
  let F : ℝ → ℝ := fun x => (x^3 - x^2 - 1)/(2 * x * (x - 1))
  let t : ℝ → ℝ := fun x => (x - 1) / x
  have cycle (x : ℝ) (hx : x ∈ univ \ {0, 1}) :
      t x ∈ univ \ {0, 1} ∧ t (t x) = -1 / (x - 1) := by
    simp only [mem_diff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and,
      not_or] at hx ⊢
    obtain ⟨h0, h1⟩ := hx
    have hn := sub_ne_zero.mpr h1
    unfold t
    exact ⟨⟨div_ne_zero hn h0, fun h => by linarith [(div_eq_iff h0).mp h]⟩,
      by field_simp; ring⟩
  have sol : ∀ x ∈ univ \ ({0, 1} : Set ℝ), F x + F (t x) = 1 + x := by
    intro x hx
    have ht := (cycle x hx).1
    simp only [mem_diff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and,
      not_or] at hx ht
    have h0 := hx.1
    have hn := sub_ne_zero.mpr hx.2
    have h2 : t x - 1 = -1 / x := by unfold t; field_simp; ring
    unfold F
    rw [h2]
    unfold t
    field_simp
    ring
  constructor
  · rintro f (rfl : f = F)
    exact sol
  · intro f hf
    refine ⟨F, rfl, ?_⟩
    intro x hx
    have ht := (cycle x hx).1
    have htt := (cycle (t x) ht).1
    have h3 : t (t (t x)) = x := by
      rw [(cycle x hx).2]
      have hn : x - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hx.2 (by simp [h]))
      unfold t
      field_simp
      ring
    have hdiff : ∀ y ∈ univ \ ({0, 1} : Set ℝ), f y - F y = -(f (t y) - F (t y)) := by
      intro y hy
      have h : f y + f (t y) = 1 + y := hf y hy
      linarith [sol y hy]
    have h := hdiff _ htt
    rw [h3] at h
    linarith [hdiff x hx, hdiff _ ht]

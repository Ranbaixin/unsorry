import Mathlib

open Metric Set EuclideanGeometry Filter Topology

theorem putnam_1970_b4 (x : ℝ → ℝ)
(hdiff : DifferentiableOn ℝ x (Set.Icc 0 1) ∧ DifferentiableOn ℝ (deriv x) (Set.Icc 0 1))
(hx : x 1 - x 0 = 1)
(hv : deriv x 0 = 0 ∧ deriv x 1 = 0)
(hs : ∀ t ∈ Set.Ioo 0 1, |deriv x t| ≤ 3/2)
: ∃ t ∈ Set.Icc 0 1, |(deriv (deriv x)) t| ≥ 9/2 := by
  by_contra! hacc
  obtain ⟨hd, hdv⟩ := hdiff
  -- On either side, the velocity is bounded by acceleration times
  -- distance from the endpoint. Use the mean value theorem on velocity.
  have ends (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      deriv x t < 9/2 * t ∧ deriv x t < 9/2 * (1-t) := by
    have hL : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2.le
    have hR : Icc t (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc ht.1.le le_rfl
    obtain ⟨u, hu, eu⟩ := exists_deriv_eq_slope (deriv x) ht.1
      (hdv.continuousOn.mono hL) (hdv.mono (Ioo_subset_Icc_self.trans hL))
    obtain ⟨v, hv', ev⟩ := exists_deriv_eq_slope (deriv x) ht.2
      (hdv.continuousOn.mono hR) (hdv.mono (Ioo_subset_Icc_self.trans hR))
    have lu := (abs_lt.mp (hacc u (hL (Ioo_subset_Icc_self hu)))).2
    have lv := (abs_lt.mp (hacc v (hR (Ioo_subset_Icc_self hv')))).1
    rw [eu, hv.1, sub_zero, sub_zero] at lu
    rw [ev, hv.2] at lv
    exact ⟨(div_lt_iff₀ ht.1).mp lu, by linarith [(lt_div_iff₀ (sub_pos.mpr ht.2)).mp lv]⟩
  -- Compare x with a quadratic on each outer third via Cauchy's MVT.
  have compare (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
      (g g' : ℝ → ℝ) (hg : Continuous g) (hgd : ∀ t, HasDerivAt g (g' t) t) :
      ∃ t ∈ Ioo (0 : ℝ) 1, (g b - g a) * deriv x t = (x b - x a) * g' t := by
    have sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope x (deriv x) hab
      (hd.continuousOn.mono sub)
      (fun t ht => (hd.differentiableAt (Icc_mem_nhds (ha.trans_lt ht.1)
        (ht.2.trans_le hb))).hasDerivAt) g g' hg.continuousOn (fun t _ => hgd t)
    exact ⟨t, ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩, he⟩
  have left : x (1/3) - x 0 < 1/4 := by
    obtain ⟨t, ht, he⟩ := compare 0 (1/3) le_rfl (by norm_num) (by norm_num)
      (fun u => u^2) (fun u => 2*u) (by fun_prop)
      (fun t => by simpa using (hasDerivAt_id' t).pow 2)
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad ht.1.le, (ends t ht).1]
  have right : x 1 - x (2/3) < 1/4 := by
    obtain ⟨t, ht, he⟩ := compare (2/3) 1 (by norm_num) le_rfl (by norm_num)
      (fun u => (u-1)^2) (fun u => 2*(u-1)) (by fun_prop)
      (fun t => by simpa using ((hasDerivAt_id' t).sub_const 1).pow 2)
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad (sub_nonneg.mpr ht.2.le), (ends t ht).2]
  obtain ⟨t, ht, he⟩ := compare (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num)
    id (fun _ => 1) continuous_id hasDerivAt_id
  simp only [id_eq] at he
  linarith [(le_abs_self _).trans (hs t ht)]

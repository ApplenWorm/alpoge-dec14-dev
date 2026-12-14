import P.M08086

noncomputable section

namespace w439130.w618655.w396559

variable {α : Type} [v074912 α]

theorem v284890 {f : α × ℕ → ℕ} {n : α → ℕ} (hf : w733139 f) (hn : w733139 n) :
    w733139 fun a => ∑ s ∈ Finset.range (n a), f (a, s) := by
  obtain ⟨B, c, m, b⟩ := hf
  have w144969 := w733139.w366159 c
  refine w733139.v558824 (g := fun a => n a * B (sz a + n a)) (by fun_prop) fun a => ?_
  refine (Finset.sum_le_card_nsmul _ _ (B (sz a + n a)) fun s hs => (b (a, s)).trans (m ?_)).trans (by simp)
  exact Nat.add_le_add_left (Finset.mem_range.1 hs).le _

theorem v029958 {f : α × ℕ → ℝ} {n : α → ℕ} (hf : w733139 f) (hn : w733139 n) :
    w733139 fun a => ∑ s ∈ Finset.range (n a), f (a, s) :=
  (v284890 hf.size hn).v508012.w610863 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun s _ => w497525 _)

end w439130.w618655.w396559

module
public import P.M35996

@[expose] public section

namespace w439130.v875870.w293026
open w439130.V.w618655

variable {G G' : ℕ → ℕ}

private theorem w921733 (h : w767388 G) (g d : ℕ) : 2 * d * g.factorial ≤ G^[2] (g + d) := by
  have h₁ : d + d ≤ G^[1] (g + d) := h.v707039 (i := 0) (by change d ≤ g + d; omega) (by change d ≤ g + d; omega)
  exact h.v904578 (i := 1) (by omega) (h.v435866 (i := 0) (by change g ≤ g + d; omega))

private theorem w192408 (a d g n : ℕ) (hn : a + 2 * d * g.factorial ≤ n) :
    (a : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ n := by
  have w463900 : Real.log (g.factorial : ℝ) ≤ g.factorial := Real.log_le_self (by positivity)
  have hn' : ((a + 2 * d * g.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left w463900 hd]

theorem w418859 (hL : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + d) ∧ G (g + 1) ≤ G^[2] (g + d) ∧ d ≤ G^[2] (g + d) ∧
      G^[7] (g + 1) ≤ G' (g + d) ∧ G (G^[2] (g + d)) ≤ G' (g + d) ∧
      (G (G^[2] (g + d)) : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + d) := h.1 (by omega)
  have hgd := h.w016201 1 (g + d)
  have h₂ := h.w016201 2 (g + d)
  have h₃ : G (G^[2] (g + d)) ≤ G^[3] (g + d) := h.v073861 le_rfl
  refine ⟨h.v049081 hG (by omega), h.up hG (by norm_num), by omega,
    hL.le (h.w324033 le_rfl (by omega)) (by norm_num), hL.le h₃ (by norm_num), ?_⟩
  refine w192408 _ _ _ _ (hL.le (i := 4) (h.v707039 (h.up h₃ le_rfl) ?_) (by norm_num))
  exact h.up (w921733 h g d) (by norm_num)

theorem w098487 (hL : Lift G G') (g d : ℕ) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + 1) ∧ G (g + 1) ≤ G^[2] (g + 1) ∧ G^[7] (g + 1) ≤ G' g ∧
      G (G^[2] (g + 1)) ≤ G' g ∧
      2 * d * Real.log (g.factorial : ℝ) + G (G^[2] (g + 1) + d) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + 1) := le_rfl
  have h₁ := h.w016201 1 (g + 1)
  have hg : g + 1 ≤ G^[1] g := h.v269580 g
  have h₂ : G^[2] (g + 1) ≤ G^[3] g := h.w907279 2 hg
  have h₂' : G^[2] (g + 1) ≤ G^[3] (g + d) := h₂.trans (h.w324033 le_rfl (by omega))
  have hd : d ≤ G^[3] (g + d) := by have := h.w016201 3 (g + d); omega
  have h₅ : G (G^[2] (g + 1) + d) ≤ G^[5] (g + d) := h.v073861 (h.v707039 h₂' hd)
  refine ⟨h.v049081 hG h₁, h.up hG (by norm_num), hL.le (h.w907279 7 hg) (by norm_num),
    hL.le (h.v073861 h₂) (by norm_num), ?_⟩
  rw [add_comm]
  refine w192408 _ _ _ _ (hL.le (i := 6) (h.v707039 h₅ ?_) (by norm_num))
  exact h.up (w921733 h g d) (by norm_num)

end w439130.v875870.w293026

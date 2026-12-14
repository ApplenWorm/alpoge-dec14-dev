import P.M47192
import P.M35996

open NumberField Module w439130.V.w618655

namespace w439130.w705092.w494574.v211053

variable {g n r r' : ℕ} {ε ε' B B' : ℝ}

private theorem w214810 (w903181 : v746865.w920195) (F : Type) [Field F] [NumberField F] (S : Set (FinitePlace F))
    (d : ℕ) (hε : ε ≤ ε') (hB : B ≤ B') : d * ((1 + ε) * (w563039 S + Real.log |(discr F : ℝ)|) + B) ≤
      d * ((1 + ε') * (w563039 S + Real.log |(discr F : ℝ)|) + B') := by
  have p := (w903181.1 F S S).1
  have q : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem w279494 (w903181 : v746865.w920195) (h : w820005 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : w820005 g n r' ε' B' := fun F _ _ hF A χ S hA hχ hS => by
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans (w214810 w903181 F S _ hε hB)⟩

theorem w053029 (w903181 : v746865.w920195) (h : w905256 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : w905256 g n r' ε' B' := fun F _ _ hF A I S hA h₀ hI hn hS => by
  obtain ⟨E, _, _, _, χ, μ, ν, a, b, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A I S hA h₀ hI hn hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, a, b, h₁, h₂, h₃,
    h₄.trans (w214810 w903181 F S _ hε hB)⟩

theorem w867106 (w903181 : v746865.w920195) (w833226 : w925072) {G G' : ℕ → ℕ} (hL : Lift G G')
    (h : ∀ s g n : ℕ, 0 < g → g + n ≤ s → w820005 g n s (1 / (s + 1)) (G s)) : w265161 G' := by
  intro s g n pos le
  have hG := hL.1
  refine ⟨w279494 w903181 (h s g n pos le) le_rfl le_rfl (Nat.cast_le.2 (hL.le (i := 1) le_rfl (by norm_num))), ?_⟩
  have a : s ≤ s * n.factorial := Nat.le_mul_of_pos_right s n.factorial_pos
  have b : s * n.factorial ≤ G^[2] s :=
    hG.v904578 (hG.w016201 1 s) (hG.v435866 (i := 0) (le_trans (Nat.le_add_left n g) le))
  have c : G (s * n.factorial) + (s * n.factorial + s * n.factorial) ≤ G' s :=
    hL.le (hG.v707039 (hG.v073861 b) (hG.v707039 b b)) (by norm_num)
  refine w053029 w903181 (w833226 g n s _ _ pos (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    (Nat.cast_nonneg _) (w279494 w903181 (h _ g n pos (le.trans a)) le_rfl (ε' := 1 / (s + 1)) (by gcongr) le_rfl))
    le_rfl le_rfl ?_
  rw [mul_assoc, two_mul]
  exact_mod_cast c

theorem w963095 (w903181 : v746865.w920195) {G : ℕ → ℕ} (h : w265161 G) : w986263 ∧ w438518 := by
  constructor <;> intro g n r pos ε hε <;> obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε <;>
    have e : (1 / ((g + n + r + k : ℕ) + 1) : ℝ) ≤ ε := le_trans (by gcongr; omega) hk.le
  exacts [⟨_, w279494 w903181 (h _ g n pos (by omega)).1 (by omega) e le_rfl⟩,
    ⟨_, w053029 w903181 (h _ g n pos (by omega)).2 (by omega) e le_rfl⟩]

end w439130.w705092.w494574.v211053

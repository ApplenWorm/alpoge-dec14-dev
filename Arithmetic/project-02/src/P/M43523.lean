import P.M43554

namespace w439130.w902588

theorem w927728 : w736488 := by
  intro hR1 w168678 w845738 hN hI hL hC k F _ _ _ _ Φ E
  obtain ⟨γ, hγ⟩ := hR1 k F
  have h0 := (hγ 0).2
  rw [w168678 k F Φ 0, sub_zero, w018049 hN hI hC] at h0
  have hd : (0 : v211053 k F).v957260 = 0 := by unfold v211053.v957260; simp
  rw [hd] at h0
  have hg : (w236986 k F : ℤ) = γ := by
    unfold w236986
    rw [w845738 k F Φ]
    push_cast at h0
    linarith
  have hE := (hγ E).2
  rw [w168678 k F Φ E] at hE
  rw [hg]
  exact hE

end w439130.w902588

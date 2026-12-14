import P.M63639

namespace w439130.w078010

namespace w784114

theorem w811752 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    w821661 d n L ≤ w821661 d n L' := by
  unfold w821661 w281435
  gcongr

end w784114

theorem w942959 : w784114 := by
  intro d n s
  induction s with
  | zero => intro L; simp [w799444]
  | succ s ih =>
    intro L
    have hL : L + w694436 d + s * w694436 d = L + (s + 1) * w694436 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (w784114.w811752 d n (by omega))
    · simpa [hL] using ih (L + w694436 d)

end w439130.w078010

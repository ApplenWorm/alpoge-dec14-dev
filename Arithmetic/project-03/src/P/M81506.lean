import P.M77920
import P.M52004
import P.M19504

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K F M M' : w870640} {A : w589644 K} {B : w589644 F} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ w632472 A e}
  {j' : V (Fin g') →+ w632472 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {π' : w811617 (Fin g') →+ v790910.w207321 B}

theorem w585191 (h : w269095 A X π) (a) : ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := w663529.w876982 a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end w357067.w664428

end

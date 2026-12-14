module
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892.w903625
open w439130.V.w618655

theorem w483221 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g d : ℕ) :
    g ≤ G g ∧ G g ≤ G^[3] g ∧ G^[3] g ≤ G^[4] g ∧ G (G^[3] g) ≤ G^[4] g ∧ g + 1 ≤ G^[4] g ∧
      (g + 1) * (g + 1) ≤ G^[3] g + 1 ∧ 1 + 2 * G^[5] g ≤ G^[6] g ∧ g + 1 ≤ G^[6] g ∧
      (g + 2) * G^[4] g ≤ G' g ∧ g * G^[7] g ≤ G' g ∧
      (g + 1) * (G^[4] g * G g * d + G (G^[3] g + d)) ≤ G' (g + d) ∧ g * G (G^[6] g + d) ≤ G' (g + d) := by
  have h : w767388 G := w513829.1
  have hL : Lift G G' := v383889.lift (i := 0) w513829
  have hmono : ∀ i, G^[i] g ≤ G^[i] (g + d) := fun i => h.w324033 le_rfl (by omega)
  have w341115 : G^[3] g ≤ G^[4] g := h.w324033 (by norm_num) le_rfl
  refine ⟨(h.v269580 g).le, h.w324033 (i := 1) (by norm_num) le_rfl, w341115, h.v073861 le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.w877084 4 g; omega
  · have h1 : g + 1 ≤ G^[1] g := by have := h.w877084 1 g; omega
    have := h.up (h.v904578 h1 h1) (show 2 ≤ 3 by norm_num); omega
  · have w911673 : (G^[5] g + 1) ^ 2 ≤ G^[5 + 1] g := h.w738684 (by omega) (by omega)
    have : 1 + 2 * G^[5] g ≤ (G^[5] g + 1) ^ 2 := by nlinarith
    exact this.trans w911673
  · have := h.w877084 6 g; omega
  · have h2 : g + 2 ≤ G^[4] g := by have := h.w877084 4 g; omega
    exact hL.le (h.v904578 h2 le_rfl) (by norm_num)
  · exact hL.le (h.v904578 (h.w016201 7 g) le_rfl) (by norm_num)
  · have hA : G^[4] g ≤ G^[4] (g + d) := hmono 4
    have hB : G g ≤ G^[4] (g + d) := (hmono 1).trans (h.w324033 (by norm_num) le_rfl)
    have hd : ∀ i, d ≤ G^[i] (g + d) := fun i => le_trans (by omega) (h.w016201 i (g + d))
    have hAB : G^[4] g * G g ≤ G^[5] (g + d) := h.v904578 hA hB
    have w637475 : G^[4] g * G g * d ≤ G^[6] (g + d) := h.v904578 hAB (hd 5)
    have hS : G^[3] g + d ≤ G^[4] (g + d) := h.v707039 (hmono 3) (hd 3)
    have w707638 : G (G^[3] g + d) ≤ G^[6] (g + d) := h.up (h.v073861 hS) (by norm_num)
    have hsum : G^[4] g * G g * d + G (G^[3] g + d) ≤ G^[7] (g + d) := h.v707039 w637475 w707638
    have hg : g + 1 ≤ G^[7] (g + d) := by have := h.w877084 7 (g + d); omega
    exact hL.le (h.v904578 hg hsum) (by norm_num)
  · have hd : d ≤ G^[6] (g + d) := le_trans (by omega) (h.w016201 6 (g + d))
    have hS : G^[6] g + d ≤ G^[7] (g + d) := h.v707039 (hmono 6) hd
    have w707638 : G (G^[6] g + d) ≤ G^[8] (g + d) := h.v073861 hS
    have hg : g ≤ G^[8] (g + d) := le_trans (by omega) (h.w016201 8 (g + d))
    exact hL.le (h.v904578 hg w707638) (by norm_num)

end w387988.w430892.w903625

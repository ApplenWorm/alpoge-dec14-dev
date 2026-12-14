import P.M53953
import P.M35996

noncomputable section

namespace w439130.v917244.w306963

open w439130.V.w618655

theorem w483221 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    1 ≤ G g ∧ g + 1 ≤ (g + 1) ^ 5 * G g ∧ (g + 1) ^ 3 ≤ (g + 1) ^ 5 * G g ∧
      G ((g + 1) ^ 5 * G g) + 1 ≤ G' g ∧ g * g * G ((g + 1) ^ 5 * G g) ≤ G' g := by
  have h := hL.1
  have w417284 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (h.2 g)
  have w147580 : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have w329684 : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : (g + 1) ^ 5 ≤ (g + 1) ^ 5 * G g := Nat.le_mul_of_pos_right _ w417284
  have h1 : g + 1 ≤ G^[2] g := by have := h.w877084 2 g; omega
  have h5 : 5 ≤ G^[2] g := le_trans (by norm_num) (h.w397981 g)
  have w729210 : (g + 1) ^ 5 ≤ G^[3] g := h.v049081 h1 h5
  have w048693 : G g ≤ G^[3] g := h.w324033 (i := 1) (by norm_num) le_rfl
  have hg' : (g + 1) ^ 5 * G g ≤ G^[4] g := h.v904578 w729210 w048693
  have w046593 : G ((g + 1) ^ 5 * G g) ≤ G^[5] g := h.v073861 hg'
  have w860464 : 1 ≤ G^[5] g := by have := h.w877084 5 g; omega
  have w081924 : G ((g + 1) ^ 5 * G g) + 1 ≤ G^[6] g := h.v707039 w046593 w860464
  have hgg : g ≤ G^[6] g := h.w016201 6 g
  have w052638 : g * g ≤ G^[7] g := h.v904578 hgg hgg
  have w616420 : G ((g + 1) ^ 5 * G g) ≤ G^[7] g := h.up w046593 (by norm_num)
  have hfin : g * g * G ((g + 1) ^ 5 * G g) ≤ G^[8] g := h.v904578 w052638 w616420
  exact ⟨w417284, w147580.trans hm, w329684.trans hm, (h.up w081924 (by norm_num : 6 ≤ 99)).trans (hL.2 g),
    (h.up hfin (by norm_num : 8 ≤ 99)).trans (hL.2 g)⟩

end w439130.v917244.w306963

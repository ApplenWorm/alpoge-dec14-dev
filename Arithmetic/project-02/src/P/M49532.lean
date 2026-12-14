module
public import P.M35996

@[expose] public section

namespace w387988.w430892.w122540
open w439130.V.w618655

def w345416 (N c g : ℕ) : ℕ := N ^ 2 * 2 ^ N * ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ N

theorem w169921 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {g n m c : ℕ} (hm : m ≤ (g + 1) ^ g)
    (hc : c ≤ ((g + 1) ^ g) ^ 2 * g) :
    (g + 1) ^ g ≤ G' g ∧ m ≤ G' (g + n) ∧ n * m * w345416 (n * m) c g ≤ G' (g + n) := by
  have hG := w513829.1
  have hL : Lift G G' := v383889.lift (i := 0) w513829
  obtain ⟨b, hb⟩ : ∃ b, g + n = b := ⟨_, rfl⟩
  rw [hb]
  have h0 : (g + 1) ^ g ≤ G^[1] g := by
    have a1 : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    have a2 : (g + 2) ^ g ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact a1.trans (a2.trans (hG.2 g))
  have w462571 : (g + 1) ^ g ≤ G^[1] b := h0.trans (hG.w324033 (i := 1) (j := 1) (b := g) (b' := b) le_rfl (by omega))
  have hg1 : g ≤ G^[1] b := (by omega : g ≤ b).trans (hG.w016201 1 b)
  have hn1 : n ≤ G^[1] b := (by omega : n ≤ b).trans (hG.w016201 1 b)
  have h2 : 2 ≤ G^[1] b := (by omega : 2 ≤ b + 2).trans (hG.w188650 b)
  have h1 : 1 ≤ G^[1] b := by omega
  have hm1 : m ≤ G^[1] b := hm.trans w462571
  have hN : n * m ≤ G^[2] b := hG.v904578 hn1 hm1
  have w304552 : ((g + 1) ^ g) ^ 2 ≤ G^[2] b := hG.v049081 w462571 h2
  have hc3 : c ≤ G^[3] b := hc.trans (hG.v904578 w304552 (hG.up hg1 (by norm_num)))
  have w148024 : c + 1 ≤ G^[4] b := hG.v707039 hc3 (hG.up h1 (by norm_num))
  have hcg : (c + 1) ^ g ≤ G^[5] b := hG.v049081 w148024 (hG.up hg1 (by norm_num))
  have hg2 : g + 1 ≤ G^[2] b := hG.v707039 hg1 h1
  have h2g : 2 ^ (g + 1) ≤ G^[3] b := hG.w089393 hg2
  have w515378 : (g + 1) * (c + 1) ^ g ≤ G^[6] b := hG.v904578 (hG.up hg2 (by norm_num)) hcg
  have w122810 : (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) ≤ G^[7] b := hG.v904578 w515378 (hG.up h2g (by norm_num))
  have hN2 : (n * m) ^ 2 ≤ G^[3] b := hG.v049081 hN (hG.up h2 (by norm_num))
  have w287166 : 2 ^ (n * m) ≤ G^[3] b := hG.w089393 hN
  have w848249 : (n * m) ^ 2 * 2 ^ (n * m) ≤ G^[4] b := hG.v904578 hN2 w287166
  have hBN : ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ (n * m) ≤ G^[8] b := hG.v049081 w122810 (hG.up hN (by norm_num))
  have w155041 : w345416 (n * m) c g ≤ G^[9] b := hG.v904578 (hG.up w848249 (by norm_num)) hBN
  have hT : n * m * w345416 (n * m) c g ≤ G^[10] b := hG.v904578 (hG.up hN (by norm_num)) w155041
  exact ⟨hL.le h0 (by norm_num), hL.le hm1 (by norm_num), hL.le hT (by norm_num)⟩

end w387988.w430892.w122540

module
public import P.M35996

@[expose] public section

namespace w387988.w430892.w687076
open w439130.V.w618655

theorem w307698 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g : ℕ) :
    g * (16 * g ^ 3) ≤ G' g ∧ 2 ^ (g * (16 * g ^ 3) + g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) ≤ G' g := by
  obtain ⟨-, -, -, hmono, w252694, w004267, -, -, w378092, -⟩ := w174552 G w513829.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (w004267 g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (w252694 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (w252694 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have w911673 := w252694 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have w458281 := w252694 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := w252694 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) w458281.2.1
  have w376869 := w252694 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have w822322 := w252694 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up w911673.2.1 (by norm_num)) w376869.2.1
  have w754179 := (w252694 9 g _ _ w822322.1 w822322.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (w378092 1 (by norm_num) g).trans (by simpa using w513829.2 g)
  exact ⟨(up w911673.2.1 (by norm_num)).trans hJ', (up w754179 (by norm_num)).trans hJ'⟩

end w387988.w430892.w687076

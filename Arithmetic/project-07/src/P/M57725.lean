module
public import P.M15122
import P.M35996
import P.M77468

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

private lemma v159485 {G G' : ℕ → ℕ} (hGG' : Lift G G') (m : ℕ) (hm : 2 ≤ m) :
    4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ G' (m + 1) := by
  obtain ⟨-, -, -, hmono, w252694, -⟩ := w174552 G hGG'.1
  set n := m + 1
  have h0 : n ≤ G^[0] n := le_rfl
  have h1 : n ≤ G^[1] n := hmono 0 1 n n (by omega) le_rfl
  have h2 : n ≤ G^[2] n := hmono 0 2 n n (by omega) le_rfl
  have w984677 : n + n ≤ G^[1] n := (w252694 0 n n n h0 h0).1
  have w932243 : 2 ^ n ≤ G^[1] n := (w252694 0 n n n h0 h0).2.2.2.1
  have w536068 : 2 ^ n * n ≤ G^[2] n := (w252694 1 n _ _ w932243 h1).2.1
  have h3a : 2 ^ n * n * n ≤ G^[3] n := (w252694 2 n _ _ w536068 h2).2.1
  have h2f : (n + n).factorial ≤ G^[2] n := (w252694 1 n _ _ w984677 w984677).2.2.2.2.1
  have w799314 : 2 ^ n * n * n * (n + n).factorial ≤ G^[4] n :=
    (w252694 3 n _ _ h3a (h2f.trans (hmono 2 3 n n (by omega) le_rfl))).2.1
  have h2p : n ^ (n + n) ≤ G^[2] n := (w252694 1 n _ _ h1 w984677).2.2.1
  have w041676 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) ≤ G^[5] n :=
    (w252694 4 n _ _ w799314 (h2p.trans (hmono 2 4 n n (by omega) le_rfl))).2.1
  have w340827 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) ≤ G^[6] n :=
    (w252694 5 n _ _ w041676 (w984677.trans (hmono 1 5 n n (by omega) le_rfl))).1
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : (m + m).factorial ≤ (n + n).factorial := Nat.factorial_le (by omega)
  have hp : (m + 1) ^ (m + m) ≤ n ^ (n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m)
      ≤ 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) := by
        gcongr <;> omega
    _ ≤ G^[6] n := w340827
    _ ≤ G^[99] n := hmono 6 99 n n (by omega) le_rfl
    _ ≤ G' n := hGG'.2 n

theorem w206494 : w739032 := by
  intro G G' hGG' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro φ H hsq hH
  exact w276849 m (by omega) _ (v159485 hGG' m (by omega)) φ H hsq hH

end w387988.Integral

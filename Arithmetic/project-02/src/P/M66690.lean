module
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892.w668010
open w439130.V.w618655

private theorem w967015 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨w864562, hj⟩ := w513829
  obtain ⟨-, -, -, hmono, -, -, -, -, w642635, -⟩ := w439130.V.w618655.w174552 G w864562
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ w126701 G b' := w642635 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem w164507 {G G' G'' : ℕ → ℕ} (w513829 : v383889 1 G G') (hJ' : v383889 1 G' G'') {g m g₁ d : ℕ}
    (hg₁ : g₁ ≤ (g + 2) ^ (g + 6)) (hm : G^[30] m ≤ G' g₁) : G m ≤ G'' g ∧ G (m + d) ≤ G'' (g + d) := by
  have hG := w513829.1
  have hG' := hJ'.1
  have w462571 : (g + 2) ^ (g + 6) ≤ G^[4] g := by
    have a3 : g + 6 ≤ G^[3] g := hG.v707039 (hG.w016201 2 g) (le_trans (by norm_num) (hG.w397981 g))
    exact hG.v049081 (le_trans (by omega) a3) a3
  have w771618 : G' g₁ ≤ G'^[2] g :=
    hG'.1 (hg₁.trans (w462571.trans (w967015 w513829 (by norm_num) le_rfl)))
  have w723505 : G m ≤ G^[30] m := hG.w324033 (i := 1) (by norm_num) le_rfl
  constructor
  · calc G m ≤ G^[30] m := w723505
      _ ≤ G' g₁ := hm
      _ ≤ G'^[2] g := w771618
      _ ≤ G'' g := w967015 hJ' (by norm_num) le_rfl
  · have hm' : m ≤ G'^[2] (g + d) :=
      ((hG.w016201 30 m).trans (hm.trans w771618)).trans (hG'.w324033 le_rfl (by omega))
    have hd : d ≤ G'^[2] (g + d) := le_trans (by omega) (hG'.w016201 2 (g + d))
    have hs : m + d ≤ G'^[3] (g + d) := hG'.v707039 hm' hd
    calc G (m + d) ≤ G' (m + d) := w967015 (c := 1) w513829 (by norm_num) le_rfl
      _ ≤ G' (G'^[3] (g + d)) := hG'.1 hs
      _ = G'^[4] (g + d) := (Function.iterate_succ_apply' G' 3 _).symm
      _ ≤ G'' (g + d) := w967015 hJ' (by norm_num) le_rfl

theorem w502778 {a p r g n : ℕ} (h : a + r + p ≤ g) (hn : n ≤ (a + p * ((r + 1) * (r + 1))) * (g + 1) ^ (r + 1)) :
    n + g + (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 6) := by
  have hr : r + 1 ≤ g + 1 := by omega
  have h₁ : a + p * ((r + 1) * (r + 1)) ≤ (g + 2) ^ 3 := by
    have : p * ((r + 1) * (r + 1)) ≤ g * ((g + 1) * (g + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr hr)
    nlinarith
  have h₂ : (g + 1) ^ (r + 1) ≤ (g + 2) ^ (g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hr)
  have hX : n ≤ (g + 2) ^ (g + 4) :=
    hn.trans ((Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by rw [← pow_add]; ring_nf)))
  have hg : g ≤ (g + 2) ^ (g + 4) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
  have hY : (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have w512847 : (g + 2) ^ (g + 6) = (g + 2) ^ 2 * (g + 2) ^ (g + 4) := by rw [← pow_add]; ring_nf
  have h₄ : 4 ≤ (g + 2) ^ 2 := by nlinarith
  rw [w512847]
  nlinarith

end w387988.w430892.w668010

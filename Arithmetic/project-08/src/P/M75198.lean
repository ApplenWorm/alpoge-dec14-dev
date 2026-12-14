module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V.w618655

private lemma w745953 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 2 * x ≤ G x :=
  calc 2 * x ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private lemma w099632 {G : ℕ → ℕ} (hG : w767388 G) : id ≤ G := fun x =>
  (Nat.le_mul_of_pos_left x two_pos).trans (w745953 hG x)

private lemma w577602 {G G' : ℕ → ℕ} (hL : Lift G G') {n d g : ℕ} (hg : g ≤ G n) :
    G (g + d) + G n ≤ G' (n + d) := by
  obtain ⟨hG, hG'⟩ := hL
  have w759487 := w099632 hG
  set b := n + d
  have hn : G n ≤ G b := hG.1 (by omega)
  have hb : b ≤ G b := w759487 b
  have h1 : g + d ≤ G (G b) :=
    calc g + d ≤ 2 * G b := by omega
      _ ≤ G (G b) := w745953    hG _
  have h2 : G (g + d) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 h1
  have h3 : G n ≤ G^[3] b := hn.trans (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (hb.trans (w759487 _)))
  calc G (g + d) + G n ≤ 2 * G^[3] b := by omega
    _ ≤ G^[4] b := by rw [Function.iterate_succ_apply']; exact w745953 hG _
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le w759487 (by norm_num) b
    _ ≤ G' b := hG' b

theorem w612548 : w435222 := by
  intro G G' hL hP hU n F _ _ K _ _ P t y hC hg hM hD w895930
  obtain ⟨w050337, hgen⟩ := hP F K P t y n hC hM hD
  calc {p : F × F | P.evalEval p.1 p.2 = 0}.encard
      ≤ (v566686 F K).encard + G n := w050337 w895930
    _ ≤ (G (w236986 F K + finrank ℚ F) : ℕ∞) + G n := add_le_add (hU F K hC hg) le_rfl
    _ = ((G (w236986 F K + finrank ℚ F) + G n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (G' (n + finrank ℚ F) : ℕ∞) := by exact_mod_cast w577602 hL hgen

end w387988.w897473

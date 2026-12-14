module
public import P.M72369
public import P.M35996

@[expose] public section

namespace w439130.V.w214750
open w439130.V.w618655

namespace w564004

private theorem w097675 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : G b ≤ w842031 G b := by
  simpa [w842031] using hG.w375972 0 (4 * b + 8) b

private theorem w990346 {G : ℕ → ℕ} (hG : w767388 G) : Monotone (w842031 G) := by
  intro b b' hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  calc w126701^[4 * b + 8] G b ≤ w126701^[4 * b + 8] G (b + k) := (hG.w812168 _).1 hb
    _ ≤ w126701^[4 * b + 8 + 4 * k] G (b + k) := hG.w375972 _ _ _
    _ = w842031 G (b + k) := by rw [w842031, show 4 * b + 8 + 4 * k = 4 * (b + k) + 8 by ring]

private theorem w952456 {G : ℕ → ℕ} (hG : w767388 G) : w767388 (w842031 G) :=
  ⟨w990346 hG, fun b => (hG.2 b).trans (w097675 hG b)⟩

private theorem w463594 {G : ℕ → ℕ} (hG : w767388 G) {s b : ℕ} (w718680 : s ≤ b) :
    (w126701^[4 * s + 4] G)^[3] b ≤ w842031 G b := by
  have hH := hG.w812168 (4 * s + 4)
  calc (w126701^[4 * s + 4] G)^[3] b ≤ w126701 (w126701^[4 * s + 4] G) b :=
        hH.w519721 (le_trans (by omega) (hH.w877084 99 b))
    _ = w126701^[4 * s + 5] G b := by rw [← Function.iterate_succ_apply' w126701]
    _ ≤ w126701^[4 * s + 5 + (4 * (b - s) + 3)] G b := hG.w375972 _ _ _
    _ = w842031 G b := by rw [w842031, show 4 * s + 5 + (4 * (b - s) + 3) = 4 * b + 8 by omega]

end w564004

open w564004 in
theorem w635269 : w564004 := by
  intro w546358 G hG
  refine ⟨w952456 hG, w097675 hG, fun w736018 G' hG' => ?_⟩
  intro X E Φ g J _ w390116 w855251
  have hs : X.s ≤ g := by have := w390116.1.card_le; omega
  refine w736018 X.s X E Φ g J le_rfl ?_ w855251
  refine w546358 (w126701^[4 * X.s + 4] G) G' X g g 0 J (hG.w812168 _) le_rfl (by simp) (fun b hb => ?_) w390116
  exact (w463594 hG (hs.trans hb)).trans (hG' b)

end w439130.V.w214750

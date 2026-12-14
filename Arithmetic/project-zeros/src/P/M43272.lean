module
public import P.M44782

@[expose] public section

namespace w357961.v810778.v155653
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

theorem w637598 : ∃ l, 1 ≤ l ∧ ∀ [Val] {w196953 : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : w926654} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    v505362 w196953 T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ w767388 : (v188849 T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → w767388 S) ∧
      Box w196953 h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : v188849 T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          v777704 (w767388 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * w034797 y := by
  obtain ⟨c, hc⟩ := w178979
  refine ⟨c + 1, Nat.le_add_left 1 c, ?_⟩
  intro _ w196953 T h i W W' N j k τ τ' w p Q J _ _ hQ w513829 hN w602375 w970608 w415066 w665134 w351924 w368782 w610478 hW' w982678
  obtain ⟨Q', J', _, _, w767388, hJ', hQ', w864562, hR⟩ := hc T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (by simpa only [mul_assoc] using w513829) (by rw [pow_add]; norm_num; omega) w602375 w970608 w415066
    (by simp only [Fintype.card_fin]; nlinarith)
  have hQW : card Q' ≤ W' := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (c + 1) * (j + 1) * 2 ^ j * 64)
    calc (c + 1) * (j + 1) * 2 ^ j * 64 * card Q' = (c + 1) * (j + 1) * 64 * (2 ^ j * card Q') := by ring
      _ ≤ (c + 1) * (j + 1) * 64 * (c * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ hQ'
      _ = 64 * (c + 1) * (j + 1) ^ 5 * W * c := by ring
      _ ≤ 64 * (c + 1) * (j + 1) ^ 5 * W * (c + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * (c + 1) ^ 2 * (j + 1) ^ 5 * W := by ring
      _ ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * W' := hW'
  have w368594 : card J' ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * N :=
    hJ'.trans (by
      rw [show c * (j + 1) * 2 ^ j * (64 * N) = ((j + 1) * 2 ^ j * 64 * N) * c by ring,
        show (c + 1) * (j + 1) * 2 ^ j * 64 * N = ((j + 1) * 2 ^ j * 64 * N) * (c + 1) by ring]
      exact Nat.mul_le_mul_left _ (by omega))
  have hR' := hR.mono (s' := (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w)) (α' := 0)
    (a' := (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w))
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + (k + 6) + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + (k + 6) + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (3 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w) := by ring)
    le_rfl
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (2 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w) := by ring)
  exact ⟨w767388, w864562, Box.use hR' (w982678 Q' J' (Fin j ⊕ Fin τ) (Fin w) hQW w368594 (by simp; omega) (by simp))⟩

end
end w357961.v810778.v155653

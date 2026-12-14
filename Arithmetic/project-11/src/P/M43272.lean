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
  obtain ⟨l₀, w381627⟩ := w178979
  refine ⟨l₀ + 1, by omega, fun {_ w196953 T h i W W' N j k τ τ' w p} Q J _ _ hQ w513829 hN hW w970608 hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have w702372 : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, w767388, a1, a2, a3, w560602⟩ := w381627 T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (w513829.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW w970608 hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have w907786 : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨w767388, a3, Box.use (w560602.mono (Nat.mul_le_mul w907786 (by simp; omega)) le_rfl
    (Nat.mul_le_mul w907786 (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end w357961.v810778.v155653

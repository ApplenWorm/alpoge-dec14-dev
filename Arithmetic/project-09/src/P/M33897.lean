module

public import P.M77574
public import P.M44782
public import P.M88508
import P.M77479
import P.M43272

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def w888214 (x C K v w : ℕ) : w926654 := ⟨3, C * K * v * w553964 w, C * K * v * w553964 w, 0, x * v⟩

def w234013 (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (w196953 : Frame) (T h i₀ i₁ v₀ K n : ℕ), w038836 V w196953 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : w926654), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    v505362 w196953 T h (i + 3) p W' (c₂ * N) (τ + C) w → v505362 w196953 T h i (w888214 x C K (W * N * w) w + p) W N τ (x * w)

private lemma w168299 (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem v092244 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ w234013 x c c₂ C := by
  obtain ⟨l, w702372, w381627⟩ := v155653.w637598
  obtain ⟨x, j, hj, hx⟩ := v155653.w984360 e l
  obtain ⟨C₁, tr⟩ := @transfer Val.v509967 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @w122496 Val.v509967 x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, w915672⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V w196953 T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, w994966, e1, e2, w694113, w033666⟩ i W W' N k τ w p
    i0 w674330 hN hk hw w851052 w734048 hW w556780 w600426 w573381 hc pb Q J w613442 Kv _ _ _ _ hQ w513829 w216465 w284176
  have w355375 : E ≤ C := by omega
  have w950536 : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ w355375).trans hw
  have w247127 : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at w950536; omega
  have w187560 : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have w966260 : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at w600426; omega
  have w734784 : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have w970608 : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ w966260).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans w556780)
  have w364377 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans w970608)
  have w744165 : C ≤ 2 ^ T * W * N :=
    w734784.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ w966260))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ w573381).trans_eq (by ring)
  have ws : w ≤ K * w * w553964 w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold w553964; positivity))
  have w098123 := fun i' x' a b c => hφ V w196953.D i' w x' (w994966 i' a b) w033666 w851052 w734048 c
  have HI := ins V w196953.D i _ w _ (v155653.w892574 (w232564 (w098123 i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V w196953.D (i + 1) _ x' w _ a (w023154 (w098123 (i + 1) x' (by omega) (by omega) a) a ws)
  have w117456 := v155653.w352737 (K := K) (by omega) (show 1 ≤ w by omega) w744165
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 w694113
  have step := v155653.w278476 HI (hF.v121055 i0 (by omega) w674330) Q J w613442 hQ w513829 hN w216465 hk (by omega) (by omega) w950536
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ w355375) w556780)
    (v155653.w289564 w117456 (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ w355375)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => w381627 Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) w970608 (by omega) w600426 w247127 w187560 (by omega) hc pb
  obtain ⟨w747348, w583709⟩ := v155653.w399494 (U := C * K * (W * N * w) * w553964 w) w915672 (by omega) ws
    (v155653.v032406 (by omega) hW (by omega) w600426) (by ring)
  refine v155653.w205863 (v155653.w759721 (by simpa using w284176) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (w168299 ..)) (Nat.add_le_add_right w747348 p.cm)
  · exact le_trans (le_of_eq (w168299 ..)) (Nat.add_le_add_right w583709 p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end w357961.v810778

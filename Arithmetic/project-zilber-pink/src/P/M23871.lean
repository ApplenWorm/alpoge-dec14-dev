module
public import P.M66759

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J w613442 : Type} [Fintype J] [Fintype w613442]

lemma w609913 : card (w227138 x) = 2 * (x + 2) := by
  simp [w227138]
lemma w505434 : card (w704268 x) = 3 * x + 7 := by
  simp [w704268, w492462, w227138]; ring
lemma w931769 (h : 3 * x + 7 ≤ w) : card (w018871 x w) ≤ 2 * (x + 2) * w := by
  simp [w018871, w704268, w492462, w227138]
  nlinarith
lemma w391791 : card (w681938 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  simp only [w681938, w433119, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  have hs : ∑ c : Fin (x + 2), (c : ℕ) * w ≤ ∑ _c : Fin (x + 2), (x + 2) * w := by
    gcongr with c
    exact c.2.le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith
lemma w916317 (hN : card J ≤ N) : card (w559729 J x) ≤ 5 * (x + 2) * N := by
  simp [w559729, w227138]
  nlinarith [Nat.mul_le_mul_left (x + 2) hN]
lemma w010705 (hN : card J ≤ N) : card (w227138 x × J × w426015 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  simp [w227138, w426015]
  nlinarith [Nat.mul_le_mul hN (show 4 * (x + 1) + 6 + 4 ≤ 10 * (x + 2) by omega), Nat.zero_le x]
lemma w645819 (hN : card J ≤ N) : card (w031389 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have e : card (w031389 J x) = (x + 4) * card J + card (w227138 x × J × w426015 (x + 1)) := by
    simp only [w031389, w492462, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    ring
  rw [e]
  have hj := w010705 (x := x) hN
  have h1 : (x + 4) * card J ≤ 80 * (x + 2) ^ 2 * N :=
    Nat.mul_le_mul (show x + 4 ≤ 80 * (x + 2) ^ 2 by nlinarith) hN
  linarith
lemma w922639 : x + 2 ≤ (x + 2) ^ 2 := by
  nlinarith

lemma w557004 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (v191352 J x w) + card (v011509 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have hw : 1 ≤ w := by omega
  have e1 : card (v191352 J x w) = card J * (card (w018871 x w) + card (w681938 x w)) + 2 * card (w559729 J x) := by
    simp only [v191352, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have e2 : card (v011509 J (Fin (τ + C₁)) x w) =
      card (w227138 x) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) + 2 * card (w559729 J x) := by
    simp only [v011509, w468266, w426015, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [e1, e2, w609913]
  have w948087 := w916317 (x := x) hN
  have w456038 : card J * (card (w018871 x w) + card (w681938 x w)) ≤ N * (2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) :=
    Nat.mul_le_mul hN (Nat.add_le_add (w931769 h) w391791)
  have w475049 : 2 * (x + 2) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) ≤
      2 * (x + 2) * (N * (10 * (x + 2)) * (2 * w)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega))
  have w303567 : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right N w922639)
  have w824431 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul (Nat.mul_le_mul_right N w922639) hw
  linarith

lemma w303315 (hN : card J ≤ N) (hT : card w613442 ≤ τ) : card (w536022 J w613442 x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have e : card (w536022 J w613442 x) = card J * (2 + card w613442) + card J * card (w704268 x) +
      card (w227138 x × J × w426015 (x + 1)) + 2 * card (w559729 J x) + 2 * card (w559729 J x) := by
    simp only [w536022, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [e, w505434]
  have hj := w010705 (x := x) hN
  have w948087 := w916317 (x := x) hN
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have m1 : card J * (2 + card w613442) ≤ N * (τ + 2) := Nat.mul_le_mul hN (by omega)
  have w066881 : card J * (3 * x + 7) ≤ N * (4 * (x + 2) ^ 2) :=
    Nat.mul_le_mul hN (by nlinarith)
  have w894543 : N * τ ≤ (x + 2) ^ 2 * N * τ := Nat.mul_le_mul_right τ hP
  have w258653 : (x + 2) * N ≤ (x + 2) ^ 2 * N := Nat.mul_le_mul_right N w922639
  nlinarith

lemma v022012 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × w559729 J x) + (card (Bool × w559729 J x) +
    (card J * (200 * (s + x * w + card (w018871 x w) + card (w681938 x w))) + card (w227138 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hw : 1 ≤ s + w := by omega
  have hB : card (Bool × w559729 J x) ≤ 10 * (x + 2) * N := by
    rw [Fintype.card_prod, Fintype.card_bool]
    linarith [w916317 (x := x) hN]
  have hi : 200 * (s + x * w + card (w018871 x w) + card (w681938 x w)) ≤
      200 * (s + x * w + 2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) := by
    linarith [w931769 h, w391791 (x := x) (w := w)]
  have w271445 := Nat.mul_le_mul hN hi
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hx : x ≤ (x + 2) ^ 2 := by nlinarith
  have w630743 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul (Nat.mul_le_mul_right N w922639) hw
  have w367541 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have w030712 : x * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N hx) (Nat.le_add_left w s)
  have w437510 : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N w922639) (Nat.le_add_left w s)
  have w908106 : (x + 2) ^ 2 * N * w ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul_left _ (Nat.le_add_left w s)
  have w851291 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ w922639))
  have w617143 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have w020316 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [w609913]
  linarith

lemma v798563 (hN : card J ≤ N) : card J * (2 * s) + card (w227138 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (w227138 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have w271445 : card J * (2 * s) ≤ N * (2 * s) := Nat.mul_le_mul_right _ hN
  have w367541 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have w851291 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ w922639))
  have w572576 : (x + 2) * (x + 1) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by nlinarith)) (Nat.le_add_left w s)
  have w617143 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have w020316 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [w609913]
  constructor <;> linarith

end
end w357961.v810778.w787142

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

lemma w609913 : card (w227138 x) = 2 * (x + 2) := by simp
lemma w505434 : card (w704268 x) = 3 * x + 7 := by simp; omega
lemma w931769 (h : 3 * x + 7 ≤ w) : card (w018871 x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma w391791 : card (w681938 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma w916317 (hN : card J ≤ N) : card (w559729 J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma w010705 (hN : card J ≤ N) : card (w227138 x × J × w426015 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (w426015 (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, w609913]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma w645819 (hN : card J ≤ N) : card (w031389 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := w010705 (x := x) hN
  have : card (Option (w492462 x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma w922639 : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma w557004 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (v191352 J x w) + card (v011509 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((w931769 h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 w922639)))
    (w391791 (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((w916317 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 w922639)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (w010705 (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := w227138 x × _), Fintype.card_prod J, Fintype.card_sum (α := w018871 x w),
    Fintype.card_prod Bool (w559729 J x), Fintype.card_prod (w227138 x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma w303315 (hN : card J ≤ N) (hT : card w613442 ≤ τ) : card (w536022 J w613442 x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ w613442) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (w922639 (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (w704268 x) ≤ 4 * (x + 2) ^ 2 by
    have := w922639 (x := x); rw [w505434]; omega)) t
  have a3 := Nat.mul_le_mul (w010705 (x := x) hN) t
  have w560602 := Nat.mul_le_mul ((w916317 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 w922639))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := w227138 x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (w704268 x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma v022012 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × w559729 J x) + (card (Bool × w559729 J x) +
    (card J * (200 * (s + x * w + card (w018871 x w) + card (w681938 x w))) + card (w227138 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := w922639 (x := x)
  have a1 : s + x * w + card (w018871 x w) + card (w681938 x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := w931769 h; have := w391791 (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((w916317 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, w609913]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma v798563 (hN : card J ≤ N) : card J * (2 * s) + card (w227138 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (w227138 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := w922639 (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [w609913]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end w357961.v810778.w787142

module

public import P.M17570

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace w830890
variable {𝓛 : w412838} {N q s : ℕ}

def w748890 (𝓛 : w412838) (N : ℕ) : Prop :=
  card 𝓛.w236689 * (card 𝓛.w046264 + card 𝓛.w812906) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.w816339 + 𝓛.w342685 + 1) ≤ N

namespace w748890
variable (h : w748890 𝓛 N)
include h
lemma v135461 : card (𝓛.w236689 × 𝓛.w812906) + card (v010796 𝓛) ≤ N := by
  have e : card (v010796 𝓛) = 2 ^ 𝓛.T * 𝓛.w816339 := by simp
  rw [Fintype.card_prod, e]
  simp only [w748890, mul_add] at h
  omega
lemma v114596 : card 𝓛.w536022 + 1 ≤ 2 * N := by
  have e : card 𝓛.w536022 = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.w816339) + 2 ^ 𝓛.T * 𝓛.w342685 := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [w748890, mul_add, mul_one] at h
  omega
lemma v280154 : card 𝓛.w236689 * card 𝓛.w046264 ≤ N := by simp only [w748890, mul_add] at h; omega
lemma w427422 : 2 ^ 𝓛.T ≤ N := by simp only [w748890, mul_add] at h; omega

variable {w534253 : Type} [Fintype w534253]
lemma w889972 (h3 : card w534253 + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.w236689 * card (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.w236689 * (card 𝓛.w046264 + card 𝓛.w812906) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.w812906]
  calc _ ≤ card 𝓛.w236689 * (card 𝓛.w046264 * q + card 𝓛.w812906 * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.w236689 * (card 𝓛.w046264 + card 𝓛.w812906) * q := by ring
    _ ≤ _ := by gcongr
lemma v078212 (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.v135461) (by simp; omega)
lemma v205952 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.w536022 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.v114596) (by simpa)
lemma w683356 (h3 : card w534253 + 1 ≤ q) : card (Fin (card (v010796 𝓛)) × Option w534253) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.v135461) (by simpa)
lemma w994486 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (v188849 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕
      (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (v188849 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕
      (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685) × Option (Fin 𝓛.b))) = card 𝓛.w236689 * card 𝓛.w046264 +
      card ((𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) + card (𝓛.w536022 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.v280154
  have := h.w427422
  have := h.v078212 (q := q) (by omega)
  have := h.v205952 (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma v333875 (h3 : card w534253 + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.w236689 × (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (v010796 𝓛)) × Option w534253) ⊕
      (𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) ⊕ 𝓛.w536022 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (v188849 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕
        (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.w889972 (w534253 := w534253) (q := q) (by omega)
  have := h.v078212 (q := q) (by omega)
  have := h.v205952 (q := q) (by omega)
  have := h.w683356 (w534253 := w534253) (q := q) (by omega)
  have := h.w994486 (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.w427422
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.w236689, mul_assoc 3]
  omega
end w748890

end w830890
end
end w357961.v810778

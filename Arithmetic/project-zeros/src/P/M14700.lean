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

private lemma w246440 (n : ℕ) : card (v188849 n) = 2 ^ n := by
  simp [v188849]

namespace w748890
variable (h : w748890 𝓛 N)
include h
lemma v135461 : card (𝓛.w236689 × 𝓛.w812906) + card (v010796 𝓛) ≤ N := by
  simp only [w748890, v010796, w412838.w236689, Fintype.card_prod, Fintype.card_fin, w246440, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma v114596 : card 𝓛.w536022 + 1 ≤ 2 * N := by
  simp only [w748890, w412838.w236689, w412838.w536022, w412838.w376745, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, w246440] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma v280154 : card 𝓛.w236689 * card 𝓛.w046264 ≤ N := by
  simp only [w748890, w412838.w236689, Fintype.card_prod, Fintype.card_fin, w246440, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma w427422 : 2 ^ 𝓛.T ≤ N := by
  simp only [w748890, w412838.w236689, Fintype.card_prod, Fintype.card_fin, w246440, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {w534253 : Type} [Fintype w534253]
lemma w889972 (h3 : card w534253 + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.w236689 * card (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) ≤ (card 𝓛.w046264 + card 𝓛.w812906) * q := by
    simp only [w412838.w613442, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.w812906) h3]
  have : card 𝓛.w236689 * (card 𝓛.w046264 + card 𝓛.w812906) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.w236689 * ((card 𝓛.w046264 + card 𝓛.w812906) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma v078212 (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.w236689 × 𝓛.w812906) (Option 𝓛.w613442), Fintype.card_option]
  have := v135461 h
  calc card (𝓛.w236689 × 𝓛.w812906) * (card 𝓛.w613442 + 1) ≤ card (𝓛.w236689 × 𝓛.w812906) * q :=
        Nat.mul_le_mul_left _ (by simp only [w412838.w613442, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma v205952 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.w536022 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.w536022 (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := v114596 h
  calc card 𝓛.w536022 * (𝓛.b + 1) ≤ card 𝓛.w536022 * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma w683356 (h3 : card w534253 + 1 ≤ q) : card (Fin (card (v010796 𝓛)) × Option w534253) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (v010796 𝓛))) (Option w534253), Fintype.card_option, Fintype.card_fin]
  have := v135461 h
  calc card (v010796 𝓛) * (card w534253 + 1) ≤ card (v010796 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma w994486 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (v188849 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕
      (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (v188849 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕
      (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685) × Option (Fin 𝓛.b))) = card 𝓛.w236689 * card 𝓛.w046264 + card ((𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) +
      card (𝓛.w536022 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [w412838.w236689, w412838.w536022, w412838.w376745, w412838.w613442, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, w246440]
    ring
  have := v280154 h
  have := v078212 h (q := q) (by omega)
  have := v205952 h (q := q) (by omega)
  have := w427422 h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma v333875 (h3 : card w534253 + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.w236689 × (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (v010796 𝓛)) × Option w534253) ⊕
      (𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) ⊕ 𝓛.w536022 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (v188849 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕
        (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.w236689 × (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (v010796 𝓛)) × Option w534253) ⊕
      (𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) ⊕ 𝓛.w536022 × Option (Fin 𝓛.b)) = card 𝓛.w236689 * card (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) + 1 +
      card (Fin (card (v010796 𝓛)) × Option w534253) + card ((𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442) +
      card (𝓛.w536022 × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have w033666 : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, w033666, Fintype.card_empty, pow_zero]
  have := w889972 h (q := q) (w534253 := w534253) (by omega)
  have := w683356 h (q := q) (w534253 := w534253) (by omega)
  have := v078212 h (q := q) (by omega)
  have := v205952 h (q := q) (by omega)
  have := w994486 h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have w456038 : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have w475049 : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
    calc 20 * (N * q ^ 4) = N * (20 * q ^ 4) := by ring
      _ ≤ N * (q ^ 96 * q ^ 4) := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hq 96)
      _ = N * q ^ 100 := by ring
  have w303567 : 100 ≤ N * q :=
    le_trans (by omega) (Nat.le_mul_of_pos_left q (le_trans Nat.one_le_two_pow (w427422 h)))
  omega
end w748890

end w830890
end
end w357961.v810778

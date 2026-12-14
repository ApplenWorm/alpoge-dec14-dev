module

public import P.M49497
import P.M45687
import P.M25109
import P.M23871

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
variable [Val]

abbrev v936915 (J w613442 : Type) (x w : ℕ) := J × ((Bool ⊕ w613442) ⊕ w433119 x w) ⊕ Bool × J × w433119 x w

def w954237 (D i : ℕ) (p : w049791) (x w s C : ℕ) : Prop := ∀ (J w613442 : Type) [Fintype J] [Fintype w613442] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card w613442 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' w559729 w536022 : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype w559729) (_ : Fintype w536022)
    (F₁ : (v936915 J w613442 x w → F) → (A₁ → F) → w654877) (w859874 : ((v936915 J w613442 x w ⊕ A₁) ⊕ A₂ → F) → w654877)
    (r : ((v936915 J w613442 x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → w559729 → A₁) (f₂ : Bool → w559729 → A₂) (nm : ((v936915 J w613442 x w ⊕ A₁) ⊕ A₂ → F) → w536022 → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card w559729 ≤ C * N ∧ card w536022 ≤ C * N * (τ + 1) ∧
    w516496 (C * N * (s + w)) w859874 ∧ (∀ z, w988864 i (i + 2) (w859874 z) ∧ w225675 D (w859874 z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, w843220 (r · j)) ∧
    v860484 D i p N (C * N * w) (fun z : v936915 J w613442 x w → F => w682678 (fun j => z (.inl j)) *
      v777704 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    v860484 D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (v936915 J w613442 x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => w859874 (Sum.elim (Sum.elim z.1 z.2) a) * w682678 (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, v468098 (Sum.elim (fun _ => false) fun q : Bool × J × w433119 x w => q.1 == h) (b h)
        fun z : v936915 J w613442 x w → F => ∑ a₁, ∑ a₂, v777704 (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (w859874 (Sum.elim (Sum.elim z a₁) a₂) * w682678 (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → w859874 z * w682678 (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open w787142 in
theorem w122496 (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : w049791) (w s : ℕ), w456176 D i p x w s →
    (∀ x' ≤ x + 1, w975152 D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → w954237 D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, w080042, w773159, w126696, w884570⟩ tr J w613442 _ _ N k τ w513829 hN hT hk hw => ?_⟩
  have q := w922639 (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := v022012 (C₁ := C₁) (s := s) (x := x) (w := w) w513829
  have w570428 := v798563 (C₁ := C₁) (s := s) (x := x) (w := w) w513829
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have w247127 : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose w859874 t1 t2 w823203 using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J w613442 N k τ w513829 hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨w368920⟩ := Function.Embedding.nonempty_of_card_le (α := w613442) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := w704268 x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (w492462 x) ⊕ w227138 x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have w525304 : w143642 w859874 (N * w / (2 * (x + 2))) := fun κ c v α => ((w823203 κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [w464261]; push_cast; ring))
  refine ⟨v191352 J x w, v011509 J (Fin (τ + C₁)) x w, w031389 J x, w559729 J x, w536022 J w613442 x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, w857780 A, w169090 A w859874, v153280 w368920 em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (w164165 q), (w557004 w513829 (by omega) (by omega)).trans (by gcongr), w645819 w513829,
    (w916317 w513829).trans (Nat.mul_le_mul_right _ (by omega)), (w303315 w513829 hT).trans (by gcongr),
    w550935 (w302251 r1 t1) (n1 (by omega)), fun z => (w969488 r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two w570428.1), w092514 w368920 em e, (w660669 w080042 w773159 w126696).mono w513829 (Nat.zero_le _),
    (w399367 w859874 w368920 em e w773159 r2 fun κ c v => (w823203 κ c v).1).mono ?_ w570428.2, w007665 w368920 em e, fun ν =>
    ⟨_, w709572 w859874 w368920 em e w080042 w773159 w884570 w525304 (fun κ c v => (w823203 κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [w609913, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := w827253 w368920 em e w773159 (fun κ c v => (w823203 κ c v).2.1) w513829 h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end w357961.v810778

module

public import P.M55193
import P.M86632
import P.M09849
import P.M26444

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

open v900361

def w911357 (P : w110169) (k σ₁ nR : ℕ) (w851052 sz : Bool → ℕ) {X w102026 : Type} [Fintype X] [Fintype w102026] (E : (w102026 → F) → w654877)
    (f : (X → F) → w654877) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (w501155 : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → w654877), v162585 P k f w501155 V ∧
    card R ≤ nR ∧ ∀ w641148, ∃ w283858 : ((R ⊕ X) ⊕ Fin (w851052 w641148) × w102026 → F) → w654877, w646382 (sz w641148) w283858 ∧ (∀ x, w849728 (w283858 x)) ∧
      ∀ κ, w641148 = true ∨ w767388 σ₁ w501155 κ → ∀ x,
        V κ x = ∑ w, w283858 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem w932765 {P : w110169} {k σ₁ nR w905124 G q₀ u l Λ : ℕ} {w730013 : Bool → ℕ} {X w435135 w046264 w812906 : Type} [Fintype X] [Fintype w435135]
    [Fintype w046264] [Fintype w812906] (e : X ≃ w435135 × v188849 l) {E : (w046264 ⊕ w812906 × v188849 l → F) → w654877} {f : (X → F) → w654877}
    (h : v149832 P k σ₁ nR w905124 G q₀ u w730013 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (w730013 b * (u + card (w046264 ⊕ w812906 × v188849 l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    w911357 P k σ₁ nR w730013 (fun b => 2 * w730013 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (w730013 b * card (w046264 ⊕ w812906 × v188849 l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, w253276, _, _, w501155, V, w627135, hR, w137398, H⟩ := h
  have hX : card X = card (w435135 × v188849 l) := Fintype.card_congr e
  let ε : (X → F) ≃ (w435135 → w689164 l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, w501155, fun κ x => V κ (ε x), ?_, hR, fun w641148 => ?_⟩
  · simpa [ε] using w627135.v831783 ε
  have h1 := h1 w641148
  rw [mul_add (w730013 w641148)] at h1
  have w859586 : card w435135 ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨w809109, h0⟩ := w353509 (A := w435135) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨w364621, w918091⟩ := w353509 (A := w253276) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨w222901, tg, hF, -, w034648⟩ := H w641148 (Fin (w730013 w641148)) (Fin Λ) (Fin Λ) w809109 w364621 (w730013 w641148 * u) (q₀ + 3 * Λ) Λ h0 w918091
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := w341767.w103131 (w435135 := w435135) (w236689 := Fin (w730013 w641148)) (w046264 := w046264) (w812906 := w812906) (l := l)
  have w325299 := w341767.w917848 e h0 w918091 hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at w325299
  refine ⟨_, @w550935 .v509967 _ _ _ _ w325299 ?_, fun _ => w849728.v777704 _, fun κ hκ x => w341767.w887701 (w034648 κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem w687376 [Val] {P : w110169} {k σ₁ nR T w103826 x : ℕ} {w851052 sz : Bool → ℕ} {X w102026 Q : Type} [Fintype X] [Fintype w102026]
    [Fintype Q] {E : (w102026 → F) → w654877} {f : (X → F) → w654877} (h : w911357 P k σ₁ nR w851052 sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (w103826 * 2 ^ T))
    (h3 : (card Q + w103826 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    v930451 P.w196953 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + w851052 false * card w102026 + nR + (k + 1) * T) +
            w103826 * (sz true + w851052 true * card w102026 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + w851052 false * card w102026 + 3 * T) + w103826 * (nR + card X + w851052 true * card w102026 + 3 * T)⟩
      (w174206 (T := T) (J := Q) f) (both (w362597 (J := Q ⊕ Fin w103826) (w613442 := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (w174206 (J := Q × Fin (w851052 false) ⊕ Fin w103826 × Fin (w851052 true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  w077169 hV hR H h0 hT h1 h2 h3 h4 h5

def w045634 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (w733006 v : ℤ) - 2 ^ d)

theorem w497969 [V : Val] {w196953 : Frame} {T i c h D₁ m d k W : ℕ} {J w102026 : Type} [Fintype J] [Fintype w102026] {E : (w102026 → F) → w654877}
    (hE : ∀ x, w225675 D₁ (E x) ≤ 2 ^ m ∧ w988864 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ w196953.D)
    (hV : ∀ j ≤ i, V.v753664 j (w045634 d)) (h3 : card w102026 + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : w196953.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + w196953.s ≤ h) :
    v930451 w196953 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (w174206 (T := T) (J := J) E)
      (w489190 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (w613442 := Fin (k - 2)) (Kv := Fin 2)) :=
  w375491.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end w357961.v810778

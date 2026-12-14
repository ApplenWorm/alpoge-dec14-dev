module

public import P.M36468
public import P.M88508
import P.M13608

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

theorem v523691 {𝓛 : w412838} {P : w110169} {k nR w905124 G q₀ u x : ℕ} {w730013 : Bool → ℕ} {E : (𝓛.w102026 → F) → w654877}
    {f : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877} (h : v149832 P k P.σ nR w905124 G q₀ u w730013 E
      fun w : 𝓛.v921748 × v188849 𝓛.T' → w689164 (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : w730013 false ≤ card 𝓛.w236689) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : w905124 ≤ G * (𝓛.w816339 * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.w812906 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (w911673 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 + (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (w376869 : x ≤ 2 ^ 𝓛.T) :
    ∃ w682678 : v853187 𝓛 x, ∀ L : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, (∀ y, w988864 0 P.i₀ (L y)) → ∑ y, w225675 P.w196953.D (L y) ≤ 2 ^ P.c →
      w217070 (2 * k / 2 ^ P.w196953.s) (w403448 P.w196953.H P.i₀ (∑ y, L y * f y))
        (w403448 P.w196953.H (P.i₀ + k) (∑ y, L y * ∑ κ, v777704 (w682678.good κ) * (w682678.w758493 κ).val E (𝓛.w343252 y))) := by
  obtain ⟨R, w253276, _, _, w501155, V, w627135, hR, w137398, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := w830890.v542752 hA
  obtain ⟨w854262, hN, w423175, hk⟩ := w830890.w280063 hA1 (by omega) (h7.trans w376869)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨w364621, c0, c1⟩ := w830890.w981546 (w253276 := w253276) (w534253 := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨w222901, tg, hF, hc, hw⟩ := hS false 𝓛.w236689 _ _ (w830890.w752842 (w830890.w236314 𝓛)) w364621 (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (w830890.w799005 _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ v188849 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let w161820 := fun κ : v188849 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ v900361.w767388 P.σ w501155 fun r => κ (e r)
  obtain ⟨w758493, p1, p2⟩ := w830890.w195058 (w161820 := w161820) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.w876644 e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV w854262
    (by rw [Fintype.card_fin]; omega) h4
  have w067778 : card (v188849 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have w042049 := p2.v388986 (w523590.v392561 e (w := 2 * 𝓛.T + 1) P.σ w627135.1 (by rw [w067778, pow_succ]; omega))
  refine ⟨⟨fun κ => w161820 fun p => κ p.1 p.2, fun κ => w758493 fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    w042049.le ?_ fun _ => rfl⟩, fun L l1 w079641 => ?_⟩
  · refine (w830890.w554792 (by omega) (by omega) ?_ (hV.w994486 (by omega))).trans hx
    rw [w067778, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert w830890.w567381 w627135 hQ e L l1 w079641 using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = v777704 (w161820 κ) * (w758493 κ).val E _
    by_cases g : w161820 κ
    · rw [(p1 κ g).2]
    · rw [w689352 g, zero_mul, zero_mul]

end
end w357961.v810778

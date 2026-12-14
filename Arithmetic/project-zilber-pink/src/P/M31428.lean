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


theorem v523691 {𝓛 : w412838} {P : w110169} {k nR w905124 G q₀ u x : ℕ} {w730013 : Bool → ℕ}
    {E : (𝓛.w102026 → F) → w654877}
    {f : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877} (h : v149832 P k P.σ nR w905124 G q₀ u w730013 E
      fun w : 𝓛.v921748 × v188849 𝓛.T' → w689164 (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : w730013 false ≤ card 𝓛.w236689) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : w905124 ≤ G * (𝓛.w816339 * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.w812906 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (w911673 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (w376869 : x ≤ 2 ^ 𝓛.T) :
    ∃ w682678 : v853187 𝓛 x, ∀ L : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, (∀ y, w988864 0 P.i₀ (L y)) →
      ∑ y, w225675 P.w196953.D (L y) ≤ 2 ^ P.c →
      w217070 (2 * k / 2 ^ P.w196953.s) (w403448 P.w196953.H P.i₀ (∑ y, L y * f y))
        (w403448 P.w196953.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, v777704 (w682678.good κ) * (w682678.w758493 κ).val E (𝓛.w343252 y))) := by
  obtain ⟨R, w253276, _, _, w501155, V, hR, w201026, w536135, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, w527015⟩ := w830890.v542752 hA.symm
  obtain ⟨a1, a2, a3, w560602⟩ := w830890.w280063 hA1 (by omega) (h7.trans w376869)
  have w151872 : card (v188849 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨w364621, c0, c1⟩ := w830890.w981546 (w253276 := w253276) (w534253 := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨w222901, tg, hF, hc, hw⟩ := hS false _ _ _ (w830890.w752842 (w830890.w236314 𝓛)) w364621 _ q _
    (w830890.w799005 _) c0 h1 w527015 (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ v188849 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [w151872]; omega)
  obtain ⟨w758493, w112801, w044520⟩ := w830890.w195058
    (w161820 := fun κ => (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ v900361.w767388 P.σ w501155 fun r => κ (e r))
    c0 c1 (hF.w876644 fun r => e r) (fun κ hκ => hw _ (.inr hκ.2))
    (fun κ hκ => Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have ha : 50 * (card (v188849 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      150 * (A * 2 ^ 𝓛.T * q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 50
      (by rw [w151872]; omega : card (v188849 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1 ≤ 2 * (A * 2 ^ 𝓛.T)))
      (by omega : 2 * 𝓛.T + 1 + 1 ≤ q)
    nlinarith
  refine ⟨⟨_, fun κ => w758493 (Function.uncurry κ), fun κ hκ => (w112801 _ hκ).1,
    (w044520.v388986 (w523590.v392561 e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [w151872, pow_succ]; omega))).le
      ((w830890.w554792 (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by omega) ha
        (hV.w994486 (by omega))).trans ?_) fun _ => rfl⟩, fun L hL hL2 => ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  convert w830890.w567381 hR hQ e L hL hL2 using 4 with y
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ => ?_).symm
  simp only [Equiv.curry_apply, Function.uncurry_curry, v777704]
  split_ifs with hκ
  · rw [(w112801 κ hκ).2]
  · simp

end
end w357961.v810778

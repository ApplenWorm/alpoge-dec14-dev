import P.M65056
import P.M71333

noncomputable section
namespace w439130.v819083
open MvPolynomial NumberField Module Height w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.v817492.w639399 w439130.w906888
open w439130.w906888.w487073
open w351061 (ht w719260)
open Fintype (card)

private theorem w593504 {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (w512847 : 4 ≤ Z) :
    2 * c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have h₁ : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  rw [show Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z from pow_succ Z _]
  generalize Z ^ (2 * (g + 1) + 2) = A at h₁
  have h₂ : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * c * (1 + 2 ^ A) ≤ 2 * 2 ^ Z * (2 * 2 ^ A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hc.trans Nat.lt_two_pow_self.le)) (by omega)
    _ = 2 ^ (Z + A + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_left A w512847))

theorem w259263 : w295280 := by
  intro w630835 w080602 w105017 w362630 w674493 w952475 w012264 w821411 w237418 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx
  beta_reduce
  have hE : 2 ^ (((w522146 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      w719260 3 (10 ^ 15 * (g + 1) ^ 5) := w821411 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨w230147, w019326⟩ := w175606 w080602 _ g hga
  have hcs : card σ + card ν ≤ g := Fintype.card_sum.ge.trans hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  have w424931 : v155653 (2 ^ (20000 * (g + 1) ^ 4 + 1)) _ (w522146 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] :=
    ⟨(w080602 _).1, fun _ => le_rfl⟩
  have w083319 := fun β => w362630 _ _ _ w424931 _ F (σ ⊕ ν) x _
    ((w674493 _ _ _ w424931 (2 ^ 2 ^ g) σ ν F ρ x v (hcard.trans hg0) hρ hx).2.2 β)
  have w528564 := fun ρ' x' v' w694965 => w237418 (2 ^ (20000 * (g + 1) ^ 4 + 1)) F σ (card ν + 1) (g + 1) (g + 1) (2 ^ g)
    (20000 * (g + 1) ^ 4) (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (Nat.succ_pos _) (Nat.succ_pos _) (by omega) w694965
    (w050125 g) (w363898 g) le_rfl
  have w109029 : (g + 1) ^ 5 ≤ w719260 3 (10 ^ 15 * (g + 1) ^ 5) := (Nat.le_mul_of_pos_left _ (by positivity)).trans (w742445 _ _)
  clear w424931 w237418 w821411
  generalize ((w522146 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE w230147 w019326 w528564
  generalize (w522146 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((w522146 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) = C
    at w230147 w083319
  generalize w719260 3 (10 ^ 15 * (g + 1) ^ 5) = E at hE w109029 ⊢
  have w459613 : 2 ^ Z ≤ E := (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE
  by_cases h0 : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := h0
    exact .inl (w211533 (w561072 (t := x ∘ .inl) (s := s) hs) (Nat.one_le_two_pow.trans w459613))
  push Not at h0
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have sum : ∀ {ι : Type} [Fintype ι] (y : ι → F), ∑ l, logHeight₁ (y l) = finrank ℚ F * ∑ l, ht (y l) := fun y => by
    simp only [ht, ← Finset.sum_div, mul_div_cancel₀ _ d0.ne']
  have w152520 : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => div_nonneg (zero_le_logHeight₁ _) d0.le
  obtain ⟨w305028, w668957, -⟩ := (w630835 F).2 E
  have w156764 := ((w630835 F).2 Z).2.2 E (Nat.lt_two_pow_self.le.trans w459613)
  rw [w668957, sum]
  refine or_iff_not_imp_right.2 fun w264725 => ?_
  push Not at w264725
  obtain ⟨a, b, ha, hb, hlt⟩ := w264725
  obtain ⟨ρ', x', v', f, w694965, w867311, w235660, hxl, hH, hf⟩ := w012264 F (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
  rw [sum, sum, mul_right_inj' d0.ne'] at hH
  obtain ⟨S, o, o', h₁, h₂, h₃⟩ := w952475 F σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
  refine hxl ▸ w211533 (w528564 ρ' x' v' w694965 w235660 w867311 ?_ ⟨S, o, o', h₁, le_trans ?_ h₂, h₃⟩) w459613
  · rw [hH]
    refine le_of_not_gt fun small => hlt.not_ge ((w105017 F (σ → σ ⊕ ν) σ _ _ a b).trans ?_)
    have hB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have w104601 : ((2 * (card (σ → σ ⊕ ν) * C) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤ E :=
      Nat.cast_le.2 ((w593504 g ((Nat.mul_le_mul_right C hB).trans w230147) w019326).trans hE)
    generalize 2 ^ Z ^ (2 * (g + 1) + 2) = B at small w104601
    push_cast at w104601
    have one : 1 + ∑ l, ht (x l) ≤ 2 * (1 + B) * w067547 E F := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add w305028 w156764) (B.cast_nonneg (α := ℝ))]
    rw [sum]
    refine le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.2 (add_nonneg g.cast_nonneg zero_le_one))
      (mul_nonneg d0.le w152520)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ =>
      (w083319 β).trans (mul_le_mul_of_nonneg_left one C.cast_nonneg)).trans ?_) d0.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right w104601 (zero_le_one.trans w305028)]
  · have sq : (card σ : ℝ) ^ 2 ≤ E := by
      exact_mod_cast ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))).trans w109029
    have := mul_le_mul_of_nonneg_left (sq.trans (le_mul_of_one_le_right E.cast_nonneg w305028)) d0.le
    rw [hH, mul_sub, mul_div_cancel₀ _ d0.ne', div_eq_mul_one_div]
    push_cast
    linarith

end w439130.v819083

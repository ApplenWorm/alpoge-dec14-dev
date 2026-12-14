module

public import P.M89310
import P.M98660

@[expose] public section

namespace w387988.w206840

open Polynomial w439130.V.w618655

private noncomputable def w537394 (J : ℕ) : ℤ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℤ))

private theorem w457146 (J : ℕ) :
    (w537394 J).map (Int.castRingHom ℚ) = w596286 J := by
  simp [w537394, w596286, Polynomial.map_prod]

private theorem w672935 (J : ℕ) : (w537394 J).natDegree = J := by
  rw [w537394, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

private theorem w453981 {p : ℤ[X]} {B : ℤ} (hB : 0 ≤ B) (h : ∀ k, |p.coeff k| ≤ B)
    (k : ℕ) : |(p * X).coeff k| ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa using h k

private theorem w372295 (J k : ℕ) :
    |(w537394 J).coeff k| ≤ (((J + 1) ^ J : ℕ) : ℤ) := by
  induction J generalizing k with
  | zero => simp [w537394, coeff_one]; split_ifs <;> simp
  | succ J ih =>
    rw [w537394, Finset.prod_range_succ, ← w537394, mul_sub, coeff_sub, mul_comm _ (C _),
      coeff_C_mul]
    have hX := w453981 (by positivity) ih k
    calc |(w537394 J * X).coeff k - (J : ℤ) * (w537394 J).coeff k|
        ≤ (((J + 1) ^ J : ℕ) : ℤ) + J * (((J + 1) ^ J : ℕ) : ℤ) := by
          refine (abs_sub _ _).trans (add_le_add hX ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (((J + 1) ^ (J + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((J + 1 + 1) ^ (J + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem w946775 {g J : ℕ} (w513829 : J ≤ g) :
    w694128 (max g ((g + 1) ^ g)) (w537394 J) := by
  refine ⟨(w672935 J).le.trans (w513829.trans (le_max_left _ _)), fun k => ?_⟩
  refine (w372295 J k).trans ?_
  have : (J + 1) ^ J ≤ (g + 1) ^ g :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) w513829)
  exact_mod_cast this.trans (le_max_right _ _)

theorem w521502 : w501340 := by
  intro G G' hL hS g d J hd w513829 F _ _ hF x hx
  have w864562 := hL.1
  have hg₁ : max g ((g + 1) ^ g) ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine max_le (w864562.w016201 1 g) (le_trans ?_ (w864562.2 g))
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hG : (G (max g ((g + 1) ^ g)) : ℝ) ≤ G' g := by
    exact_mod_cast hL.le (w864562.v073861 hg₁) (by norm_num)
  have w428092 := w457146 J
  have h := hS _ d (w537394 J) (hd.trans (le_max_left _ _)) (w946775 w513829)
    (w428092 ▸ (w026841 J).1) F hF x (by rwa [w428092])
  rw [w428092] at h
  have hε : 1 / ((max g ((g + 1) ^ g) : ℕ) + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max g ((g + 1) ^ g))])
      (by positivity)
  have hx0 := w552000 x
  dsimp only at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hε hx0]

end w387988.w206840

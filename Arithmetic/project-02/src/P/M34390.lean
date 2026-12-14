import P.M63732
import P.M58054

noncomputable section
namespace w439130.v849713
open D E E.w735106 MvPolynomial

theorem w502942 : w449540 := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hC
  obtain ⟨-, -, -, -, -, w058584, w578897⟩ := w686411 ι κ φ n s k hι hκ hφ hn hnk hs
  intro J z ρ u g τ γ M w513829 hz hρ hu hM w354958
  have hH : w949381.w776062 s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hX : 0 < (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos w578897 8)) (Nat.succ_pos Q)) 2
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_right J₀ _)).trans w513829
  have w281186 : (0 : ℝ) < J := (Nat.cast_pos.mpr hX).trans_le hJ'
  have w632629 : ((J₀ : ℕ) : ℝ) ≤ w885182 k * J := by
    have h1 : ((J₀ : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_left J₀ _)).trans w513829
    have h2 : (1 : ℝ) ≤ w885182 k := by exact_mod_cast (show 1 ≤ w885182 k by unfold w885182; omega)
    exact h1.trans (le_mul_of_one_le_left w281186.le h2)
  obtain ⟨hτ', w618899, w646646, w138088⟩ := w664007 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ M w281186 hH hM w354958
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hC (w885182 k * J) (w024830 s) (fun j f => eval z (u j f)) g (w232697 n k τ u) (w451514 k γ)
    (M' s z u M) w632629 hτ' w618899 w646646 w138088
  obtain ⟨hrel, w188509⟩ := w698618 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ'
    le_rfl hH hq w423175
  obtain ⟨p, hp, w062196, hkp, w225853⟩ := w264725 (y' n k q J z u) (e' n k q J τ z u) (w913770 n k τ ρ u)
    (w814983 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ' le_rfl hH hq w423175) hrel w188509
  refine ⟨p, hp, fun hd => w062196 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans w058584 hkp, ?_⟩
  exact v298554.w837817 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ q w281186 hH p
    (fun h => w062196 (Dvd.dvd.mul_right h _)) w225853

end w439130.v849713

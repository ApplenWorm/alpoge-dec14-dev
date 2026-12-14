import P.M09223
import P.M58054

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w564828
open E w357961 MvPolynomial
open E.w735106

theorem w615242 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (w056039 ι φ s) ≤ (4 * s + 2) * a ∧ Fintype.card (w844196 κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ w093005 k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have w809874 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have w058584 : k ≤ k * k := Nat.le_mul_self k
  have w963968 : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [w093005, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem w213371 : w192611 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hsk
  show v285448 ι κ φ n s k (w295084 (F ((4 * s + 2) * a) s n) k) (w295084 (F ((4 * s + 2) * a) s n) k)
  set w035694 : ℕ → ℕ := F ((4 * s + 2) * a) s n
  have w714185 := hι.trans hak
  have w896118 := hκ.trans hak
  have w157691 := hφ.trans hak
  obtain ⟨hι', hκ', hφ', w633556⟩ := w615242 (κ := κ) hι hκ hφ ha hak hsk
  obtain ⟨-, -, -, hn', hs', w058584, w578897⟩ := w686411 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk
  intro J z ρ u g τ γ M w513829 hz hρ hu hM w354958
  have hH : w949381.w776062 s k (w295084 w035694 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k w578897; omega)
  have w894379 : w035694 (w093005 k) + 1 ≤ w295084 w035694 k := by
    unfold w295084 w093005
    calc w035694 (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (w035694 (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (w035694 (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (w035694 (w093005 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := w513829
  have w281186 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le w894379) w513829
  have w632629 : ((w035694 (w093005 k) : ℕ) : ℝ) ≤ w885182 k * J := by
    have h1 : ((w035694 (w093005 k) : ℕ) : ℝ) ≤ (w295084 w035694 k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans w894379
    have h2 : (1 : ℝ) ≤ w885182 k := by exact_mod_cast (show 1 ≤ w885182 k by unfold w885182; omega)
    exact h1.trans (w513829.trans (le_mul_of_one_le_left w281186.le h2))
  obtain ⟨hτ', w618899, w646646, w138088⟩ :=
    w664007 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk (w295084 w035694 k) J z ρ u g τ γ M w281186 hH hM w354958
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hF (w056039 ι φ s) (w844196 κ φ s) φ n s ((4 * s + 2) * a) (w093005 k) hι' hκ' hφ'
    (Nat.mul_pos (by omega) ha) w633556 hn hn' hs' (w885182 k * J) (w024830 s) (fun j f => eval z (u j f)) g (w232697 n k τ u) (w451514 k γ) (M' s z u M) w632629 hτ' w618899 w646646 w138088
  obtain ⟨hrel, w188509⟩ := w698618 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk (w295084 w035694 k) (w035694 (w093005 k)) J z ρ
    u g τ γ q hJ' w894379 hH hq w423175
  obtain ⟨p, hp, w062196, hkp, w225853⟩ := w264725 (y' n k q J z u) (e' n k q J τ z u) (w913770 n k τ ρ u)
    (w814983 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk (w295084 w035694 k) (w035694 (w093005 k)) J z ρ u g τ γ q hJ' w894379 hH hq w423175) hrel w188509
  refine ⟨p, hp, fun hd => w062196 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans w058584 hkp, ?_⟩
  exact v298554.w837817 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk (w295084 w035694 k) J z ρ u g τ γ q w281186 hH p
    (fun h => w062196 (Dvd.dvd.mul_right h _)) w225853

end w439130.w564828

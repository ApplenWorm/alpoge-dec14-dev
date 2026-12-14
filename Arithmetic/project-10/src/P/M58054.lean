import P.M62387
import P.M92695

open scoped NNReal BigOperators
noncomputable section
namespace w439130.v298554
open E w357961 MvPolynomial
open E.w735106

theorem w615242 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (w056039 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (w844196 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ w093005 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have w809874 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have w824370 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have w654204 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have w963968 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have w181692 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [w093005, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem w837817 : w158038 :=
  w411651 (w667747 w929246 w773171 (w591528 w929246 w773171 w080436 w750347 w354010 w788103)
    (w232583 w929246 w773171 w613919) w775501 w613919 w157391) w430520

theorem w213371 : w192611 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show v285448 ι κ φ n s k (w295084 (F (6 * a ^ 2)) k) (w295084 (F (6 * a ^ 2)) k)
  set w035694 : ℕ → ℕ := F (6 * a ^ 2)
  have w714185 := hι.trans hak
  have w896118 := hκ.trans hak
  have w157691 := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', w633556⟩ := w615242 (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, w058584, w578897⟩ := w686411 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk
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
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hF (w056039 ι φ s) (w844196 κ φ s) φ n s (6 * a ^ 2) (w093005 k) hι' hκ' hφ' hn hn' hs'
    w633556 (w885182 k * J) (w024830 s) (fun j f => eval z (u j f)) g (w232697 n k τ u) (w451514 k γ) (M' s z u M) w632629 hτ' w618899 w646646 w138088
  obtain ⟨hrel, w188509⟩ := w698618 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk (w295084 w035694 k) (w035694 (w093005 k)) J z ρ
    u g τ γ q hJ' w894379 hH hq w423175
  obtain ⟨p, hp, w062196, hkp, w225853⟩ := w264725 (y' n k q J z u) (e' n k q J τ z u) (w913770 n k τ ρ u)
    (w814983 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk (w295084 w035694 k) (w035694 (w093005 k)) J z ρ u g τ γ q hJ' w894379 hH hq w423175) hrel w188509
  refine ⟨p, hp, fun hd => w062196 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans w058584 hkp, ?_⟩
  exact w837817 ι κ φ n s k w714185 w896118 w157691 hn hnk hsk (w295084 w035694 k) J z ρ u g τ γ q w281186 hH p
    (fun h => w062196 (Dvd.dvd.mul_right h _)) w225853

end w439130.v298554

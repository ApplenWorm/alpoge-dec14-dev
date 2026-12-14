import P.M02479
import P.M71398
import P.M79108

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140 w357961 w357961.w560388.w846893 MvPolynomial Liouville

theorem w294477 : w155979 := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF w555067 x y hx hy hxy hxH w157985 hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, w430520, _, _, hhk, w301547, hdk, hκ, _, _⟩ := hG'
  have w578897 : 1 ≤ k := by omega
  have w499992 : d ≤ k := by omega
  have w942730 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w532320 : (0 : ℝ) < k := by linarith
  have w092615 : ((K : ℝ) + e) ≤ k := by exact_mod_cast w301547
  have w214348 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast w430520
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact w555067 (by simp [w206100])
  have w831488 : 1 ≤ w859874 F := w965034.w981920 hF0
  have w244542 : 0 ≤ Real.log (w859874 F) := Real.log_nonneg w831488
  obtain ⟨H, w830699⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← w830699] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have w708344 : H ≤ x := w830699 ▸ min_le_left _ _
  have w471291 : H ≤ y := w830699 ▸ min_le_right _ _
  have w119855 : 1 ≤ H := w830699 ▸ le_min hx1 hy1
  have w152520 : 0 < H := by linarith
  have w518995 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [w830699, h2]
      nlinarith
    · rw [w830699, h2]
      exact h1
  have w085387 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast w157985
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [w830699, h2]
      exact h1
    · rw [w830699, h2]
      nlinarith
  obtain ⟨w844682, w273151⟩ : ∃ w844682 : ℝ, w844682 = Real.log H := ⟨_, rfl⟩
  rw [← w273151] at hT hcon
  unfold w283155 at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (w859874 F) := by linarith
  have w839977 : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have w413845 : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have w819175 : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ w844682 := by
    have := mul_le_mul_of_nonneg_left hA1 w819175
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ w844682 := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (w859874 F) ≤ w844682 := by
    have h1 : (Q : ℝ) * Real.log (w859874 F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (w859874 F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (w859874 F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (w859874 F)) =
          Q * Real.log (w859874 F) + (((J₀ : ℝ) + 1) * (1 + Real.log (w859874 F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (w859874 F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (w859874 F)) :=
      mul_le_mul_of_nonneg_right w413845 (by linarith)
    linarith
  have w394241 : (k : ℝ) * (1 + Real.log (w859874 F)) ≤ w844682 := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (w859874 F))
    linarith
  have w058584 : (k : ℝ) * k ≤ w844682 := by linarith
  have w329040 : 1 ≤ w844682 := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have w326091 : 0 < w844682 := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * w844682 := le_mul_of_one_le_right (by linarith) w329040
  have w830310 : 0 ≤ (d : ℝ) * w844682 := mul_nonneg w579870 w326091.le
  have w066627 : 0 ≤ κ * w844682 := mul_nonneg hκ w326091.le
  have w760782 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have w701380 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → v023688 v ≤ Real.log ((d : ℝ) + 2) +
      w844682 := by
    intro v hv1 w013285
    have w961853 : (0 : ℝ) < v := by linarith
    have w879684 : v ≠ 0 := by exact_mod_cast w961853.ne'
    have w469865 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [w965034.Liouville.w269138 w879684, abs_of_pos w961853, w273151, ← Real.log_mul w469865
        w152520.ne']
    exact Real.log_le_log w961853 w013285
  have w647783 : ∀ v : ℤ, H ≤ (v : ℝ) → w844682 ≤ v023688 v := by
    intro v w573381
    have w961853 : (0 : ℝ) < v := by linarith
    have w879684 : v ≠ 0 := by exact_mod_cast w961853.ne'
    rw [w965034.Liouville.w269138 w879684, abs_of_pos w961853, w273151]
    exact Real.log_le_log w152520 w573381
  have w246520 := w701380 x hx1 w518995
  have w331628 := w701380 y hy1 w085387
  have w815257 := w647783 x w708344
  have w786353 := w647783 y w471291
  have w554919 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ w844682 := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right w092615 h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 w532320.le
    linarith
  have hlm : v023688 (w206100 F x y) = Real.log |(w206100 F x y : ℝ)| :=
      w965034.Liouville.w269138 hm
  have w427559 : 0 ≤ v023688 (w206100 F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, w485398⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * w844682 := ⟨_, rfl⟩
  have w632629 : 0 < J := by
    rw [w485398]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this w326091
  have w984489 : J / 4 = ((d : ℝ) + 2) * w844682 := by rw [w485398]; ring
  have w989780 : w844682 ≤ J := by rw [w485398]; linarith
  obtain ⟨lam, w078005⟩ : ∃ lam : ℝ, lam = w844682 / J := ⟨_, rfl⟩
  obtain ⟨s, w361782⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [w361782]; positivity
  have w740422 : 0 ≤ lam := by
    rw [w078005]
    exact div_nonneg w326091.le w632629.le
  obtain ⟨τ, w060693⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => v023688 (w041377 F x y l) / J := ⟨_, rfl⟩
  have w845335 : ∀ l, τ l * J = v023688 (w041377 F x y l) := fun l => by rw [w060693, div_mul_cancel₀ _ w632629.ne']
  have w551961 : ∀ l, 0 ≤ τ l := fun l => by
    rw [w060693]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) w632629.le
  have w333658 : w041377 F x y 0 = x := rfl
  have w922698 : w041377 F x y 1 = y := rfl
  have hz2 : w041377 F x y 2 = w206100 F x y := rfl
  have hzJ : ∀ l, v023688 (w041377 F x y l) ≤ J / 4 := by
    intro l
    rw [w984489]
    fin_cases l
    · show v023688 x ≤ _
      linarith
    · show v023688 y ≤ _
      linarith
    · show v023688 (w206100 F x y) ≤ _
      linarith
  have w157548 : ∀ a c : ℝ, a ≤ c * w844682 → a / J ≤ c * lam := fun a c h => by
    rw [w078005, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h w632629.le
  have w721173 : Real.log ((d : ℝ) + 2) ≤ s * w844682 := by
    rw [w361782, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, w785565, w393929⟩ := hN F hF w555067
  have w646646 : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have w138088 : v023688 (x * y * D) ≤ k * J := by
    have h1 := w965034.Liouville.w469918 (x * y) D
    have h2 := w965034.Liouville.w469918 x y
    have w929493 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left w632629.le w929493
    linarith
  have w020018 : ∀ l, τ l = v023688 (w041377 F x y l) / J := fun l => by rw [w060693]
  obtain ⟨p, hp, w729626, hkp, w307406⟩ := hC J (w041377 F x y) (w192940 F) w793855 (w540466 K (3 * h)) τ
    (w209927 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(w845335 l).ge, le_of_mul_le_mul_right (by rw [w845335 l]; linarith [hzJ l]) w632629⟩)
    (fun i => ⟨w634796 hF.1 w499992 w578897 w831488 (hQl.trans w989780) i, w828195 F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨w528902, w172896⟩ := w957920 hG w326091 w786353 w485398 w078005 w361782
        refine ⟨fun f => ⟨w369099 w578897 w632629.le 0 f, ?_, ?_, ?_⟩, ?_, w528902, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [w330974]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [w330974]
          fin_cases f
          · exact hzJ 1
          · show v023688 1 ≤ J / 4
            rw [w965034.Liouville.w805544 (by norm_num)]
            positivity
        · intro f f' hff
          rw [w330974, w330974]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, w330974, w330974]
          show _ ≤ ((K : ℕ) : ℝ) * (v023688 y / J) + ((0 : ℕ) : ℝ) * (v023688 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact w172896
      · obtain ⟨w591162, w315190⟩ := w502415 hG w326091 w815257 w786353 w485398 w078005 w361782
        refine ⟨fun f => ⟨w369099 w578897 w632629.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, w591162, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [w325914]
          fin_cases f
          · exact hx
          · exact hy
        · rw [w325914]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [w325914, w325914]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, w325914, w325914]
          exact w315190
      · omega)
    w646646 w138088
  have w040810 : τ 0 ≤ (1 + s) * lam := by
    rw [w020018 0]
    exact w157548 _ _ (by rw [w333658]; linarith)
  have w727940 : τ 1 ≤ (1 + s) * lam := by
    rw [w020018 1]
    exact w157548 _ _ (by rw [w922698]; linarith)
  have w770460 : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [w020018 2]
    refine w157548 _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg w579870 hs0) w326091.le
    linarith
  obtain ⟨P, hP, w407867⟩ := w393929 x y hx hy hxy hm p hp hkp w729626 lam s τ w740422 hs0 (w551961 0) w040810 (w551961 1)
      w727940 (w551961 2) w770460
  exact w407867 (w307406 P hP)

end w403962.w926509

import P.M38878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

theorem w060779 (hS : w948928) (hP : w118186) (w814983 : w347913) (w245832 : w079255) (hK : w158038) (w035694 : ℕ → ℕ)
    (hQ : w059615 w035694) : w109773 (w295084 w035694) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M w513829 hz hρ hu hM w354958
  obtain ⟨hι', hκ', hφ', hn', hs', w058584, w578897⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : w949381.w776062 s k (w295084 w035694 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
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
  obtain ⟨hτ', w618899, w646646, w138088⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (w295084 w035694 k) J z ρ u g τ γ M w281186 hH hM w354958
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hQ (w056039 ι φ s) (w844196 κ φ s) φ n s (w093005 k) hι' hκ' hφ' hn hn' hs'
    (w885182 k * J) (w024830 s) (fun j f => eval z (u j f)) g (w232697 n k τ u) (w451514 k γ) (M' s z u M) w632629 hτ' w618899 w646646 w138088
  obtain ⟨hrel, w188509⟩ := w245832 ι κ φ n s k hι hκ hφ hn hnk hs (w295084 w035694 k) (w035694 (w093005 k)) J z ρ u g τ γ q hJ' w894379 hH hq w423175
  obtain ⟨p, hp, w062196, hkp, w225853⟩ := w264725 (y' n k q J z u) (e' n k q J τ z u) (w913770 n k τ ρ u)
    (w814983 ι κ φ n s k hι hκ hφ hn hnk hs (w295084 w035694 k) (w035694 (w093005 k)) J z ρ u g τ γ q hJ' w894379 hH hq w423175) hrel w188509
  refine ⟨p, hp, fun hd => w062196 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans w058584 hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (w295084 w035694 k) J z ρ u g τ γ q w281186 hH p
    (fun h => w062196 (Dvd.dvd.mul_right h _)) w225853

theorem w978085 (hS : w948928) (hP : w118186) (w814983 : w347913) (w245832 : w079255) (hK : w158038) : w439130.E.w735106 :=
  fun w035694 hQ => w060779 hS hP w814983 w245832 hK w035694 hQ

theorem w727967 (hS : w948928) (hP : w118186) (w814983 : w347913) (w245832 : w079255) (hKc : w328275) (w430520 : w815561) (hKs : w959861) :
    w439130.E.w735106 :=
  w978085 hS hP w814983 w245832 (hKs hKc w430520)

theorem w931740 (hS : w948928) (hP : w118186) (w814983 : w347913) (w245832 : w079255) (h1 : w737806) (h2 : w811319)
    (h3 : w776283) (h4 : w819699) (h5 : w861151) (hBC : w054608) (w226095 : w798395) (hC : w963065)
    (w430520 : w815561) (hKs : w959861) : w439130.E.w735106 :=
  w727967 hS hP w814983 w245832 (hC h1 h2 h3 h4 h5 hBC w226095) w430520 hKs

theorem w523068 (hS : w948928) (hP : w118186) (w814983 : w347913) (w245832 : w079255) (h1 : w737806) (h2 : w811319) (hB : w161995)
    (hW : w482709) (w586463 : w299121) (w051453 : w751055) (hRT : w268350) (hBC : w054608) (w790002 : w182755)
    (h5 : w861151) (w226095 : w798395) (hC : w963065) (w430520 : w815561) (hKs : w959861) : w439130.E.w735106 :=
  w727967 hS hP w814983 w245832
    (hC h1 h2 (hRT h1 h2 hB hW w586463 w051453) (w790002 h1 h2 hBC) h5 hBC w226095) w430520 hKs

end w439130.E.w735106

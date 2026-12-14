module
public import P.M07251
public import P.M54223
public import P.M47186
public import P.M76820
import all P.M76820

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061
open w439130.V.w618655

namespace w439130.w250134

private theorem w230112 {G : ℕ → ℕ} (hG : w767388 G) (g d : ℕ) :
    w126701^[4] G (g + d) * G^[30] (g + d) * ((w256659 g).factorial + 1) ≤ w126701^[6] G (g + d) := by
  have hH := hG.w812168 5
  have h1 : w126701^[4] G (g + d) ≤ (w126701^[5] G)^[1] (g + d) := by
    rw [Function.iterate_one]
    exact hG.w775925 (k := 4) (le_refl _) (by norm_num)
  have h2 : G^[30] (g + d) ≤ (w126701^[5] G)^[1] (g + d) := by
    have h0 : G^[30] (g + d) ≤ w126701 G (g + d) := hG.w033403 (n := 30) (by norm_num) (le_refl _)
    rw [Function.iterate_one]
    exact hG.w775925 (k := 1) (h0.trans_eq (by rw [Function.iterate_one])) (by norm_num)
  have h3 := hH.v749740 (hH.v435866 (w887445 hH (hH.v558824 0 (Nat.le_add_right g d))))
  exact hG.w219179 (by norm_num) (hH.v904578 (hH.up (hH.v904578 h1 h2) (by norm_num)) h3)

theorem w993395 {G : ℕ → ℕ} (hG : w767388 G) (h : w346185 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    w702303 g d (w126701^[6] G (g + d) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', w497543, w671896, hsize⟩ := w239371 (w256659 g) S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    w303689 hg F hd K L hgen S' fun l hl => hS l fun h => hl (w497543 h)
  obtain ⟨e', w681963⟩ := h.w025880 (X := w194980.mk F K L hd hgen x hx S' r) (i := 0) hG hg
    (Nat.le_add_right g d) (Nat.le_add_left d g) w671896 ⟨J, e, he⟩
  have w527694 : w779398 F K (8 * g - 8)
      ((w126701^[4] G (g + d) : ℕ) * max 1 ((G^[30] (g + d) : ℕ) * w969218 F S')) :=
    w681963.tov047965.w177899 hG hg (Nat.le_add_right g d) (Nat.le_add_left d g)
  refine w527694.mono ?_
  have h1 := w964611 S'
  have h2 := w964611 S
  have hC : (1 : ℝ) ≤ (G^[30] (g + d) : ℕ) := by exact_mod_cast hG.v207317 (i := 29)
  have w463900 : 1 + Real.log (w256659 g).factorial ≤ (((w256659 g).factorial + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (w256659 g).factorial)]
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hC h1)]
  calc ((w126701^[4] G (g + d) : ℕ) : ℝ) * ((G^[30] (g + d) : ℕ) * w969218 F S')
      ≤ (w126701^[4] G (g + d) : ℕ) * ((G^[30] (g + d) : ℕ) *
          ((((w256659 g).factorial + 1 : ℕ) : ℝ) * w969218 F S)) := by
        gcongr
        exact hsize.trans (mul_le_mul_of_nonneg_right w463900 (by linarith))
    _ = ((w126701^[4] G (g + d) * G^[30] (g + d) * ((w256659 g).factorial + 1) : ℕ) : ℝ) * w969218 F S := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w230112 hG g d)) (by linarith)

end w439130.w250134

import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M15334

noncomputable section

namespace w439130.w705092.w374723

open NumberField Height Module w439130.V w439130.V.w618655 v746865
open NumberField Height Module w439130.V w439130.V.w618655 v746865

namespace w764844

theorem w211533 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e') :
    w536890 e t → w536890 e' t := fun ⟨H, h0, ⟨hd, hc⟩, hz⟩ =>
  ⟨H, h0, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem v563462 {g s : ℕ} (hs : 2 * g + 3 ≤ s) {h A : ℝ} (hA : 0 ≤ A)
    (hh : (1 - 2 / ((s : ℝ) + 1)) * h ≤ A) : h ≤ (1 + 1 / ((g : ℝ) + 1)) * A := by
  have hs' : (2 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have e : ((s : ℝ) + 1) * ((1 - 2 / ((s : ℝ) + 1)) * h) = (s - 1) * h := by
    field_simp; ring
  have key : ((s : ℝ) - 1) * h ≤ (s + 1) * A := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hh hs1.le
  have eg : (1 + 1 / ((g : ℝ) + 1)) = (g + 2) / (g + 1) := by field_simp; ring
  rw [eg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have w456038 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ g + 1)
  have w475049 := mul_nonneg hA (by linarith : (0 : ℝ) ≤ s - 2 * g - 3)
  by_contra hc
  push Not at hc
  have w303567 := mul_lt_mul_of_pos_left hc hpos
  nlinarith

end w764844

theorem w764844 : w739491 := by
  intro hP hN G G₁ G' hG hL hD hS g d w375690 F _ _ hr y hy
  have hP0 : ∀ S : Set (FinitePlace F), 0 ≤ w563039 S := fun S => (hP.1 F S S).1
  have w262360 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases hN F d y hy with h0 | ⟨d', y', rfl, hy', w918091, w860464, hc, hle⟩
  · rw [h0]
    exact add_nonneg (mul_nonneg (by linarith) (add_nonneg (hP0 _) w262360)) (Nat.cast_nonneg _)
  obtain ⟨s, X, hs, hsG, w887369, hspec, w301734⟩ := hD (2 * g + 3) d' F y' (by omega) hy' w918091 w860464
  set r := finrank ℚ F with w350856
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hC : G (s + r) ≤ G^[9] s := by
    have h1 : s + r ≤ G^[0 + 1] s := hG.v707039 (x := s) (y := r) le_rfl (by simp; omega)
    exact hG.up (hG.v073861 h1) (by norm_num)
  unfold w016275 w704644 at hS
  rcases hS s d' X w887369 F y' hy' hspec with hex | w660186
  · exact absurd (w764844.w211533 hC hex) w301734
  rw [hc] at w660186
  beta_reduce at w660186
  rw [← w350856] at w660186
  set P := w563039 (w079489 y)
  set L := Real.log |(NumberField.discr F : ℝ)|
  set C : ℝ := ((G (s + r) : ℕ) : ℝ) with w517777
  have w163632 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have key : (1 - 2 / ((s : ℝ) + 1)) * logHeight y' ≤ P + L + r * C := by
    have := mul_le_mul_of_nonneg_left w660186 hr0.le
    have e1 : (r : ℝ) * ((1 - 2 / ((s : ℝ) + 1)) * (logHeight y' / r)) =
        (1 - 2 / ((s : ℝ) + 1)) * logHeight y' := by field_simp
    have e2 : (r : ℝ) * (P / r + (L / r + C)) = P + L + r * C := by field_simp; ring
    rw [e1, e2] at this
    exact this
  have hh := w764844.v563462 hs
    (add_nonneg (add_nonneg (hP0 _) w262360) (mul_nonneg hr0.le w163632)) key
  have w083233 : 2 * r * G (s + r) + r ≤ G' g := by
    have a : 2 * g + 3 ≤ G₁^[1] g := by
      have := hL.1.2 g
      have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Function.iterate_one]; nlinarith
    have b : G (s + r) ≤ G₁^[2] g := by
      have : G₁ (2 * g + 3) ≤ G₁^[2] g := by
        simpa using hL.1.1 (by simpa using a)
      exact (hC.trans hsG).trans this
    have w510753 : r ≤ G₁^[2] g :=
      hL.1.up (hL.1.w016201 0 g |>.trans' (by simpa using hr)) (by norm_num)
    have two : 2 ≤ G₁^[2] g := by
      have := hL.1.w188650 (G₁^[1] g)
      have : G₁ (G₁^[1] g) = G₁^[2] g := by simp [Function.iterate_succ_apply']
      omega
    have m1 : 2 * r ≤ G₁^[3] g := hL.1.v904578 two w510753
    have w066881 : 2 * r * G (s + r) ≤ G₁^[4] g := hL.1.v904578 m1 (hL.1.up b (by norm_num))
    have w894543 : 2 * r * G (s + r) + r ≤ G₁^[5] g := hL.1.v707039 w066881 (hL.1.up w510753 (by norm_num))
    exact hL.le w894543 (by norm_num)
  have w555264 : 2 * (r : ℝ) * C + r ≤ (G' g : ℝ) := by
    rw [w517777]; exact_mod_cast w083233
  have w316566 : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have w045884 := mul_le_mul_of_nonneg_right w316566 (mul_nonneg hr0.le w163632)
  have hPL : 0 ≤ P + L := add_nonneg (hP0 _) w262360
  calc w266979 y ≤ logHeight y' + r := hle
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L + r * C) + r := by linarith
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L) + (G' g : ℝ) := by nlinarith

end w439130.w705092.w374723

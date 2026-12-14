import P.M96812
import P.M72284
import P.M05004
import P.M39343
import P.M91406
import P.M57699
import P.M23900
import P.M38194
import P.M62615
import P.M72437
import P.M24831
import P.M63822
import P.M95483
import P.M53667
import P.M11845
import P.M60484
import P.M05000
import P.M93785
import P.M81782
import P.M46211
import P.M95111
import P.M79074
import P.M91594

noncomputable section

namespace w439130.w705092.w374723

open NumberField Height Module Polynomial w439130.V.w618655
open v746865

namespace w845767

theorem w016201 {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) : ∀ k b, b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (w016201 hG k b).trans (hG _)

theorem w028071 {G G' : ℕ → ℕ} (hL : Lift G G') {g g' : ℕ} (hg' : g' ≤ G g) :
    2 * G g' ≤ G' g := by
  obtain ⟨⟨hmono, w462571⟩, w571671⟩ := hL
  have hG : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [w462571 b]
  have w417284 : ∀ b, b ≤ G b := fun b => by linarith [hG b]
  have h3 : 2 * G g' ≤ G^[3] g := by
    have : G g' ≤ G (G g) := hmono hg'
    show 2 * G g' ≤ G (G (G g))
    linarith [hG (G (G g))]
  have w832365 : G^[3] g ≤ G^[99] g := by
    have : G^[99] g = G^[96] (G^[3] g) := by rw [← Function.iterate_add_apply]
    rw [this]
    exact w016201 w417284 96 _
  exact h3.trans (w832365.trans (w571671 g))

theorem v498324 {G : ℕ → ℕ} (hG : w767388 G) {g d : ℕ} (hd : 4 ≤ d) (w375690 : d ≤ g) :
    d ^ 2 * (g + 1) ≤ G g := by
  have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : d ^ 2 * (g + 1) ≤ (g + 2) ^ 3 := by
    have : d ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left w375690 2
    nlinarith
  exact h2.trans (h1.trans (hG.2 g))

theorem w228978 {D Gg M x y S B₀ : ℝ} (w229152 : 4 ≤ D) (w105040 : D ≤ Gg) (hM : 0 < M)
    (hK : D + 1 ≤ M * (D - 2)) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + 1 / (D ^ 2 * (Gg + 1) + 1)) * (S + y) + B₀)
    (hyx : y ≤ D / (M * (D - 2)) * x) :
    x - y ≤ (1 + 1 / (Gg + 1)) * S + 2 * |B₀| := by
  set e : ℝ := 1 / (D ^ 2 * (Gg + 1) + 1) with w878028
  have w736210 : 0 ≤ Gg := by linarith
  have w022898 : 0 < e := by rw [w878028]; positivity
  have hX : e * (D ^ 2 * (Gg + 1) + 1) = 1 := by
    rw [w878028, one_div, inv_mul_cancel₀ (by positivity)]
  have w469865 : (0 : ℝ) < D - 2 := by linarith
  set c : ℝ := D / (M * (D - 2)) with w215133
  have w541066 : 0 < M * (D - 2) := by positivity
  have w982931 : c * (M * (D - 2)) = D := by rw [w215133]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have w643909 : c * (D + 1) ≤ D := by linarith [mul_le_mul_of_nonneg_left hK hc0]
  set t : ℝ := 1 - c with w467053
  have w250137 : 1 ≤ (D + 1) * t := by rw [w467053]; nlinarith
  have ht : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have w038255 : t ≤ 1 := by linarith
  set μ : ℝ := 4 * e / t with w348278
  have hμ0 : 0 < μ := by positivity
  have h5 : 5 * (D + 1) ≤ D ^ 2 * (Gg + 1) + 1 := by nlinarith
  have w908112 : 4 * e * (D + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h5 w022898.le]
  have hμt : μ ≤ 4 * e * (D + 1) := by
    rw [w348278, div_le_iff₀ ht]
    nlinarith
  have hμ1 : μ ≤ 1 := hμt.trans w908112
  have w793505 : 7 * μ / 12 ≤ 1 / (Gg + 1) := by
    have h1 : 7 * μ / 12 ≤ 7 * (e * (D + 1)) / 3 := by linarith
    refine h1.trans ?_
    have h7 : 7 * (D + 1) ≤ 3 * D ^ 2 := by nlinarith
    have hP : 7 * (D + 1) * (Gg + 1) ≤ 3 * (D ^ 2 * (Gg + 1) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ Gg + 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP w022898.le]
  have he_eq : e = μ * t / 4 := by rw [w348278]; field_simp
  have key := w897473.w005522.w228978 ht w038255 (by rw [w467053]; ring) he_eq hμ0 hμ1
    hy hS hx hyx
  have hfin : (1 + 7 * μ / 12) * S ≤ (1 + 1 / (Gg + 1)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

end w845767

theorem w845767 : w998304 := by
  intro hCB w686387 G G' w922230 hDiv g d w375690 m w424745 hdm
  have w780940 : 4 ≤ d := by
    rcases (by omega : d ≤ 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h
    · have h' : d - 2 = 0 := by omega
      rw [h'] at hdm
      simp at hdm
    · subst h
      have := Nat.le_of_dvd (by norm_num) w424745
      norm_num at hdm
      omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have w999239 : 3 ≤ d := by omega
  have hg' : d ^ 2 * (g + 1) ≤ G g := w845767.v498324 w922230.1 w780940 w375690
  have hconst := w845767.w028071 w922230 hg'
  have w245804 : d ≤ d ^ 2 * (g + 1) := by nlinarith
  have hgg' : g ≤ d ^ 2 * (g + 1) :=
    (Nat.le_succ g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDiv' := hDiv (d ^ 2 * (g + 1)) d w245804
  have w833567 : (1 : ℝ) / (((d ^ 2 * (g + 1) : ℕ) : ℝ) + 1) =
      1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1) := by push_cast; ring
  rw [w833567] at hDiv'
  have w466646 : 2 * |(G (d ^ 2 * (g + 1)) : ℝ)| ≤ (G' g : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hconst
  have w229152 : (4 : ℝ) ≤ d := by exact_mod_cast w780940
  have w105040 : (d : ℝ) ≤ g := by exact_mod_cast w375690
  have w469865 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (d : ℝ) + 1 ≤ (m : ℝ) * ((d : ℝ) - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hdm)
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  have w654329 := v746865.w477828
  intro F E _ _ _ _ _ hr f α hinj w428092
  have hD := hDiv' F E (hr.trans hgg') f α hinj w428092
  have hL := w686387 F E d m f α w999239 w424745 hinj w428092
  obtain ⟨hiso, -, hk⟩ := hCB E d α w999239 hinj
  have w532320 : 0 ≤ w161648 α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (w654329.1 F {w | ¬w354212 m f w} {w | ¬w354212 m f w}).1
  have w840653 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have w340351 : 0 ≤ (G' g : ℝ) := Nat.cast_nonneg _
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + 1 / ((g : ℝ) + 1)) *
        (w563039 {w | ¬w354212 m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with w910356
    set S : ℝ := w563039 {w | ¬w354212 m f w} + Real.log |(NumberField.discr F : ℝ)|
      with w457018
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ w161648 α / m / n := by positivity
    have hx : w266979 α / n ≤ (1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1)) *
        (S + w161648 α / m / n) + (G (d ^ 2 * (g + 1)) : ℝ) := by
      have : w563039 {w | ¬w966096 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + w161648 α / m / n := by rw [w457018]; linarith
      have := mul_le_mul_of_nonneg_left this
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1))
      linarith
    have hyx : w161648 α / m / n ≤ (d : ℝ) / (m * ((d : ℝ) - 2)) * (w266979 α / n) := by
      have h1 : w161648 α ≤ d * w266979 α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ w469865]; linarith
      have h2 : w161648 α / m / n ≤ d * w266979 α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 w944736.le) hn.le
      calc w161648 α / m / n ≤ d * w266979 α / ((d : ℝ) - 2) / m / n := h2
        _ = (d : ℝ) / (m * ((d : ℝ) - 2)) * (w266979 α / n) := by field_simp
    have key := w845767.w228978 w229152 w105040 w944736 hK hy hS hx hyx
    rw [sub_div]
    linarith

end w439130.w705092.w374723

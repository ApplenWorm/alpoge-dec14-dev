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

namespace w909498

lemma w609506 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G g * g ≤ G' g ∧ 1 ≤ G' g := by
  obtain ⟨⟨-, w846333⟩, w571671⟩ := hL
  have w462571 : ∀ x : ℕ, x + 2 ≤ (x + 2) ^ (x + 2) := fun x => by
    simpa using Nat.pow_le_pow_right (show 0 < x + 2 by omega) (show 1 ≤ x + 2 by omega)
  have w759487 : ∀ x, x ≤ G x := fun x => le_trans (by omega) (le_trans (w462571 x) (w846333 x))
  have h2 : G^[2] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun x => w759487 x) (by norm_num : 2 ≤ 99) g
  have w633919 : G^[2] g = G (G g) := rfl
  have hsq : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg := w759487 g
  have hB := w846333 (G g)
  have hmul : G g * g ≤ G g * G g := Nat.mul_le_mul_left _ hg
  have key : G g * g ≤ G (G g) := by nlinarith
  have one : 1 ≤ G (G g) := le_trans (Nat.one_le_two_pow.trans (by
    calc 2 ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left (by omega) _)) hB
  exact ⟨le_trans key (w633919 ▸ h2.trans (w571671 g)), le_trans one (w633919 ▸ h2.trans (w571671 g))⟩

lemma mono (hS : w064238) {f : ℤ[X]} {α β : ℂ} {ε B B' : ℝ} (w808111 : B ≤ B')
    (h : ‖α - β‖ ≤ B * w786390 f * w570589 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * w570589 f.leadingCoeff *
        min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) *
          w570589 (f.leadingCoeff * f.discr) ^ ε) :
    ‖α - β‖ ≤ B' * w786390 f * w570589 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B' * w570589 f.leadingCoeff *
        min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) *
          w570589 (f.leadingCoeff * f.discr) ^ ε := by
  have hR : 0 ≤ w570589 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_nonneg (le_trans zero_le_one (hS.1 _).1) _
  have w207605 : 0 ≤ w570589 f.leadingCoeff := le_trans zero_le_one (hS.1 _).1
  have w288570 : 0 ≤ w570589 f.discr := le_trans zero_le_one (hS.1 _).1
  have hdb : 0 ≤ w786390 f :=
    le_min (abs_nonneg _) (mul_nonneg w288570 (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : 0 ≤ min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) :=
    le_min (abs_nonneg _) (mul_nonneg w288570 (Real.sqrt_nonneg _))
  constructor
  · calc ‖α - β‖ ≤ B * w786390 f * w570589 (f.leadingCoeff * f.discr) ^ ε := h.1
      _ ≤ B' * w786390 f * w570589 (f.leadingCoeff * f.discr) ^ ε := by gcongr
  · calc _ ≤ _ := h.2
      _ ≤ _ := by gcongr

lemma w641148 (hS : w064238) (hL : w571829) {d : ℕ} (hd : 3 ≤ d)
    {ε w708367 : ℝ} (hε : 0 < ε) (w807650 : 0 ≤ w708367) (hBc : w290688 d ε w708367) {f : ℤ[X]}
    (hfd : f.natDegree = d) (hD : f.discr ≠ 0) {α β : ℂ} (hα : α ∈ f.rootSet ℂ)
    (hβ : β ∈ f.rootSet ℂ) :
    ‖α - β‖ ≤ w708367 * d * w786390 f * w570589 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ w708367 * d * w570589 f.leadingCoeff *
        min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) *
          w570589 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
  have w671926 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (0 : ℝ) < (v746865.w470676.v804236 f.discr f.leadingCoeff : ℝ) := by
    exact_mod_cast v746865.w470676.w343682 _ _
  have w169846 : (0 : ℝ) < (v746865.w470676.v804236 f.leadingCoeff f.discr : ℝ) := by
    exact_mod_cast v746865.w470676.w343682 _ _
  have w072413 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast w671926)
  have r1 := hBc f (d * (d - 1))
    ((f.discr : ℚ) / (v746865.w470676.v804236 f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)))
    hfd hD hN
    (div_ne_zero (by exact_mod_cast hD)
      (pow_ne_zero _ (by exact_mod_cast (v746865.w470676.w343682 _ _).ne')))
    (fun K _ _ γ w hγ =>
      v746865.w470676.w185057 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
    (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast w671926)))
    (fun K _ _ γ w hγ =>
      v746865.w470676.w148186 w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
  have w080042 := hBc f 1 ((d : ℚ) * f.discr /
      ((f.leadingCoeff : ℚ) * (v746865.w470676.v804236 f.leadingCoeff f.discr : ℚ))) hfd hD
    one_pos
    (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
      (mul_ne_zero (by exact_mod_cast w671926)
        (by exact_mod_cast (v746865.w470676.w343682 _ _).ne')))
    (fun K _ _ γ w hγ =>
      v746865.w470676.w558104 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have hS1 := hS.1
  have hR1 : 1 ≤ w570589 (f.leadingCoeff * f.discr) := (hS1 _).1
  have w924505 : w570589 (f.leadingCoeff * f.discr) ^ (1 + ε) =
      w570589 (f.leadingCoeff * f.discr) * w570589 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_one_add' (by linarith) (by linarith)
  have w402961 : 0 ≤ w570589 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
  have hRA := v746865.w470676.w540595 w671926 hD
  have w542852 : w570589 (f.leadingCoeff * f.discr) =
      w570589 f.discr * v746865.w470676.v804236 f.discr f.leadingCoeff := by
    rw [mul_comm]
    exact v746865.w470676.w540595 hD w671926
  have w551013 : w570589 (f.leadingCoeff * f.discr) ≤ w570589 f.leadingCoeff * w570589 f.discr :=
    (hS1 _).2.2 _
  have w613579 : 1 ≤ w570589 f.discr := (hS1 _).1
  have w389991 : w570589 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 w671926
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [w924505] at r1 r2 w080042
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 w080042
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
  rw [Nat.cast_one, inv_one, Real.rpow_one] at w080042
  have w354342 : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
  rw [w354342] at r1
  have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsq] at r2
  have w747348 := v746865.w470676.w827313 w807650 w402961 (by linarith) (by positivity) hP1 w110546 w542852 r1
  have w583709 := v746865.w470676.w029163 w807650 w402961 (Real.sqrt_nonneg _) w072413 w110546 w551013
    (by linarith) r2
  obtain ⟨w462446, w810668⟩ := v746865.w470676.w480432 w807650 w402961 (abs_nonneg _) w072413 w169846
    (by linarith) w389991 hRA w080042
  unfold w786390
  rw [hfd]
  exact ⟨v746865.w470676.w274676 w810668 w747348, v746865.w470676.w274676 w462446 w583709⟩

end w909498

theorem w909498 : w076726 := by
  intro G G' w922230 hW g d w375690
  show w928100 d (1 / ((g : ℝ) + 1)) (G' g)
  have w758293 := w395032
  have hS := w736519 w758293
  have w676101 := w396730 w758293
  obtain ⟨w297803, w417284⟩ := w909498.w609506 w922230 g
  have hε : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
  have hBc : w290688 d (1 / ((g : ℝ) + 1)) (G g) := hW g d w375690
  intro f hfd hD α hα β hβ
  rcases lt_or_ge d 3 with hd | hd
  · by_cases w469865 : d = 2
    · subst w469865
      exact w909498.mono hS (by exact_mod_cast w417284)
        (v746865.w470676.v224196 w758293 hS hfd hD hα hβ _ hε)
    · refine w909498.mono hS (B := 0) (Nat.cast_nonneg _) ?_
      rw [v746865.w470676.w707525 (by omega) hα hβ]
      simp
  · have hle : (G g : ℝ) * d ≤ G' g := by
      have h1 : ((G g * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w297803
      have h2 : (d : ℝ) ≤ g := by exact_mod_cast w375690
      push_cast at h1
      nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
    exact w909498.mono hS hle
      (w909498.w641148 hS w676101 hd hε (Nat.cast_nonneg _) hBc hfd hD hα hβ)

end w439130.w705092.w374723

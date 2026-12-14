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

namespace w410700

lemma w643438 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 3 ^ G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, w846333⟩, w571671⟩ := hL
  have w547274 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) (b + 2)) (w846333 b)
  have w759487 : id ≤ G := fun b => le_trans (by simp) (w547274 b)
  have h3 : ∀ b, 3 ^ b ≤ G b := by
    intro b
    refine le_trans ?_ (w846333 b)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · norm_num
    · exact le_trans (Nat.pow_le_pow_left (by omega) b)
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hA : G (g + 1) ≤ G (G g) := hmono (by have := w547274 g; omega)
  have hB : G (G (G g)) ≤ G^[99] g := by
    have := Function.monotone_iterate_of_id_le w759487 (show 3 ≤ 99 by norm_num) g
    simpa [Function.iterate_succ_apply'] using this
  calc 3 ^ G (g + 1) ≤ 3 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) hA
    _ ≤ G (G (G g)) := h3 _
    _ ≤ G^[99] g := hB
    _ ≤ G' g := w571671 g

lemma w724811 (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h := Real.exp_one_lt_d9
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) n

lemma w196452 (m : ℤ) : 1 ≤ w570589 m :=
  Finset.one_le_prod₀ fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

end w410700

theorem w410700 : w447924 := by
  intro G G' hL hP g d w375690 f N q hd hD hN hq hw w617143 w922698 w020316 hz2
  have w157548 := hP (g + 1) d (by omega)
  set ε' : ℝ := 1 / (((g + 1 : ℕ) : ℝ) + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have w638862 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from
        RingHom.ext_int _ _, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hb := v746865.w682430.bound w395032 w477828 ε'
    (G (g + 1) : ℝ) hε0 f N q (fun w268104 α => w157548 ℚ E (by simp) w268104 α) hD hN hq (hw E) hs
    w617143 w020316 w922698 hz2
  refine hb.trans ?_
  have w062432 := w410700.w196452 (f.leadingCoeff * f.discr)
  have w354342 : Real.exp (G (g + 1) : ℝ) ≤ (G' g : ℝ) := by
    refine (w410700.w724811 _).trans ?_
    exact_mod_cast w410700.w643438 hL g
  have w462571 : w570589 (f.leadingCoeff * f.discr) ^ (1 + ε') ≤
      w570589 (f.leadingCoeff * f.discr) ^ (1 + 1 / ((g : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le w062432 (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact mul_le_mul w354342 w462571 (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)

end w439130.w705092.w374723

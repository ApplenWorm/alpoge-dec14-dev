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

namespace w454592

theorem w419725 {G : ℕ → ℕ} (hG : w439130.V.w618655.w767388 G) (g : ℕ) :
    Real.exp (G g) ≤ (G^[99] g : ℕ) := by
  have w759487 : id ≤ G := fun b => by
    have h : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    exact (show b ≤ b + 2 by omega).trans (h.le.trans (hG.2 b))
  have h1 : 1 ≤ G g := le_trans (Nat.succ_le_of_lt (by positivity)) (hG.2 g)
  have h3 : 3 ^ G g ≤ G (G g) := by
    calc 3 ^ G g ≤ (G g + 2) ^ G g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have w832365 : G (G g) ≤ G^[99] g := by
    have := Function.iterate_add_apply G 97 2 g
    rw [show 97 + 2 = 99 from rfl] at this
    rw [this]
    exact Function.id_le_iterate_of_id_le w759487 97 (G^[2] g)
  have he : Real.exp (G g) ≤ (3 : ℝ) ^ G g := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc Real.exp (G g) ≤ (3 : ℝ) ^ G g := he
    _ ≤ (G^[99] g : ℕ) := by exact_mod_cast h3.trans w832365

end w454592

theorem w454592 : w555090 := by
  intro G G' hL hP g d w375690 y hy hg a b
  have w903181 := w477828
  have w579870 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hg
    · exact h
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, w579870⟩, ⟨0, w579870⟩)⟩
  have hg1 : finrank ℚ ℚ ≤ g := by rw [Module.finrank_self]; omega
  set ε : ℝ := 1 / (g + 1) with w262948
  have hε : 0 < ε := by positivity
  set B : ℝ := (G g : ℝ)
  have hB := hP g d w375690
  set P : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) with w799076
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (hy.ne (Finset.mem_Ioi.1 hj).ne)
  have w062432 : 0 < w570589 P :=
    Finset.prod_pos fun p hp => by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have key := hB ℚ hg1 (fun i => (y i : ℚ)) (Int.cast_injective.comp hy)
  have hH : w266979 (fun i => (y i : ℚ)) =
      Real.log ((⨆ p : Fin d × Fin d, |y p.1 - y p.2| : ℤ) : ℝ) := by
    have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
    refine Eq.trans ?_ this
    unfold w266979
    congr 1
    ext p
    simp
  have hS : w563039 (w079489 fun i => (y i : ℚ)) ≤ Real.log (w570589 P) := by
    obtain ⟨hfin, hsum⟩ := w903181.2.2.2 P hP0
    rw [← hsum]
    refine (w903181.1 ℚ _ _).2 hfin ?_
    intro w hw
    obtain ⟨i, j, a', b', hij, hlt⟩ := hw
    obtain ⟨c, hc⟩ := v746865.w449704.w077081 y hij
    show w (P : ℚ) < 1
    have h1 : w ((y a' : ℚ) - y b') ≤ 1 := by
      have := v746865.w449704.w573633 w (y a' - y b')
      push_cast at this
      exact this
    rw [w799076, hc]
    push_cast
    rw [map_mul]
    calc w ((y i : ℚ) - y j) * w (c : ℚ) ≤ w ((y i : ℚ) - y j) * 1 :=
          mul_le_mul_of_nonneg_left (v746865.w449704.w573633 w c) (apply_nonneg w _)
      _ < 1 := by rw [mul_one]; exact hlt.trans_le h1
  rw [hH, NumberField.discr_rat] at key
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at key
  set M : ℤ := ⨆ p : Fin d × Fin d, |y p.1 - y p.2| with hM
  have hab : |y a - y b| ≤ M :=
    le_ciSup (f := fun p : Fin d × Fin d => |y p.1 - y p.2|) (Set.finite_range _).bddAbove (a, b)
  have hab' : |((y a : ℝ) - y b)| ≤ (M : ℝ) := by exact_mod_cast hab
  have hR : 0 ≤ Real.exp B * w570589 P ^ (1 + ε) := by positivity
  have w354342 : Real.exp B ≤ (G' g : ℝ) :=
    (w454592.w419725 hL.1 g).trans (by exact_mod_cast hL.2 g)
  calc |((y a : ℝ) - y b)| ≤ (M : ℝ) := hab'
    _ ≤ Real.exp B * w570589 P ^ (1 + ε) := by
      rcases le_or_gt (M : ℝ) 0 with h | h
      · exact h.trans hR
      · rw [← Real.exp_log h, Real.rpow_def_of_pos w062432, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ 1 + ε)
        nlinarith
    _ ≤ (G' g : ℝ) * w570589 P ^ (1 + ε) := by gcongr

end w439130.w705092.w374723

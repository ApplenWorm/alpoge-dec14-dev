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

lemma w443664 (d : ℕ) : ((d : ℝ) + 1) ^ (d + 1) ≤ w778835 d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : (d + 1) ^ (d + 1) ≤ 2 ^ (d + 2) ^ 3 :=
    calc (d + 1) ^ (d + 1) ≤ (2 ^ d) ^ (d + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (d + 2) ^ 3 := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc d * (d + 1) ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (d + 2) ^ 3 := by ring
  unfold w778835
  exact_mod_cast h2

theorem w513549 : w632055 := by
  intro d G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with w218842
  have w139292 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG w218842.symm
  have hpd : p.natDegree ≤ d := by
    have := w771658.w928707 p d
    rwa [w139292, ← w218842] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at w139292
    rw [← w139292, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := w771658.w291533 hp0 hpd
  have hfc : (w771658.w431459 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [w771658.w061450]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (w771658.w881988 p d t) hfc
  have w029106 : w771658.w431459 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have w512298 : Squarefree ((w771658.w431459 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [w771658.w555809]
    refine w771658.w617681 (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← w771658.w555809,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, w139292]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← w139292, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  have w262360 : 0 ≤ L := (abs_nonneg _).trans (hLp 0 (Nat.zero_le _))
  have hc : ((d : ℝ) + 1) ^ (d + 1) * L ≤ w778835 d * L :=
    mul_le_mul_of_nonneg_right (w443664 d) w262360
  refine ⟨w771658.w431459 p d t, t, htd, w029106, hfd,
    w771658.w147341 w512298, le_trans ?_ hc, ?_⟩
  · unfold size
    rcases (w771658.w431459 p d (t : ℤ)).support.eq_empty_or_nonempty with he | w713276
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L := mul_nonneg (by positivity) w262360
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ w713276
        (fun i => ((w771658.w431459 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact w771658.w646067 p d t htd L hLp k
  · intro x y
    rw [w771658.w495129, w771658.w524977 hpd, w139292]

end w439130.w705092.w374723

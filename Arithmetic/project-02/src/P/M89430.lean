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

namespace w639724

theorem mono {d m : ℕ} {ε B B' : ℝ} (h : w960420 d m ε B) (w808111 : B ≤ B') :
    w960420 d m ε B' := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  refine (h G L hG hsq hL x z y H hxz hy hV hH).trans ?_
  have w262360 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have w152520 : 0 ≤ H := by rw [hH]; exact le_max_of_le_left (abs_nonneg _)
  have ha : 0 ≤ L ^ (2 * d - 3 + 1 / m : ℝ) := Real.rpow_nonneg w262360 _
  have hb : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg w152520 w262360) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w808111 ha) hb

theorem w726069 {d m : ℕ} {ε B : ℝ} (hd : 3 ≤ d) (hm : 0 < m) (hB : w571842 d ε B) :
    w960420 d m ε (max B 0 * ((d : ℝ) + 1) ^ (1 / m : ℝ)) := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  have w736210 : G ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨s0, hs0⟩ := MvPolynomial.ne_zero_iff.mp w736210
  have w831488 : 1 ≤ L := by
    have h := hL s0
    have h' : (1 : ℝ) ≤ |(G.coeff s0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hs0
    linarith
  have w262360 : 0 ≤ L := by linarith
  have w445726 : 0 < L := by linarith
  have w119855 : 1 ≤ H := by
    rw [hH]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        rintro rfl
        subst hx
        exact not_isUnit_zero (isCoprime_zero_left.mp hxz)
      exact le_max_of_le_right (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz)
    · exact le_max_of_le_left (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx)
  have w152520 : 0 ≤ H := by linarith
  have w740734 : 0 < H := by linarith
  have hV0 : MvPolynomial.eval ![x, z] G ≠ 0 := by rw [← hV]; exact pow_ne_zero m hy
  have w931899 := hB G L hG hsq hL x z H hxz hV0 hH
  have w062432 : w570589 (MvPolynomial.eval ![x, z] G) ≤ |(y : ℝ)| := by
    rw [← hV]; exact w897473.w620926.w310030 hy hm
  have w486708 : 0 ≤ w570589 (MvPolynomial.eval ![x, z] G) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have w895458 : |(y : ℝ)| ^ m ≤ (d + 1) * L * H ^ d := by
    have h := w897473.w620926.w376017 hG hL x z
    rw [← hH, ← hV, Int.cast_pow, abs_pow] at h
    exact h
  have w275887 : |(y : ℝ)| ≤ (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) := by
    have hm0 : m ≠ 0 := hm.ne'
    calc |(y : ℝ)| = (|(y : ℝ)| ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hm0).symm
      _ ≤ (((d : ℝ) + 1) * L * H ^ d) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) w895458 (by positivity)
      _ = _ := by rw [one_div]
  have hK : (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) =
      ((d : ℝ) + 1) ^ (1 / m : ℝ) * L ^ (1 / m : ℝ) * H ^ ((d : ℝ) / m) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) w262360) (pow_nonneg w152520 _),
      Real.mul_rpow (by positivity) w262360, ← Real.rpow_natCast H d, ← Real.rpow_mul w152520,
      mul_one_div]
  have hP : 0 ≤ L ^ (2 * d - 3) * (H * L) ^ ε :=
    mul_nonneg (pow_nonneg w262360 _) (Real.rpow_nonneg (mul_nonneg w152520 w262360) _)
  have h1 : B * w570589 (MvPolynomial.eval ![x, z] G) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) :=
    mul_le_mul (le_max_left _ _) (w062432.trans w275887) w486708 (le_max_right _ _)
  have w137697 : H ^ (d - 2) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by
    calc H ^ (d - 2) ≤ B * w570589 (MvPolynomial.eval ![x, z] G) * L ^ (2 * d - 3) * (H * L) ^ ε :=
          w931899
      _ = B * w570589 (MvPolynomial.eval ![x, z] G) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP
  have w627908 : H ^ (d - 2) = H ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  have w364312 : L ^ (2 * d - 3) = L ^ (2 * (d : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ 2 * d)]
    push_cast
    ring_nf
  rw [w627908, w364312, hK] at w137697
  rw [Real.rpow_sub w740734, Real.rpow_add w445726, div_le_iff₀ (Real.rpow_pos_of_pos w740734 _)]
  refine w137697.trans (le_of_eq ?_)
  ring

theorem w016201 {G : ℕ → ℕ} (hG : w439130.V.w618655.w767388 G) : ∀ n b, b ≤ G^[n] b := by
  have hlt : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  intro n
  induction n with
  | zero => intro b; exact le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply]
    exact (hlt b).trans (ih (G b))

theorem w475500 {G : ℕ → ℕ} (hG : w439130.V.w618655.w767388 G) (g : ℕ) :
    G g * (g + 1) ≤ G^[99] g := by
  have hg : g + 1 ≤ G g := (Nat.succ_le_succ (Nat.le_succ g)).trans
    ((Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g))
  have h2 : G g * G g ≤ G (G g) := by
    calc G g * G g = G g ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have w832365 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  calc G g * (g + 1) ≤ G g * G g := Nat.mul_le_mul_left _ hg
    _ ≤ G (G g) := h2
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := w016201 hG 97 _
    _ = G^[99] g := w832365.symm

end w639724

theorem w639724 : w798426 := by
  intro G G' w922230 hW g d w375690 hd m hm
  have key := w639724.w726069 hd hm (hW g d w375690 hd)
  refine w639724.mono key ?_
  have w736210 : (0 : ℝ) ≤ (G g : ℝ) := Nat.cast_nonneg _
  have w110546 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have w354342 : (1 / m : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_one (by linarith)]
    exact this
  have w462571 : ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ (d : ℝ) + 1 := by
    calc ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ ((d : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w110546 w354342
      _ = (d : ℝ) + 1 := Real.rpow_one _
  have w083233 : G g * (d + 1) ≤ G' g :=
    (Nat.mul_le_mul_left _ (by omega)).trans
      ((w639724.w475500 w922230.1 g).trans (w922230.2 g))
  have w688553 : (G g : ℝ) * ((d : ℝ) + 1) ≤ (G' g : ℝ) := by exact_mod_cast w083233
  rw [max_eq_left w736210]
  exact (mul_le_mul_of_nonneg_left w462571 w736210).trans w688553

end w439130.w705092.w374723

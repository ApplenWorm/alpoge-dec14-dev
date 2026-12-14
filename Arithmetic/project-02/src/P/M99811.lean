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

theorem w869192 (G : ℕ → ℕ) (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem w009906 (G : ℕ → ℕ) (hG : w767388 G) (b : ℕ) : 2 ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

theorem w573385 (G : ℕ → ℕ) (hG : w767388 G) (b : ℕ) : b * b ≤ G b := by
  have h1 : b * b ≤ (b + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact (h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

theorem w101664 (G : ℕ → ℕ) (hG : w767388 G) (g d : ℕ) (w375690 : d ≤ g) (hd : 3 ≤ d) :
    2 * d * (g + 1) ≤ G g ∧ (d + 2) ^ 3 * (6 * d) ≤ G g := by
  have h5 : (g + 2) ^ 5 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ g + 2)).trans (hG.2 g)
  constructor
  · calc 2 * d * (g + 1) ≤ (g + 2) * (g + 2) * (g + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h5
  · calc (d + 2) ^ 3 * (6 * d) ≤ (g + 2) ^ 3 * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by nlinarith)
      _ = (g + 2) ^ 5 := by ring
      _ ≤ G g := h5

theorem w575194 (G G' : ℕ → ℕ) (hl : Lift G G') (g d : ℕ) (w375690 : d ≤ g)
    (hd : 3 ≤ d) : (G (G g) : ℝ) * w778835 d ^ (6 * d) ≤ G' g := by
  obtain ⟨hG, w571671⟩ := hl
  have hE := (w101664 G hG g d w375690 hd).2
  have w570746 : w778835 d ^ (6 * d) = ((2 ^ ((d + 2) ^ 3 * (6 * d)) : ℕ) : ℝ) := by
    unfold w778835; push_cast; rw [← pow_mul]
  rw [w570746]
  have hA : 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G g) :=
    (Nat.pow_le_pow_right (by norm_num) hE).trans (w009906 G hG _)
  have h3 : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G (G g)) :=
    (Nat.mul_le_mul_left _ hA).trans (w573385 G hG _)
  have hmono : Monotone (fun n => G^[n] g) := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact w869192 G hG _
  have w832365 : G^[3] g ≤ G^[99] g := hmono (by norm_num)
  have hfin : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G' g := h3.trans (w832365.trans (w571671 g))
  exact_mod_cast hfin

theorem w646803 {d : ℕ} {ε B B' : ℝ} (h : w571842 d ε B) (hB : B ≤ B') :
    w571842 d ε B' := by
  intro G L hG hsq hL x y H hxy hV0 hH
  have h1 := h G L hG hsq hL x y H hxy hV0 hH
  have w262360 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have w152520 : 0 ≤ H := by rw [hH]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ w570589 (MvPolynomial.eval ![x, y] G) := by
    linarith [w504544 (MvPolynomial.eval ![x, y] G)]
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg w152520 w262360) _
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg w262360 _)
  exact mul_le_mul_of_nonneg_right hB hr

set_option maxHeartbeats 800000 in
theorem w958223 (hsize : w771819) (w273139 : w632055) {d : ℕ} (hd : 3 ≤ d)
    {ε e w809348 : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hde : 2 * d * e ≤ ε) (w646960 : 0 ≤ w809348)
    (w715134 : w385284 d e w809348) : w571842 d ε (w809348 * w778835 d ^ (6 * d)) := by
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with w885043
  obtain ⟨f, t, ht, w029106, hfd, hD0, w596599, hfG⟩ := w273139 d G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have w118556 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := w715134 f hfd hD0 x (y - t * x) V hcop w118556 hV0
  obtain ⟨w826361, -, -, w245832⟩ := hsize d f w029106 hfd
  have hS1 : 1 ≤ size f := w003818 f w029106
  set c := w778835 d with hc
  clear_value c
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with w119855
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have w500833 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have w725108 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have w606755 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have w157985 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have w110325 : 0 ≤ H1 := (abs_nonneg _).trans w725108
  have w300801 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [w500833]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have w296389 : H1 ≤ ((d : ℝ) + 1) * H := by
    have w152520 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [w500833]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have w813697 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at w157985 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have w736210 : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [w885043])
  have w831488 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp w736210
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have w862524 : S ≤ c * L := w596599
  have hS0 : 0 ≤ S := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; unfold w778835; exact one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by linarith
  have w351207 : min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √c * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(c * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt w826361
        _ = √c * S ^ (d - 1) := by
          rw [Real.sqrt_mul hc0]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √c * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √c * (c * L) ^ (2 * d - 3) := by gcongr
      _ = √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  set K : ℝ := c ^ 2 * c ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : w570589 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have w415589 : w570589 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := w378452 V D
      have h2 := w033069 V hV0
      have h3 := w033069 D hD0
      have h4 := w504544 D
      calc w570589 (V * D) ≤ w570589 V * w570589 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have w595976 : |(V : ℝ)| ≤ c * S * H1 ^ d := by
      have := w245832 x (y - t * x)
      rw [← w118556] at this
      simpa [w119855] using this
    have hbound : w570589 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have w262360 : 0 ≤ L := by linarith
      calc w570589 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := w415589
        _ ≤ (c * S * H1 ^ d) * (c * S ^ (2 * d - 2)) := by
          apply mul_le_mul w595976 w826361 (abs_nonneg _); positivity
        _ = c ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ c ^ 2 * (c * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ w570589 (V * D) := by linarith [w504544 (V * D)]
    have hHL : 1 ≤ H * L := by nlinarith
    have w593678 : 0 ≤ H * L := by linarith
    calc w570589 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0
      _ = K ^ e * (H * L) ^ ((2 * d : ℕ) * e) := by
        rw [Real.mul_rpow hK0 (pow_nonneg w593678 _), ← Real.rpow_natCast, ← Real.rpow_mul w593678]
      _ ≤ K ^ e * (H * L) ^ ε := by
        gcongr
        push_cast
        linarith
  have w875415 : 0 ≤ w570589 V := by linarith [w504544 V]
  have hm0 : 0 ≤ min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (w570589 D) √|(D : ℝ)| :=
      le_min (by linarith [w504544 D]) (Real.sqrt_nonneg _)
    positivity
  have w261063 : 0 ≤ w570589 (V * D) ^ e :=
    Real.rpow_nonneg (by linarith [w504544 (V * D)]) _
  have hT' : H1 ^ (d - 2) ≤ w809348 * w570589 V * (min (w570589 D) √|(D : ℝ)| * S ^ (d - 2)) *
      w570589 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ w809348 * w570589 V * min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) * w570589 (V * D) ^ e := hT
      _ = w809348 * w570589 V * (min (w570589 D) √|(D : ℝ)| * S ^ (d - 2)) * w570589 (V * D) ^ e := by ring
  have w152520 : 0 ≤ H := by linarith
  have hdc : (d : ℝ) + 1 ≤ c := by
    have h1 : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + 1) ≤ 2 ^ ((d + 2) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _))
    have h3 : d + 1 ≤ 2 ^ ((d + 2) ^ 3) := by omega
    rw [hc]; unfold w778835; exact_mod_cast h3
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hc1))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have w430520 : K ^ e ≤ K := by
    calc K ^ e ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
      _ = K := Real.rpow_one K
  have hKc : K ≤ c ^ 2 * c ^ (2 * d - 1) * c ^ d := by rw [hK]; gcongr
  have w609872 : √c ≤ c := by
    calc √c ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hc0 hc1)
      _ = c := Real.sqrt_sq hc0
  have hconst : ((d : ℝ) + 1) ^ (d - 2) * w809348 * (√c * c ^ (2 * d - 3)) * K ^ e ≤
      w809348 * c ^ (6 * d) := by
    calc ((d : ℝ) + 1) ^ (d - 2) * w809348 * (√c * c ^ (2 * d - 3)) * K ^ e
        ≤ c ^ (d - 2) * w809348 * (c * c ^ (2 * d - 3)) * (c ^ 2 * c ^ (2 * d - 1) * c ^ d) := by
          gcongr
          exact w430520.trans hKc
      _ = w809348 * c ^ (6 * d - 3) := by
          rw [show 6 * d - 3 = (d - 2) + 1 + (2 * d - 3) + 2 + (2 * d - 1) + d by omega]
          simp only [pow_add, pow_one]
          ring
      _ ≤ w809348 * c ^ (6 * d) := by
          gcongr
          omega
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have w579623 : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ w152520 w300801 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (w809348 * w570589 V * (√c * c ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = (((d : ℝ) + 1) ^ (d - 2) * w809348 * (√c * c ^ (2 * d - 3)) * K ^ e) * w570589 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring
    _ ≤ w809348 * c ^ (6 * d) * w570589 V * L ^ (2 * d - 3) * (H * L) ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_right hconst w875415

theorem w163355 : w467741 := by
  intro hsize w273139 G G' hlift hP g d w375690 hd
  have hB := w575194 G G' hlift g d w375690 hd
  have w839725 : 2 * d * (g + 1) ≤ G g := (w101664 G hlift.1 g d w375690 hd).1
  have w382075 : d ≤ G g := by nlinarith
  have hT := hP (G g) d w382075 hd
  have he1 : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  have hde : 2 * (d : ℝ) * (1 / ((G g : ℕ) + 1 : ℝ)) ≤ 1 / ((g : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * d * (g + 1) : ℝ) ≤ G g := by exact_mod_cast w839725
    nlinarith
  exact w646803
    (w958223 hsize w273139 hd (by positivity) he1 hde (by positivity) hT) hB

end w439130.w705092.w374723

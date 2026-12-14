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

namespace w971131

theorem w132824 (G G' : ℕ → ℕ) (hL : Lift G G') {g d : ℕ} (w375690 : d ≤ g)
    (hd : 3 ≤ d) :
    w778835 d * w778835 d ^ (d - 2) * (G g : ℝ) ≤ G' g := by
  obtain ⟨⟨hmono, w846333⟩, hlift⟩ := hL
  have hinf : ∀ b, b ≤ G b := fun b =>
    le_trans (le_trans (by omega : b ≤ b + 2) (Nat.le_self_pow (by omega) (b + 2))) (w846333 b)
  have h2 : G (G g) ≤ G' g := by
    have hm := hmono.monotone_iterate_of_le_map (hinf g)
    have w359536 : G^[2] g ≤ G^[99] g := hm (by norm_num)
    exact le_trans w359536 (hlift g)
  set a := G g with w692773
  have ha : (g + 2) ^ (g + 2) ≤ a := w846333 g
  have w354342 : (d + 2) ^ 3 * (d - 1) ≤ a + 1 :=
    calc (d + 2) ^ 3 * (d - 1) ≤ (d + 2) ^ 3 * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a + 1 := le_trans ha (Nat.le_succ a)
  have w083233 : 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ G' g :=
    calc 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ 2 ^ (a + 1) * (a + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) w354342) (by omega)
      _ ≤ (a + 2) ^ (a + 1) * (a + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 2) ^ (a + 2) := by ring
      _ ≤ G a := w846333 a
      _ ≤ G' g := h2
  have w688553 : w778835 d * w778835 d ^ (d - 2) = (2 : ℝ) ^ ((d + 2) ^ 3 * (d - 1)) := by
    unfold w778835
    rw [← pow_succ', ← pow_mul, show d - 2 + 1 = d - 1 by omega]
  rw [w688553]
  exact_mod_cast w083233

end w971131

open w971131 in
theorem w971131 : w534528 := by
  intro hsize w461813 G G' hL hw g d w375690 hd f hf hD x y V hxy hV hV0
  have hw' := hw g d w375690
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := w439130.w705092.v746865.w699824.w574149 f d hf
  obtain ⟨w115677, p, β, hg, hgl, w003901, hβ, w794384⟩ :=
    w439130.w705092.v746865.w387556 w439130.w705092.v746865.w395032
      f d x y V α hf hα hxy hV hV0
  have w713276 : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [w115677, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := w461813 d (by omega) α x y w713276
  obtain ⟨-, hdisc⟩ := w439130.w705092.v746865.w395032 ℤ ℂ f d α w029106 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with w799076
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, w799076]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨-, -, hM, -⟩ := hsize d f w029106 hf
  have hM' := hM α hα
  have w526322 : p.discr ≠ 0 := w003901 ▸ hD
  have hdiam := (hw' p hg w526322 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, w003901] at hdiam
  rw [← w794384 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm w115677
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with w039754
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have w159613 : min |(f.discr : ℝ)| (w570589 f.discr * s) = s * min (w570589 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← w039754, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (w570589 _) s]
  rw [w159613] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set w271790 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set w809348 := ‖β a - β b‖
  set ε : ℝ := 1 / ((g : ℝ) + 1) with w262948
  set w858269 : ℝ := w778835 d * w778835 d ^ (d - 2) * (G g : ℝ) with hB0
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ w271790 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have w570746 : 0 ≤ w778835 d := by unfold w778835; positivity
  have w110546 : d - 1 = (d - 2) + 1 := by omega
  have w653547 : 0 ≤ w705092.size f := Nat.cast_nonneg _
  have key : s * H ^ (d - 2) ≤ s * (w858269 * w570589 V * min (w570589 f.discr) s *
      w705092.size f ^ (d - 2) * w570589 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (w778835 d * w271790 ^ (d - 2) * Lp * w809348) := by gcongr
      _ = w778835 d * (A * w271790) ^ (d - 2) * ((A * Lp) * w809348) := by rw [w110546]; ring
      _ ≤ w778835 d * (w778835 d * w705092.size f) ^ (d - 2) * (|(V : ℝ)| * w809348) := by
          rw [← hVn]; gcongr
      _ ≤ w778835 d * (w778835 d * w705092.size f) ^ (d - 2) *
          ((G g : ℝ) * w570589 V * (s * min (w570589 f.discr) s) * w570589 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by rw [hB0]; ring
  have hfin := le_of_mul_le_mul_left key hs0
  have w062432 : ∀ m : ℤ, 0 ≤ w570589 m := fun m => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  have hR : 0 ≤ w570589 V * min (w570589 f.discr) s * w705092.size f ^ (d - 2) *
      w570589 (V * f.discr) ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (w062432 V) (le_min (w062432 _) hs0.le))
      (pow_nonneg w653547 _)) (Real.rpow_nonneg (w062432 _) _)
  calc H ^ (d - 2) ≤ w858269 * (w570589 V * min (w570589 f.discr) s * w705092.size f ^ (d - 2) *
        w570589 (V * f.discr) ^ ε) := hfin.trans_eq (by ring)
    _ ≤ (G' g : ℝ) * (w570589 V * min (w570589 f.discr) s * w705092.size f ^ (d - 2) *
        w570589 (V * f.discr) ^ ε) := mul_le_mul_of_nonneg_right (w132824 G G' hL w375690 hd) hR
    _ = _ := by ring

end w439130.w705092.w374723

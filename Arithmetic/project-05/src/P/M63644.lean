import P.M37230

noncomputable section
namespace w439130.w000119
open NumberField Module w439130.v896959 w439130.F
open w357961.w560388.w574028 (ex)

namespace w734298

variable {F : Type} [Field F] [NumberField F]

theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

theorem w363723 (d q r : ℕ) : 3 * d + 2 * q + 2 ≤ w316249 d q r := by
  unfold w316249
  have h1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : d + q + 2 ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by nlinarith
  have h4 : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 = 100 * ((q + 1) ^ 3 * (d + q + 2) ^ 2) := by ring
  omega

theorem w240202 (d q r : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (d : ℝ) * L + Real.log (2 * ((d : ℝ) + q + 1)) < w316249 d q r * (L + B) ∧
      L ≤ w316249 d q r * (L + B) := by
  have hn : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hc : (3 * d + 2 * q + 2 : ℝ) ≤ w316249 d q r := by exact_mod_cast w363723 d q r
  have w916902 : (3 * d + 2 * q + 2 : ℝ) * L ≤ w316249 d q r * L :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have w536415 : (w316249 d q r : ℝ) * L ≤ w316249 d q r * (L + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hL' : 0 ≤ ((d : ℝ) + q + 1) * (L - 1) := mul_nonneg (by positivity) (by linarith)
  constructor <;> nlinarith

theorem w455898 (x : 𝓞 F) (hx : x ≠ 0) :
    w370835 x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  unfold w370835
  rw [e, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx').ne')]
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]

theorem w587662 (x : 𝓞 F) : w370835 x ≤ w439130.v023688 (Algebra.norm ℤ x) := by
  unfold w370835 w439130.v023688
  rcases eq_or_ne (Algebra.norm ℤ x) 0 with h | h
  · simp [h]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem w972696 (x : 𝓞 F) (k : ℕ) : w370835 (x ^ k) = k * w370835 x := by
  unfold w370835
  rw [map_pow, Int.cast_pow, abs_pow, Real.log_pow]

variable {q r : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : w826054 F r}

theorem w156194 (hR : R.w767388 q G a b B) : R.w464261 ≠ 0 := by
  have w728137 : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro hp
    have hs := hR.split
    rw [hp, zero_mul] at hs
    exact mul_ne_zero (by exact_mod_cast hR.w257744.2.1) hR.w582849 hs
  intro h0
  unfold w826054.w464261 at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  have hex : ex r j - 1 ≠ 0 := by
    intro he
    rw [he, pow_zero] at hj
    exact one_ne_zero hj
  have w998640 : R.part j = 0 := pow_eq_zero_iff hex |>.mp hj
  exact w728137 (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w998640, zero_pow (by omega)]))

theorem w050848 (hR : R.w767388 q G a b B) (hnum : R.num ≠ 0) :
    finrank ℚ F * (w351061.ht ((a : F) / b) - finrank ℚ F * w627752 F - Real.log (2 * (finrank ℚ F + q + 1))) ≤
      w370835 R.num := by
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hs := Finset.sum_le_sum fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hR.w390754 w) (Nat.cast_nonneg (α := ℝ) w.mult)
  rw [← Finset.sum_mul, w098827] at hs
  rw [w455898 _ hnum]
  exact hs

end w734298

open w734298 in
theorem w964379 : w734298 := by
  intro hc F _ _ q r K' G B a b R _ _ hB hR hh
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlt, w270582⟩ := w240202 (finrank ℚ F) q r (w627752 F) B (w421693 F) hB
  have hnum : R.num ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hw := hR.w390754 w
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  have w169087 := w156194 hR
  have hX := w050848 hR hnum
  have w728137 : w370835 (R.num ^ K' * R.w464261) = K' * w370835 R.num + w370835 R.w464261 := by
    rw [(hc F _ _).2.2.2.2.2.2.1 (pow_ne_zero _ hnum) w169087, w972696]
  have w159769 := w587662 (R.num ^ K' * R.w464261)
  have hg := hR.w935371
  have w062432 := hR.radical
  have hgcd := hR.w720017
  set o : ℝ := (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B)
  set h := w351061.ht ((a : F) / b)
  have w911548 : (finrank ℚ F : ℝ) * (h - o) ≤ w370835 R.num := by nlinarith
  have w012985 : (K' : ℝ) * ((finrank ℚ F : ℝ) * (h - o)) ≤ K' * w370835 R.num :=
    mul_le_mul_of_nonneg_left w911548 (Nat.cast_nonneg _)
  have w227239 : (finrank ℚ F : ℝ) * w627752 F ≤ finrank ℚ F * o := mul_le_mul_of_nonneg_left w270582 hd.le
  have e : (finrank ℚ F : ℝ) * ((1 - 2 / (r : ℝ)) * (w370835 (R.v080867 G) / finrank ℚ F)) =
      (1 - 2 / (r : ℝ)) * w370835 (R.v080867 G) := by
    field_simp
  nlinarith

end w439130.w000119

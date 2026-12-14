import P.M71893
import P.M87694
import P.M18750
import P.M72767
import P.M26233
import P.M77537
import P.M31345
import P.M37530
import P.M28107
import P.M32013

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v033979
open NumberField Module MvPolynomial w000119 w000119.v692232

private lemma w129105 (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

private lemma w306563 {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [w129105, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem w229356 {e₀ n B : ℕ} (w365541 : w074723 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    w172014 (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast w055743
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (w539082 e₀ F).2.2.2.2 B
  have hN := w293640 ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : w351061.ht ((a : F) / b) < v538031 e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using w316315 F
  have w000881 : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, w055743, sub_eq_zero, hab]
  have key := w365541 F _ 0 hhom hsq le_rfl w306563 a b w055743 w000881 (by simpa using hlt)
  have w062432 := w571976 a b ha0 w055743 hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have w137697 : w351061.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * w351061.w647290 ((a : F) / b) := calc
    w351061.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        w351061.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans w062432) (by positivity)
  linarith

private lemma w992759 (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem w991492 (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    v538031 e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with w760176
  set L : ℝ := Real.log |(discr F : ℝ)| with w298899
  have w110546 : (1 : ℝ) ≤ d := by
    rw [w760176]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have w718289 : d ≤ 2 * (1 + L) := w989390 F
  have w462571 := w992759 e₀ w110546
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold v538031 w836812
  rw [← w760176, ← w298899]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg w110546])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

theorem w544226 {n : ℕ} (hn : 0 < n) : 1 ≤ w397788 n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.w969710.v533259; omega) 2)

variable (slope : w175935)
include slope

theorem w979751 {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    w213642 (fun F _ _ ι κ _ _ => w509073 F ι κ) (w397788 n) n a (w589510 n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  w486392 (w544226 hn) w913053 hn hna
    (w401520 (w544226 hn) w021529 hn h₃
      (w949381.w391179.Over.w505443 hn (sq h₃) (w316807 slope (sq (sq h₃)))))

theorem w114651 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    w074723 q (1 / (t + 1)) (w397788 (w987364 q t)) (w035846 q t) :=
  w024765 (w544226 (Nat.succ_pos _)) (w042895.v999155.w170381 w913053 w021529)
    _ _ _ _ q t hq (w568179 q)
    (w979751 slope (Nat.succ_pos _) (le_max_right _ _))

theorem w566086 (t : ℕ) : w172014 (1 / (t + 1)) (w989263 t) (w323962 t) :=
  w229356 (w114651 slope le_rfl (t + 1))

theorem w860421 : w213915 w752950 := fun t _ F _ _ _ x h0 h1 =>
  (w566086 slope t F x h0 h1).trans (add_le_add le_rfl (w991492 _ _ F))

end w439130.w906888.v033979

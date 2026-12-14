import P.M71893
import P.M91207
import P.M84219
import P.M42151
import P.M77753
import P.M71358
import P.M74499

section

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
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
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
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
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
    w074723 q (1 / (t + 1)) (w397788 (w987364 q t)) (w653877 q t) :=
  w024765 (w544226 (Nat.succ_pos _))
      (w042895.v999155.w170381 w913053 w021529)
    _ _ _ _ q t hq (w568179 q)
    (w979751 slope (Nat.succ_pos _) (le_max_right _ _))

theorem w566086 (t : ℕ) : w172014 (1 / (t + 1)) (w989263 t) (w323962 t) :=
  w229356 (w114651 slope le_rfl (t + 1))

theorem w860421 : w213915 w752950 :=
  fun t _ F _ _ _ x h0 h1 =>
  (w566086 slope t F x h0 h1).trans (add_le_add le_rfl (w991492 _ _ F))

end w439130.w906888.v033979

end

end

namespace w439130.w906888.v033979
open E E.w980052 v896959 w000119 w000119.v692232 NumberField
open w351061 (w719260)

open v599322 (w650241 w790401)
open v298554 (w180281)

theorem w740079 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : w397788 n ≤ 2 ^ (3 * x + 56) :=
  calc w397788 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((w873140.w819447 h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem w939578 {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : w098372 0 (2 * x + 100) 0 k) : w098372 0 (36 * x + 460) 0 (w589510 n a k) := by
  have c := @w049637 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold w589510 w096240 v298554.w935577 w009727 w223586 w700570
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : w098372 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : w098372 0 (9 * x + 145) 0 (w564828.w783123 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    w650241 (w180281
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize w564828.w783123 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @w049637 0 (9 * x + 145) (by omega)
  have h2 : w098372 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := v599322.w878061 (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (w650241 (w180281 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).w340776
  have m := ((w650241 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((w650241 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := w650241 (w180281 Q (w740079 h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @w049637 0 (36 * x + 420) (by omega) 1
  have A := w650241 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := w650241 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact w650241 ((A'.mul (((A.mul (((M.add u).mul (w650241 T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)

theorem w680597 {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    w989263 t ≤ 2 ^ (3 * l + 83) ∧ w098372 0 (36 * l + 784) 10 (w323962 t) := by
  have w410163 : w697493 3 = 61 := rfl
  have el : w246861 61 3 (t + 1) = l := by rw [w246861, ← hl]; ring
  have hr₂ : 2 * w265872 3 (t + 1) ≤ l := by rw [w265872]; omega
  have hy : 20 ≤ l := by omega
  rw [w989263, w323962, w653877, w244532, w987364, w042895.w694969, w042895.w242830,
      w042895.w131092, w160667, w410163, el]
  clear hl el
  generalize w265872 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @w049637 0 l hy
  have n₁ := @w049637 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, w098372 0 l c x → c ≤ 60 → w098372 0 (2 * l + 60) 0 x :=
      fun h hc => w650241 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : w098372 0 l 0 l := w397003 Nat.lt_two_pow_self.le
  have R : w098372 0 l 0 r := L.v558824 hr
  have m0 : 2 * w671148 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [w671148, w030278, pow_succ]
    omega
  have M : w098372 0 l 11 (w671148 3 l + 1) := (w397003 (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * w671148 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : w098372 0 (2 * l + 60) 0 (w195883 3 l) := w650241 (w180281
    ((((n₀ 2).mul (T.mul (L.add (n₀ (w606390 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : w098372 0 l 13 (w182598 3 (w671148 3 l)) := (n₀ (4 * 3)).mul M
  have A : w098372 0 l 20 (w701306 3 61 l (w671148 3 l)) :=
      (P.mul (T.mul (L.v558824 (Nat.sub_le _ _)))).mono (by decide)
  have C : w098372 0 l 22 (w839360 61 l (w671148 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : w098372 0 (2 * l + 60) 20 (w336478 1 3 r 61 l (w671148 3 l) (w195883 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : w671148 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (w671148 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, w098372 0 l c x → c ≤ 60 → w098372 0 (36 * l + 784) 0 x :=
      fun h hc => w650241 h (by omega)
  have B := w650241 (w939578 (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (w650241 Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(w740079 (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem w489944 (t : ℕ) : w989263 t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (w680597 rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem w803778 (t : ℕ) : w323962 t ≤ w719260 2 (2 ^ 16 * (t + 2)) :=
  le_trans (w680597 rfl).2 (w834081 2 (by omega))

theorem w918380 (t : ℕ) : w752950 t ≤ w719260 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := w680597 (t := t) rfl
  have E' : w098372 0 (36 * (1488 * (t + 2)) + 784) 0 (w989263 t).factorial := w650241
    ((w180281 (w790401 E le_rfl) E).v558824 (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((w049637 (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (w834081 2 (by omega))

theorem w205976 (slope : w175935) (t : ℕ) :
    w172014 (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (w719260 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (w566086 slope t F x h0 h1).trans (add_le_add le_rfl
    (((w539082 _ F).2.1 _ _ (w803778 t)).trans ?_))
  exact (w539082 _ F).2.2.2.1 _ _ (w489944 t)

theorem w006151 (slope : w175935) :
    w213915 fun t => w719260 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (w860421 slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (w918380 t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end w439130.w906888.v033979

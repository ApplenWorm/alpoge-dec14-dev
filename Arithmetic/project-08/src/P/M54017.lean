import P.M49103

open scoped BigOperators
noncomputable section
namespace w439130.w949381.w576900

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem w961454 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem w588314 {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem w771571 {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem w898614 : 0 < w443216 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold w443216; positivity

theorem v455516 : 0 < w164545 k / (k : ℝ) ^ 2 ∧ w164545 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold w164545
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem w437994 (j : ℕ) : 0 < w591178 k s (j + 1) := by
  have := w898614 hk
  have := (v455516 hk).1
  rw [w591178, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem w421446 {j : ℕ} (hj : j < s) : 12 * w591178 k s j ≤ w591178 k s (j + 1) := by
  cases j with
  | zero => rw [w591178, if_pos rfl, mul_zero]; exact (w437994 hk 0).le
  | succ j =>
    have e : w591178 k s (j + 1) = w591178 k s (j + 1 + 1) * (w164545 k / (k : ℝ) ^ 2) := by
      rw [w591178, w591178, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (v455516 hk).2 (w437994 (s := s) hk (j + 1)).le
    linarith

theorem w245655 {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, w591178 k s (i + 1) ≤ 2 * w591178 k s j := by
  induction j with
  | zero => simp [w591178]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := w421446 hk (show j < s by omega)
    have h3 := w437994 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem w094357 (j : ℕ) : w443216 k * w591178 k s j ≤ 1 / 4 := by
  have hq := w898614 hk
  rw [w591178]
  split_ifs
  · norm_num
  · have h1 : (w164545 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (v455516 hk).1.le (by linarith [(v455516 hk).2])
    have e : w443216 k * (1 / (4 * w443216 k) * (w164545 k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (w164545 k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem w416130 : w864701 k s = w591178 k s 1 * (w164545 k / (k : ℝ) ^ 2) / 20 := by
  rw [w864701]; ring

theorem w316011 : 0 < w864701 k s := by
  have := w437994 (s := s) hk 0
  have := (v455516 hk).1
  rw [w416130 hk]; positivity

theorem w437745 {j : ℕ} (hj : j < s) : 240 * w864701 k s ≤ w591178 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (v455516 hk).2 (w437994 (s := s) hk 0).le
    rw [w416130 hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := w421446 hk hj
    have h3 := w437994 (s := s) hk j
    linarith

omit hk in
theorem w508937 {j : ℕ} (hj : j < s) : w197929 k s j = w197929 k s (j + 1) + w443216 k * w591178 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [w197929, w197929, e, Finset.sum_insert (by simp)]
  ring

theorem w768447 {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : w197929 k s j ≤ w197929 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := w508937 (k := k) (show j < s by omega)
    have := mul_pos (w898614 hk) (w437994 (s := s) hk j)
    linarith [ih (by omega)]

theorem w420102 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : w197929 k s j ≤ 2 / 3 := by
  refine (w768447 hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, w591178 k s i = ∑ i ∈ Finset.range s, w591178 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (w591178 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (w245655 hk (le_refl s)) (w898614 hk).le
  have h2 := w094357 (s := s) hk s
  have h3 := w437745 hk hs
  have h4 := w094357 (s := s) hk (0 + 1)
  have h5 : 1 ≤ w443216 k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold w443216; nlinarith
  have w911673 := le_mul_of_one_le_left (w437994 (s := s) hk 0).le h5
  rw [w197929, e]
  linarith

theorem w409546 {i j : ℕ} (h : i < j) (hj : j ≤ s) : w762717 k s j + 2 * w864701 k s ≤ w762717 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (w316011 (s := s) hk).le
  unfold w762717
  linarith

theorem w166067 (hs : s ≤ k) : 3 ≤ w864701 k s * w468242 k := by
  have w532320 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : w864701 k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : w164545 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [w164545]; field_simp
    rw [w416130 hk, w591178, if_neg one_ne_zero, e1, w443216, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ w468242 k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have w911673 : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine w911673.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have w376869 : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ w376869
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end w439130.w949381.w576900

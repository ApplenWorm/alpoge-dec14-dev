module
public import P.M53100

public section

namespace w387988

open w351061 NumberField IsDedekindDomain Module Height Real

section w075803

variable {F : Type} [Field F] [NumberField F]

private lemma w570976 : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma w552000 (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private lemma w552735 (z : F) : logHeight₁ z = finrank ℚ F * ht z := by
  unfold ht
  field_simp [(w570976 (F := F)).ne']

private lemma w773028 (z : F) (n : ℕ) : ht (z ^ n) = n * ht z := by
  unfold ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma w212495 (z : F) : ht z⁻¹ = ht z := by
  unfold ht
  rw [logHeight₁_inv]

private lemma w748277 (z w : F) : ht (z * w) ≤ ht z + ht w := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le z w

private lemma w727055 (z w : F) : ht (z - w) ≤ log 2 + ht z + ht w := by
  have hD := w570976 (F := F)
  have h := logHeight₁_sub_le z w
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [show log 2 + logHeight₁ z / finrank ℚ F + logHeight₁ w / finrank ℚ F =
      (finrank ℚ F * log 2 + logHeight₁ z + logHeight₁ w) / finrank ℚ F by
    field_simp]
  gcongr

private lemma w792672 {a x : F} (ha : a ≠ 0) (n : ℕ) :
    n * ht x ≤ ht a + ht (a * x ^ n) := by
  have hx : x ^ n = a⁻¹ * (a * x ^ n) := by field_simp
  have h := w748277 a⁻¹ (a * x ^ n)
  rw [← hx, w773028, w212495] at h
  exact h

private lemma w559277 {a b x y : F} (hb : b ≠ 0) {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) :
    n * ht y ≤ log 2 + ht b + ht (a * x ^ n) := by
  have hy : y ^ n = b⁻¹ * (1 - a * x ^ n) := by
    rw [← heq]
    field_simp
    ring
  have h₁ := w748277 b⁻¹ (1 - a * x ^ n)
  have h₂ := w727055 (1 : F) (a * x ^ n)
  have h₃ : ht (1 : F) = 0 := by
    unfold ht
    rw [logHeight₁_one, zero_div]
  rw [← hy, w773028, w212495] at h₁
  linarith

private lemma w524661 [DecidableEq F] {a b x y : F} {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) (v : HeightOneSpectrum (𝓞 F))
    (w573381 : v.valuation F (a * x ^ n) ≠ 1 ∨ v.valuation F (a * x ^ n - 1) ≠ 1) :
    ∃ z ∈ ({a, b, x, y} : Finset F), v.valuation F z ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have h₁ : a * x ^ n - 1 = -(b * y ^ n) := by linear_combination heq
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hcon
  obtain ⟨hva, hvb, hvx, hvy⟩ := hcon
  rcases w573381 with w573381 | w573381
  · exact w573381 (by rw [map_mul, map_pow, hva, hvx, one_pow, one_mul])
  · exact w573381 (by rw [h₁, Valuation.map_neg, map_mul, map_pow, hvb, hvy, one_pow, one_mul])

omit [Field F] [NumberField F] in
private lemma w199383 [DecidableEq F] {f : F → ℝ} (hf : ∀ z, 0 ≤ f z)
    (a : F) (s : Finset F) : ∑ z ∈ insert a s, f z ≤ f a + ∑ z ∈ s, f z := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    linarith [hf a]
  · rw [Finset.sum_insert h]

private lemma w819878 [DecidableEq F] (a b x y : F) :
    ∑ z ∈ ({a, b, x, y} : Finset F), ht z ≤ ht a + ht b + ht x + ht y := by
  calc ∑ z ∈ ({a, b, x, y} : Finset F), ht z
      ≤ ht a + ∑ z ∈ ({b, x, y} : Finset F), ht z := w199383 w552000 _ _
    _ ≤ ht a + (ht b + ∑ z ∈ ({x, y} : Finset F), ht z) := by
        gcongr
        exact w199383 w552000 _ _
    _ ≤ ht a + (ht b + (ht x + ht y)) := by
        gcongr
        exact (w199383 w552000 _ _).trans_eq (by rw [Finset.sum_singleton])
    _ = ht a + ht b + ht x + ht y := by ring

end w075803

private lemma w698954 {n K c s h : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hh : c ≤ h) (hn : (K / c + K + 1) * (1 + s) ≤ n) (hb : n * h ≤ K * (1 + s + h)) :
    False := by
  have hq : K / c * c = K := div_mul_cancel₀ K hc.ne'
  have w190203 : 0 ≤ K / c := div_nonneg hK hc.le
  have h₁ : K / c * (1 + s) + 1 ≤ n - K := by linarith [mul_nonneg hK hs]
  have h₂ : (K / c * (1 + s) + 1) * c ≤ (n - K) * h :=
    mul_le_mul h₁ hh hc.le (by linarith [mul_nonneg w190203 hs])
  have h₃ : (K / c * (1 + s) + 1) * c = K * (1 + s) + c := by
    rw [add_mul, mul_comm (K / c) (1 + s), mul_assoc, hq]
    ring
  linarith

private lemma w222692 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (w085275 A C d : ℝ) = ∑ e ∈ Finset.range (d + 1), ((A e 0 : ℝ) + C e) := by
  unfold w085275
  push_cast
  rfl

private lemma w270191 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (w671666 A C d : ℝ) =
      2 * (5 + w085275 A C d + w085275 A C d * w085275 A C d * d) := by
  unfold w671666
  push_cast
  ring

private lemma w702635 (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) :
    (w883260 A C g d : ℝ) =
      (w671666 A C d : ℝ) / (1 / (g d : ℝ)) + w671666 A C d + 1 := by
  unfold w883260
  push_cast
  rw [one_div, div_inv_eq_mul]

theorem w525105 : w160450 := by
  intro A C g hg hS w840653 w060308 hA d
  classical
  set c : ℝ := 1 / (g d : ℝ) with w215133
  have hc : 0 < c := by
    rw [w215133]
    have : (0 : ℝ) < g d := by exact_mod_cast hg d
    positivity
  set M : ℝ := (w085275 A C d : ℝ) with hM
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  set K : ℝ := (w671666 A C d : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hKM : K = 2 * (5 + M + M * M * d) := w270191 A C d
  intro F _ _ hd a b x y hgen ha hb n hn heq
  rw [w702635] at hn
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hxy, hfin⟩ := hcon
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  set e := finrank ℚ F with he
  have hD : (0 : ℝ) < e := w570976
  have hD1 : (1 : ℝ) ≤ e := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w296089 : (e : ℝ) ≤ d := by exact_mod_cast hd
  have hmem : e ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have w240005 : (A e 0 : ℝ) + C e ≤ M := by
    rw [hM, w222692]
    exact Finset.single_le_sum (f := fun e' ↦ (A e' 0 : ℝ) + C e')
      (fun e' _ ↦ by positivity) hmem
  have w571516 : (A e 0 : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (C e) : (0 : ℝ) ≤ C e)]
  have w624850 : (C e : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (A e 0) : (0 : ℝ) ≤ A e 0)]
  have w820797 := w552000 a
  have w513270 := w552000 b
  have hhx := w552000 x
  have hhy := w552000 y
  set hsum := ht a + ht b + ht x + ht y with w490429
  have w022392 : 0 ≤ hsum := by positivity
  set t := a * x ^ n with w467053
  have w846707 : t ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx0)
  have w038255 : t ≠ 1 := by
    intro h₁
    have : b * y ^ n = 0 := by linear_combination heq - h₁
    exact mul_ne_zero hb (pow_ne_zero _ hy0) this
  have w239852 : w647290 t ≤ 2 * hsum := by
    have h₁ := hS F {a, b, x, y} t
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h <;> rw [h] <;> assumption)
      w846707 w038255 (fun v w573381 ↦ w524661 heq v w573381)
    linarith [w819878 a b x y]
  have hdisc : log |(discr F : ℝ)| ≤ M * (d * (1 + hsum)) := by
    have w513829 : (1 : ℝ) ≤ 1 + e * hsum := le_add_of_nonneg_right (mul_nonneg hD.le w022392)
    have h₁ := w840653 e F rfl {a, b, x, y} (1 + e * hsum) w513829
      (fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rw [w552735]
        have hz' : ht z ≤ hsum := by
          rcases hz with h | h | h | h <;> rw [h] <;> linarith
        have := mul_le_mul_of_nonneg_left hz' hD.le
        linarith) hgen
    have h₂ : (C e : ℝ) * (1 + e * hsum) ≤ M * (1 + e * hsum) :=
      mul_le_mul_of_nonneg_right w624850 (by linarith)
    have h₃ : 1 + e * hsum ≤ d * (1 + hsum) := by
      have := mul_le_mul_of_nonneg_right w296089 w022392
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ w646646
    linarith
  have w014420 : 0 ≤ log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hat : ht t ≤ 4 * hsum + M + M * M * d * (1 + hsum) := by
    have h₁ := hA e 0 F rfl t w846707 w038255
    rw [Nat.cast_zero, zero_add, div_one] at h₁
    have h₂ : (A e 0 : ℝ) * (1 + log |(discr F : ℝ)|) ≤ M * (1 + M * (d * (1 + hsum))) := by
      gcongr
    linarith
  have w203211 : log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hnx := w792672 ha n (x := x)
  have hny := w559277 hb heq
  have w782184 : 0 ≤ M * hsum := mul_nonneg w646646 w022392
  have w590034 : 0 ≤ M * M * d := by positivity
  have hK2 : K / 2 * (1 + hsum) =
      5 + 5 * hsum + M + M * hsum + M * M * d + M * M * d * hsum := by
    rw [hKM]
    ring
  have hbx : (n : ℝ) * ht x ≤ K / 2 * (1 + hsum) := by linarith
  have hby : (n : ℝ) * ht y ≤ K / 2 * (1 + hsum) := by linarith
  set h := max (ht x) (ht y) with hh
  have hch : c ≤ h := by
    rcases not_and_or.mp hfin with hfx | hfy
    · exact (w060308 d F hd x hx0 hfx).trans (le_max_left _ _)
    · exact (w060308 d F hd y hy0 hfy).trans (le_max_right _ _)
  have hbound : (n : ℝ) * h ≤ K * (1 + (ht a + ht b) + h) := by
    have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hxh : ht x ≤ h := le_max_left _ _
    have hyh : ht y ≤ h := le_max_right _ _
    have hmax : (n : ℝ) * h = max ((n : ℝ) * ht x) ((n : ℝ) * ht y) := by
      rw [hh, mul_max_of_nonneg _ _ w143865]
    have hKx := mul_le_mul_of_nonneg_left hxh hK0
    have w169777 := mul_le_mul_of_nonneg_left hyh hK0
    have w050680 := mul_nonneg hK0 (add_nonneg w820797 w513270)
    rw [hmax]
    apply max_le <;> linarith
  refine w698954 hc hK0 (add_nonneg w820797 w513270) hch ?_ hbound
  calc (K / c + K + 1) * (1 + (ht a + ht b)) = (K / c + K + 1) * (1 + ht a + ht b) := by ring
    _ ≤ n := hn

end w387988

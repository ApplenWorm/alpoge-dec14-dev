module
public import P.M11679
public import P.M02467

@[expose] public section

namespace w000636

open NumberField IsDedekindDomain Module w351061 w387988 Polynomial

def w989483 (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

theorem w071812 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    w989483 c d ≤ w989483 c' d := by
  unfold w989483
  have := h d
  omega

theorem w116143 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (w989483 c) := by
  have h : Primrec fun n : ℕ => 28 * n + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 28) Primrec.id) (Primrec.const 20)
  exact h.to_comp.comp hc

variable {F : Type} [Field F] [NumberField F]

private theorem w649966 {v : HeightOneSpectrum (𝓞 F)} {a b e : F}
    (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) (he : v.valuation F e = 1)
    (h : a ^ 2 - b ^ 2 = e) : v.valuation F (a - b) = 1 := by
  have h1 : v.valuation F (a - b) ≤ 1 := Valuation.map_sub_le _ ha hb
  have h2 : v.valuation F (a + b) ≤ 1 := Valuation.map_add_le _ ha hb
  have h3 : v.valuation F (a - b) * v.valuation F (a + b) = 1 := by
    rw [← map_mul, ← he, ← h]; congr 1; ring
  refine le_antisymm h1 ?_
  calc (1 : _) = v.valuation F (a - b) * v.valuation F (a + b) := h3.symm
    _ ≤ v.valuation F (a - b) * 1 := by gcongr
    _ = v.valuation F (a - b) := mul_one _

private theorem w062152 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (w573381 : v ∉ w241348 x) : v.valuation F x = 1 := by
  by_contra h
  exact w573381 ((w172054 hx).mpr h)

theorem w943451 {c : ℕ → ℕ} (hc : w969473 c) :
    w503791 (w989483 c) := by
  classical
  intro d F _ _ hd S e₁ e₂ e₃ x α₁ α₂ α₃ _ _ _ h12 h13 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
  simp only [w989483, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  set c₀ : ℝ := (c d : ℝ) with w697497
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  have w713276 : ∀ {a b e e' : F}, a ^ 2 = x - e → b ^ 2 = x - e' → e ≠ e' → a - b ≠ 0 := by
    intro a b e e' ha hb hee h
    apply hee
    have : a = b := sub_eq_zero.mp h
    have : x - e = x - e' := by rw [← ha, ← hb, this]
    linear_combination -this
  have w714907 : α₁ - α₂ ≠ 0 := w713276 hx₁ hx₂ h12
  have w098115 : α₁ - α₃ ≠ 0 := w713276 hx₁ hx₃ h13
  have w431165 : α₂ - α₃ ≠ 0 := w713276 hx₂ hx₃ h23
  have w391383 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have w804893 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
  have w751768 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
  set T := S ∪ w241348 (e₁ - e₂) ∪ w241348 (e₁ - e₃) ∪ w241348 (e₂ - e₃) with w954161
  have hunit : ∀ v ∉ T, v.valuation F (α₁ - α₂) = 1 ∧ v.valuation F (α₁ - α₃) = 1 ∧
      v.valuation F (α₂ - α₃) = 1 := by
    intro v w573381
    simp only [w954161, Finset.mem_union, not_or] at w573381
    obtain ⟨⟨⟨w651042, w538026⟩, w829577⟩, w377578⟩ := w573381
    refine ⟨?_, ?_, ?_⟩
    · refine w649966 (hα₁ v w651042) (hα₂ v w651042)
        (e := -(e₁ - e₂)) ?_ (by rw [hx₁, hx₂]; ring)
      rw [Valuation.map_neg, w062152 w391383 w538026]
    · refine w649966 (hα₁ v w651042) (hα₃ v w651042)
        (e := -(e₁ - e₃)) ?_ (by rw [hx₁, hx₃]; ring)
      rw [Valuation.map_neg, w062152 w804893 w829577]
    · refine w649966 (hα₂ v w651042) (hα₃ v w651042)
        (e := -(e₂ - e₃)) ?_ (by rw [hx₂, hx₃]; ring)
      rw [Valuation.map_neg, w062152 w751768 w377578]
  have w774279 : (α₁ - α₂) * (α₁ + α₂) = e₂ - e₁ := by linear_combination hx₁ - hx₂
  have w662666 : (α₁ - α₃) * (α₁ + α₃) = e₃ - e₁ := by linear_combination hx₁ - hx₃
  set u := (α₁ - α₂) / (α₁ - α₃) with w428303
  set w := (α₂ - α₃) / (α₁ - α₃) with w032782
  have hu : w514986 T u := by
    refine ⟨div_ne_zero w714907 w098115, fun v w573381 => ?_⟩
    obtain ⟨h1, h2, -⟩ := hunit v w573381
    rw [w428303, map_div₀, h1, h2, div_one]
  have hw : w514986 T w := by
    refine ⟨div_ne_zero w431165 w098115, fun v w573381 => ?_⟩
    obtain ⟨-, h2, h3⟩ := hunit v w573381
    rw [w032782, map_div₀, h3, h2, div_one]
  have huw : 1 * u + 1 * w = 1 := by
    rw [w428303, w032782, one_mul, one_mul, ← add_div, div_eq_one_iff_eq w098115]; ring
  have w254347 := hc d F hd T 1 1 u w one_ne_zero one_ne_zero hu hw huw
  simp only [w658758, add_zero] at w254347
  have hw' : 1 - u = w := by linear_combination -huw
  have hu0 : u ≠ 0 := hu.1
  have hw0 : w ≠ 0 := hw.1
  have w094685 : (e₂ - e₁) / u = (α₁ + α₂) * (α₁ - α₃) := by
    rw [← w774279, w428303]; field_simp
  have w895881 : (α₁ - α₃) ^ 2 * w = (α₁ - α₃) * (α₂ - α₃) := by
    rw [w032782]; field_simp
  have w642251 : (α₁ - α₃) ^ 2 = ((e₂ - e₁) / u - (e₃ - e₁)) / (1 - u) := by
    rw [hw', eq_div_iff hw0, w895881, w094685, ← w662666]; ring
  have w270648 : α₁ = ((α₁ - α₃) + (e₃ - e₁) / (α₁ - α₃)) / 2 := by
    rw [← w662666]; field_simp; ring
  have w052096 : x = α₁ ^ 2 + e₁ := by linear_combination -hx₁
  set t := α₁ - α₃ with w467053
  have L2 : ht (2 : F) = Real.log 2 := by
    have := w602686 (F := F) 2
    simp only [Int.cast_ofNat] at this
    rw [this]; norm_num
  have w262360 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w831488 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h21 := w727055 e₂ e₁
  have h31 := w727055 e₃ e₁
  have hq : ht ((e₂ - e₁) / u - (e₃ - e₁)) ≤ ht (e₂ - e₁) + ht u + ht (e₃ - e₁) + Real.log 2 :=
    (w727055 _ _).trans (by linarith [w879351 (e₂ - e₁) u])
  have w794512 : ht (1 - u) ≤ ht u + Real.log 2 := by
    have := w727055 (1 : F) u; rw [w658758] at this; linarith
  have w082701 : 2 * ht t ≤ ht (e₂ - e₁) + ht (e₃ - e₁) + 2 * ht u + 2 * Real.log 2 := by
    have h := w773028 t 2
    rw [w642251] at h
    have := w879351 ((e₂ - e₁) / u - (e₃ - e₁)) (1 - u)
    push_cast at h
    linarith
  have hα : ht α₁ ≤ 2 * ht t + ht (e₃ - e₁) + 2 * Real.log 2 := by
    rw [w270648]
    have a1 := w879351 (t + (e₃ - e₁) / t) 2
    have a2 := w080101 t ((e₃ - e₁) / t)
    have a3 := w879351 (e₃ - e₁) t
    linarith
  have w984379 : ht x ≤ 2 * ht α₁ + ht e₁ + Real.log 2 := by
    rw [w052096]
    have w747348 := w080101 (α₁ ^ 2) e₁
    have w583709 := w773028 α₁ 2
    push_cast at w583709
    linarith
  have hT : w698540 T ≤ w698540 S + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have w456038 := w079263 (S ∪ w241348 (e₁ - e₂) ∪ w241348 (e₁ - e₃))
      (w241348 (e₂ - e₃))
    have w475049 := w079263 (S ∪ w241348 (e₁ - e₂)) (w241348 (e₁ - e₃))
    have w303567 := w079263 S (w241348 (e₁ - e₂))
    have p1 := w790976 (e₁ - e₂)
    have p2 := w790976 (e₁ - e₃)
    have w042049 := w790976 (e₂ - e₃)
    rw [w954161]
    linarith
  have w683721 := w727055 e₁ e₂
  have w263271 := w727055 e₁ e₃
  have w733159 := w727055 e₂ e₃
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have n1 := w552000 e₁
  have w570428 := w552000 e₂
  have w074350 := w552000 e₃
  have w253057 := w875128 S
  set X := 1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + w698540 S with hX
  have w404670 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + w698540 T :=
    by linarith [w875128 T]
  have w018205 : 1 + Real.log |(discr F : ℝ)| + w698540 T ≤ 7 * X := by linarith
  have hu_le : ht u ≤ c₀ * (7 * X) := w254347.trans (mul_le_mul_of_nonneg_left w018205 hc₀)
  have hX1 : 1 ≤ X := by linarith
  nlinarith

end w000636

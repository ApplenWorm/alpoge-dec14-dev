module
public import P.M24752
public import P.M99208

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

theorem v052466.v820467.w124723 {ω : v052466} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.v820467 Y ζ) (hζ : ζ ≤ ζ') :
    ω.v820467 Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

theorem w925625 :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → 4 / ζ + 8 ≤ x →
      ∃ (ω : v052466) (lo : ℕ), x - 1 ≤ lo ∧ (lo : ℝ) ≤ 4 * x ∧ ω.v820467 lo ζ ∧
        ω.v804745 lo (2 * lo) ∧ ζ * x / 40 ≤ ω.Λ := by
  classical
  obtain ⟨x₁, hx₁⟩ := w180387
  refine ⟨x₁, fun x hx ζ w396909 hζ1 w858085 => ?_⟩
  have w521225 : 0 < 4 / ζ := div_pos (by norm_num) w396909
  have w418287 : 8 ≤ x := by linarith
  obtain ⟨Y, w703501, w749115⟩ := hx₁ x hx (ζ / 2) (half_pos w396909) (by linarith) ∅
    (by simp only [Finset.filter_empty, Finset.sum_empty]; linarith)
  obtain ⟨w364623, w675721⟩ := w703501
  set I := Finset.Icc ⌈Y⌉₊ ⌊Y * (1 + ζ / 2)⌋₊ with hI
  set S : Finset Nat.Primes := I.subtype Nat.Prime with hS
  set Λ : ℝ := ∑ P ∈ S, Real.log ((P : ℕ) : ℝ) with hΛ
  have w105017 : ∑ p ∈ I with (p.Prime ∧ p ∉ (∅ : Finset ℕ)), Real.log p = Λ := by
    have hsub := Finset.sum_subtype_eq_sum_filter (s := I) (fun p : ℕ => Real.log (p : ℝ)) (p := Nat.Prime)
    have hf : (I.filter fun p => p.Prime ∧ p ∉ (∅ : Finset ℕ)) = I.filter Nat.Prime :=
      Finset.filter_congr (fun p _ => by simp)
    rw [hf, hΛ, hS]
    exact hsub.symm
  have w951818 : 0 < Λ := by
    have : 0 < ζ / 2 * x / 20 := div_pos (mul_pos (half_pos w396909) (by linarith)) (by norm_num)
    linarith
  have w463900 : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  have w903681 : ∀ P ∈ S, ⌈Y⌉₊ ≤ (P : ℕ) ∧ (P : ℕ) ≤ ⌊Y * (1 + ζ / 2)⌋₊ := by
    intro P hP
    rw [hS] at hP
    have h1 : (P : ℕ) ∈ I := (Finset.mem_subtype (p := Nat.Prime) (s := I) (a := P)).1 hP
    exact Finset.mem_Icc.1 h1
  have w597482 : 0 ≤ Y := by linarith
  have hceil : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have w349685 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one w597482
  have hc1 : 1 ≤ ⌈Y⌉₊ := by
    have : (0 : ℝ) < ⌈Y⌉₊ := by linarith
    exact_mod_cast this
  have hlo : (((⌈Y⌉₊ - 1 : ℕ)) : ℝ) = (⌈Y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  let ω : v052466 :=
    { S := S
      w := fun P => if P ∈ S then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      w077387 := w951818
      w899016 := by
        intro P hP
        have h1 : ((⌈Y⌉₊ : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (w903681 P hP).1
        have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h7
      nonneg := by
        intro P
        by_cases hP : P ∈ S
        · simp only [hP, if_true]
          exact div_nonneg (w463900 P) w951818.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      w654244 := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self w951818.ne']
      w719171 := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  refine ⟨ω, ⌈Y⌉₊ - 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo]; linarith
  · rw [hlo]; linarith
  · intro P hP
    have hP' := w903681 P hP
    refine ⟨by omega, ?_⟩
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg w597482 (by linarith))
    have w704251 : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have w143106 : 4 + 8 * ζ ≤ Y * ζ := by
      have h1 : (4 / ζ + 8) * ζ ≤ Y * ζ := mul_le_mul_of_nonneg_right (by linarith) w396909.le
      have h2 : (4 / ζ + 8) * ζ = 4 + 8 * ζ := by field_simp
      linarith
    rw [hlo]
    nlinarith [mul_le_mul_of_nonneg_right hceil (by linarith : (0 : ℝ) ≤ 1 + ζ)]
  · intro P hP
    have hP' := w903681 P hP
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg w597482 (by linarith))
    have w704251 : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have w219070 : (⌈Y⌉₊ : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hP'.1
    rw [hlo]
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hζ1 w597482]
  · show ζ * x / 40 ≤ Λ
    linarith

end w883580

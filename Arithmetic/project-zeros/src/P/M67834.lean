module
public import P.M98452
public import P.M12591
public import P.M42796
public import P.M84872
public import P.M51302

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w841114
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

theorem w395375 (sc : w816080) (hω : w.w231743 sc.ω) (hc : w.w809109 ≤ sc.T) {x y : w.W.M.F} (hx0 : x.v463997 = 0)
    (hy0 : y.v463997 = 0) (hx : w.v090508 x sc.G sc.G (sc.e / sc.T ^ 2)) (hy : w.v090508 y sc.G sc.G (sc.e / sc.T ^ 2)) :
    w.v090508 (x ⊞₂ y) (5 * sc.G) (100 * sc.G ^ 5 / sc.e) (sc.e / sc.T) ∧
      sc.ω.w953472 sc.e fun P => dist (w.v040221 P (x ⊞₂ y)) (w.v040221 P x ⊞₂ w.v040221 P y) ≤ 2 * sc.e := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have w735590 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w735590]; linarith)
  have hG : 100 ≤ sc.G := hT.trans w743664
  have w736210 : 0 < sc.G := by linarith
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w344235 : w.w809109 ≤ sc.G := hc.trans w743664
  have hc0 : 0 ≤ w.w809109 := by linarith
  set e₀ := sc.e / sc.T ^ 2 with w776060
  set S : ℝ := 2 * (sc.G + 2) with w677583
  have he₀ : 0 < e₀ := by positivity
  have w944431 : 10000 ≤ sc.T ^ 2 := by nlinarith
  have w254653 : e₀ ≤ 1 := by rw [w776060, div_le_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [w677583]; positivity
  have w109726 : 2 * S ≤ 5 * sc.G := by rw [w677583]; linarith
  have w578794 : S ≤ 3 * sc.G := by rw [w677583]; linarith
  have w094685 : 1 ≤ 2 * S / e₀ := by rw [le_div_iff₀ he₀]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg w094685
  have w463900 : Real.log (2 * S / e₀) ≤ 5 * sc.G ^ 3 / sc.e := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos w094685)
    have h2 : 2 * S / e₀ = 2 * S * sc.T ^ 2 / sc.e := by rw [w776060, div_div_eq_mul_div]
    have w414016 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ w735590.le w743664 2
    have h3 : 2 * S * sc.T ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc 2 * S * sc.T ^ 2 ≤ (5 * sc.G) * sc.G ^ 2 :=
            mul_le_mul w109726 w414016 (by positivity) (by positivity)
        _ = 5 * sc.G ^ 3 := by ring
    have h4 : 2 * S * sc.T ^ 2 / sc.e ≤ 5 * sc.G ^ 3 / sc.e := div_le_div_of_nonneg_right h3 he.le
    linarith
  set H : ℝ := 2 * sc.G + w.w809109 * 2 * S * Real.log (2 * S / e₀) with w736681
  have w152520 : 0 ≤ H := by rw [w736681]; positivity
  have hH : H ≤ 27 * sc.G ^ 5 / sc.e := by
    have w534712 : sc.G ≤ sc.G ^ 5 / sc.e := by
      rw [le_div_iff₀ he]
      have : sc.G ≤ sc.G ^ 5 := by
        calc sc.G = sc.G ^ 1 := (pow_one _).symm
          _ ≤ sc.G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hm : w.w809109 * 2 * S ≤ sc.G * (5 * sc.G) := by
      calc w.w809109 * 2 * S = w.w809109 * (2 * S) := by ring
        _ ≤ sc.G * (5 * sc.G) := mul_le_mul w344235       w109726 (by positivity) w736210.le
    have hb : w.w809109 * 2 * S * Real.log (2 * S / e₀) ≤ sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) :=
      mul_le_mul hm w463900 w823810 (by positivity)
    have hb' : sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) = 25 * (sc.G ^ 5 / sc.e) := by ring
    have : 27 * sc.G ^ 5 / sc.e = 27 * (sc.G ^ 5 / sc.e) := by ring
    rw [w736681]; linarith
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.w659948
    have hy : 100 ≤ sc.G / sc.e := hG.trans (le_div_self w736210.le he he1)
    have hnum : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) ≤
        sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) := by
      have w660186 : 8 * S * (2 : ℝ) ^ 3 * H ≤ 8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e) := by
        have : 8 * S * (2 : ℝ) ^ 3 * H = 8 * S * 8 * H := by norm_num
        rw [this]
        have w376869 : 8 * S * 8 ≤ 8 * (3 * sc.G) * 8 := by linarith
        exact mul_le_mul w376869 hH w152520 (by positivity)
      exact mul_le_mul (hdc.trans w344235) w660186 (by positivity) w736210.le
    have heq : sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 =
        5184 * (sc.G ^ 7 / sc.e ^ 4) := by ring
    have h7 : sc.G ^ 7 / sc.e ^ 4 ≤ (sc.G / sc.e) ^ 7 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one he.le he1 (by norm_num))
    have w739633 : 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 20 := by
      have hy0 : 0 ≤ sc.G / sc.e := by linarith
      have h13 : (5184 : ℝ) ≤ (sc.G / sc.e) ^ 13 := by
        calc (5184 : ℝ) ≤ 100 ^ 13 := by norm_num
          _ ≤ (sc.G / sc.e) ^ 13 := pow_le_pow_left₀ (by norm_num) hy 13
      calc 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 13 * (sc.G / sc.e) ^ 7 :=
            mul_le_mul_of_nonneg_right h13 (pow_nonneg hy0 7)
        _ = (sc.G / sc.e) ^ 20 := by ring
    calc (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3
        ≤ sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5184 * (sc.G ^ 7 / sc.e ^ 4) := heq
      _ ≤ 5184 * (sc.G / sc.e) ^ 7 := by linarith
      _ ≤ _ := w739633
  have hsum := w.w250156 (ι := Fin 2) Finset.univ (N := 2) (by simp) (by norm_num) ![x, y]
    (fun _ => 1) sc.ω hω (R₀ := sc.G) (B₀ := sc.G) (e₀ := e₀) (e₁ := sc.e) (S := S)
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
    (fun _ _ => le_rfl) (by linarith) w736210.le he₀ w254653 he (by rw [w677583]; push_cast; ring)
    (by push_cast; exact hΛ)
  have w046396 : (w381257 Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • (![x, y] : Fin 2 → w.W.M.F) i) = x ⊞₂ y := by
    rw [w883580.w799527]; simp
  have w938792 : ∀ P, (w381257 Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • w.v040221 P ((![x, y] : Fin 2 → w.W.M.F) i)) =
      w.v040221 P x ⊞₂ w.v040221 P y := fun P => by rw [w883580.w799527]; simp
  obtain ⟨h1, h2⟩ := hsum
  push_cast at h1 h2
  have w606718 : 40 / sc.T ≤ 1 := by rw [div_le_one w735590]; linarith
  have hE : 40 * e₀ ≤ sc.e / sc.T := by
    rw [w776060, show 40 * (sc.e / sc.T ^ 2) = sc.e / sc.T * (40 / sc.T) by ring]
    exact mul_le_of_le_one_right (by positivity) w606718
  have w745764 : 40 * e₀ ≤ sc.e := hE.trans (div_le_self he.le (by linarith))
  have w837062 := hH
  rw [w736681] at w837062
  have hfin : 27 * sc.G ^ 5 / sc.e ≤ 100 * sc.G ^ 5 / sc.e :=
    div_le_div_of_nonneg_right (by nlinarith [pow_pos w736210 5]) he.le
  refine ⟨?_, ?_⟩
  · rw [w046396] at h1
    exact w883580.Field.v690086.w178017.v090508.mono w h1 (by linarith) (by linarith) (by linarith)
  · refine v052466.w953472.mono sc.ω h2 le_rfl fun P _ hP => ?_
    rw [w046396, w938792] at hP
    linarith
end w920300.v476373.w841114

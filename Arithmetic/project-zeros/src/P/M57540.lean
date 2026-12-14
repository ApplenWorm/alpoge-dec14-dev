module
public import P.M75473
public import P.M97304
public import P.M26152
public import P.M61208
import P.M85479
import P.M94947

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w967668

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w325189 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R D o : ℝ} (h : v542217 y R D o) :
    w790130 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

theorem w603979 {w097933 S₁ δ : ℝ} (hr : w142918 w097933 S₁ δ) (B P E : ℝ) (hP : 0 ≤ P) :
    ∃ S S₂ : ℝ, w142918 S S₂ δ ∧ S₁ ≤ S₂ ∧ B ≤ S₂ ∧
      P * E + P * (S₂ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
  set S₂ : ℝ := max S₁ B with hS₂
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.w890057
  have h1 : S₁ ≤ S₂ := le_max_left _ _
  have w385948 : 1 ≤ S₂ := by linarith
  set A : ℝ := 10 ^ 10 * P * max E 0 + 2 * 10 ^ 10 * P * S₂ ^ 6 + S₂ ^ 4 + 10 ^ 6 with hA
  have w076856 : 0 ≤ max E 0 := le_max_right _ _
  have w418555 : 0 ≤ S₂ ^ 6 := by positivity
  have w647901 : 0 ≤ P * max E 0 := mul_nonneg hP w076856
  have w572634 : 0 ≤ P * S₂ ^ 6 := mul_nonneg hP w418555
  have w988088 : (10 : ℝ) ^ 6 ≤ A := by rw [hA]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S₂) 4]
  have hA1 : 1 ≤ A := by linarith
  have w848249 : S₂ ^ 4 ≤ A := by rw [hA]; nlinarith
  have w078459 : S₂ ≤ S₂ ^ 4 := by
    calc S₂ = S₂ ^ 1 := (pow_one _).symm
      _ ≤ S₂ ^ 4 := pow_le_pow_right₀ w385948 (by norm_num)
  refine ⟨A ^ 2, S₂, ⟨?_, ?_, ?_, ?_, ?_, hr.w922889, ?_⟩, h1, le_max_right _ _, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have : S₂ ^ 8 = (S₂ ^ 4) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) w848249 2
  · calc 1 / S₂ ≤ 1 / S₁ := one_div_le_one_div_of_le (by linarith) h1
      _ ≤ δ := hr.w458423
  · obtain ⟨ω, -, -, hω, -⟩ := w883580.w127349 (x := max (10 ^ 6) ((A ^ 2) ^ 140)) (le_max_left _ _)
    exact ⟨ω, le_trans (le_max_right _ _) hω⟩
  · have w826553 : Real.log A ≤ A := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
      linarith
    have w463900 : Real.log (A ^ 2) ≤ 2 * A := by
      rw [Real.log_pow]; push_cast; linarith
    have w823810 : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (by nlinarith)
    have e1 : P * E ≤ P * max E 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hP
    have e2 : P * (S₂ ^ 6 * Real.log (A ^ 2)) ≤ (P * S₂ ^ 6) * (2 * A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left w463900 w572634
    have w694113 : 10 ^ 10 * (P * max E 0) ≤ A := by rw [hA]; nlinarith
    have w033666 : 2 * 10 ^ 10 * (P * S₂ ^ 6) ≤ A := by rw [hA]; nlinarith
    have w574061 : 10 ^ 10 * (P * max E 0) ≤ A ^ 2 := by nlinarith
    have w727708 : 10 ^ 10 * ((P * S₂ ^ 6) * (2 * A)) ≤ A ^ 2 := by nlinarith
    nlinarith

theorem w809944 (β : ℝ) (r : ℕ) : ∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) ≤ (w021946 β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) ≤ 1 := by
    intro l
    have hρ : (0 : ℝ) < (w288658 β r : ℝ) ∨ (w288658 β r : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (w288658 β r) with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    unfold w398373
    push_cast
    rcases hρ with hρ | hρ
    · rw [div_le_one hρ]
      have : (w021946 β r - (l : ℕ) + r : ℕ) ≤ w288658 β r := by unfold w288658; omega
      exact_mod_cast this
    · rw [hρ, div_zero]; norm_num
  calc ∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) ≤ ∑ _l : Fin (w021946 β r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (w021946 β r : ℝ) + 1 := by simp

theorem w063651 {w : w883580.w178017} {Γ : Type} (c : Γ) {p : w.A.M.F} (hm : p.v463997 = 0)
    (hf : v050344 (fun _ : w131897 => c) p) : p = 0 := by
  have h1 : w831599 (fun _ : w131897 => c) p = p :=
    w894829.w340780 (w140289 _).1 (w140289 _).2 hf (fun v _ => le_rfl) (w206583 _).ge
  rw [w487753] at h1
  rw [← h1]
  exact (w999140 _).1 (w755866 w.A.prod hm)

theorem w149792 {w : w883580.w178017} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [IsEmpty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)}
    {R D o w097933 S₁ w480636 z w608293 : ℝ} (hy : v542217 y R D o) (ho : 0 ≤ o) (w181890 : v477383.w142918 w097933 S₁ w480636)
    (w599816 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (w021946 β r + 1) ≤ w608293)
    (v : v617641) : w790130 (w803705 (β := β) v q' (v640107 (β := β) y)) w608293 (200 * (Real.sqrt (w021946 β r + 1) * (o + w480636))) := by
  obtain ⟨X₀, -, -, w640087, -⟩ := w945056 (w502244.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have w221876 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ w640087
    exact w357961.w080701.v155653.IsRat.w046131 hu
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := w181890.w890057
  have hδ : 0 ≤ w480636 := le_trans (by positivity) w181890.w458423
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) := Real.sqrt_nonneg _
  have hW : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w266118 : R ≤ w608293 := by
    have e1 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := mul_nonneg hs hL
    have e2 : R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ ≤
        200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (w021946 β r + 1) := by
      have w694113 : 0 ≤ R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := by linarith
      have w033666 : (1 : ℝ) ≤ 200 * ((w021946 β r : ℝ) + 1) := by linarith
      nlinarith
    linarith
  have w423963 : o ≤ 200 * (Real.sqrt (w021946 β r + 1) * (o + w480636)) := by
    have hn : 1 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have e1 : o + w480636 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) * (o + w480636) := le_mul_of_one_le_left (by linarith) hn
    linarith
  have hy' := v477383.w975957 hy w266118 le_rfl w423963
  have hy0 : y.Y X₀ = 0 := by
    have hX : X₀ = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := y.mean X₀ w640087
    have hf := y.fix X₀ w640087
    rw [hX] at hm hf ⊢
    exact w063651 _ hm hf
  intro X hX
  have w308160 : (w803705 (β := β) v q' (v640107 (β := β) y)).Y X = 0 := by
    have w327966 : X = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := (w803705 (β := β) v q' (v640107 (β := β) y)).mean X hX
    have hf := (w803705 (β := β) v q' (v640107 (β := β) y)).fix X hX
    rw [w327966] at hm hf ⊢
    exact w063651 _ hm hf
  obtain ⟨u, hu, hd⟩ := hy' X₀ w640087
  refine ⟨u, hu.range, ?_⟩
  rw [w308160, ← hy0]
  exact hd

theorem w311900 {w : w883580.w178017} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] [Nonempty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)} {R D o w097933 S₁ w480636 z w608293 : ℝ}
    (hN : v037641 h η β r k₀) (hy : v542217 y R D o) (ho : 0 ≤ o) (w181890 : v477383.w142918 w097933 S₁ w480636)
    (hz : Real.log q ≤ z) (w922698 : 1 ≤ z)
    (hS : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (w021946 β r + 1) ≤ S₁)
    (w599816 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (w021946 β r + 1) ≤ w608293)
    (i : Fin 3) : w790130 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) y)) w608293
      (200 * (Real.sqrt (w021946 β r + 1) * (o + w480636))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w547309 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hρ : ((w288658 β r : ℕ) : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have w653026 : (1 : ℝ) ≤ w288658 β r := by rw [hρ]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := w181890.w890057
  have w807230 : 0 < S₁ := by linarith
  have hδ : 0 < w480636 := lt_of_lt_of_le (by positivity) w181890.w458423
  have hδ1 : w480636 ≤ 1 := w181890.w922889
  have w386953 : 1 ≤ w480636 * S₁ := by
    have := w181890.w458423
    rw [div_le_iff₀ w807230] at this
    linarith
  have w831488 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le w807230]
    have := Real.exp_one_lt_d9
    linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by
    have : 0 < Fintype.card (Φ × Fin (r + 1)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨X₀, -, -, w640087, -⟩ := w945056 (w502244.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have w221876 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ w640087
    exact w357961.w080701.v155653.IsRat.w046131 hu
  have w117508 : (Fintype.card (w386538 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (w021946 β r + 1)), Fintype.card_fin]; push_cast; ring
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = (Fintype.card (Φ × Fin (r + 1)) : ℝ) := ⟨_, rfl⟩
  rw [← w357003] at hS w599816 hM1 w117508
  obtain ⟨s, w039754⟩ : ∃ s : ℝ, s = Real.sqrt (M * z) := ⟨_, rfl⟩
  rw [← w039754] at hS w599816
  have w344415 : s ^ 2 = M * z := by rw [w039754]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [w039754]; exact Real.sqrt_nonneg _
  obtain ⟨σ, w978826⟩ : ∃ σ : ℝ, σ = Real.sqrt (M * ((w021946 β r : ℝ) + 1) * z) := ⟨_, rfl⟩
  have w697866 : 1 ≤ M * ((w021946 β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM1 (by linarith)
  have hσ2 : σ ^ 2 = M * ((w021946 β r : ℝ) + 1) * z := by rw [w978826]; exact Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by rw [w978826, Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le w697866 w922698
  have w619246 : σ ≤ s * ((w021946 β r : ℝ) + 1) := by
    have w229801 : 0 ≤ M * z := by positivity
    have e1 : σ ^ 2 ≤ (s * ((w021946 β r : ℝ) + 1)) ^ 2 := by
      rw [hσ2, mul_pow, w344415]
      have e2 : ((w021946 β r : ℝ) + 1) ≤ ((w021946 β r : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left e2 w229801
      linarith
    have w732630 : 0 ≤ σ := by linarith
    have w846707 : 0 ≤ s * ((w021946 β r : ℝ) + 1) := by positivity
    nlinarith
  have w806240 : s * ((w021946 β r : ℝ) + 1) ≤ S₁ := by
    have e0 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0 w831488
    have e : s * ((w021946 β r : ℝ) + 1) ≤ 200 * (R + 1 + s * Real.log S₁) * ((w021946 β r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have w413779 : σ ≤ S₁ := le_trans w619246 w806240
  have w122429 : 0 ≤ Real.log (σ / w480636) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hℓ : Real.log (σ / w480636) ≤ 2 * Real.log S₁ := by
    have h1 : σ / w480636 ≤ S₁ ^ 2 := by
      rw [div_le_iff₀ hδ]
      have e : S₁ ≤ S₁ * (w480636 * S₁) := le_mul_of_one_le_right w807230.le w386953
      have e' : S₁ * (w480636 * S₁) = S₁ ^ 2 * w480636 := by ring
      linarith
    calc Real.log (σ / w480636) ≤ Real.log (S₁ ^ 2) := Real.log_le_log (div_pos (by linarith) hδ) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨S, S₂, w043364, -, w607183, w774704⟩ := w603979 w181890
    ((w288658 β r : ℝ) * (((w021946 β r : ℝ) + 1) * (R + 1)) + 1 +
      20 * ((w288658 β r : ℝ) + 1) * σ * (1 + Real.log (σ / w480636)) + w021946 β r + 2 + w288658 β r + σ)
    (((w288658 β r : ℝ) + 1) * ((w021946 β r : ℝ) + 1 + 1) * ((w021946 β r : ℝ) + 4)) (max D 0) (by positivity)
  obtain ⟨f1, f2, w207706, w816711, w337210, w182488, w544219⟩ := w227126 hρ hr1 w547309 w221876 hδ1 hσ1 w122429 w607183
  have hS0 : 0 ≤ S := by have := w043364.w414919; linarith
  have w470871 : 0 ≤ S₂ ^ 6 := by have := w043364.w890057; positivity
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by have := w043364.w414919; linarith)
  obtain ⟨g1, g2, w731638⟩ := w234237 (a := S₂ ^ 6) (b := Real.log S) w653026 w547309 (le_max_left D 0)
    (le_max_right D 0) w470871 w702144 hS0 w774704
  have h1 := w609563.w732161 (β := β) w043364 f1 g1 hy
  have hsum := w809944 β r
  have w022392 : 0 ≤ ∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) :=
    Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  have w669210 : (∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ)) * D + ((w021946 β r : ℝ) + 1) * S₂ ^ 6 * Real.log S ≤
      ((w021946 β r : ℝ) + 1) * max D 0 + ((w021946 β r : ℝ) + 1) * S₂ ^ 6 * Real.log S := by
    have : (∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ)) * D ≤ ((w021946 β r : ℝ) + 1) * max D 0 :=
      calc (∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ)) * D
          ≤ (∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ)) * max D 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) w022392
        _ ≤ ((w021946 β r : ℝ) + 1) * max D 0 := mul_le_mul_of_nonneg_right hsum (le_max_right _ _)
    linarith
  have w860464 := v477383.w975957 h1 le_rfl w669210 le_rfl
  have h2 := v477383.w949402 w043364 (w288658 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact w207706) f2 g2 w860464
  simp only [NNReal.coe_natCast] at h2
  have hH : Real.log (∏ _α : w386538 Φ β r, (q : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2, w117508]
    have w190203 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M * ((w021946 β r : ℝ) + 1))
    linarith
  have h3 := v173046.w080899 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (q := fun _ => q) (q' := fun _ => q')
    w043364 (some (w592841 i)) (2 * r : ℝ≥0) (by push_cast; exact w816711) hσ1 w337210 hH
    (by push_cast; linarith [w182488]) (by linarith [w731638]) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h3
  have h4 := v477383.w949402 w043364 ((w288658 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact w544219)
    (by linarith [w182488]) (by linarith [w731638]) h3
  have h5 := v477383.w975957 h4 (R' := w608293) (D' := _) (o' := 200 * (Real.sqrt (w021946 β r + 1) * (o + w480636)))
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact w159112 w547309 hr1 w221876 hδ1 hσ1 w619246 w122429 hℓ w831488 hs0 w599816)
    le_rfl
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact w979987 w547309 hr1 ho hδ.le)
  exact w325189 h5

theorem w950939 : ∃ C : ℝ, 0 < C ∧ ∀ {w : w883580.w178017} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)} {R D o w097933 S₁ w480636 z w608293 : ℝ},
    v037641 h η β r k₀ → v542217 y R D o → 0 ≤ o → v477383.w142918 w097933 S₁ w480636 → Real.log q ≤ z → 1 ≤ z →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ →
    w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 →
    C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ w608293 →
    ∀ i : Fin 3, w790130 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) y)) w608293
      (C * (Real.sqrt (w021946 β r + 1) * (o + w480636))) := by
  refine ⟨200, by norm_num, ?_⟩
  intro w h η β r Φ _ _ q q' _ _ k₀ y R D o w097933 S₁ w480636 z w608293 hN hy ho w181890 hz w922698 hS _ w599816 i
  obtain ⟨X₀, -, -, w640087, -⟩ := w945056 (w502244.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have w221876 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ w640087
    exact w357961.w080701.v155653.IsRat.w046131 hu
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w547309 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hρ : ((w288658 β r : ℕ) : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have w653026 : (1 : ℝ) ≤ w288658 β r := by rw [hρ]; linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [w181890.w890057])
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) ≤
      Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) := Real.sqrt_le_sqrt (by linarith)
  have hS0 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (w021946 β r + 1) ≤ S₁ :=
    w010150 w653026 hsq (Real.sqrt_nonneg _) hL w221876 w547309 hS
  have w372878 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (w021946 β r + 1) ≤ w608293 :=
    w010150 (ρ := 1) le_rfl hsq (Real.sqrt_nonneg _) hL w221876 w547309 (by linarith [w599816])
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · exact w149792 hy ho w181890 w372878 _
  · exact w311900 hN hy ho w181890 hz w922698 hS0 w372878 i

end w920300.v468098.w967668

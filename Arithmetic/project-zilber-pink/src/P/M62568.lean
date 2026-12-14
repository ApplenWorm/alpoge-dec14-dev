module
public import P.M25131
public import P.M74494
public import P.M27182
public import P.M17377
public import P.M20845
public import P.M54636

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w629089 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w891839 w809109 := by
  obtain ⟨c₀, hc₀⟩ := w888500.w659631 h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun w809109 w916902 => ?_⟩
  have base : ∀ {k : ℕ} (E : h.w555175 k), E.w932892 (0, 1) → h.v319926 (E.v892529 (0, 1)) ≤
      ∑ v, h.v319926 (E.z v) + max c₀ 0 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * (E.w492462 + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.w492462 + 1)) := Real.log_nonneg (by nlinarith [E.w492462.cast_nonneg (α := ℝ)])
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.w492462 : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w181890 : (0 : ℝ) ≤ E.w492462 := E.w492462.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.w492462 : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs => ⟨w888500.w893040 h E hs, ?_⟩, fun p hp hoff => ⟨w888500.w893040 h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with w228540
    have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have w609581 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have w023342 : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.w858857 v * γ) i j : 𝓞 L) : L) = ((E.w858857 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.w858857 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := w609581 0 j
      have g2 := w609581 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have w570428 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.w858857 v i 0 : 𝓞 L) : L)
      have w066881 := NumberField.house_nonneg ((E.w858857 v i 1 : 𝓞 L) : L)
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 w570428 (by linarith)]
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have w801172 : 0 < H' := Nat.lt_ceil.mpr (by push_cast; positivity)
    have hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (w023342 v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have w325487 : E.w932892 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hs
    have key := base (w888500.move h E γ hγ H' w801172 hb) (w888500.w299417 E γ hγ H' w801172 hb w325487)
    rw [w888500.w390476 E γ hγ H' w801172 hb w325487, hcol, w888500.w313506, w888500.w034207,
      w888500.w289700] at key
    have w463900 := w888500.w823830 (H' := (H' : ℝ)) (b := (E.w492462 : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity); linarith)
      (by exact_mod_cast w801172)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.w492462 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left w463900 (mul_nonneg hc0 hsq)
    have t2 : 3 * max c₀ 0 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.w492462 : ℝ) + 1)) ≤
        w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.w492462 : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w916902 hsq) hl
    nlinarith
  ·
    obtain ⟨w213323, w254759, w206190, w557112, w700477⟩ := w888500.w156529 hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have w055743 : p.2 = 0 := by omega
      rw [ha, w055743] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := w213323.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix w213323 from rfl, ← RingHom.map_det, w557112, map_one]
    have w609581 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := w700477 i j
      have e : ((γ i j : 𝓞 L) : L) = ((w213323 i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have w023342 : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.w858857 v * γ) i j : 𝓞 L) : L) = ((E.w858857 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.w858857 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := w609581 0 j
      have g2 := w609581 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have w570428 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.w858857 v i 0 : 𝓞 L) : L)
      have w646646 : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 w570428 (by linarith)]
    set H' : ℕ := 2 * E.H * (M + 1)
    have w801172 : 1 ≤ H' := by
      have := E.one_le
      simp only [H']; nlinarith
    have hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (w023342 v i j).trans (by simp [H'])
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      simp [γ, w254759, w206190]
    have w325487 : E.w932892 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
    have key := base (w888500.move h E γ hγ H' w801172 hb) (w888500.w299417 E γ hγ H' w801172 hb w325487)
    rw [w888500.w390476 E γ hγ H' w801172 hb w325487, hcol, w888500.w313506, w888500.w034207,
      w888500.w289700] at key
    have w844882 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have w463900 := w888500.w381686 (b := (E.w492462 : ℝ) + 1) hH w844882 (by linarith)
    have w774704 : w357961.ht p = Real.log M := by simp [w357961.ht, M]
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.w492462 : ℝ) + 1)) + Real.log M :=
      add_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg w844882)
    have t1 := mul_le_mul_of_nonneg_left w463900 (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w916902 hsq) hl
    rw [w774704]
    nlinarith

theorem w172953 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w045862 w809109 :=
  w888500.w172953 h

end v166225

end w883580.Field

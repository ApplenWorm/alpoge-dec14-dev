module
public import P.M41127
public import P.M30320
public import P.M40442
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766.w913717

open w883580 w357961 w357961.w080701 w903466

theorem w808165 {w : w883580.w178017} {S : w816080} {Q Q₂ q : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 S Q a) (J₂ : w.w514595 S Q₂ a) {B : w131897 → ZMod Q} {X : w131897 → ZMod q}
    {D : w131897 → ZMod Q₂} (hBX : w369767 (v908891 B X)) (hD : w369767 D) (w793388 : Indep D (v908891 B X))
    (hQ₂ : 4 * (Q : ℝ) ≤ S.τ * Q₂) (hcard : (Q₂ : ℝ) ≤ Real.exp S.T) (w071167 : 4 * (q : ℝ) ≤ Q) {o : ℝ}
    (hip : w530770 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B) ≤ o) :
    w369767 (v908891 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) X) ∧
      dist (w831599 X (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B))
        (w831599 X (J₂.Y (v156606 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) (w136914 X)) ⊞₂
          w851296 w.A.tow058570 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)))) ≤
        (70 * S.e + 20 * w176568 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) +
          Real.sqrt (2 * o + 2 * (70 * S.e + 20 * w176568 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) *
            Real.sqrt (Real.log Q)) := by
  classical
  set V : w131897 → ZMod Q := v156606 B (w136914 X) with w885043
  set B₂ : w131897 → ZMod Q₂ := fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂) with w718806
  set W : w131897 → ZMod Q₂ := v156606 D (w136914 V) with w591657
  set W' : w131897 → ZMod Q₂ := v156606 B₂ (w136914 X) with w793955
  have hB : w369767 B := ((w250976).1 hBX).1
  have hX : w369767 X := ((w250976).1 hBX).2.1
  have w553871 : Indep B X := ((w250976).1 hBX).2.2
  have hV : w369767 V := w369767.v206528 (w369767.w153800 hBX (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q)))
  have w737560 : w704569 V (v908891 B X) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    simp only [w885043, v156606, w136914, h.1, h.2]
  have w149565 : Indep D V := w793388.mono (fun _ _ h => h) w737560
  have w104274 : Indep D (w136914 V) := w793388.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [w136914, w737560 ω ω' h])
  have hW : w369767 W := w369767.v206528 (w369767.w153800 ((w250976).2 ⟨hD, hV, w149565⟩)
    (fun v : ZMod Q => (((v.val : ℤ)) : ZMod Q₂)))
  have w508596 : w369767 (v908891 D (v908891 B X)) := (w250976).2 ⟨hD, hBX, w793388⟩
  have w269331 : w369767 (v908891 B₂ (v908891 B X)) :=
    w369767.w153800 w508596 (fun w279451 : ZMod Q × ZMod q => (((w279451.1.val : ℕ)) : ZMod Q₂))
  have hB₂ : w369767 B₂ := ((w250976).1 w269331).1
  have w676984 : w369767 (v908891 B₂ X) := (w250976).2 ⟨hB₂, hX,
    ((w250976).1 w269331).2.2.mono (fun _ _ h => h) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; exact h.2)⟩
  have hW' : w369767 W' := w369767.v206528 (w369767.w153800 w676984 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₂)))
  have hτ := S.w282656
  have he := S.w126749
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w173544 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have w480655 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hunit : dist (J₂.Y W ⊞₂ w851296 w.A.tow058570 D) (J.Y V ⊞₂ w851296 w.A.tow058570 D) ≤ 50 * S.e := by
    refine w920300.v476208.w991921 w J₂ J (w856897 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hD.1 (by simpa [ZMod.card] using hcard) hV w149565.symm (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hW ?_
    have w069565 := w401992 (X := D) (V := w136914 V) hD w104274 (m := Q) (fun ω => by
      have h1 : ((V ω).val : ℝ) < Q := by exact_mod_cast ZMod.val_lt (V ω)
      simp only [w136914]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q : ℝ) / Q₂ ≤ S.τ / 4 := by
      rw [div_le_div_iff₀ w173544 (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (w069565.trans hle)
    simp [w136914, W]
  have w472331 : dist (J₂.Y W) (J₂.Y W') ≤ 20 * S.e + 20 * w176568 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    refine w178017.w514595.w979577 w J₂ J₂ hW hW' ?_ ?_
    · rw [div_le_iff₀ w332728]; linarith
    · have w179205 : Indep B (w136914 X) := w553871.mono (fun _ _ h => h) (fun ω ω' h => by simp only [w136914, h])
      have w069565 := w401992 (X := B) (V := w136914 X) hB w179205 (m := q) (fun ω => by
        have h1 : ((X ω).val : ℝ) < q := by exact_mod_cast ZMod.val_lt (X ω)
        simp only [w136914]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
      refine le_trans ?_ w069565
      unfold v780494
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro w713276
      apply hω
      have hne' : (((v156606 B (w136914 X) ω).val : ℤ)) = ((B ω).val : ℤ) + ((X ω).val : ℤ) := w713276
      have w012486 : W ω = W' ω := by
        show D ω + ((((v156606 B (w136914 X)) ω).val : ℤ) : ZMod Q₂) =
          (D ω + (((B ω).val : ℕ) : ZMod Q₂)) + (((X ω).val : ℤ) : ZMod Q₂)
        rw [hne']
        push_cast
        ring
      show (((W ω).val : ℤ)) = ((W' ω).val : ℤ)
      rw [w012486]
  have w046396 : dist (J₂.Y W ⊞₂ w851296 w.A.tow058570 D) (J₂.Y W' ⊞₂ w851296 w.A.tow058570 D) ≤
      20 * S.e + 20 * w176568 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T :=
    by
      refine (w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact w472331
  have hd : dist (J.Y V ⊞₂ w851296 w.A.tow058570 D) (J₂.Y W' ⊞₂ w851296 w.A.tow058570 D) ≤
      70 * S.e + 20 * w176568 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    have := dist_triangle (J.Y V ⊞₂ w851296 w.A.tow058570 D) (J₂.Y W ⊞₂ w851296 w.A.tow058570 D)
      (J₂.Y W' ⊞₂ w851296 w.A.tow058570 D)
    rw [dist_comm] at hunit
    linarith
  have hXD : w369767 (v908891 X D) := (w250976).2 ⟨hX, hD,
    (w793388.mono (fun _ _ h => h) (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2)).symm⟩
  have w233864 : Indep B (v908891 D X) := (Indep.v084743 w793388 w553871).2
  have w762869 : Indep B (v908891 X D) := w233864.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hU : w369767 fun ω => (B ω, X ω, D ω) := (w250976).2 ⟨hB, hXD, w762869⟩
  have w741467 : v050344 (v908891 B X) (J.Y V) := v050344.mono (J.fix V hV) w737560
  have w238949 : v050344 (v908891 B₂ X) (J₂.Y W') := v050344.mono (J₂.fix W' hW') (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [W', v156606, w136914, h.1, h.2])
  have w237077 := w920300.v476208.w037057 w.A hU (fun b : ZMod Q => (((b.val : ℕ)) : ZMod Q₂))
    (J.mean V hV) w741467 (J₂.mean W' hW') w238949 hd hip
  have w252779 : H B = Real.log Q := by rw [w369767.H hB, ZMod.card]
  rw [w252779] at w237077
  exact ⟨w676984, w237077.2.1⟩

end w920300.w614766.w913717

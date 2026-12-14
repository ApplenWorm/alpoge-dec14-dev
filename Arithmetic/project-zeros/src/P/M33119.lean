module
public import P.M23050
public import P.M38826
public import P.M12812
public import P.M07095
public import P.M01803

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem w369431 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w890194 : w551197 w sc q p} {w846571 : w551197 w sc q' ((1 - lam) • g')} {w735937 : w551197 w sc q ((1 - lam) • g)}
    (w637320 : w648824.w464626 w890194) (w155733 : w648824.w464626 w846571) (w031326 : w648824.w464626 w735937)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w890194.Y Z ⊞₂ lam • w851296 w.A.tow058570 X') (w846571.Y X' ⊞₂ w735937.Y Z) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT := H.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  set x := sc.T ^ (1 / 2000 : ℝ) with hx
  have hxs : x ≤ s := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg w404670.le _
  have w154330 : 1 ≤ Real.log sc.T := by
    have he : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9, sc.w487912]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hx1 : x + 1 ≤ s := by linarith [H.w654594]
  set Q : ℕ := ⌈Real.exp x⌉₊ with w880091
  have w332728 : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos x)
  haveI : NeZero Q := ⟨w332728.ne'⟩
  have w146387 : Real.exp x ≤ (Q : ℝ) := Nat.le_ceil _
  have w376242 : (Q : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have w328297 : x ≤ Real.log Q :=
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos x) w146387
  have w109546 : Real.log Q ≤ s := by
    have w307765 : (0 : ℝ) < Q := by exact_mod_cast w332728
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    have h3 : (Q : ℝ) ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]
      nlinarith
    have h4 : Real.log Q ≤ x + 1 := by
      have h5 := Real.log_le_log w307765 h3
      rwa [Real.log_exp] at h5
    linarith
  obtain ⟨J⟩ := (H.w746093 top H.w321324.2.2.2 H.tiles.2.2.2 fun _ _ => le_rfl).1 Q w328297 w109546
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.w654244
    rw [h] at h1
    simp at h1
  have hw := sc.w694196 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
  have w722820 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have w156420 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (b m)) → (∀ m μ, b m μ ≤ top m μ) →
      w081091 sc.n b b ≤ s := by
    intro b w367314 hbt
    calc w081091 sc.n b b ≤ sc.n * Real.log sc.Y :=
          w957713 w367314 (fun m μ => (hbt m μ).trans (J.le_one m μ)) w722820 fun m μ h => by
            have h' : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hbt m μ).trans h0.le) zero_le)
            obtain ⟨h1, h2⟩ := J.supp m μ h'
            exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩
      _ ≤ s := hT.2.1
  have hft : ∀ m μ, (1 - lam) * g' m μ ≤ top m μ := fun m μ => le_trans le_add_self (H.le_top m μ)
  have hgp := w156420 p H.w321324.1.1 fun m μ => le_trans le_self_add (H.le_top m μ)
  have hgf := w156420 ((1 - lam) • g') (fun m => (H.w321324.2.2.1.1 m).const_smul (1 - lam)) fun m μ => hft m μ
  have hgh := w156420 ((1 - lam) • g) (fun m => (H.w321324.2.1.1 m).const_smul (1 - lam)) fun m μ =>
    le_trans (mul_le_mul_of_nonneg_left (H.w131021 m μ) zero_le) (hft m μ)
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : w551197 w sc q₀ b), w648824.w464626 ζ →
      w081091 sc.n b b ≤ s → ∀ X : w131897 → ZMod q₀, w369767 X → w225675 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.w803044 X hX)).2
    have w836543 : 1 / sc.T ≤ 1 := (div_le_one w404670).2 w857782
    have hs1 : 1 ≤ s := Real.one_le_rpow w857782 (by norm_num)
    have hn := w603083 (ζ.Y X)
    nlinarith
  have w512847 : w369767 Z := w369767.v206528 (E := Z) (E' := X') w437781
  have hX' : w369767 X' := w369767.snd (E := Z) (E' := X') w437781
  have w539763 : Real.log q' ≤ s := by
    have w492324 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have h1 : (q' : ℝ) ≤ q := by nlinarith [H.qq]
    exact (Real.log_le_log w492324 h1).trans (H.w147868.trans hxs)
  have hF : w225675 (lam • w851296 w.A.tow058570 X') ≤ s := by
    rw [w889675]
    have h1 : w225675 (w851296 w.A.tow058570 X') ≤ √s := w883580.w850479 w.A.tow058570 hX' id w539763
    have hs1 : 1 ≤ s := Real.one_le_rpow w857782 (by norm_num)
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.w084376
    have h5 := w603083 (w851296 w.A.tow058570 X')
    have w911673 := lam.2
    nlinarith
  have hp := hcell w890194 w637320 hgp Z w512847
  have hf := hcell w846571 w155733 hgf X' hX'
  have hh := hcell w735937 w031326 hgh Z w512847
  have hA := w883580.w175431.w156876 (w890194.Y Z) (lam • w851296 w.A.tow058570 X')
  have hB := w883580.w175431.w156876 (w846571.Y X') (w735937.Y Z)
  have hd := w883580.w494834 (w890194.Y Z ⊞₂ lam • w851296 w.A.tow058570 X') (w846571.Y X' ⊞₂ w735937.Y Z)
  have hfin : 7 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add w404670]
      norm_num
    have w754179 : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have w238474 : (7 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have w694113 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [w694113]
      norm_num
    have hs0 : 0 ≤ s := Real.rpow_nonneg w404670.le _
    rw [hsplit]
    nlinarith
  linarith

end w920300.v193216.w523470.w405892

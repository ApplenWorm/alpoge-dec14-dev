module

public import P.M48366
public import P.M08298
public import P.M12812
public import P.M07095
public import P.M01803

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem w525761 (w663229 : θ ≤ 1) (hT : w841544 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (w019837 : w.w514595 sc Q (fun m μ => min (a m μ) θ)) (w113563 : w.w514595 sc Q (fun m μ => a m μ - θ))
    {w872185 : w551197 w sc q (fun m μ => min (a m μ) θ)} {w791017 : w551197 w sc q' (fun m μ => a m μ - θ)} (w124710 : w464626 w872185) (w446229 : w464626 w791017)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w872185.Y Z ⊞₂ θ • w851296 w.A.tow058570 X') (w791017.Y X') ≤ sc.T ^ (1 / 100 : ℝ) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow w857782 (by norm_num)
  have w156420 : ∀ {b : ℕ → ℝ → ℝ≥0} {Q₀ : ℕ} [NeZero Q₀], w.w514595 sc Q₀ b → w081091 sc.n b b ≤ s := by
    intro b Q₀ _ J
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h1 := sc.ω.w654244
      rw [h] at h1
      simp at h1
    have hw := sc.w694196 P hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
    have w722820 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
    calc w081091 sc.n b b ≤ sc.n * Real.log sc.Y :=
          w957713 J.w321324.1 J.le_one w722820
            (fun m μ h => ⟨(J.supp m μ h).1, (J.supp m μ h).2.trans_le (hw.1.trans hw.2)⟩)
      _ ≤ s := hT.2.1
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : w551197 w sc q₀ b), w464626 ζ →
      w081091 sc.n b b ≤ s → ∀ X : w131897 → ZMod q₀, w369767 X → w225675 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.w803044 X hX)).2
    have w836543 : 1 / sc.T ≤ 1 := (div_le_one w404670).2 w857782
    have hn := w603083 (ζ.Y X)
    nlinarith
  have w512847 : w369767 Z := w369767.v206528 (E := Z) (E' := X') w437781
  have hX' : w369767 X' := w369767.snd (E := Z) (E' := X') w437781
  have w539763 : Real.log q' ≤ s := by
    have w492324 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
    have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have w480655 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (q' : ℝ) ≤ Q := by nlinarith
    exact (Real.log_le_log w492324 h1).trans w869645
  have hF : w225675 (θ • w851296 w.A.tow058570 X') ≤ s := by
    rw [w889675]
    have h1 : w225675 (w851296 w.A.tow058570 X') ≤ √s :=
      w883580.w850479 w.A.tow058570 hX' id w539763
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast w663229
    have h5 := w603083 (w851296 w.A.tow058570 X')
    have w911673 := θ.2
    nlinarith
  have hm := hcell w872185 w124710 (w156420 w019837) Z w512847
  have hr := hcell w791017 w446229 (w156420 w113563) X' hX'
  have w046396 := w883580.w175431.w156876 (w872185.Y Z) (θ • w851296 w.A.tow058570 X')
  have hd := w883580.w494834 (w872185.Y Z ⊞₂ θ • w851296 w.A.tow058570 X') (w791017.Y X')
  have hfin : 5 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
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
    have w238474 : (5 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have w694113 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [w694113]
      norm_num
    rw [hsplit]
    nlinarith
  linarith

end w920300.w648824.w523470

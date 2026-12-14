import P.M74285

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w135819

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

theorem w821104 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : w626514 p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : w131897 → ZMod Q} (hA : w369767 A) (hB : w369767 B)
    (hAB : v780494 (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • w851296 W A) (l • w851296 W B) ≤ 1 := by
  have w513829 : 16 ≤ J := by nlinarith [hN.w536605.2.1, hN.w536605.2.2]
  have w846345 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w513829 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have w551961 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := w963759 (x := fun E : w131897 → ZMod Q => l • w851296 W E) (w315389 w401404 l) (v171196.1 (w291415.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.w176568, mul_le_mul_of_nonneg_left hs hl]

end w135819

open w135819 in
theorem w069233 (w400991 : w544833) : w135819 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V w616812 hV E w087680 hat
  obtain ⟨g, w769639, w769206⟩ := w400991 w616812 w087680.1
  have w143549 : w369767 (w205776 g E) := w087680.w205776 g
  have w740315 : v780494 (fun ω => w205776 g E ω ≠ w398963 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ w398963 (p ^ j) V ω := (w087680.1.v908891 w616812.1).w966344 (by w539688)
    rw [← w769639]
    exact (w428642 g loc).trans_le hat
  have red : dist (w936722 Z x a l V) (Y E) = dist (w936722 Z x a l V) (Y (w205776 g E)) := by
    have w524152 : g • w936722 Z x a l V = w936722 Z x a l V := w348128 V _ g w769639
    rw [← hY.1 g E w087680, ← _root_.dist_smul g, w524152]
  rw [red, hY.2 _ w143549 (w181844.w838602 w769206 (w181844.w918754 _ _))]
  clear red hat
  generalize w205776 g E = E' at w143549 w740315 w769206
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = w398963 _ V ω → S (v908891 E' V ω) = V ω - w136914 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, w800729⟩, ha⟩ := hP (v908891 E' V) S w769206 fun ω => by
    have hm := hS.size.1
    have w573381 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = w398963 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [w136914]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - w136914 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, w181844.w009770, e, w398963, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (v908891 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have w745764 : w205776 h E' = E' := w999899 hT (w181844.w918754 _ _)
  have iX : Indep (x ∘ Z) (v908891 E' V) := w181844.w838602 w769206.symm fun _ _ e => congrArg x e
  obtain ⟨w871664, -⟩ := w181844.w447101 (V := w136914 E') hS.w405995 iX (by w539688)
  obtain ⟨w918499, -⟩ := w181844.w447101 (V := V) hS.w405995 iX (by w539688)
  have w399197 : w205776 h (v156606 (x ∘ Z) (w136914 E')) = v156606 (w205776 h (x ∘ Z)) (w136914 E') := by
    conv_rhs => rw [← w745764]
    rfl
  have w278090 : v780494 (fun ω => v156606 (w205776 h (x ∘ Z)) (w136914 E') ω ≠ v156606 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have w513829 : 1 ≤ J := by nlinarith [hN.w536605.2.1, hN.w536605.2.2]
    have w954857 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ w513829) (by norm_num)
    refine (w181844.w268309 w800729 w740315 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [v156606] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E')))) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) V)) ≤ d + 1 := by
    rw [w497732, smul_comm h l, w401404 h _ w871664, w399197]
    exact (w933315 _ _ _ _).trans (add_le_add ha
      (w821104 hN hS.size.2.2 (w399197 ▸ w871664.w205776 h) w918499 w278090))
  have f₁ : v050344 (v908891 Z E') (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))) :=
    w005887 (hS.fix.mono (w181844.w918754 _ _)) (w979112 ((w401404.v062926 w871664).mono (by w539688)) l)
  have f₂ : v050344 (v908891 Z V) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) V)) :=
    w005887 (hS.fix.mono (w181844.w918754 _ _)) (w979112 ((w401404.v062926 w918499).mono (by w539688)) l)
  have p₁ := w507686 w769206.symm (w181844.w918754 _ _) f₁
  rw [w542026 (w181844.w894535 E') (by w539688)] at p₁
  have p₂ := w507686 w769206.symm (w181844.w240671 _ _) f₂
  have p₃ := w622988 h (v908891 E' V) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E')))
  rw [hT, w348128 _ _ h hT] at p₃
  unfold w936722
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (w207485 _ _ _).trans hu

end w439130.E.w999802

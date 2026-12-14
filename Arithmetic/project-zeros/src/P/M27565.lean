module

public import P.M48366
public import P.M08298
public import P.M59365
public import P.M13521
public import P.M21759
public import P.M15472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem w135448 (w663229 : θ ≤ 1) (hT : w841544 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (w019837 : w.w514595 sc Q (fun m μ => min (a m μ) θ)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (w266869 : w.w514595 sc Q₂ (fun m μ => min (a m μ) θ)) {w872185 : w551197 w sc q (fun m μ => min (a m μ) θ)} (w124710 : w464626 w872185)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (v036057 w.A.tow058570 1 (w872185.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • w851296 w.A.tow058570 X' ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 X'))
      (w872185.Y Z ⊞₂ θ • w851296 w.A.tow058570 X') ≤ v670591 sc 2 := by
  classical
  have w512847 : w369767 Z := w369767.v206528 (E' := X') w437781
  have hX' : w369767 X' := w369767.snd (E := Z) w437781
  have hI : Indep Z X' := w369767.v255836 w437781
  have w857782 : (1 : ℝ) ≤ sc.T := by
    exact le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w985840 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)
    linarith
  have w071167 : (q : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ (q : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)
    linarith
  have w492324 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => w369767.v206528 (w369767.w153800 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV (fun d : ZMod q' => ((d.val : ℕ) : ZMod q)))
  have hf2 : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => w369767.v206528 (E' := fun o => (V o).2) hV
  let w597710 : w889322 w (ZMod q × ZMod q') := w062687 θ Prod.snd (w872185.tow889322.v663963 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hf1)
  let w253539 : w889322 w (ZMod q × ZMod q') := w062687 θ Prod.snd (w872185.tow889322.v663963 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have w752278 : w623087 w597710 w253539 (v670591 sc 2) := by
    intro V hV
    have w721042 : w369767 fun o => (V o).1 := hf2 V hV
    have w315701 : w369767 fun o => (V o).2 := w369767.snd (E := fun o => (V o).1) hV
    have w775326 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [w315701.H, ZMod.card]
      calc Real.log (q' : ℝ) ≤ Real.log Q := Real.log_le_log w492324 (w985840.trans w071167)
        _ ≤ _ := w869645
    have key := w293269 (a := fun m μ => min (a m μ) θ) (θ := θ) (fun m μ => min_le_right _ _) w663229 hQ w869645 hT w019837
      hQ₂ w435889 w266869 w124710 (β := fun o => (V o).2) w315701.1 w315701 w775326 w721042 (w369767.v255836 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) (fun d => by
        have w573381 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have : |(((d.val : ℕ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
        rw [this]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right w573381 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have w800729 : v156606 (fun o => (V o).1) ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [v156606]
    rw [w800729] at key
    exact key
  have h1 := w623087.v815277 1 Prod.fst Prod.snd w752278 (v908891 Z X') w437781
  have hx : v050344 Z (w872185.Y Z) := w872185.fix Z w512847
  have hx' : v050344 X' (θ • w851296 w.A.tow058570 X') := w889322.w750315 (w := w) θ X' hX'
  have h2 := w725601 (w := w) 1 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) w253539 (v908891 Z X') w437781 hI
    hx hx' (w872185.mean Z w512847) (w889322.w187570 (w := w) θ X' hX') rfl
  have e1 : (v815277 1 Prod.fst Prod.snd w597710).Y (v908891 Z X') =
      v036057 w.A.tow058570 1 (w872185.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • w851296 w.A.tow058570 X' ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 X') := rfl
  have e2 : w253539.Y (v908891 Z X') = w872185.Y Z ⊞₂ θ • w851296 w.A.tow058570 X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end w920300.w648824.w523470

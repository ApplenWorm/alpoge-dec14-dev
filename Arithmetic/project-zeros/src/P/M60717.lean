module
public import P.M23050
public import P.M59365
public import P.M13521
public import P.M21759
public import P.M15472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w681584 {T x : ℝ} (hT : 1 ≤ T)
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have w404670 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := w654594

theorem w096098 {T : ℝ} (hT : 4 ≤ T)
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (w679150 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w400209 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have w957931 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ w857782
  have w460386 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le w400209 w957931
  have w880555 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log w190203).symm
      _ ≤ _ := Real.exp_le_exp.mpr w679150
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, w109546, w328297⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, w900818, w941211⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul w460386 w957931 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right w109546 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have w089491 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) w957931).trans w328297
  have w038899 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) w957931
  have w307765 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) w089491
  have w206190 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ w857782 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have w884515 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left w206190 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast w307765, by exact_mod_cast (lt_of_lt_of_le w307765 (w038899.trans w900818)), ?_, w900818,
    w681584 w857782 w654594 w089491 w884515, w681584 w857782 w654594 (w089491.trans (w038899.trans w900818)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right w880555 (by positivity)).trans w328297

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem w132185 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w890194 : w551197 w sc q p} (w637320 : w648824.w464626 w890194)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (v036057 w.A.tow058570 2 (w890194.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • w851296 w.A.tow058570 X' ⊞₂
        (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X'))
      (w890194.Y Z ⊞₂ lam • w851296 w.A.tow058570 X') ≤ w648824.v670591 sc 2 := by
  classical
  have w749152 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w216720 : (4 : ℝ) ≤ sc.T := by linarith
  have w480655 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, w307765, w201064, w071167, w829011, ⟨w328297, w109546⟩, ⟨w900818, w941211⟩⟩ :=
    w096098 w216720 H.w654594 w480655 H.w147868
  haveI : NeZero Q := ⟨w307765.ne'⟩
  haveI : NeZero Q₂ := ⟨w201064.ne'⟩
  have w931132 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_self_add.trans (H.le_top j μ)
  have hsup := H.w746093 p H.w321324.1 H.tiles.1 w931132
  have J : w.w514595 sc Q p := (hsup.1 Q w328297 w109546).some
  have J₂ : w.w514595 sc Q₂ p := (hsup.1 Q₂ w900818 w941211).some
  have w512847 : w369767 Z := w369767.v206528 (E' := X') w437781
  have hX' : w369767 X' := w369767.snd (E := Z) w437781
  have hI : Indep Z X' := w369767.v255836 w437781
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)).trans H.qq
  have w985840 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)).trans hq
  have w772288 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)).trans w071167
  have w492324 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : w131897 → ZMod q × ZMod q', w369767 V →
      w369767 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) := by
    intro V hV
    have h := w369767.v206528 (w369767.w153800 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
      (fun d : ZMod q' => -((d.val : ℕ) : ZMod q)))
    simpa only [sub_eq_add_neg] using h
  have hf2 : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => w369767.v206528 (E' := fun o => (V o).2) hV
  let w597710 : w889322 w (ZMod q × ZMod q') :=
    w062687 lam Prod.snd (w890194.tow889322.v663963 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hf1)
  let w253539 : w889322 w (ZMod q × ZMod q') := w062687 lam Prod.snd (w890194.tow889322.v663963 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have w752278 : w623087 w597710 w253539 (w648824.v670591 sc 2) := by
    intro V hV
    have w721042 : w369767 fun o => (V o).1 := hf2 V hV
    have w315701 : w369767 fun o => (V o).2 := w369767.snd (E := fun o => (V o).1) hV
    have key := w648824.w293269 (a := p) (θ := lam) H.w614672 H.w084376 w071167 w109546 H.w350050 J w829011 w941211 J₂ w637320
      (β := fun o => (V o).2) w315701.1 w315701
      (by
        rw [w315701.H, ZMod.card]
        exact (Real.log_le_log w492324 (w985840.trans w772288)).trans w109546)
      w721042 (w369767.v255836 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
        have w573381 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
          push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
        rw [habs]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right w573381 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have w800729 : v156606 (fun o => (V o).1) ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [v156606, sub_eq_add_neg]
    rw [w800729] at key
    exact key
  have h1 := w623087.v815277 2 Prod.fst Prod.snd w752278 (v908891 Z X') w437781
  have hx : v050344 Z (w890194.Y Z) := w890194.fix Z w512847
  have hx' : v050344 X' (lam • w851296 w.A.tow058570 X') := w889322.w750315 (w := w) lam X' hX'
  have h2 := w725601 (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) w253539 (v908891 Z X')
    w437781 hI hx hx' (w890194.mean Z w512847) (w889322.w187570 (w := w) lam X' hX') rfl
  have e1 : (v815277 2 Prod.fst Prod.snd w597710).Y (v908891 Z X') =
      v036057 w.A.tow058570 2 (w890194.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • w851296 w.A.tow058570 X' ⊞₂
        (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X') := rfl
  have e2 : w253539.Y (v908891 Z X') = w890194.Y Z ⊞₂ lam • w851296 w.A.tow058570 X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end w920300.v193216.w523470.w405892

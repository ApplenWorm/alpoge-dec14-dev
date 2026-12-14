module

public import P.M51188
public import P.M13521
public import P.M62203
public import P.M38292

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w048479

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {σ Pl w776805 : Type}

theorem w331098 (e : w561867 Pl w776805 σ) {q' : σ → ℕ} :
    Function.Injective fun B : Box q' => (e.w011110 B, e.w130215 B) := by
  intro B B' h
  funext α
  have h1 := congrFun (congrArg Prod.fst h) α
  have h2 := congrFun (congrArg Prod.snd h) α
  simp only [w561867.w011110, w561867.w130215] at h1 h2
  by_cases hα : e.w417928 α
  · simpa [hα] using h2
  · simpa [hα] using h1

theorem w261433 [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ) {q' : σ → ℕ}
    [∀ α, NeZero (q' α)]
    (X : w131897 → Box q') (hX : w369767 X) :
    Indep (fun o => e.w011110 (X o)) (fun o => e.w130215 (X o)) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd (fun α => ¬ e.w417928 α) (fun α => ZMod (q' α))
  have hU : w369767 fun o => f (X o) := w063112.w523873 hX f
  have hI : Indep (fun o => (f (X o)).1) (fun o => (f (X o)).2) := (w250976.mp hU).2.2
  refine hI.mono ?_ ?_
  · intro o o' h
    funext α
    simp only [w561867.w011110]
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, hα⟩
  · intro o o' h
    funext α
    simp only [w561867.w130215]
    split_ifs with hα
    · exact congrFun h ⟨α, not_not.mpr hα⟩
    · rfl



theorem w505432 {w : w883580.w178017} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : w561867 Pl w776805 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (w158765 : a ≤ 2) {wi : ℤ} {Hn J ϖ : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (w119855 : 1 ≤ Hn) (w513829 : 4 ≤ J) (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π))
    (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (w845218 : 0 ≤ ϖ) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (t : ℝ≥0) (R : ℕ) (y : w889322 w (Box q)) (X : w131897 → Box (e.w342685 a q)) (hX : w369767 X) :
    w225675 ((e.w066707 hν wi t R ha y).Y X) ≤
      w225675 ((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.v049779 (ν v) y).Y fun o => e.ex a wi (X o)) +
        Real.sqrt (2 * Fintype.card Pl) * ϖ := by
  have h1 := w083398 (w := w) 1 e.w011110 e.w130215 (w331098 e)
    (w062687 1 (e.w898953 a wi) (v663963 (e.ex a wi) (e.w142416 ha wi)
      (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.v049779 (ν v) y))) X hX
    (w261433 e X hX)
  have hF : w225675 (w851296 w.A.tow058570 fun o => e.w898953 a wi (X o)) ≤
      Real.sqrt (2 * Fintype.card Pl) * ϖ := by
    have hL : Loc (fun o => e.w898953 a wi (X o)) := hX.1.comp (e.w898953 a wi)
    have hsq := w761826 (W := w.A.tow058570) hL
    have hH := e.w341888 ha w158765 hw hwH w119855 w513829 X hX w328243
    rw [← hϖ] at hH
    have h0 : 0 ≤ w225675 (w851296 w.A.tow058570 fun o => e.w898953 a wi (X o)) := w603083 _
    have hP : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq w845218, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ϖ]
  refine h1.trans ?_
  change w225675 ((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.v049779 (ν v) y).Y
      (fun o => e.ex a wi (X o)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w898953 a wi (X o)) ≤ _
  refine (w565168.w342624 _ _).trans ?_
  rw [w889675]
  simp only [NNReal.coe_one, one_mul]
  linarith

end w920300.w502244.w048479

module
public import P.M53687
public import P.M06101
public import P.M89781
public import P.M68071
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

theorem w172644 {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]
    (e : w561867 Pl w776805 σ) {N : σ → ℕ} [∀ α, NeZero (N α)] (P : Nat.Primes) (v : ℤ) (Z : w131897 → Box N)
    (w512847 : w369767 Z) :
    w.A.w420401 P (w851296 w.A.tow058570 (w201639 e Z)) ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 (w938815 e v Z)) =
      w.A.w420401 P (w851296 w.A.tow058570 Z) := by
  classical
  have w247376 : ∀ (π : Pl) (i : Fin 2), i ≠ 0 → ¬ e.w907039 (e (Sum.inl (π, i))) := by
    rintro π i hi ⟨π', h⟩
    have h' := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hi h'.2.symm
  have w483761 : ∀ j : w776805, ¬ e.w907039 (e (Sum.inr j)) := by
    rintro j ⟨π', h⟩
    exact Sum.inl_ne_inr (e.injective h)
  have w485237 : ∀ x : Pl ⊕ w776805, ¬ e.w907039 (w716979 e x) := by
    rintro (π | j)
    · exact w247376 π 1 (by decide)
    · exact w483761 j
  have hY : w369767 ((e.w381272 v) ∘ Z) := w357961.w080701.w369767.comp w512847 (e.w259327 v)
  have hT := ((w357961.w080701.w834876 (E := fun α o => (e.w381272 v) (Z o) α)).1 hY).2
  have w404670 := w883580.w645911 hT
    (A := fun α o => if e.w907039 α then (0 : ZMod (N α)) else (e.w381272 v) (Z o) α)
    (B := fun α o => if e.w907039 α then (e.w381272 v) (Z o) α else (0 : ZMod (N α)))
    (fun α o o' h => by simp only [h])
    (fun α o o' h => by simp only [h])
    (fun α => by
      by_cases hα : e.w907039 α
      · simp only [hα, if_true]
        exact w883580.w873154 0 (hT.1 α)
      · simp only [hα, if_false]
        exact (w883580.w873154 0 (hT.1 α)).symm)
  have w418712 : w357961.w080701.Indep (w201639 e Z) (w938815 e v Z) := by
    refine w404670.mono ?_ ?_
    · intro o o' h
      funext x
      have hx := congrFun h (w716979 e x)
      simp only [w485237 x, if_false] at hx
      show Z o (w716979 e x) = Z o' (w716979 e x)
      rw [← e.w034583 v (Z o) _ (w485237 x), ← e.w034583 v (Z o') _ (w485237 x)]
      exact hx
    · intro o o' h
      funext π
      have hx := congrFun h (e.up π)
      simp only [show e.w907039 (e.up π) from ⟨π, rfl⟩, if_true] at hx
      exact hx
  have w286148 : w357961.w080701.w704569 (w357961.w080701.v908891 (w201639 e Z) (w938815 e v Z)) Z := by
    intro o o' h
    exact Prod.ext (show w201639 e Z o = w201639 e Z o' by unfold w201639; rw [h])
      (show w938815 e v Z o = w938815 e v Z o' by unfold w938815; rw [h])
  have w194241 : w357961.w080701.w704569 Z (w357961.w080701.v908891 (w201639 e Z) (w938815 e v Z)) := by
    intro o o' h
    have h1 : w201639 e Z o = w201639 e Z o' := congrArg Prod.fst h
    have h2 : w938815 e v Z o = w938815 e v Z o' := congrArg Prod.snd h
    apply (e.w381272 v).injective
    funext α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        exact congrFun h2 π
      · rw [e.w034583 v (Z o) _ (w247376 π i hi), e.w034583 v (Z o') _ (w247376 π i hi)]
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        exact congrFun h1 (Sum.inl π)
    · rw [e.w034583 v (Z o) _ (w483761 j), e.w034583 v (Z o') _ (w483761 j)]
      exact congrFun h1 (Sum.inr j)
  rw [w357961.w080701.w405871 P w418712.1, w357961.w080701.w405871 P w418712.2.1, w357961.w080701.w405871 P w512847.1,
    ← (w357961.w080701.w878789 (W := w.A.res P) w418712).1]
  exact w357961.w080701.w715882 w286148 w194241

end w920300.v307400

import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w637084

private theorem w438735 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : w877358 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem w221478 {k F : Type} [Field k] [Field F] [Algebra k F] (P : w877358 k F)
    (n : ℤ) : v211053.v957260 (Finsupp.single P n : v211053 k F) = n := by
  simp [v211053.v957260, Finsupp.sum_single_index]

end w637084

open w637084 in
theorem w053682 : w536477 → w419132 → w703309 := by
  intro w114902 w926984 w257914 _ hPl _ _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hC hC' w251088
  have := hC
  have := hC'
  have : Nonempty (w877358 k F) := by
    have := w926984 k F
    infer_instance
  obtain P := Classical.arbitrary (w877358 k F)
  obtain ⟨P', hP', hU⟩ := (hPl k F k' F' hC hC' w251088).2 P
  set n : ℤ := ((2 * w236986 k F + 2 * w236986 k' F' : ℕ) : ℤ) with hn
  have h1 : ∀ (Q : w877358 k F) (Q' : w877358 k' F'), Q'.R.comap (algebraMap F F') = Q.R →
      (Finsupp.single P' n : v211053 k' F') Q' = (Finsupp.single P n : v211053 k F) Q := by
    intro Q Q' hQ
    by_cases hq : P = Q
    · subst hq
      simp [hU Q' hQ]
    · have hq' : P' ≠ Q' := by
        rintro rfl
        exact hq (w438735 (hP'.symm.trans hQ))
      simp [hq, hq']
  have h2 : ∀ Q' : w877358 k' F', (∀ Q : w877358 k F, Q'.R.comap (algebraMap F F') ≠ Q.R) →
      (Finsupp.single P' n : v211053 k' F') Q' = 0 := by
    intro Q' hQ
    have hq : P' ≠ Q' := by
      rintro rfl
      exact hQ P hP'
    simp [hq]
  have w214820 := w257914 k F k' F' hC hC' w251088 _ _ h1 h2
  have hF := w114902 k F (Finsupp.single P n) (by rw [w221478]; omega)
  have hF' := w114902 k' F' (Finsupp.single P' n) (by rw [w221478]; omega)
  rw [w221478] at hF hF'
  rw [w214820] at hF'
  omega

end w439130.w902588

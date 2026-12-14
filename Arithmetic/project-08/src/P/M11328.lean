module

public import P.M70360

@[expose] public section

noncomputable section

namespace w439130.w165611

private lemma w550775 {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hA : ∀ w : Fin n → K, A.mulVec w = 0 → w = 0) :
    ∃ B : Matrix (Fin n) (Fin m) K, B * A = 1 := by
  have hinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    have h : A.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hA _ h)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

private lemma w514723 {F : Type} [Field F] (E : Subfield F) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) (w : Fin n → E) (hw : A.mulVec w = 0) :
    (A.map (E.subtype : E →+* F)).mulVec (fun i => (w i : F)) = 0 := by
  ext i
  have := congrArg (fun x : Fin m → E => ((x i : E) : F)) hw
  simpa [Matrix.mulVec, dotProduct] using this

theorem w335497 : w830667 := by
  intro F _ E m n A v w573381 hAv w706694
  obtain ⟨w, hw0, hw⟩ : ∃ w : Fin n → E, w ≠ 0 ∧ A.mulVec w = 0 := by
    by_contra hcon
    obtain ⟨B, hB⟩ := w550775 A
      (fun w hw => by_contra fun h => hcon ⟨w, h, hw⟩)
    have w842139 : B.map (E.subtype : E →+* F) * A.map (E.subtype : E →+* F) = 1 := by
      rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
    apply w573381
    rw [← Matrix.one_mulVec v, ← w842139, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  obtain ⟨a, ha⟩ := w706694 _ (w514723 E A w hw)
  refine ⟨a, ?_, fun i => ?_⟩
  · rintro rfl
    apply hw0
    funext i
    have := congrFun ha i
    simpa using this
  · have := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact (w i).2

end w439130.w165611

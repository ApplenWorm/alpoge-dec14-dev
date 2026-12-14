module
public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

open Classical in
private lemma w278275 (w557215 : w954536) (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) :
    ∃ e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r := by
  have hW : C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] :=
    map_variableChange W C _
  have h := w557215 ℚ_[p] (W.baseChange ℚ_[p]) (C.baseChange ℚ_[p])
  rw [hW] at h
  exact h

open Classical in
private lemma w708849 (w752278 : w754216) (w118699 : w636956)
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r)
    (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    P ∈ w311478 (C • W) ↔ e P ∈ w311478 W := by
  cases P with
  | zero =>
    refine iff_of_true (w863802 _) ?_
    convert w863802 W
    exact map_zero e
  | some x y h =>
    have w713276 : e (.some x y h) ≠ 0 :=
      (map_ne_zero_iff e e.injective).2 (Affine.Point.some_ne_zero h)
    have hx := he _ (Affine.Point.some_ne_zero h)
    generalize e (.some x y h) = Q at w713276 hx ⊢
    cases Q with
    | zero => exact absurd rfl w713276
    | some X Y h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
      obtain ⟨w214820, w724807⟩ := w118699 p W C x y X _ hx rfl
      rw [w156266, w156266, not_iff_not, w724807]
      have hXY := w214820.1 h.1
      exact ⟨fun hs => w752278 p W X _ X Y hXY h'.1 hs (by simp),
        fun hs => w752278 p W X Y X _ h'.1 hXY hs (by simp)⟩

theorem w468729 : w553260 := by
  classical
  intro w557215 w752278 w118699 p _ W C
  obtain ⟨e, he⟩ := w278275 w557215 W C
  have himage : e '' w311478 (C • W) = w311478 W := by
    ext Q
    refine ⟨fun ⟨P, hP, hPQ⟩ => hPQ ▸ (w708849 w752278 w118699 W C e he P).1 hP,
      fun hQ => ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    rw [w708849 w752278 w118699 W C e he, e.apply_symm_apply]
    exact hQ
  rw [w111975, w111975, ← himage, ← AddSubgroup.index_map_equiv _ e, AddMonoidHom.map_closure]
  rfl

end w387988

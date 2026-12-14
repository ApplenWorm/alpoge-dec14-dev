module
public import P.M33740
public import P.M12844

@[expose] public section

namespace w439130.w611278.v160468.v668685

open MvPolynomial

noncomputable abbrev w526895 : Cone where
  θ := Unit
  η := Empty
  Φ := Unit
  A := Unit
  wt := Empty.elim
  I := ⊥
  w582376 _ hG _ := by rw [Ideal.mem_bot.1 hG, map_zero]; exact zero_mem _
  integral y := y.elim
  k₁ := 0
  W _ := 1
  w945878 _ := isWeightedHomogeneous_one _ _
  bound _ := ∅
  eqn _ _ := 0
  w399424 _ _ := zero_mem _
  Δ _ := 1
  w720922 _ := ⟨0, isWeightedHomogeneous_one _ _⟩
  w245440 _ := by simp
  span _ _ hG := by rw [Ideal.mem_bot.1 hG, mul_zero]; exact zero_mem _

variable (k : Type) [Field k] [CharP k 2]

noncomputable def w634773 : w526895.w807485 (v130188 k) where
  toBase := (renameEquiv ℤ (Equiv.sumEmpty Unit Empty)).toRingEquiv.toRingHom
  w076330 := (renameEquiv k (Equiv.sumEmpty Unit Empty)).toAlgHom
  w163762 := (renameEquiv ℤ _).surjective
  w411791 := (renameEquiv k _).surjective
  w990139 := (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv ℤ _).injective
  w330403 := by
    rw [Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv k _).injective
  w711992 G := map_rename _ _ G
  w261796 d c hc := by
    refine ⟨rename Sum.inl c, ?_, ?_⟩
    · have h : w526895.v668546 = 1 := by
        funext l
        rcases l with _ | l
        exacts [rfl, l.elim]
      rw [h]
      exact IsHomogeneous.rename_isHomogeneous hc
    · exact (rename_rename _ _ c).trans (rename_id_apply c)
  index := Function.Embedding.refl _
  w688782 _ _ := ()
  frame_eq _ _ := by simp
  w295366 _ := (map_one _).symm
  w376142 φ h := (h ⟨φ, rfl⟩).elim
  covers _ _ x _ _ := w220622 k x
  regular x _ _ := ⟨w549108 k _, (), by simp⟩

end w439130.w611278.v160468.v668685

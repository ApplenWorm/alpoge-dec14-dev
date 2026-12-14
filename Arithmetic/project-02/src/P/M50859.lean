import P.M47192

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.v211053

private lemma w095756 {K R : Type} [Field K] [CommRing R] [Algebra K R] (y : R)
    (hy : Algebra.adjoin K {y} = ⊤) (J : Ideal R) (p : Polynomial K) (hp : p ≠ 0)
    (w943276 : Polynomial.aeval y p ∈ J) : Module.Finite K (R ⧸ J) := by
  set z := Ideal.Quotient.mkₐ K J y
  have hz : IsIntegral K z := by
    refine (IsAlgebraic.isIntegral ⟨p, hp, ?_⟩)
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact w943276
  have htop : Algebra.adjoin K {z} = ⊤ := by
    rw [show ({z} : Set (R ⧸ J)) = Ideal.Quotient.mkₐ K J '' {y} by simp [z], Algebra.adjoin_image, hy,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K J
  have : Module.Finite K (Algebra.adjoin K {z}) := hz.fg_adjoin_singleton |> Module.Finite.iff_fg.mpr
  rw [htop] at this
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := K) (A := R ⧸ J)).toLinearEquiv

private lemma w550219 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (y : A) [Module.Finite (Algebra.adjoin K {y}) A] (I : Ideal A) (hI : I ≠ ⊥) : Module.Finite K (A ⧸ I) := by
  set S := Algebra.adjoin K {y}
  set J : Ideal S := I.comap (algebraMap S A)
  have w513829 : J ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxI (Algebra.IsIntegral.isIntegral x)
  obtain ⟨c, w277847, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w513829
  have w924030 : (c : A) ∈ Set.range (Polynomial.aeval (R := K) y) := by
    rw [← AlgHom.coe_range, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.2
  obtain ⟨p, hp⟩ := w924030
  set y' : S := ⟨y, Algebra.self_mem_adjoin_singleton K y⟩
  have hpc : Polynomial.aeval y' p = c := by
    apply Subtype.val_injective
    rw [← hp]
    exact (Polynomial.aeval_algHom_apply S.val y' p).symm
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hpc, map_zero])
  have hy' : Algebra.adjoin K {y'} = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Module.Finite K (S ⧸ J) := w095756 y' hy' J p hp0 (hpc ▸ w277847)
  have : I.LiesOver J := ⟨rfl⟩
  exact Module.Finite.trans (S ⧸ J) (A ⧸ I)

theorem w598478 : w972593 := by
  intro cells F _ g A I hA hI
  obtain ⟨-, w472461, w328243⟩ := hA
  have w886878 := cells.w930249.w811665 F g A
  obtain ⟨C, hC, -, w633072⟩ := w886878.1 w472461 w328243
  have w295639 : w541206.w371391 (2 * g + 1) (C.f (2 * g + 1)) :=
    (cells.w930249.w814691 F g C hC).2.1 _ (by omega)
  have hmem : C.f (2 * g + 1) ∈ A := w633072 ▸ Algebra.subset_adjoin ⟨_, rfl⟩
  obtain ⟨hfin, -⟩ := (w886878.2 C hC w633072).2.2 (2 * g + 1) ⟨_, hmem⟩ w295639 (by omega)
  exact w550219 (⟨_, hmem⟩ : A) I hI

end w439130.w705092.w494574.v211053

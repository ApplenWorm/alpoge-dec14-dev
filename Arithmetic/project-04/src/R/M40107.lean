import Mathlib
import R.M94334
import R.M30114
import R.M43716
import R.M66304
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w129261

variable {X Y : Scheme.{u}}

private theorem w787687 (s : w129261 X) (t : w129261 Y)
    (hlen : s.length = t.length)
    (w789389 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.v819118 a ≤ t.v819118 a := by
  refine s.w674453 (t.w604977 a) ?_
  rcases Nat.lt_or_ge (t.v819118 a) s.length with h | h
  · refine Or.inl ?_
    have hlt : t.v819118 a < t.length := by rw [← hlen]; exact h
    rcases t.w411124 a with hd | hd
    · intro hc
      exact hd ((w789389 _ h).1 hc)
    · exact absurd hd (not_le.mpr hlt)
  · exact Or.inr h

theorem w567221 (s : w129261 X) (t : w129261 Y)
    (hlen : s.length = t.length)
    (w789389 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.v819118 a = t.v819118 a := by
  refine le_antisymm (w787687 s t hlen w789389 a) ?_
  refine w787687 t s hlen.symm ?_ a
  intro i hi
  have hi' : i < s.length := by rw [hlen]; exact hi
  exact (w789389 i hi').symm

theorem w704704 (s : w129261 X) (t : w129261 Y)
    (hlen : s.length = t.length)
    (w789389 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.w728054 = t.w728054 := by
  funext j
  induction j with
  | zero =>
      rw [w253071, w253071]
      exact w567221 s t hlen w789389 0
  | succ j ih =>
      rw [w424783, w424783, ih]
      exact w567221 s t hlen w789389 _

private theorem w419809 (s : w129261 X) (t : w129261 Y)
    (hlen : s.length = t.length) (w596202 : s.w728054 = t.w728054) :
    s.w935166 ≤ t.w935166 := by
  by_contra hc
  push Not at hc
  have h1 : s.w728054 t.w935166 < s.length := s.w530093 hc
  have h2 : t.length ≤ t.w728054 t.w935166 := t.w415073
  rw [← w596202, ← hlen] at h2
  exact absurd h2 (not_le.mpr h1)

theorem w792450 (s : w129261 X) (t : w129261 Y)
    (hlen : s.length = t.length)
    (w789389 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.w935166 = t.w935166 := by
  have w596202 : s.w728054 = t.w728054 := w704704 s t hlen w789389
  exact le_antisymm (w419809 s t hlen w596202)
    (w419809 t s hlen.symm w596202.symm)

end w129261

private theorem w387552 {P Q : Scheme.{u}} (m : P ⟶ Q) [IsIso m] {V : Q.Opens}
    {U : P.Opens} (h : m ⁻¹ᵁ V = U) : (inv m) ⁻¹ᵁ U = V := by
  rw [← h, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem w087235 {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (D : A.IdealSheafData) :
    ∃ m : (D.comap (e ≫ π)).subscheme ⟶ (D.comap π).subscheme,
      IsIso m ∧ m ≫ (D.comap π).subschemeι = (D.comap (e ≫ π)).subschemeι ≫ e := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.w283845 e (D.comap π)

private theorem w273185 {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (Z D : A.IdealSheafData) :
    ∃ φ : (w745854 (e ≫ π) Z D).toScheme ⟶
        (w745854 π Z D).toScheme,
      IsIso φ ∧ φ ≫ w547425 π Z D
        = w547425 (e ≫ π) Z D ≫ e := by
  obtain ⟨μ, w402656, w210112⟩ := w087235 e π D
  have := w402656
  have hbase : ∀ T : Set B, ⇑μ.base ⁻¹' (⇑(D.comap π).subschemeι.base ⁻¹' T)
      = ⇑(D.comap (e ≫ π)).subschemeι.base ⁻¹' (⇑e.base ⁻¹' T) := by
    intro T
    have h := congrArg (fun m : (D.comap (e ≫ π)).subscheme ⟶ B => ⇑m.base ⁻¹' T) w210112
    simpa [Set.preimage_comp] using h
  have hsupp : (((Z.comap (e ≫ π)).support.compl : C.Opens) : Set C)
      = ⇑e.base ⁻¹' (((Z.comap π).support.compl : B.Opens) : Set B) := by
    have h1 : (((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)
        = ⇑π.base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)
        = ⇑(e ≫ π).base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    show (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)ᶜ
        = ⇑e.base ⁻¹' ((((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)ᶜ)
    rw [h1, h2, Set.preimage_compl]
    simp [Set.preimage_comp]
  have w181343 : ⇑μ.base ⁻¹' ((w745854 π Z D :
        ((D.comap π).subscheme).Opens) : Set ((D.comap π).subscheme))
      = ((w745854 (e ≫ π) Z D :
        ((D.comap (e ≫ π)).subscheme).Opens) : Set ((D.comap (e ≫ π)).subscheme)) := by
    rw [w913075, w913075, hbase, hsupp]
  have w028908 : μ ⁻¹ᵁ (w745854 π Z D)
      = w745854 (e ≫ π) Z D := TopologicalSpace.Opens.ext w181343
  have w976694 : (inv μ) ⁻¹ᵁ (w745854 (e ≫ π) Z D)
      = w745854 π Z D := w387552 μ w028908
  refine ⟨μ.resLE (w745854 π Z D) (w745854 (e ≫ π) Z D)
      w028908.ge, ?_, ?_⟩
  · refine ⟨(inv μ).resLE (w745854 (e ≫ π) Z D)
      (w745854 π Z D) w976694.ge, ?_, ?_⟩
    · rw [← cancel_mono (Scheme.Opens.ι (w745854 (e ≫ π) Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (Scheme.Opens.ι (w745854 π Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [w101388, w101388, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, w210112, ← Category.assoc]

theorem w138360 {A B : Scheme.{u}} (π : B ⟶ A) (D : A.IdealSheafData)
    [QuasiCompact (w547425 π ⊤ D)] :
    w138317 π ⊤ D = D.comap π := by
  have hs : (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) = ∅ := by
    simp
  have hsupp : ((((⊤ : A.IdealSheafData).comap π).support :
        TopologicalSpace.Closeds B) : Set B)
      = ⇑π.base ⁻¹' (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hc : ((((⊤ : A.IdealSheafData).comap π).support.compl : B.Opens) : Set B) = Set.univ := by
    show (((((⊤ : A.IdealSheafData).comap π).support : TopologicalSpace.Closeds B) : Set B))ᶜ
        = Set.univ
    rw [hsupp, hs]
    simp
  have hU : ((w745854 π ⊤ D : ((D.comap π).subscheme).Opens) :
      Set ((D.comap π).subscheme)) = Set.univ := by
    rw [w913075, hc, Set.preimage_univ]
  have hrange : ∀ g : (D.comap π).subscheme ⟶ (D.comap π).subscheme,
      Set.range ⇑g.base
        ⊆ Set.range ⇑(Scheme.Opens.ι (w745854 π ⊤ D)).base := by
    intro g
    rw [Scheme.Opens.range_ι, hU]
    exact Set.subset_univ _
  have : IsIso (Scheme.Opens.ι (w745854 π ⊤ D)) := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (w745854 π ⊤ D)) (𝟙 _)
      (hrange (𝟙 _)), ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (Scheme.Opens.ι (w745854 π ⊤ D)), Category.assoc,
      IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  rw [w583473, w101388,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem w625578 {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (e : C ⟶ B) [IsIso e] (π : B ⟶ A) (Z D : A.IdealSheafData)
    (w504583 : w718279 π Z) :
    w138317 (e ≫ π) Z D = (w138317 π Z D).comap e := by
  have : QuasiCompact (w547425 (e ≫ π) Z D) := inferInstance
  have : QuasiCompact (w547425 (e ≫ π) Z D ≫ e) := inferInstance
  obtain ⟨φ, w853780, w625630⟩ := w273185 e π Z D
  have := w853780
  have w441061 : (w547425 (e ≫ π) Z D ≫ e).ker
      = (w547425 π Z D).ker :=
    w680901 _ _ φ w625630
  have h2 := w375493 (w547425 (e ≫ π) Z D) e
  rw [w583473, w583473, ← h2, w441061]

end w947660

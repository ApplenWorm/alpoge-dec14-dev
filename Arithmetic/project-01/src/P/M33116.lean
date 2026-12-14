import P.M11862
import P.M10751

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194

namespace w042943

theorem w283196 (k F : Type) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [FiniteDimensional k F] (hk : (⊤ : IntermediateField ℚ k).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem v887503.mono {N : ℕ} {S T : Set (v506607 N)} (hST : S ⊆ T) {L : ℝ} {p q : v506607 N}
    (h : v887503 S L p q) : v887503 T L p q := by
  induction h with
  | refl p c hc => exact v887503.refl p c hc
  | step L p X a c hX w356625 ha hc _ ih =>
    exact v887503.step L p X a c hX (fun z hz => hST (w356625 z hz)) ha hc ih

end w042943

open w009046 w042943

theorem w029232 : w273732 := by
  intro w482950 hC hHG k _ _ _ N G hk w941003 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, w592256, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [w353932] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have w148780 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := w941003 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have w986768 : w450912 {y : v506607 (V.M + 1) | V.w884527 y} := by
    intro f hf w118556
    refine hG f hf fun z => ⟨(w118556 z).1, fun g hg => ?_⟩
    have h := (w118556 z).2 _ (w148780 g hg)
    rwa [aeval_map_algebraMap] at h
  have w232560 := hHG F V n hn w592256 w986768
  have hF : (⊤ : IntermediateField ℚ F).FG := w283196 k F hk
  obtain ⟨G', e, w154073, w442593, hfin⟩ := w482950 F V n hn hF w232560
  have w539228 := hfin F (IntermediateField.fg_top F F)
  have w579418 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e w154073).2.2 ((hfz.union w539228).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨w100318 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact w442593 ((key G' e w154073).1 ((hQ G' e w154073).2.1 w579418))

theorem w363586 : w763133 := by
  intro w482950 hC w209814 k _ _ _ N G H hk w941003 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, w592256, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [w353932] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have w148780 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := w941003 g (Or.inl hg)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 g hg
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, w761201⟩ := (hQP hx₀).2
  obtain ⟨e, he⟩ := w941003 h (Or.inr hH)
  have w223575 : map (algebraMap k F) h ∉ V.ideal := fun hm => w761201 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  have hsub : {y : v506607 (V.M + 1) | V.w884527 y} ⊆ {y | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} := by
    intro y hy
    refine ⟨hy.1, fun g hg => ?_⟩
    have h := hy.2 _ (w148780 g hg)
    rwa [aeval_map_algebraMap] at h
  have w245098 : w910908 {y : v506607 (V.M + 1) | V.w884527 y}
      {y | aeval y (map (algebraMap k F) h) = 0} := by
    intro p hp q hq hch
    rcases hG p (hsub hp) q (hsub hq) fun ε hε => (hch ε hε).imp fun L hL =>
        ⟨hL.1, w042943.v887503.mono hsub hL.2⟩ with hc | ⟨w057951, w863564⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, ?_⟩
      · change aeval p (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact w057951 h hH
      · change aeval q (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact w863564 h hH
  have w232560 := w209814 F V n e _ hn w592256 (he.map _) w223575 w245098
  have hF : (⊤ : IntermediateField ℚ F).FG := w283196 k F hk
  obtain ⟨G', e, w154073, w442593, hfin⟩ := w482950 F V n hn hF w232560
  have w539228 := hfin F (IntermediateField.fg_top F F)
  have w579418 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e w154073).2.2 ((hfz.union w539228).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨w100318 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact w442593 ((key G' e w154073).1 ((hQ G' e w154073).2.1 w579418))

end w439130.w772194

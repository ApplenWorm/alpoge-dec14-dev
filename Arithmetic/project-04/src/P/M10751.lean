import P.M45419

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194

namespace w009046

theorem w100318 {F : Type} [Field F] (V : w475708 F)
    {x : Fin (V.M + 1) → F} (hx : x ≠ 0)
    (h : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e → g ∈ V.ideal →
      aeval x g = 0) : V.w884527 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem w353932 {F : Type} [Field F] {m : ℕ} (h : m = m) (g : MvPolynomial (Fin m) F) :
    rename (Fin.cast h) g = g := by
  have hc : (Fin.cast h : Fin m → Fin m) = id := funext fun i => Fin.ext rfl
  rw [hc, rename_id]
  rfl

end w009046

open w009046 in
theorem w413658 : w130492 := by
  intro w482950 hC hHG k _ _ _ N G w941003 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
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
  obtain ⟨w046262, m, ω, hω, hreg⟩ := hHG F V n hn w592256 w986768
  have w232560 : w776944 F V.v777681 n := ⟨w046262, m, ω, hω, fun i O hO => hreg i O hO.1⟩
  obtain ⟨G', e, w154073, w442593, w844253⟩ := w482950 F V n hn w232560 F
  refine w442593 ((key G' e w154073).1 fun x hx => w844253 x.rep ?_)
  exact w100318 V x.rep_nonzero fun g e' hg hgV => (key g e' hg).2 hgV x hx

end w439130.w772194

import P.M45419
import P.M92108
import P.M01392

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580 w439130.w772194.w631018

namespace w439130.w772194

theorem w169330 (w743664 : w372573) {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : v827334 k K) {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (π : X' ⟶ X) (J : X.IdealSheafData)
    (hR : ∃ ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X,
      (∀ b, IsOpenImmersion (ι b) ∧
        ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.w667821 b))) ∧
        Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η) ∧
      (∀ x : X, ∃ b q, (ι b).base q = x) ∧
      ∀ b c (q : PrimeSpectrum (Y.w667821 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
        (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉ q.asIdeal)
    (hπ : w947660.w718279 π J) (w713276 : Nonempty X') :
    ∃ (Y' : v827334 k K) (η' : Spec (CommRingCat.of K) ⟶ X'),
      (∃ ι' : ∀ b, Spec (CommRingCat.of (Y'.w667821 b)) ⟶ X',
        (∀ b, IsOpenImmersion (ι' b) ∧
          ι' b ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y'.w667821 b))) ∧
          Spec.map (CommRingCat.ofHom (Y'.w667821 b).val.toRingHom) ≫ ι' b = η') ∧
        (∀ x : X', ∃ b q, (ι' b).base q = x) ∧
        ∀ b c (q : PrimeSpectrum (Y'.w667821 b)), (∃ q', (ι' c).base q' = (ι' b).base q) ↔
          (⟨Y'.x c / Y'.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y'.w667821 b) ∉ q.asIdeal) ∧
      η' ≫ π = η ∧ ∀ b', ∃ b, Y.w667821 b ≤ Y'.w667821 b' := by
  obtain ⟨ι, hι, hcov, w330382⟩ := hR
  have hopen : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η :=
    fun b => (hι b).2.2
  obtain ⟨R, e, g, a, hga⟩ :=
    w743664 k K Y (fun b => w140899 J (ι b)) (w899835 ι hopen η hη w330382 J)
  have hne' : ∃ l, g l ≠ 0 := by
    obtain ⟨x'⟩ := w713276
    obtain ⟨i, q, hq⟩ := hcov (π.base x')
    have := hopen i
    have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
    obtain ⟨l, -, -, -, -, -, hl⟩ := w341659 hπ (hga i).2 hx
    refine ⟨l, fun h => hl (Subtype.ext ?_)⟩
    rw [(hga i).1 l, h, zero_div]
    rfl
  obtain ⟨G, hG⟩ := w164239 (fun b => w140899 J (ι b)) g a (fun b => (hga b).1)
    (fun b => (hga b).2) hne'
  refine ⟨G.v452872,
    Spec.map (CommRingCat.ofHom (G.v452872.w667821 0).val.toRingHom) ≫ w700387 hπ ι G hG 0,
    ⟨w700387 hπ ι G hG, fun j => ⟨w347536 hπ ι hopen G hG j,
      w174981 hπ ι G hG (fun b => (hι b).2.1) j,
      w034982 hπ ι η hη G hG j⟩,
    w351587 hπ ι hopen G hG hcov, w571192 hπ ι hopen η hη w330382 G hG⟩,
    ?_, fun j => ⟨G.w023087 j, G.w141775 j⟩⟩
  rw [Category.assoc, w611404, w233699, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact hη (G.w023087 0)

theorem w801455 : w062593 := by
  intro w743664 k K _ _ _ Y X X' f π J hR hπ w713276
  obtain ⟨ι, η, hR'⟩ := hR
  obtain ⟨Y', η', ⟨ι', hR''⟩, -, -⟩ := w169330 w743664 Y f η π J ⟨ι, hR'⟩ hπ w713276
  exact ⟨Y', ι', η', hR''⟩

end w439130.w772194

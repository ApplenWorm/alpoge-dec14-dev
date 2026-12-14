import P.M30476
import P.M97044

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : v827334 k K}

def w233699 (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (G : w941028 Y)
    (j : Fin (G.v452872.M + 1)) : Spec (CommRingCat.of (G.v452872.w667821 j)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (G.w141775 j)).toRingHom) ≫ ι (G.w023087 j)

theorem w393858 (G : w941028 Y) (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : G.a i l ≠ 0 := fun h =>
  G.w914958 i l (by rw [h]; rfl)

theorem w972947 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (G : w941028 Y)
    (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.v452872.M + 1)) : w947660.w700544 (J.comap (w233699 ι G j)) := by
  refine w483271 J (ι (G.w023087 j)) (G.a (G.w023087 j)) (hG _) _
    (G.w029428 j) ?_ ?_
  · intro h
    apply G.w914958 (G.w023087 j) (G.w029428 j)
    have := congrArg Subtype.val h
    simpa using this
  · intro m
    refine ⟨⟨G.g m / G.g (G.w029428 j), G.w325236 j m⟩, Subtype.ext ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
      MulMemClass.coe_mul]
    rw [mul_comm]
    exact (G.v335169 _ _ _).symm

def w700387 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (G : w941028 Y)
    (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.v452872.M + 1)) : Spec (CommRingCat.of (G.v452872.w667821 j)) ⟶ X' :=
  (hπ.2 _ (w233699 ι G j) (w972947 ι G hG j)).exists.choose

theorem w611404 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (G : w941028 Y)
    (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.v452872.M + 1)) : w700387 hπ ι G hG j ≫ π = w233699 ι G j :=
  (hπ.2 _ (w233699 ι G j) (w972947 ι G hG j)).exists.choose_spec

theorem w347536 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : w947660.w718279 π J) (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (G : w941028 Y)
    (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b))) (j : Fin (G.v452872.M + 1)) :
    IsOpenImmersion (w700387 hπ ι G hG j) := by
  have := hopen (G.w023087 j)
  exact w699024 hπ (G.w141775 j) (hG _) (fun m => G.g m / G.g (G.w029428 j))
    (G.w325236 j) (G.w029428 j) (fun m => G.v335169 _ _ _) (G.w012691 j)
    (w393858 G _ _) (w611404 hπ ι G hG j)

theorem w532990 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η)
    (G : w941028 Y) (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b))) :
    w947660.w700544 (J.comap η) := by
  rw [← hη 0]
  refine w483271 J (ι 0) (G.a 0) (hG 0) _ 0 (G.w914958 0 0) ?_
  intro m
  exact (isUnit_iff_ne_zero.mpr (G.w914958 0 0)).dvd

theorem w034982 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η)
    (G : w941028 Y) (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.v452872.M + 1)) :
    Spec.map (CommRingCat.ofHom (G.v452872.w667821 j).val.toRingHom) ≫ w700387 hπ ι G hG j =
      Spec.map (CommRingCat.ofHom (G.v452872.w667821 0).val.toRingHom) ≫
        w700387 hπ ι G hG 0 := by
  have key : ∀ j, (Spec.map (CommRingCat.ofHom (G.v452872.w667821 j).val.toRingHom) ≫
      w700387 hπ ι G hG j) ≫ π = η := by
    intro j
    rw [Category.assoc, w611404, w233699, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact hη (G.w023087 j)
  exact w033127 hπ (w532990 ι η hη G hG) (key j) (key 0)

theorem w174981 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (G : w941028 Y)
    (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b)))
    {f : X ⟶ Spec (CommRingCat.of k)}
    (hf : ∀ b, ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.w667821 b))))
    (j : Fin (G.v452872.M + 1)) :
    w700387 hπ ι G hG j ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (G.v452872.w667821 j))) := by
  rw [← Category.assoc, w611404, w233699, Category.assoc, hf, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

theorem w351587 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (G : w941028 Y) (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b)))
    (hcov : ∀ x : X, ∃ b q, (ι b).base q = x) (x' : X') :
    ∃ j q, (w700387 hπ ι G hG j).base q = x' := by
  have : ∀ b, IsOpenImmersion (ι b) := hopen
  obtain ⟨i, q, hq⟩ := hcov (π.base x')
  have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
  obtain ⟨l, W, w752705, hW, hxW, hC, -⟩ := w341659 hπ (hG i) hx
  have tr : ∀ (i' : Fin (Y.M + 1)) (l' : Fin (G.R + 1)) (j : Fin (G.v452872.M + 1))
      (_ : G.w023087 j = i') (_ : G.w029428 j = l') (hW' : W ≤ π ⁻¹ᵁ (ι i' ''ᵁ ⊤)),
      w101614 π (ι i') (G.a i') l' W hW' → ∃ q, (w700387 hπ ι G hG j).base q = x' := by
    intro i' l' j hj1 hj2 hW' hC'
    subst hj1 hj2
    exact ⟨_, (w862163 hπ (G.w141775 j) (hG _) _ (G.w325236 j) _
      (fun m => G.v335169 _ _ _) (G.w012691 j) (w393858 G _ _)
      (w611404 hπ ι G hG j) w752705 hW' hC' hxW).choose_spec⟩
  exact ⟨_, tr i l (G.index (i, l)) (by simp) (by simp) hW hC⟩

end w439130.w772194.w631018

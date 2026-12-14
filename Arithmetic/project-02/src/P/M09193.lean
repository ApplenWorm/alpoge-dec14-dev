import P.M55303

noncomputable section
namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry IntermediateField v861911

private theorem w648073 (b : w997902) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (σ : X.functionField →+* L) {p : Spec (.of L) ⟶ X} {f z} (h : v230335 p f z) (e : p = spec σ ≫ w470903 X) :
    σ f = z := by
  have v := ((b.w253152 X X.functionField (w470903 X)).2.2 L σ).2 f z
  erw [← e] at v
  obtain ⟨_, ⟨a, rfl, rfl⟩, rfl⟩ := v.1 h
  exact congrArg (fun φ => σ (φ.hom a)) (X.stalkClosedPointTo_fromSpecStalk (genericPoint X)).symm

private theorem v576370 {F : Type} [Field F] {C C' : w285463 F} (e : C'.field ≃ₐ[F] C.field) {f : C.X ⟶ C'.X}
    {g : C'.X ⟶ C.X} (hf : f ≫ C'.hom = C.hom) (hg : g ≫ C.hom = C'.hom)
    (hf' : w470903 _ ≫ f = spec (e : C'.field →+* C.field) ≫ w470903 _)
    (hg' : w470903 _ ≫ g = spec (e.symm : C.field →+* C'.field) ≫ w470903 _) : f ≫ g = 𝟙 _ := by
  have : IsDominant (w470903 C.X) := ⟨(dense_iff_closure_eq.2 (genericPoint_spec C.X)).mono
    (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩
  refine ext_of_isDominant_of_isSeparated C.hom (by simp [hf, hg]) (w470903 C.X) ?_
  rw [reassoc_of% hf', hg', ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    show (e : C'.field →+* C.field).comp e.symm = .id _ from RingHom.ext e.apply_symm_apply]
  simp

theorem w172067 : w404743 := fun b F _ C C' e => by
  obtain ⟨f, hf, hf'⟩ := b.w214483 F C C' e
  obtain ⟨g, hg, hg'⟩ := b.w214483 F C' C e.symm
  refine ⟨⟨f, g, v576370 e hf hg hf' hg', v576370 e.symm hg hf hg' hf'⟩, hf, fun x x' h => ?_⟩
  obtain ⟨r, hr⟩ := b.w957780 F C'
  let y : C'.v294081 := ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩
  have m (x : C'.v294081) (u) : u ∈ (r x).1 ↔ u ∈ w461946 x.v903378 := hr x ▸ Iff.rfl
  have l (u) (hu : u ∈ (r y).1) : e u ∈ w461946 x.v903378 ∧ (w784698 x.v903378 (e u) ↔ w784698 y.v903378 u) := by
    obtain ⟨u', h1, h2, h3, -⟩ := (b.w513425 C.X C'.X f).2 x.v903378 u ((m y u).1 hu)
    obtain rfl := w648073 b (e : C'.field →+* C.field) h1 hf'
    exact ⟨h2, h3⟩
  refine congrArg Subtype.val (r.injective (Subtype.ext (le_antisymm (fun u hu => (m _ _).2 ((h u).1 (l u hu).1))
    fun u hu => ((r y).1.mem_or_inv_mem u).elim id fun i => ?_)) : y = x')
  rcases eq_or_ne u 0 with rfl | u0
  · exact zero_mem _
  · simpa [m] using ((l _ i).2.1 ⟨by simpa, (l _ i).1, by simpa using (h u).2 ((m _ _).1 hu)⟩).2.2

end w439130.w285463.v296206

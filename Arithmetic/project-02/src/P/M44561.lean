import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter v861911 w919280

theorem w813811 {A B : Type} [CommRing A] [CommRing B] {i : A →+* B} (hi : i.FiniteType) {κ : ℚ →+* A}
    (hκ : Function.Surjective κ) : ∃ s : Finset B, ∀ (L : Type) [Field L] (φ φ' : B →+* L),
      (∀ g ∈ s, φ g = φ' g) → φ = φ' := by
  let _ := i.toAlgebra
  obtain ⟨s, hs⟩ := hi.out
  refine ⟨s, fun L _ φ φ' h => RingHom.ext fun g => ?_⟩
  induction hs.ge (Algebra.mem_top (x := g)) using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap a =>
    obtain ⟨r, rfl⟩ := hκ a
    exact RingHom.congr_fun (Subsingleton.elim (φ.comp (i.comp κ)) (φ'.comp (i.comp κ))) r
  | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

theorem w081879 : w672784 := by
  intro hK Φ 𝒰 E _ K _ e p he p' q h h'
  obtain ⟨V, hA, hq, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.X.isBasis_affineOpens
    (show v586620 q ∈ (⊤ : Φ.X.Opens) from trivial)
  have hg : genericPoint Φ.X ∈ V := ((genericPoint_spec Φ.X).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq⟩
  obtain ⟨s, hs⟩ := w813811 (HasRingHomProperty.appLE @LocallyOfFiniteType (Φ.π ≫ Φ.b) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hA⟩ le_top) (κ := (Scheme.ΓSpecIso (.of ℚ)).inv.hom)
    (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective
  have w000881 : ∀ᶠ k in 𝒰, ∀ g ∈ s, ∃ z, v230335 (p k) (Φ.X.presheaf.germ V _ hg g) z ∧
      v230335 (p' k) (Φ.X.presheaf.germ V _ hg g) z := (eventually_all_finset s).2 fun g _ => by
    obtain ⟨u, hu⟩ := ((hK.w546907 Φ.X).2.2 V hg g _ hq).1
    obtain ⟨w, hw⟩ := he.1 (Scheme.stalkClosedPointTo q u)
    exact (((h.2 _ w).1 ⟨u, hu, hw.symm⟩).and ((h'.2 _ w).1 ⟨u, hu, hw.symm⟩)).mono fun k hk => ⟨_, hk⟩
  filter_upwards [w000881, (h.1 V).1 hq, (h'.1 V).1 hq] with k h1 h2 h3
  obtain ⟨φ, hφ⟩ := ((hK.w660601 _ V _).1 (p k)).1 h2
  obtain ⟨φ', hφ'⟩ := ((hK.w660601 _ V _).1 (p' k)).1 h3
  obtain rfl : φ = φ' := hs _ φ φ' fun g hgs => by
    obtain ⟨z, e1, e2⟩ := h1 g hgs
    exact (((hφ g).1 z).1 (((hK.w253152 _ _ _).2.1 V hg g z h2).1 e1)).trans
      (((hφ' g).1 z).1 (((hK.w253152 _ _ _).2.1 V hg g z h3).1 e2)).symm
  exact ((hK.w660601 _ V _).2 hA φ).unique (fun g => ((hφ g).1 _).2 rfl) fun g => ((hφ' g).1 _).2 rfl

end w439130.w285463.v296206

import P.M81012
import P.M99315

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : v827334 k K}

theorem w342272 {A C B : Subalgebra k K} (hAC : A ≤ C) (hCB : C ≤ B) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAC).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAC.trans hCB)).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem w571192 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η)
    (w330382 : ∀ b c (q : PrimeSpectrum (Y.w667821 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉ q.asIdeal)
    (G : w941028 Y) (hG : ∀ b, w140899 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j j' : Fin (G.v452872.M + 1)) (q : PrimeSpectrum (G.v452872.w667821 j)) :
    (∃ q', (w700387 hπ ι G hG j').base q' = (w700387 hπ ι G hG j).base q) ↔
      (⟨G.v452872.x j' / G.v452872.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.v452872.w667821 j) ∉
        q.asIdeal := by
  have w846707 : G.v452872.x j' / G.v452872.x j ≠ 0 := div_ne_zero (G.v452872.x_ne j') (G.v452872.x_ne j)
  constructor
  · rintro ⟨q', hq'⟩
    have := w347536 hπ ι hopen G hG j'
    let O := (w700387 hπ ι G hG j) ⁻¹ᵁ (w700387 hπ ι G hG j').opensRange
    have w966650 : q ∈ O := ⟨q', hq'⟩
    obtain ⟨_, ⟨s, rfl⟩, hqs, w290170⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := (O : Set (Spec (CommRingCat.of (G.v452872.w667821 j))))) w966650 O.2
    have hs : s ∉ q.asIdeal := hqs
    have hs0 : (s : K) ≠ 0 := fun h0 =>
      hs (by rw [show s = 0 from Subtype.ext h0]; exact q.asIdeal.zero_mem)
    let B : Subalgebra k K := G.v452872.w667821 j ⊔ Algebra.adjoin k {(s : K)⁻¹}
    have w496850 : G.v452872.w667821 j ≤ B := le_sup_left
    have w585401 : (s : K)⁻¹ ∈ B := le_sup_right (a := G.v452872.w667821 j) (Algebra.subset_adjoin rfl)
    have hunit : ∀ P : PrimeSpectrum B, Subalgebra.inclusion w496850 s ∉ P.asIdeal := by
      intro P hP
      apply P.isPrime.ne_top
      refine Ideal.eq_top_of_isUnit_mem _ hP
        (isUnit_iff_exists_inv.mpr ⟨⟨_, w585401⟩, Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact mul_inv_cancel₀ hs0
    let h := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w496850).toRingHom) ≫
      w700387 hπ ι G hG j
    have hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h =
        Spec.map (CommRingCat.ofHom (G.v452872.w667821 0).val.toRingHom) ≫
          w700387 hπ ι G hG 0 := by
      rw [← Category.assoc, ← Spec.map_comp]
      exact w034982 hπ ι η hη G hG j
    have hr : ∀ Q, ∃ q'', (w700387 hπ ι G hG j').base q'' = h.base Q := by
      intro Q
      have hP : PrimeSpectrum.comap (Subalgebra.inclusion w496850).toRingHom Q ∈
          (O : Set (Spec (CommRingCat.of (G.v452872.w667821 j)))) := w290170 (hunit Q)
      obtain ⟨q'', hq''⟩ := hP
      exact ⟨q'', hq''⟩
    obtain ⟨hAB, -⟩ := w794871 (A := G.v452872.w667821 j') (B := B)
      (w700387 hπ ι G hG j') _ (w034982 hπ ι η hη G hG j') h hh hr
    have w132991 : (G.v452872.x j' / G.v452872.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hAB (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := w105889 w496850 s w585401 (w036483 _ s) q hs
    intro ht
    have w351318 : Subalgebra.inclusion w496850
        (⟨G.v452872.x j' / G.v452872.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.v452872.w667821 j) ∈
          Q.asIdeal := by
      have hmem : (⟨G.v452872.x j' / G.v452872.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ :
          G.v452872.w667821 j) ∈ Q.asIdeal.comap (Subalgebra.inclusion w496850).toRingHom := hQ ▸ ht
      exact hmem
    apply Q.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ w351318
      (isUnit_iff_exists_inv.mpr ⟨⟨_, w132991⟩, Subtype.ext ?_⟩)
    simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ w846707
  · intro ht
    have := hopen (G.w023087 j)
    let B : Subalgebra k K := G.v452872.w667821 j ⊔ G.v452872.w667821 j'
    have w496850 : G.v452872.w667821 j ≤ B := le_sup_left
    have w771318 : G.v452872.w667821 j' ≤ B := le_sup_right
    have w132991 : (G.v452872.x j' / G.v452872.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact w771318 (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := w105889 w496850
      ⟨G.v452872.x j' / G.v452872.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ w132991
      (w761850 G.v452872 j j') q ht
    have w288007 : Y.w667821 (G.w023087 j) ≤ B := (G.w141775 j).trans w496850
    have w188122 : Y.w667821 (G.w023087 j') ≤ B := (G.w141775 j').trans w771318
    have w881476 : Y.w667821 (G.w023087 j) ⊔ Y.w667821 (G.w023087 j') ≤ B := sup_le w288007 w188122
    have w846563 : w947660.w700544 (J.comap
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w288007).toRingHom) ≫
          ι (G.w023087 j))) := by
      refine w483271 J (ι (G.w023087 j)) (G.a (G.w023087 j)) (hG _) _
        (G.w029428 j) ?_ ?_
      · intro h0
        apply G.w914958 (G.w023087 j) (G.w029428 j)
        have := congrArg Subtype.val h0
        simpa using this
      · intro m
        refine ⟨⟨G.g m / G.g (G.w029428 j), w496850 (G.w325236 j m)⟩, Subtype.ext ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
          MulMemClass.coe_mul]
        rw [mul_comm]
        exact (G.v335169 _ _ _).symm
    have e₁ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w496850).toRingHom) ≫
        w700387 hπ ι G hG j) ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w288007).toRingHom) ≫
            ι (G.w023087 j) := by
      rw [Category.assoc, w611404, w233699, ← Category.assoc,
        w342272]
    have e₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w771318).toRingHom) ≫
        w700387 hπ ι G hG j') ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w288007).toRingHom) ≫
            ι (G.w023087 j) := by
      rw [Category.assoc, w611404, w233699, ← Category.assoc,
        w342272,
        ← w342272 (le_sup_right : Y.w667821 (G.w023087 j') ≤
          Y.w667821 (G.w023087 j) ⊔ Y.w667821 (G.w023087 j')) w881476, Category.assoc,
        ← w361665 ι hopen η hη w330382, ← Category.assoc, w342272]
    have w214820 := w033127 hπ w846563 e₁ e₂
    refine ⟨(Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w771318).toRingHom)).base Q, ?_⟩
    have hq : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w496850).toRingHom)).base Q = q :=
      PrimeSpectrum.ext hQ
    rw [← hq]
    exact (congrArg (fun f => f.base Q) w214820).symm

end w439130.w772194.w631018

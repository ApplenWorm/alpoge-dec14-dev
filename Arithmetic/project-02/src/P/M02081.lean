module
public import P.M58599
public import P.M78543
public import P.M00263
public import P.M37463
public import P.M21218
public import P.M91231
public import P.M98188
public import P.M17597

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate
open NumberField IsDedekindDomain

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [w523590 k L] [CharZero k]

omit [IsAlgClosed k] [w523590 k L] [CharZero k] in
private theorem w309741.v782004 {x y : L} {G : k[X][Y]} (h : w309741 x y G) :
    Submodule.span k⟮x⟯ (Set.range fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) = ⊤ := by
  obtain ⟨pb, hgen, hdim⟩ := h.w722859
  have e : pb.dim = finrank k⟮x⟯ L := hdim.trans h.natDegree_eq
  have hs := pb.basis.span_eq
  rw [PowerBasis.coe_basis, hgen] at hs
  rw [← hs]
  congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e.symm j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e j, rfl⟩

theorem w309741.w864317 {x y : L} {G : k[X][Y]} (h : w309741 x y G) :
    ∃ T : Finset k, ∀ V : ValuationSubring k, (∀ a ∈ T, a ∈ V) →
      ∃ (w091031 w084172 : Type) (_ : Field w091031) (_ : Field w084172) (_ : Algebra w091031 w084172) (_ : IsAlgClosed w091031) (_ : w523590 w091031 w084172)
        (R : v760493 k L w091031 w084172), R.w946951 = V ∧
        (R.w012146 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) ∧ R.v967289 x ∧
        adjoin w091031 {R.v711957 x, R.v711957 y} = ⊤ ∧ w236986 k L = w236986 w091031 w084172 := by
  classical
  have w143865 : 0 < G.natDegree := h.v708298
  have hnk : (G.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 w143865.ne'
  have hxs : w903725 k x :=
    w847999 h.transcendental h.w477668 (by rw [← h.natDegree_eq]; exact hnk)
  have w477261 := h.v782004
  obtain ⟨T₁, hT₁⟩ := w652012 h.monic h.irreducible
  obtain ⟨T₂, hT₂⟩ := v760493.w723279 hxs w477261
  let T₀ : Finset k := G.support.biUnion fun j => (G.coeff j).support.image (G.coeff j).coeff
  refine ⟨T₀ ∪ T₁ ∪ T₂ ∪ {(G.natDegree : k)⁻¹}, fun V hV => ?_⟩
  have hc : ∀ j i, (G.coeff j).coeff i ∈ V := by
    intro j i
    by_cases hj : j ∈ G.support
    · by_cases hi : i ∈ (G.coeff j).support
      · exact hV _ (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image_of_mem _ hi⟩))))
      · rw [Polynomial.notMem_support_iff.1 hi]
        exact V.zero_mem
    · rw [Polynomial.notMem_support_iff.1 hj, Polynomial.coeff_zero]
      exact V.zero_mem
  have hinv : (G.natDegree : k)⁻¹ ∈ V := hV _ (by simp)
  let w091031 := IsLocalRing.ResidueField V
  have w777486 : IsAlgClosed w091031 := w179376 V
  let r : V →+* w091031 := IsLocalRing.residue V
  have hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hl : G ∈ lifts (mapRingHom (algebraMap V k)) := (lifts_iff_coeff_lifts G).2 fun j => by
    obtain ⟨q, hq⟩ := (mem_lifts (G.coeff j)).1 ((lifts_iff_coeff_lifts (f := algebraMap V k) _).2 fun i => ⟨⟨_, hc j i⟩, rfl⟩)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨G', hG', w624900, w575258⟩ := lifts_and_natDegree_eq_and_monic hl h.monic
  have hirr : Irreducible (G'.map (mapRingHom r)) :=
    hT₁ V.toSubring (fun a ha => hV a (by simp [ha])) G' hG' w091031 r
  obtain ⟨w084172, _, _, _, ξ, υ, hb⟩ := w196164 (w575258.map (mapRingHom r)) hirr
  have h' : w309741 x y (G'.map (mapRingHom (algebraMap V k))) := by rw [hG']; exact h
  obtain ⟨R, w410659, -, w072924, hxr, hyr, w453312⟩ :=
    w108055 V r IsLocalRing.residue_surjective hr₀ h' hb
  have hgen : adjoin w091031 {R.v711957 x, R.v711957 y} = ⊤ := by
    rw [hxr, hyr]
    exact hb.w477668
  have hfr := w453312.w320792 w072924 hgen
  have hnb : (G.natDegree : w091031) ≠ 0 := by
    intro h0
    have hu : (G.natDegree : V) * ⟨_, hinv⟩ = 1 :=
      Subtype.ext (by push_cast; exact mul_inv_cancel₀ hnk)
    have := congrArg r hu
    rw [map_mul, map_natCast, map_one] at this
    change (G.natDegree : w091031) * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have w718680 : w903725 w091031 (R.v711957 x) := by
    rw [hxr]
    refine w847999 hb.transcendental hb.w477668 ?_
    rw [← hb.natDegree_eq, w575258.natDegree_map, w624900]
    exact hnb
  have hprim := w453312.v965016 hxs w718680
  have w675291 : w236986 k L = w236986 w091031 w084172 :=
    hT₂ w091031 w084172 R hfr (fun a ha => by rw [w410659]; exact hV a (by simp [ha])) hprim
  exact ⟨w091031, w084172, inferInstance, inferInstance, inferInstance, w777486, inferInstance, R, w410659, hfr, hprim, hgen,
    w675291⟩

end

variable {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] [IsAlgClosed k] [w523590 k L] [IsGalois F k]

variable (k L) in
theorem w507144 {x : K} (hx : Transcendental F x) {I : Type} [Finite I] {κ : I → Type}
    [∀ i, Finite (κ i)] {u : ∀ i, κ i → K} (hu : ∀ i, LinearIndependent F (u i)) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S,
      ∃ (w091031 w084172 : Type) (_ : Field w091031) (_ : Field w084172) (_ : Algebra w091031 w084172) (_ : IsAlgClosed w091031) (_ : w523590 w091031 w084172)
        (R : v760493 k L w091031 w084172), R.v367619 l ∧ R.w920838 K ∧ R.v967289 (algebraMap K L x) ∧
        ∀ i, R.w808210 fun a => algebraMap K L (u i a) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨y, G, hG⟩ := w573733 k L hx
  obtain ⟨T, hT⟩ := hG.w864317
  have w477261 := hG.v782004
  choose w514675 w000959 using fun i =>
    v760493.w895032 w477261 (w807277 k L (hu i))
  obtain ⟨S, hS⟩ := w021177 F (T ∪ Finset.univ.biUnion w514675)
  refine ⟨S, fun l hl => ?_⟩
  obtain ⟨V, hV⟩ := w588420 k l
  have hmem := hS l hl V hV
  obtain ⟨w091031, w084172, _, _, _, w777486, _, R, w410659, hfr, hprim, hgen, w675291⟩ :=
    hT V fun a ha => hmem a (Finset.mem_union_left _ ha)
  refine ⟨w091031, w084172, inferInstance, inferInstance, inferInstance, w777486, inferInstance, R, fun a => ?_,
    ⟨⟨x, hfr.w712338⟩, w675291, ?_⟩, hprim, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, ← hV, ← w410659]
    rfl
  · rw [eq_top_iff, ← hgen]
    refine adjoin.mono _ _ _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  · refine w000959 i w091031 w084172 R hfr fun a ha => ?_
    rw [w410659]
    exact hmem a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩))

end w439130.w250134

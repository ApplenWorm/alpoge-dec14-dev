import Mathlib
import R.M73586
import R.M10784
import R.M97060
import R.M89198
import R.M29553
import R.M80962
import R.M91027
import R.M10244
import R.M33294
import R.M51575
import R.M76172
import R.M19847
import R.M99152
import R.M25883
import R.M45287
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w836942 {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) : IsClopen K := by
  have hKc : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
  have hcompl : Kᶜ = ⋃₀ (irreducibleComponents S \ {K}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩, ?_⟩
      · simp only [Set.mem_singleton_iff]
        intro h
        exact hx (by rw [← h]; exact (irreducibleComponent_property x).2.1 rfl)
      · exact (irreducibleComponent_property x).2.1 rfl
    · rintro ⟨C, ⟨hC, hCK⟩, hxC⟩ hxK
      have w713276 : C ≠ K := by
        intro h
        exact hCK (by simp [h])
      exact Set.disjoint_left.mp (hsep C hC K hK w713276) hxC hxK
  have w985912 : (irreducibleComponents S).Finite := NoetherianSpace.finite_irreducibleComponents
  have hfin : (irreducibleComponents S \ {K}).Finite :=
    Set.Finite.subset w985912 Set.sdiff_subset
  refine ⟨hKc, ?_⟩
  rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)

theorem w787834 {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) {x : S} (hx : x ∈ K) :
    connectedComponent x ⊆ K :=
  (w836942 hsep hK).connectedComponent_subset hx

namespace w027093

private theorem w957540 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := List.getElem_mem hj
  have hDiv : w208929 T.w011900 (T.boundary.get ⟨j, hj⟩) :=
    ((w992416 T.w011900 T.boundary).mp hV.w240350).1 _ hmem
  exact ((w887372 _ _).mp hDiv).2

private theorem w984142 (T : w933046.{u}) (hV : T.v225906)
    (j : ℕ) (hj : j < T.boundary.length) :
    NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.v980632
  have : NoetherianSpace ↥T.scheme := inferInstance
  exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι).isInducing.noetherianSpace

private theorem w189566 {X Z : Scheme.{u}} (hX : NoetherianSpace ↥X) (V : X.Opens)
    (g : X ⟶ Z) (x : ↥X) (hx : x ∈ V) :
    AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g) ≠ ⊤ := by
  have := hX
  have : NoetherianSpace ↥V.toScheme := inferInstanceAs (NoetherianSpace ↥(V : Set ↥X))
  intro h
  have : AlgebraicGeometry.QuasiCompact (V.ι ≫ g) := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hx' : x ∈ Set.range ⇑V.ι := by simpa using hx
  obtain ⟨y, hy⟩ := hx'
  have h3 : ⇑g x ∈ ((AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g)).support : Set ↥Z) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
    exact subset_closure ⟨y, by simp [hy]⟩
  rw [h] at h3
  simp at h3

theorem w407824 (T : w933046.{u}) (hV : T.v225906)
    (w634891 : T.w634298 hV.w921582) (j : ℕ) (hj : j < T.boundary.length)
    (w512847 : w027093.w411115 T j hj = ⊤) :
    w378854
      ((w027093.w411859 T).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have := hV.w921582
  have w387345 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
    w957540 T hV j hj
  have w793440 : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    w984142 T hV j hj
  have := w793440
  have w766263 : w308203 T.base T.w011900 T.ideal T.mult := w634891
  have hcs : w185976 T.ideal T.mult = (T.ideal.support : Set ↥T.scheme) :=
    w340657 T.base T.w011900 T.ideal T.mult w766263 hV.one_le_mult
  have hdisj : ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      C₁ ≠ C₂ → Disjoint C₁ C₂ :=
    w594767 T.base (T.boundary.get ⟨j, hj⟩).subscheme
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) w387345
  have hopen := w359232 T hV j hj
  rw [w027093.w670516 T j hj hopen] at w512847
  have hI : w027093.w411859 T = T.ideal := by
    show T.ideal.comap (𝟙 T.scheme) = T.ideal
    simp
  rw [hI, w027300]
  intro C hC hsub
  have hirr : IsIrreducible C := hC.1
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have w535141 : C ⊆ ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult := by
    intro y hy
    have h1 : y ∈ ((T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι).support :
        Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := hsub hy
    rw [Set.mem_preimage, hcs]
    simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using h1
  have hxV : connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult :=
    fun z hz => w535141 (w787834 hdisj hC hxC hz)
  exact absurd w512847 (w189566 w793440 _ _ x hxV)

theorem w366972 (T : w933046.{u}) (hV : T.v225906)
    (w691295 : T.w498137) (w634891 : T.w634298 hV.w921582) (j : ℕ)
    (hj : j < T.boundary.length) (w512847 : w027093.w411115 T j hj = ⊤) :
    (w027093.w838976 T j hj).v225906 := by
  have := hV.charZero
  have := hV.smooth
  have := hV.w921582
  have := hV.w004176
  have w387345 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
    w957540 T hV j hj
  have := w387345
  have w974165 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) := inferInstance
  have w745809 : w059955 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
      ((T.boundary.eraseIdx j).map fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) :=
    w028885 T.w011900 T.boundary hV.w240350 j hj
  have w700477 : w027093.w207566 T = T.boundary := by
    show List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary = T.boundary
    simp
  have w937731 : w059955 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
      (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((w027093.w207566 T).eraseIdx j))) := by
    rw [w700477, List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))]
    exact w745809
  exact ⟨hV.charZero, w974165,
    w407824 T hV w634891 j hj w512847, hV.one_le_mult, hqc, w387345, w937731⟩

end w027093

end w947660

end

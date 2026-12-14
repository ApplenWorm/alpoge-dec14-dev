import Mathlib
import R.M68617
import R.M86799
import R.M73645
import R.M97060
import R.M37355
import R.M90830
import R.M29553
import R.M55916
import R.M99909
import R.M80962
import R.M91976
import R.M17238
import R.M62695

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w330927 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P Y : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (D : P.IdealSheafData), w208929 p D → w208929 (g ≫ p) (D.comap g)

private theorem w040073 {P Y : Scheme.{u}} (g : Y ⟶ P)
    (I : P.IdealSheafData) {U : P.Opens} {V : Y.Opens} {f : V.toScheme ⟶ U.toScheme}
    (hf : f ≫ U.ι = V.ι ≫ g) :
    w360251 (I.comap g) V = (w360251 I U).comap f := by
  rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hf]

private theorem w522898 {P Y : Scheme.{u}} (g : Y ⟶ P)
    {I J : P.IdealSheafData} {U : P.Opens}
    (hle : w360251 I U ≤ w360251 J U) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    w360251 (I.comap g) V ≤ w360251 (J.comap g) V := by
  have hf : (Y.homOfLE hV ≫ (g ∣_ U)) ≫ U.ι = V.ι ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [w040073 g I hf,
    w040073 g J hf]
  exact Scheme.IdealSheafData.comap_mono _ hle

theorem w636910.w332753 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : w636910 k p A μ H) :
    w208929 p H := by
  refine w426211 H ?_
  intro x
  obtain ⟨U, hU, hxU, w869464⟩ := h x
  rcases w869464 with ⟨-, htop⟩ | ⟨n, c, j, w107961, -⟩
  · obtain ⟨U', m, w181987, w832642, -, ⟨c'⟩⟩ := w575558 p x U hxU
    exact ⟨U', w181987, m, c', Or.inl (w723250 H w832642 htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, w107961⟩⟩

theorem w636910.w635704 {k : Type u} [Field k] [CharZero k]
    {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : w636910 k p A μ H) (hμ : 1 ≤ μ)
    (w997551 : ∀ y : Y, y ∈ (H.comap g).support →
      ∃ (V : Y.Opens) (n : ℕ) (c : w624375 (g ≫ p) V n) (j : Fin n),
        y ∈ V ∧ w360251 (H.comap g) V = c.w230504 {j}) :
    w636910 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  intro y
  by_cases hy : y ∈ (H.comap g).support
  · obtain ⟨V, n, c, j, hyV, w760078⟩ := w997551 y hy
    have hx : g.base y ∈ H.support := (Scheme.IdealSheafData.w987728 ..).mp hy
    obtain ⟨U, hU, hxU, w869464⟩ := h (g.base y)
    have hle : w360251 H U ≤ w360251 (w054139 k p A μ) U := by
      rcases w869464 with ⟨-, htop⟩ | ⟨n₀, c₀, j₀, w107961, w171211⟩
      · exact absurd hx (w042609 H U htop _ hxU)
      · rw [w107961]
        exact w171211
    have w133830 : y ∈ (V ⊓ g ⁻¹ᵁ U : Y.Opens) := ⟨hyV, hxU⟩
    obtain ⟨V', w342551, w782347, w345727⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens w133830
    have w527709 : V' ≤ V := le_trans w345727 inf_le_left
    have w677765 : V' ≤ g ⁻¹ᵁ U := le_trans w345727 inf_le_right
    have heq : w360251 (H.comap g) V' = (c.v243971 w527709).w230504 {j} :=
      w575961 w527709 c (H.comap g) {j} w760078
    refine ⟨V', w342551, w782347, Or.inr ⟨n, c.v243971 w527709, j, heq, ?_⟩⟩
    have hgoal : (c.v243971 w527709).w230504 {j} ≤
        w360251 (w054139 k (g ≫ p) (A.comap g) μ) V' := by
      rw [← heq, w486716 k p g A μ]
      exact w522898 g hle V' w677765
    exact hgoal
  · have w692410 : IsOpen (((H.comap g).support : Set ↥Y)ᶜ) :=
      (H.comap g).support.2.isOpen_compl
    obtain ⟨V, w440107, hyV, hVW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⟨((H.comap g).support : Set ↥Y)ᶜ, w692410⟩ : Y.Opens) from hy)
    refine ⟨V, w440107, hyV, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro z hz hzV
      have hz2 := hz
      rw [w193103 k p g A μ] at hz2
      have hz3 : g.base z ∈ H.support := h.w151882 hμ hz2
      have w188328 : z ∈ (H.comap g).support := (Scheme.IdealSheafData.w987728 ..).mpr hz3
      exact (hVW hzV) w188328
    · refine (w947660.w914894 _ _).mpr ?_
      intro z hzV
      exact hVW hzV

theorem w636910.w240899 {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (w157548 : w330927.{u})
    (hH : w208929 p H)
    (h : w636910 k p A μ H) (hμ : 1 ≤ μ) :
    w636910 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  refine w636910.w635704 g h hμ ?_
  intro y hy
  obtain ⟨V, m, c, j, hyV, heq⟩ :=
    w087100 (g ≫ p) (H.comap g)
      (w157548 k P Y p g H hH) y hy
  exact ⟨V, m, c, j, hyV, heq⟩

theorem w928229
    (w157548 : w330927.{u}) : w337546.w859371.{u} := by
  intro k hk w532320 P p w217862 hfp Y g hsg hfg A μ hμ H hH
  exact w636910.w240899 g w157548
    (w636910.w332753 hH) hH hμ

end w947660

end

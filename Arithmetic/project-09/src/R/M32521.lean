import Mathlib
import R.M86160
import R.M86516
import R.M97060
import R.M09307
import R.M33473
import R.M17658
import R.M75363

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w401737 (c d : ℕ) : Finset (Fin (c + d)) :=
  (Finset.univ : Finset (Fin c)).image (Fin.castAdd d)

theorem w404432 (c d : ℕ) :
    w401737 c d = (Finset.univ : Finset (Fin c)).image (Fin.castAdd d) := rfl

theorem w926860 (c d : ℕ) : (w401737 c d).card = c := by
  have hinj : Function.Injective (Fin.castAdd d : Fin c → Fin (c + d)) := by
    intro a b hab
    have w573381 : ((Fin.castAdd d a : Fin (c + d)) : ℕ) = ((Fin.castAdd d b : Fin (c + d)) : ℕ) :=
      congrArg (fun z : Fin (c + d) => (z : ℕ)) hab
    exact Fin.ext w573381
  rw [w404432, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

private theorem w063419 {X' : Scheme.{u}} (U : X'.Opens)
    (V : U.toScheme.Opens) (y : X') (hy : y ∈ U) (h : (⟨y, hy⟩ : ↥U) ∈ V) :
    y ∈ U.ι ''ᵁ V := by
  exact ⟨⟨y, hy⟩, h, rfl⟩

private theorem w368638 {X' : Scheme.{u}} (U : X'.Opens) (V : U.toScheme.Opens) :
    Set.range ((V.ι ≫ U.ι).base) = (↑(U.ι ''ᵁ V) : Set ↥X') := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

private def w953418 (k : Type u) [Field k] (c : ℕ) :
    w624375 (w382548 k c) (⊤ : (w517865 k c).Opens) c where
  map := (⊤ : (w517865 k c).Opens).ι
  w876678 := rfl
  w790410 := inferInstance

private theorem w700221 (k : Type u) [Field k] (c : ℕ) :
    (w953418 k c).map = (⊤ : (w517865 k c).Opens).ι := rfl

private theorem w291446 (k : Type u) [Field k] (c : ℕ) :
    w360251 (w774289 k c (Finset.univ : Finset (Fin c)))
      (⊤ : (w517865 k c).Opens) = (w953418 k c).w230504 Finset.univ := by
  rw [w830706, w624375.w165618, w700221]

theorem w334036 {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (U : X'.Opens) (V : U.toScheme.Opens) (n : ℕ)
    (ch : w624375 (U.ι ≫ p) V n) (D : X'.IdealSheafData) (S : Finset (Fin n))
    (h : w360251 (w360251 D U) V = ch.w230504 S) :
    ∃ ch' : w624375 p (U.ι ''ᵁ V) n, w360251 D (U.ι ''ᵁ V) = ch'.w230504 S := by
  have hr : Set.range ((U.ι ''ᵁ V).ι).base = Set.range ((V.ι ≫ U.ι).base) := by
    rw [Scheme.Opens.range_ι, ← w368638]
  let φ : (U.ι ''ᵁ V).toScheme ≅ V.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((U.ι ''ᵁ V).ι) (V.ι ≫ U.ι) hr
  have hfac : φ.hom ≫ (V.ι ≫ U.ι) = (U.ι ''ᵁ V).ι :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have hcs : (φ.hom ≫ ch.map) ≫ w382548 k n = (U.ι ''ᵁ V).ι ≫ p := by
    calc (φ.hom ≫ ch.map) ≫ w382548 k n
        = φ.hom ≫ (ch.map ≫ w382548 k n) := Category.assoc _ _ _
      _ = φ.hom ≫ (V.ι ≫ (U.ι ≫ p)) := by rw [ch.w876678]
      _ = (φ.hom ≫ (V.ι ≫ U.ι)) ≫ p := by simp only [Category.assoc]
      _ = (U.ι ''ᵁ V).ι ≫ p := by rw [hfac]
  have : AlgebraicGeometry.Etale ch.map := ch.w790410
  have w036682 : (D.comap U.ι).comap V.ι = (w774289 k n S).comap ch.map := by
    rw [← w830706, ← w830706, h, w624375.w165618]
  refine ⟨⟨φ.hom ≫ ch.map, hcs, inferInstance⟩, ?_⟩
  rw [w830706, w624375.w165618]
  calc D.comap (U.ι ''ᵁ V).ι
      = ((D.comap U.ι).comap V.ι).comap φ.hom := by
        rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = ((w774289 k n S).comap ch.map).comap φ.hom := by rw [w036682]
    _ = (w774289 k n S).comap (φ.hom ≫ ch.map) := by
        rw [Scheme.IdealSheafData.comap_comp]

theorem w277786
    {X X' : Scheme.{u}} {k : Type u} [Field k] (p : X' ⟶ Spec (CommRingCat.of k))
    (τ : X ⟶ X') (c : ℕ) (U : X'.Opens) (q : U.toScheme ⟶ w517865 k c)
    [AlgebraicGeometry.Smooth q] (hq : q ≫ w382548 k c = U.ι ≫ p)
    (w441061 : w360251 τ.ker U =
      (w774289 k c (Finset.univ : Finset (Fin c))).comap q)
    (x : X) (hx : τ.base x ∈ U) :
    ∃ (V : U.toScheme.Opens) (_ : IsAffineOpen V) (_ : (⟨τ.base x, hx⟩ : ↥U) ∈ V) (d : ℕ)
      (ch : w624375 (U.ι ≫ p) V (c + d)),
      w360251 (w360251 τ.ker U) V = ch.w230504 (w401737 c d) := by
  have : AlgebraicGeometry.Smooth (w382548 k c) := w648538 ..
  obtain ⟨V, hVU, d, ch, w440107, hyV, w721131⟩ :=
    w582324 (w382548 k c) q (w953418 k c)
      (⟨τ.base x, hx⟩ : ↥U) (by trivial)
  have w967038 : (w774289 k c (Finset.univ : Finset (Fin c))).ideal
      ⟨⊤, isAffineOpen_top (w517865 k c)⟩
      = Ideal.span ((w953418 k c).v724479 ''
          ((Finset.univ : Finset (Fin c)) : Set (Fin c))) :=
    w624375.w301477 (w953418 k c) (isAffineOpen_top (w517865 k c))
      (w774289 k c (Finset.univ : Finset (Fin c))) Finset.univ
      (w291446 k c)
  have w628565 : (w360251 τ.ker U).ideal ⟨V, w440107⟩
      = Ideal.span (ch.v724479 ''
          ((w401737 c d : Finset (Fin (c + d))) : Set (Fin (c + d)))) := by
    rw [w441061,
      Scheme.IdealSheafData.w513275
        (w774289 k c (Finset.univ : Finset (Fin c))) q
        ⟨⊤, isAffineOpen_top (w517865 k c)⟩ ⟨V, w440107⟩ hVU,
      w967038, Ideal.map_span]
    congr 1
    rw [Set.image_image, w404432, Finset.coe_image, Set.image_image]
    exact Set.image_congr (fun j _ => (w721131 j).symm)
  have hcs : ch.map ≫ w382548 k (c + d) = V.ι ≫ (U.ι ≫ p) := by
    rw [ch.w876678, hq]
  refine ⟨V, w440107, hyV, d, ⟨ch.map, hcs, ch.w790410⟩, ?_⟩
  exact w171447 w440107 _ _ (w401737 c d) w628565

theorem w618615 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (τ : X ⟶ X') (c : ℕ)
    (h : ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (q : U.toScheme ⟶ w517865 k c),
      AlgebraicGeometry.Smooth q ∧ q ≫ w382548 k c = U.ι ≫ p ∧
        w360251 τ.ker U =
          (w774289 k c (Finset.univ : Finset (Fin c))).comap q) :
    w626325 p τ c := by
  intro x
  obtain ⟨U, hxU, q, w652852, hqc, w441061⟩ := h x
  have := w652852
  obtain ⟨V, w440107, hxV, d, ch, hch⟩ :=
    w277786 p τ c U q hqc w441061 x hxU
  obtain ⟨ch', w374706⟩ :=
    w334036 p U V (c + d) ch τ.ker (w401737 c d) hch
  exact ⟨U.ι ''ᵁ V, w063419 U V (τ.base x) hxU hxV, c + d, ch',
    w401737 c d, w926860 c d, w374706⟩

end w947660

end

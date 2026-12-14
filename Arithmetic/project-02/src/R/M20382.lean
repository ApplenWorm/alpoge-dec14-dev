import Mathlib
import R.M91027
import R.M53566
import R.M67285
import R.M44920
import R.M86199
import R.M17238
import R.M29989

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

variable {A B C : Scheme.{u}}

theorem w154026 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (J : B.IdealSheafData) :
    ((J.comap γ).comap W.ι).comap (w935692 γ W h).inv = J.comap (w045142 γ W h).ι := by
  simp [← w974757 γ W h]

theorem w111771 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (S : Set ↥B) :
    (w935692 γ W h).inv.base ⁻¹' (W.ι.base ⁻¹' (γ.base ⁻¹' S))
      = (w045142 γ W h).ι.base ⁻¹' S := by
  ext x
  simp [← w974757 γ W h]

theorem w582771 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (w045142 γ W h).ι ≫ f = (w935692 γ W h).inv ≫ W.ι ≫ γ ≫ f :=
  (w295876 γ W h f).symm

theorem w054028
    (hopen : ∀ (k : Type u) [Field k], w403593 k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : w266125.w976215 g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (w632393 : w082766 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      w082766 V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := w383965 g hg x
  refine ⟨w045142 g U hU, hxU, ?_⟩
  have hres := w632393.v243971 (hopen k) U
  have w592256 := w082766.w338572 (w935692 g U hU).symm
    (w582771 g U hU p) hres
  simp only [Iso.symm_hom, w154026, w111771] at w592256
  exact w592256

def w941049 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
    (∀ x : ↥W, ∃ V : W.Opens, x ∈ V ∧
      w082766 V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι)) →
    w082766 W p N μ Mem Z

theorem w794438
    (hopen : ∀ (k : Type u) [Field k], w403593 k)
    (w066773 : w941049.{u})
    (k : Type u) [Field k] (W W' : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : w266125.w976215 g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (w632393 : w082766 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g)) :
    w082766 W p N μ Mem Z :=
  w066773 k W p N μ Mem Z
    (fun x => w054028 hopen p g hg N μ Mem Z w632393 x)

end w947660

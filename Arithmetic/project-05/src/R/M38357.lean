import Mathlib
import R.M61719
import R.M66304
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w921239 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    I.comap f = (I.subschemeι ≫ inv f).ker := by
  have : IsIso (Limits.pullback.snd f I.subschemeι) :=
    (IsPullback.of_hasPullback f I.subschemeι).flip.isIso_fst_of_isIso
  have hw : Limits.pullback.fst f I.subschemeι
      = Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ inv f := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  unfold AlgebraicGeometry.Scheme.IdealSheafData.comap
  rw [hw, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem w719630 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    w896909 f J = J.comap (inv f) := by
  rw [w630929, w921239 (inv f) J, IsIso.inv_inv]

theorem w045207 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    w896909 f (I.comap f) = I := by
  rw [w719630, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem w351367 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (w896909 f J).comap f = J := by
  rw [w719630, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.hom_inv_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem w099550 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = w896909 w g.ker := by
  rw [w630929, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.Hom.ker_comp, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]

private theorem w302896 {A B : Scheme.{u}} (w : A ⟶ B) [IsIso w]
    (I : B.IdealSheafData) :
    ∃ θ : (I.comap w).subscheme ≅ I.subscheme,
      θ.hom ≫ I.subschemeι = (I.comap w).subschemeι ≫ w := by
  have e1 : ((I.comap w).subschemeι ≫ w).ker = I := by
    rw [w099550, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      w045207]
  have e2 : (I.subschemeι ≫ inv w).ker = I.comap w := by
    rw [w099550, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      w719630, IsIso.inv_inv]
  have h1 : I.subschemeι.ker ≤ ((I.comap w).subschemeι ≫ w).ker :=
    le_of_eq (by rw [e1, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  have h2 : (I.comap w).subschemeι.ker ≤ (I.subschemeι ≫ inv w).ker :=
    le_of_eq (by rw [e2, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  refine ⟨⟨IsClosedImmersion.lift I.subschemeι ((I.comap w).subschemeι ≫ w) h1,
    IsClosedImmersion.lift (I.comap w).subschemeι (I.subschemeι ≫ inv w) h2, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (I.comap w).subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  · exact IsClosedImmersion.lift_fac ..

theorem w672477 {A B C : Scheme.{u}} (w : A ⟶ B) [IsIso w] (g : B ⟶ C)
    (I : B.IdealSheafData) :
    w896909 (w ≫ g) (I.comap w) = w896909 g I := by
  obtain ⟨θ, hθ⟩ := w302896 w I
  rw [w630929 (w ≫ g) (I.comap w), w630929 g I, ← Category.assoc, ← hθ,
    Category.assoc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

private theorem w433230 {A B : Scheme.{u}} (v : A ⟶ B) (I : B.IdealSheafData) :
    (I.comap v).support.compl = (TopologicalSpace.Opens.map v.base).obj I.support.compl := by
  ext x
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem w551749 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (U : C.Opens) :
    (TopologicalSpace.Opens.map (f ≫ g).base).obj U
      = (TopologicalSpace.Opens.map f.base).obj ((TopologicalSpace.Opens.map g.base).obj U) := by
  ext x
  simp

private theorem w886647 {B : Scheme.{u}} (W : B.Opens) :
    (TopologicalSpace.Opens.map (𝟙 B : B ⟶ B).base).obj W = W := by
  ext x
  exact Iff.rfl

private theorem w351725 {A B : Scheme.{u}} (θ : A ≅ B) (V' : A.Opens) (V : B.Opens)
    (w260862 : V' = (TopologicalSpace.Opens.map θ.hom.base).obj V) :
    ∃ c : (↑V' : Scheme.{u}) ≅ (↑V : Scheme.{u}), c.hom ≫ V.ι = V'.ι ≫ θ.hom := by
  have hcomp : (TopologicalSpace.Opens.map θ.inv.base).obj V'
      = (TopologicalSpace.Opens.map (θ.inv ≫ θ.hom).base).obj V := by
    rw [w260862, w551749]
  have hle : V ≤ (TopologicalSpace.Opens.map θ.inv.base).obj V' :=
    le_of_eq (by rw [hcomp, Iso.inv_hom_id, w886647])
  refine ⟨⟨Scheme.Hom.resLE θ.hom V V' (le_of_eq w260862),
    Scheme.Hom.resLE θ.inv V' V hle, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono V'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · exact Scheme.Hom.resLE_comp_ι ..

private theorem w080694 {P Q T : Scheme.{u}} (c : Q ≅ P) (h₁ : P ⟶ T) (h₂ : Q ⟶ T)
    (hc : c.hom ≫ h₁ = h₂) : h₁.ker = h₂.ker := by
  rw [← hc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem w910476 {X X₁ Y Y₁ : Scheme.{u}}
    (φ : X₁ ⟶ X) (ψ : Y₁ ⟶ Y) (u : X ⟶ Y) (u₁ : X₁ ⟶ Y₁) [IsIso u] [IsIso u₁]
    (hsq : u₁ ≫ ψ = φ ≫ u) (Z D : X.IdealSheafData) :
    w896909 u₁ (w138317 φ Z D)
      = w138317 ψ (w896909 u Z) (w896909 u D) := by
  have hψ : ψ = inv u₁ ≫ φ ≫ u := by
    rw [← hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hmaps : ψ ≫ inv u = inv u₁ ≫ φ := by
    rw [hψ, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have w672386 : ∀ I : X.IdealSheafData,
      (w896909 u I).comap ψ = (I.comap φ).comap (inv u₁) := by
    intro I
    rw [w719630,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hmaps]
  obtain ⟨θ, hθ⟩ := w302896 (inv u₁) (D.comap φ)
  have w260862 : (TopologicalSpace.Opens.map ((D.comap φ).comap (inv u₁)).subschemeι.base).obj
        ((Z.comap φ).comap (inv u₁)).support.compl
      = (TopologicalSpace.Opens.map θ.hom.base).obj
        ((TopologicalSpace.Opens.map (D.comap φ).subschemeι.base).obj
          (Z.comap φ).support.compl) := by
    rw [w433230, ← w551749, ← w551749, hθ]
  obtain ⟨c, hc⟩ := w351725 θ _ _ w260862
  rw [w213005, w213005, w946048,
    w946048, w195687, w195687,
    w672386 Z, w672386 D, ← w099550]
  refine w080694 c _ _ ?_
  simp only [Category.assoc]
  rw [← Category.assoc c.hom, hc, Category.assoc, reassoc_of% hθ]
  simp

namespace w974216

theorem v230986 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {w175482 : w129261 S} {B B' : w129261 X}
    (h : w974216 j w175482 B) (he : B.v472058 B') :
    w974216 j w175482 B' := by
  obtain ⟨hlen, σ, hci, h0, w424931, w951016, w441061⟩ := h
  obtain ⟨w369614, e, he0, w118027, w317555⟩ := he
  have w727923 : ∀ (i : ℕ) (hp : i + 1 ≤ B.length) (hq : i ≤ B.length),
      (e (i + 1) hp).hom ≫ B'.w058096 i = B.w058096 i ≫ (e i hq).hom :=
    fun i hp _ => w118027 i hp
  have w436049 : ∀ (i : ℕ) (hp : i < B.length) (hq : i ≤ B.length),
      (B'.center i).comap (e i hq).hom = B.center i := fun i hp _ => w317555 i hp
  refine ⟨by omega, fun i hi => σ i hi ≫ (e i (by omega)).hom, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hci i hi
    infer_instance
  · have hgoal : (σ 0 (Nat.zero_le _) ≫ (e 0 (Nat.zero_le _)).hom) ≫ B'.isoZero.hom
        = w175482.isoZero.hom ≫ j := by
      rw [Category.assoc, he0, h0]
    exact hgoal
  · intro i hi
    have w288007 : i < B.length := by omega
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) w288007).hom) ≫ B'.w058096 i
        = w175482.w058096 i ≫ (σ i hi.le ≫ (e i w288007.le).hom) := by
      rw [Category.assoc, w727923 i w288007 w288007.le, ← Category.assoc, w424931 i hi, Category.assoc]
    exact hgoal
  · intro i hi
    have w288007 : i < B.length := by omega
    have hgoal : w896909 (σ i hi.le ≫ (e i w288007.le).hom) (w175482.center i) = B'.center i := by
      rw [w725760, ← w951016 i hi, ← w436049 i w288007 w288007.le,
        w045207]
    exact hgoal.symm
  · intro i hi
    have w288007 : i < B.length := by omega
    have w362383 : w896909 (e i w288007.le).hom (B.center i) = B'.center i := by
      rw [← w436049 i w288007 w288007.le, w045207]
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) w288007).hom).ker
        = w138317 (B'.w058096 i) (B'.center i)
            ((σ i hi.le ≫ (e i w288007.le).hom).ker) := by
      rw [w099550, w441061 i hi,
        w910476 (B.w058096 i) (B'.w058096 i)
          (e i w288007.le).hom (e (i + 1) w288007).hom (w727923 i w288007 w288007.le) (B.center i)
          ((σ i hi.le).ker),
        w362383, w099550]
    exact hgoal

theorem w361433 {S' S X : Scheme.{u}} (e : S' ⟶ S) [IsIso e]
    (j : S ⟶ X) [IsClosedImmersion j] (j' : S' ⟶ X) [IsClosedImmersion j']
    (hj : j' = e ≫ j)
    {w733854 : w129261 S'} {w175482 : w129261 S} {B : w129261 X}
    (hpb : w095652 e w733854 w175482) (h : w974216 j w175482 B) :
    w974216 j' w733854 B := by
  obtain ⟨w369614, τ, w551961, w118929, w104031⟩ := hpb
  obtain ⟨hlen, σ, hci, h0, w424931, w951016, w441061⟩ := h
  have w532044 : ∀ hp : (0 : ℕ) ≤ w733854.length,
      τ 0 hp ≫ w175482.isoZero.hom = w733854.isoZero.hom ≫ e := fun _ => w551961
  have hiso : ∀ (i : ℕ) (hi : i ≤ w733854.length), IsIso (τ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have w808970 : τ 0 hi = w733854.isoZero.hom ≫ e ≫ w175482.isoZero.inv := by
          rw [← Category.assoc, ← w532044 hi]
          simp
        rw [w808970]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < w733854.length := by omega
        have := ih (by omega)
        exact (w118929 n hn).isIso_fst_of_isIso
  refine ⟨by omega, fun i hi => τ i hi ≫ σ i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    have := hci i (by omega)
    infer_instance
  · have hgoal : (τ 0 (Nat.zero_le _) ≫ σ 0 (Nat.zero_le _)) ≫ B.isoZero.hom
        = w733854.isoZero.hom ≫ j' := by
      rw [hj, Category.assoc, h0, ← Category.assoc, w551961, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < w175482.length := by omega
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS) ≫ B.w058096 i
        = w733854.w058096 i ≫ (τ i hi.le ≫ σ i hiS.le) := by
      rw [Category.assoc, w424931 i hiS, ← Category.assoc, (w118929 i hi).w, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < w175482.length := by omega
    have := hiso i hi.le
    have hgoal : w896909 (τ i hi.le ≫ σ i hiS.le) (w733854.center i) = B.center i := by
      rw [w104031 i hi, w951016 i hiS]
      exact w672477 (τ i hi.le) (σ i hiS.le) (w175482.center i)
    exact hgoal.symm
  · intro i hi
    have hiS : i < w175482.length := by omega
    have := hiso (i + 1) hi
    have := hiso i hi.le
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS).ker
        = w138317 (B.w058096 i) (B.center i) ((τ i hi.le ≫ σ i hiS.le).ker) := by
      rw [AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso,
        AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]
      exact w441061 i hiS
    exact hgoal

theorem w306336 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (w175482 : w129261 S) (B : w129261 X)
    (hS : w175482.length = 0) (hX : B.length = 0) :
    w974216 j w175482 B := by
  have key : ∀ i : ℕ, i ≤ w175482.length → i = 0 := fun i hi => by omega
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg w175482.v482225 (key i hi)) ≫ w175482.isoZero.hom ≫ j ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.v482225 (key i hi).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem w311540 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {w175482 : w129261 S} {B B' : w129261 X}
    (he : B.v472058 B') (h : w974216 j w175482 B) :
    w974216 j w175482 B' :=
  v230986 j h he

end w974216

end w947660

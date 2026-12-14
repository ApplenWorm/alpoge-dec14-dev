import Mathlib
import R.M25534
import R.M61719
import R.M98547
import R.M66304
import R.M09965
import R.M17658
import R.M18840
import R.M91027
import R.M10244
import R.M51575
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w833757
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) :
    (w642662 p (Z.map i)).comap i' = w642662 q Z := by
  rw [w319826, w319826, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_comp, w711317]

theorem w086219
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) (w846563 : w700544 (w642662 q Z))
    (m : ℕ) (A : X.IdealSheafData) (A' : X'.IdealSheafData) (J' : S'.IdealSheafData)
    (hA : w642662 p (Z.map i) ^ m * A' = A.comap p)
    (w513829 : w642662 q Z ^ m * J' = (A.comap i).comap q) :
    A'.comap i' = J' := by
  have h1 : (w642662 p (Z.map i) ^ m * A').comap i' = (A.comap p).comap i' := by
    rw [hA]
  rw [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049,
    w833757 i i' p q hsq Z,
    ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp] at h1
  have h2 : w642662 q Z ^ m * A'.comap i' = w642662 q Z ^ m * J' := by
    rw [h1, w513829]
  exact (w846563.pow m).w345241 h2

namespace w027093

variable (hres : w818840.{u}) (hno : w662383.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)

theorem w169098 (t : ℕ) :
    w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
        (w663906 hres hno T j hj I₀ E₀ s hpr).map t =
      s.w058096 t ≫ w217601 hres hno T j hj I₀ E₀ s hpr t :=
  w196381 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr t

instance w803419 (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (w217601 hres hno T j hj I₀ E₀ s hpr t) :=
  w007384 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr t

theorem w501677 :
    w217601 hres hno T j hj I₀ E₀ s hpr 0 =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι :=
  w817233 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr

private theorem w792161 :
    (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (w498602 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr)

theorem w424231 (t : ℕ) (ht : t ≤ s.length)
    (w157548 : ∀ i < t, ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i))) :
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  revert ht w157548
  induction t with
  | zero =>
    intro ht w157548
    have e1 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult 0).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr 0) =
          I₀.comap (w217601 hres hno T j hj I₀ E₀ s hpr 0 ≫
            (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom) := by
      rw [w389887.w987355]
      exact (Scheme.IdealSheafData.comap_comp ..).symm
    have e2 : w217601 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
          s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
      rw [w792161 hres hno T j hj I₀ E₀ s hpr,
        w501677 hres hno T j hj I₀ E₀ s hpr]
      exact Category.comp_id _
    have w694113 : s.ideal 0 =
        I₀.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      s.w263128.trans (Scheme.IdealSheafData.comap_comp ..).symm
    exact e1.trans ((congrArg (fun f => I₀.comap f) e2).trans w694113.symm)
  | succ t IH =>
    intro ht w157548
    have w082701 : t < s.length := ht
    have w213212 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
      IH (Nat.le_of_succ_le ht) (fun i hi => w157548 i (Nat.lt_succ_of_lt hi))
    have h0 := w389887.w212573 (w663906 hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
      (w157548 t (Nat.lt_succ_self t))
    rw [w800443 hres hno T j hj I₀ E₀ s hpr t] at h0
    have w513829 : w642662 (s.w058096 t) (s.center t) ^ T.mult * s.ideal (t + 1) =
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
          (w217601 hres hno T j hj I₀ E₀ s hpr t)).comap (s.w058096 t) := by
      rw [w213212]
      exact s.w723795 t w082701
    exact w086219
      (w217601 hres hno T j hj I₀ E₀ s hpr t)
      (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t) (s.w058096 t)
      (w169098 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      (w861720 (s.w836267 t w082701)) T.mult
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult (t + 1))
      (s.ideal (t + 1)) h0 w513829

end w027093

end w947660

end

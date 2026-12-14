import Mathlib
import R.M59081
import R.M25534
import R.M73586
import R.M30114
import R.M61719
import R.M98547
import R.M04576
import R.M84508
import R.M78985
import R.M40628
import R.M86017
import R.M14736
import R.M69620
import R.M70941
import R.M10244
import R.M28606
import R.M88987
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

theorem w755302
    (hres : w818840.{u})
    (hno : w662383.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : w389887 S) (s' : w389887 S')
    (hs : s.w467916) (hs' : s'.w467916)
    (hpb : w095652 h' s'.v751272 s.v751272) :
    w095652 h (w146290 ι' s' hres hno hs').v751272
      (w146290 ι s hres hno hs).v751272 := by
  have hstrict : w095652 h
      (((w146290 ι s hres hno hs).v751272).w254409 h)
      ((w146290 ι s hres hno hs).v751272) :=
    w804897 ((w146290 ι s hres hno hs).v751272) h
  have hN : ∀ i : ℕ, i ≤ ((w146290 ι s hres hno hs).v751272).length →
      AlgebraicGeometry.IsLocallyNoetherian (((w146290 ι s hres hno hs).v751272).v482225 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((w146290 ι s hres hno hs).v751272).v482225 i) :=
      w792703 ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((w146290 ι s hres hno hs).v751272).w254409 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((w146290 ι s hres hno hs).v751272).w254409 h).v482225 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((w146290 ι s hres hno hs).v751272).w254409 h).v482225 i) :=
      w972076
        (((w146290 ι s hres hno hs).v751272).w254409 h) i hi
    infer_instance
  have w129699 : w974216 ι' s'.v751272
      (((w146290 ι s hres hno hs).v751272).w254409 h) :=
    w974216.w814290 ι ι' h h' hsq s.v751272
      ((w146290 ι s hres hno hs).v751272) s'.v751272
      (((w146290 ι s hres hno hs).v751272).w254409 h) hN hN'
      (w904547 ι s hres hno hs) hpb hstrict
  have hequiv : ((((w146290 ι s hres hno hs).v751272).w254409 h)).v472058
      ((w146290 ι' s' hres hno hs').v751272) :=
    w974216.w318296 ι' w129699
      (w904547 ι' s' hres hno hs')
  exact w095652.w548173 hstrict hequiv

theorem w277914
    (hres : w818840.{u})
    (hno : w662383.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : w389887 S) (s' : w389887 S')
    (hs : s.w467916) (hs' : s'.w467916)
    (hpb : w543961 h' s'.v751272 s.v751272) :
    w543961 h (w146290 ι' s' hres hno hs').v751272
      (w146290 ι s hres hno hs).v751272 := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have w909622 : w095652 h' (s.v751272.w254409 h') s.v751272 :=
    w804897 s.v751272 h'
  have hstrict : w095652 h
      (((w146290 ι s hres hno hs).v751272).w254409 h)
      ((w146290 ι s hres hno hs).v751272) :=
    w804897 ((w146290 ι s hres hno hs).v751272) h
  have hN : ∀ i : ℕ, i ≤ ((w146290 ι s hres hno hs).v751272).length →
      AlgebraicGeometry.IsLocallyNoetherian (((w146290 ι s hres hno hs).v751272).v482225 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((w146290 ι s hres hno hs).v751272).v482225 i) :=
      w792703 ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((w146290 ι s hres hno hs).v751272).w254409 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((w146290 ι s hres hno hs).v751272).w254409 h).v482225 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((w146290 ι s hres hno hs).v751272).w254409 h).v482225 i) :=
      w972076
        (((w146290 ι s hres hno hs).v751272).w254409 h) i hi
    infer_instance
  have w129699 : w974216 ι' (s.v751272.w254409 h')
      (((w146290 ι s hres hno hs).v751272).w254409 h) :=
    w974216.w814290 ι ι' h h' hsq s.v751272
      ((w146290 ι s hres hno hs).v751272) (s.v751272.w254409 h')
      (((w146290 ι s hres hno hs).v751272).w254409 h) hN hN'
      (w904547 ι s hres hno hs) w909622 hstrict
  have w639309 : w974216 ι' (s.v751272.w254409 h').w284677
      ((((w146290 ι s hres hno hs).v751272).w254409 h)).w284677 :=
    w620459 ι' (s.v751272.w254409 h')
      (((w146290 ι s hres hno hs).v751272).w254409 h) hN' w129699
  have heq : ((s.v751272.w254409 h').w284677).v472058 s'.v751272 :=
    w543961.v831783 w909622.w460277 hpb
  have w078751 : w974216 ι' s'.v751272
      ((((w146290 ι s hres hno hs).v751272).w254409 h)).w284677 :=
    w974216.w198772 ι' heq w639309
  have w978635 : (((((w146290 ι s hres hno hs).v751272).w254409 h)).w284677).v472058
      ((w146290 ι' s' hres hno hs').v751272) :=
    w974216.w318296 ι' w078751
      (w904547 ι' s' hres hno hs')
  exact w543961.v230986 hstrict.w460277 w978635

end w947660

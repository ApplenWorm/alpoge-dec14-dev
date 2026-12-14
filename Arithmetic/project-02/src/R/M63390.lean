import Mathlib
import R.M61719
import R.M29553
import R.M91027
import R.M44920
import R.M37445
import R.M20838
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w067216

def w418672 {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure w006461 (T : w933046.{u}) : Prop where
  valid : T.v225906
  w901108 : ∀ x ∈ w185976 T.ideal T.mult, w418672 T.boundary T.ideal x

theorem w006461.w423276 {T : w933046.{u}}
    (h : w799948 T) : w006461 T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure w459720 (P : ℕ → Prop) (F : w015599.{u}) : Prop where
  w752403 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).v482225 i)) ⊆
          w570236.w157866 (F T) i
  cert :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ i < (F T).length,
        w515323 ((F T).v482225 i) (w570236.w468724 (F T) i) ((F T).ideal i) T.mult
          (w570236.w157866 (F T) i) ((F T).center i)
  base_change :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.v288993 L f).scheme.IdealSheafData),
        w933046.w189128 (T.v288993 L f).boundary E' →
          w006461 ((T.v288993 L f).w430183 E') →
            P ((T.v288993 L f).w430183 E').dim →
              w543961
                (Limits.pullback.fst T.w011900 (w719513 T.base L f))
                (F ((T.v288993 L f).w430183 E')).tow129261 (F T).tow129261
  w921036 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.v288993 L f).scheme.IdealSheafData),
        w933046.w189128 (T.v288993 L f).boundary E' →
          w006461 ((T.v288993 L f).w430183 E') →
            P ((T.v288993 L f).w430183 E').dim →
              w095652
                (Limits.pullback.fst T.w011900 (w719513 T.base L f))
                (F ((T.v288993 L f).w430183 E')).tow129261 (F T).tow129261
  center_eq :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = w842287 ((F T).ideal i) T.mult ((F T).boundary i)
  w341953 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ i < (F T).length, w814858 ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  w114807 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (v233583 ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (v233583 ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  w867233 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ w185976 ((F T).ideal i) T.mult,
        w418672 ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).v482225 i)).Nonempty
  w127779 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      w570236.w814892 (F T)
  w903435 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
        ∀ (E' : List Y.IdealSheafData),
          w933046.w189128 (T.w140027 Y q h).boundary E' →
            w006461 ((T.w140027 Y q h).w430183 E') →
              P ((T.w140027 Y q h).w430183 E').dim →
                w543961 h
                  (F ((T.w140027 Y q h).w430183 E')).tow129261 (F T).tow129261
  w534293 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.w011900 = q →
        ∀ (E' : List Y.IdealSheafData),
          w933046.w189128 (T.w140027 Y q h).boundary E' →
            w006461 ((T.w140027 Y q h).w430183 E') →
              P ((T.w140027 Y q h).w430183 E').dim →
                w095652 h
                  (F ((T.w140027 Y q h).w430183 E')).tow129261 (F T).tow129261
  w695761 :
    ∀ (T : w933046.{u}), w006461 T → P T.dim →
      w185976 T.ideal T.mult = ∅ → (F T).length = 0

def w142085 : Prop :=
  ∀ (T : w933046.{u}), w006461 T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      w006461 (T.w140027 Y q h) →
      ((w814858 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (v233583 T.ideal T.mult T.boundary).Le
            (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((v233583 T.ideal T.mult T.boundary).rank =
              (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (v233583 T.ideal T.mult T.boundary).value =
              (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (v233583 T.ideal T.mult T.boundary).w797292 =
              (v233583 (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).w797292) →
          w842287 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (w842287 T.ideal T.mult T.boundary).comap h) ∧
        ((w842287 T.ideal T.mult T.boundary).comap h = ⊤ →
          (v233583 T.ideal T.mult T.boundary).v574918
              (v233583 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            w814858 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

theorem w209223 (H : w142085.{u}) : w742462.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (w006461.w423276 hT) Y q h hq
    (w006461.w423276 hT')

end w067216

end w947660

end

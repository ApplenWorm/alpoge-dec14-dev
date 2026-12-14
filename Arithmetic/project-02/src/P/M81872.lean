module
public import P.M61907

@[expose] public section

noncomputable section
namespace w439130.w250134
open Polynomial w274735
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def w333576 (Q : (w274735 p R)[X][Y]) : R[X][Y] := Q.map (mapRingHom w038842)

def w413962 (f : R →+* S) (Q : (w274735 p R)[X][Y]) : (w274735 p S)[X][Y] := Q.map (mapRingHom (v878620 f))

def w195242 (Q : (w274735 p R)[X][Y]) : R[X][Y] :=
  w934332 ((w413962 ((C : R[X] →+* R[X][Y]).comp C) Q).evalEval (w742607 (C X)) (w742607 Y))

theorem w187239 (Q : (w274735 p R)[X][Y]) : w333576 (derivative Q) = derivative (w333576 Q) := by
  exact (derivative_map Q _).symm

theorem w842608 (f : R →+* S) (Q : (w274735 p R)[X][Y]) :
    w413962 f (derivative Q) = derivative (w413962 f Q) := by
  exact (derivative_map Q _).symm

theorem w312797 {Q : (w274735 p R)[X][Y]} (hQ : Q.Monic) : (w333576 Q).Monic := hQ.map _

theorem w823999 (f : R →+* S) (Q : (w274735 p R)[X][Y]) :
    w333576 (w413962 f Q) = (w333576 Q).map (mapRingHom f) := by
  simp only [w333576, w413962, map_map, mapRingHom_comp, w301981]

theorem w155264 {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) (Q : (w274735 p R)[X][Y]) :
    w413962 g (w413962 f Q) = w413962 (g.comp f) Q := by
  simp only [w413962, map_map, mapRingHom_comp, w222059]

theorem w472877 (f : R →+* S) (Q : (w274735 p R)[X][Y]) (x y : w274735 p R) :
    v878620 f (Q.evalEval x y) = (w413962 f Q).evalEval (v878620 f x) (v878620 f y) := by
  exact (map_mapRingHom_evalEval (v878620 f) Q x y).symm

theorem w261108 (f : R →+* S) (Q : (w274735 p R)[X][Y]) :
    w195242 (w413962 f Q) = (w195242 Q).map (mapRingHom f) := by
  have h : ((C : S[X] →+* S[X][Y]).comp C).comp f =
      (mapRingHom (mapRingHom f)).comp ((C : R[X] →+* R[X][Y]).comp C) := by
    ext a; simp
  have key := w472877 (p := p) (mapRingHom (mapRingHom f)) (w413962 ((C : R[X] →+* R[X][Y]).comp C) Q)
    (w742607 (C X)) (w742607 Y)
  simp only [w409522, coe_mapRingHom, map_C, map_X] at key
  rw [w195242, w195242, w155264, h, ← w155264, ← key, w068687, coe_mapRingHom]

variable [Algebra R S]

omit [Fact p.Prime] in
private theorem w133733 (a b : S) (P : R[X][Y]) :
    aevalAeval a b P = (P.map (mapRingHom (algebraMap R S))).evalEval a b := by
  rw [← eval₂_eval₂RingHom_apply]
  change ((aevalAeval a b).toRingHom : R[X][Y] →+* S) P = eval₂RingHom (eval₂RingHom (algebraMap R S) a) b P
  congr 1
  ext <;> simp

theorem w264646 (Q : (w274735 p R)[X][Y]) (x y : w274735 p S) :
    w038842 ((w413962 (algebraMap R S) Q).evalEval x y) =
      aevalAeval (w038842 x) (w038842 y) (w333576 Q) := by
  rw [w133733, ← w823999, w333576, map_mapRingHom_evalEval]

theorem w709826 (Q : (w274735 p R)[X][Y]) (x y : S) :
    w934332 ((w413962 (algebraMap R S) Q).evalEval (w742607 x) (w742607 y)) = aevalAeval x y (w195242 Q) := by
  have h : ((aevalAeval x y).toRingHom : R[X][Y] →+* S).comp ((C : R[X] →+* R[X][Y]).comp C) = algebraMap R S := by
    ext a; simp
  have key := w472877 (p := p) ((aevalAeval x y).toRingHom : R[X][Y] →+* S)
    (w413962 ((C : R[X] →+* R[X][Y]).comp C) Q) (w742607 (C X)) (w742607 Y)
  have hx : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) (C X) = x := by simp
  have hy : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) Y = y := by simp
  rw [w409522, w409522, hx, hy] at key
  rw [w195242, ← h, ← w155264, ← key, w068687]
  rfl

theorem w913369 [CharP S p] (Q : (w274735 p R)[X][Y]) (x : S) (y : w274735 p S) :
    w934332 ((w413962 (algebraMap R S) Q).evalEval (w742607 x) y) = aevalAeval x (w038842 y) (w195242 Q) +
      aevalAeval x (w038842 y) (derivative (w333576 Q)) ^ p * w934332 y := by
  conv_lhs => rw [← w797629 y, ← map_evalRingHom_eval, w937301, w292357,
    map_evalRingHom_eval, derivative_map, map_evalRingHom_eval, ← w842608,
    w709826, w264646]
  simp only [w953984, w187239]

end w439130.w250134

module
public import P.M81872
public import P.M80980

@[expose] public section

noncomputable section
namespace w439130.w250134
open Polynomial w274735
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def w060111 (G Q : (w274735 p R)[X][Y]) : R[X][Y] :=
  derivative (w333576 G) ^ p * w195242 Q - derivative (w333576 Q) ^ p * w195242 G

def w306567 (G num den : (w274735 p R)[X][Y]) : R[X][Y] :=
  w060111 G num * w333576 den ^ p - w060111 G den * w333576 num ^ p

variable (p R) in
structure w014759 where
  G : (w274735 p R)[X][Y]
  num : (w274735 p R)[X][Y]
  den : (w274735 p R)[X][Y]
  n : R[X]
  m : R[X]
  a : R[X]
  U : R[X][Y]

namespace w014759

def v878620 (D : w014759 p R) (f : R →+* S) : w014759 p S where
  G := w413962 f D.G
  num := w413962 f D.num
  den := w413962 f D.den
  n := D.n.map f
  m := D.m.map f
  a := D.a.map f
  U := D.U.map (mapRingHom f)

def w374670 (D : w014759 p R) (B : R[X][Y]) (r : ℕ) : R[X][Y] :=
  B * w306567 D.G D.num D.den * D.U ^ p * C (D.a ^ (3 * p) * D.n ^ (2 * p - r))

def v080867 (D : w014759 p R) (B : R[X][Y]) (r : ℕ) : R :=
  (((D.w374670 B r * derivative (w333576 D.G)) %ₘ w333576 D.G).coeff ((w333576 D.G).natDegree - 1) %ₘ
    D.m ^ p).coeff ((D.m ^ p).natDegree - 1)

end w014759

theorem w920306 (f : R →+* S) (G Q : (w274735 p R)[X][Y]) :
    w060111 (w413962 f G) (w413962 f Q) = (w060111 G Q).map (mapRingHom f) := by
  simp only [w060111, w823999, w261108, derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub]

theorem w872904 (f : R →+* S) (G num den : (w274735 p R)[X][Y]) :
    w306567 (w413962 f G) (w413962 f num) (w413962 f den) = (w306567 G num den).map (mapRingHom f) := by
  simp only [w306567, w920306, w823999, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

theorem w014759.w732315 [Nontrivial S] (D : w014759 p R) (hG : D.G.Monic) (hm : D.m.Monic) (f : R →+* S)
    (B : R[X][Y]) (r : ℕ) : f (D.v080867 B r) = (D.v878620 f).v080867 (B.map (mapRingHom f)) r := by
  have hnum : (D.v878620 f).w374670 (B.map (mapRingHom f)) r = (D.w374670 B r).map (mapRingHom f) := by
    simp only [w014759.w374670, w014759.v878620, w872904, Polynomial.map_mul, Polynomial.map_pow,
      map_C, coe_mapRingHom]
  have w793207 : w333576 (D.v878620 f).G = (w333576 D.G).map (mapRingHom f) := w823999 f D.G
  have w723505 : (w333576 D.G).Monic := w312797 hG
  have hmp : (D.m ^ p).Monic := hm.pow p
  simp only [w014759.v080867, hnum, w793207, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_modByMonic _ w723505, coeff_map, w723505.natDegree_map]
  simp only [w014759.v878620, ← Polynomial.map_pow, coe_mapRingHom, ← Polynomial.map_modByMonic _ hmp, coeff_map,
    hmp.natDegree_map]

end w439130.w250134

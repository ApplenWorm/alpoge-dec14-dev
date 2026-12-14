import P.M20782
import P.M73711

set_option autoImplicit false

noncomputable section

open MvPolynomial
open w341306 (w368789 w791158)

namespace w675311
namespace w959108
variable {s N : ℕ} {R : Type} [CommRing R]

def w902116 (F : w572068 s N R) : w572068 s N (MvPolynomial (Fin N × Fin N) R) := w547636 (w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)

theorem w454910 (x : Fin N × Fin N → R) (F : w572068 s N R) : map (eval x) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = F := by
  rw [map_map, show (eval x).comp (C : R →+* MvPolynomial (Fin N × Fin N) R) = RingHom.id R from RingHom.ext fun a => eval_C a, map_id]

theorem ev (w582664 : w800738) (x : Fin N × Fin N → R) (F : w572068 s N R) : map (eval x) (w902116 F) = w547636 (w368789 x) F := by
  have h := ((w582664 s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.1 R (eval x)).1 (w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  rw [w791158, w454910] at h
  exact h

theorem v592540 (w582664 : w800738) (F : w572068 s N R) (r : Fin N × Fin N) (α : v973332 s N →₀ ℕ) :
    pderiv r ((w902116 F).coeff α) = (∑ l, X (l, r.2) * w902116 (pderiv (l, r.1) F)).coeff α := by
  classical
  have h1 := ((w582664 s N (MvPolynomial (Fin N × Fin N) R) (w902116 F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (w582664 s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : w814801 (pderiv r : Derivation R (MvPolynomial (Fin N × Fin N) R) (MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  have h5 : w547636 (w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (0 : w572068 s N (MvPolynomial (Fin N × Fin N) R)) = 0 := by
    unfold w547636
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold w902116
  rw [h4]
  refine congrArg (fun G : w572068 s N (MvPolynomial (Fin N × Fin N) R) => G.coeff α) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 r.2) = 1 := pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 j) = 0 := pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) i j) = 0 := pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem w916375 (w582664 : w800738) (F : w572068 s N R) (I : Fin N × Fin N → v973332 s N →₀ ℕ) (x : Fin N × Fin N → R) :
    eval x ((w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)).det * (w141780 I (w902116 F)).det) = (w368789 x).det * (w141780 I (w547636 (w368789 x) F)).det := by
  have h := ((w582664 s N (MvPolynomial (Fin N × Fin N) R) (w902116 F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [ev w582664] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, w791158, h]

theorem v511422 (w582664 : w800738) (F : w572068 s N R) (I : Fin N × Fin N → v973332 s N →₀ ℕ) (x : Fin N × Fin N → R) (hx : w368789 x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((w902116 F).coeff (I q))).det = (w141780 I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((w902116 F).coeff (I q))) = (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)
  rw [v592540 w582664, ← coeff_map, map_sum]
  refine congrArg (fun G : w572068 s N R => G.coeff (I q)) (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_mul, map_X, ev w582664, hx, (w582664 s N R (pderiv (l, r.1) F)).1]

end w959108
open w959108

theorem w296490 : w800738 → w341306.Lift → w238359 := by
  intro w582664 li s N c d k L _ _ _ _ _ O F hO hG
  classical
  obtain ⟨F₀, rfl, -, I, hu⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  let x₀ : Fin N × Fin N → O := fun r => (1 : Matrix (Fin N) (Fin N) O) r.1 r.2
  have hx₀ : w368789 x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin N × Fin N) (fun q => (w902116 F₀).coeff (I q))
    ((w368789 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) O)).det * (w141780 I (w902116 F₀)).det) x₀ (by
      rw [map_mul, w916375 w582664, v511422 w582664 F₀ I x₀ hx₀, hx₀, (w582664 s N O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [w916375 w582664] at hx2
  have h1 : IsUnit (w368789 x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (w141780 I (w547636 (w368789 x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin N) O := Matrix.GeneralLinearGroup.mk'' (w368789 x) h1
  let g : GL (Fin N) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (w368789 x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : w547636 g.val (map O.subtype F₀) = map O.subtype (w547636 (w368789 x) F₀) := by
    rw [hg]
    exact (((w582664 s N O F₀).2.2.2.2.2.1 L O.subtype).1 (w368789 x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (w368789 x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← ev w582664, coeff_map, ← hc]
    rfl
  · rw [hsub, ((w582664 s N O (w547636 (w368789 x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end w675311

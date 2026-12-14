import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w545473
open w439130.V.w214750.v126221 (subst)

namespace w666284

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev v485645 : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ w033810 s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem v636734 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem v958932 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem w891166 (c : γ → R) (x : w033810 s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => w021680 c x (v724479 l)) (subst c P) =
      w021680 c x (rename v485645 (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, w021680]
  | add p q hp hq => simp only [v636734, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [v958932, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, w021680, v724479, v485645]

theorem w841189 (c : γ → R) (x : w033810 s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => w021680 c x (v724479 l)) (pderiv (Sum.inr j) (subst c P)) =
      w021680 c x (rename v485645 (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [v636734, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => w021680 c x (v724479 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        w021680 c x (rename v485645 (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, w021680, v724479, v485645, pderiv_X, Pi.single_apply]
    simp only [v958932, map_mul, pderiv_mul, map_add, hp, hX, w891166]

end w666284

open w666284 in
theorem w518843 : w666284 := by
  intro s r φ R _ 𝓛 c x
  simp only [v882934, w200581]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact w841189 c x j (𝓛.ρ i)

end w439130.w078010

import P.M72197

namespace w439130.w705092.v256363.w817163
open w439130.w705092.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

lemma w196855 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

lemma w121886 (x : Fin d) (l : List (Fin d)) : v333374 (x :: l) = gen x * v333374 l := by
  simp [v333374]

lemma w778200 (l m : List (Fin d)) : v333374 (l ++ m) = v333374 l * v333374 m := by
  simp [v333374]

lemma w753337 (hN : v092584) (g : v895175 d) : v035323 (w086941 g) ∧ v333374 (w086941 g) = g :=
  Classical.epsilon_spec (hN d g).exists

lemma w190042 (hN : v092584) {g : v895175 d} {l : List (Fin d)} (hl : v035323 l) (h : v333374 l = g) :
    w086941 g = l :=
  (hN d g).unique (w753337 hN g) ⟨hl, h⟩

lemma w437052 (hN : v092584) : w086941 (1 : v895175 d) = [] :=
  w190042 hN List.isChain_nil (by simp [v333374])

lemma w025317 (hN : v092584) {l : List (Fin d)} (hl : v035323 l) (h : v333374 l = 1) :
    l = [] := by
  rw [← w190042 hN hl h, w437052 hN]

lemma w153419 (g : v895175 d) : w077945 g = w694462 (w086941 g) := rfl

lemma w564611 (hN : v092584) {l : List (Fin d)} (hl : v035323 l) : w077945 (v333374 l) = w694462 l := by
  rw [w153419, w190042 hN hl rfl]

lemma w737370 (e : Sym2 V) (σ : Perm V) : v388146 (e.map σ) = σ * v388146 e * σ⁻¹ := by
  induction e using Sym2.ind with
  | h p q => simp [v388146, Sym2.map_mk, Sym2.lift_mk, swap_apply_apply]

lemma v828228 (e : Sym2 V) (v : V) : v388146 e (v388146 e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [v388146, Sym2.lift_mk, swap_apply_self]

lemma w449007 {e : Sym2 V} {v : V} (w573381 : v ∉ e) : v388146 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at w573381
    simp [v388146, Sym2.lift_mk, swap_apply_of_ne_of_ne w573381.1 w573381.2]

section Laws
variable [Fintype V] (hw : w014962) (ε : Fin (d + 2) → Sym2 V)
include hw

lemma w784523 (v : V) (g h : Order.v895175 (d + 2)) : v380217 ε v (g * h) = v380217 ε (v380217 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

lemma w033457 (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

lemma w413248 (v : V) : v380217 ε v 1 = v := (hw d V ε v).2.1

lemma w240869 (v : V) : v809484 ε v 1 = 1 := (hw d V ε v).2.2.1

lemma w788426 (v : V) (i : Fin (d + 2)) : v380217 ε v (gen i) = v388146 (ε i) v :=
  ((hw d V ε v).2.2.2.1 i).1

lemma w800310 (v : V) (i : Fin (d + 2)) : v809484 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hw d V ε v).2.2.2.1 i).2

lemma w460566 {v : V} {g : Order.v895175 (d + 2)} (h : v809484 ε v g = 1) : v380217 ε v g = v := by
  rw [← ((hw d V ε v).2.2.2.2 g).2.1, h, w413248 hw]

lemma w015454 {S : Finset (Fin (d + 2))} {v : V} {g : Order.v895175 (d + 2)} (hg : g ∈ v121055 S) :
    v809484 ε v g ∈ v121055 S ∧ ∀ i ∈ w086941 (v809484 ε v g), i ∈ S := by
  have h1 := (((hw d V ε v).2.2.2.2 g).2.2.2.2.2 S hg).1
  exact ⟨h1, (((hw d V ε v).2.2.2.2 (v809484 ε v g)).2.2.2.2.2 S h1).2⟩

end Laws

section Swap
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.v895175 (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

lemma w132500 (hN : v092584) (hw : w014962) (hφ : w151472 a b φ) (hb : ε' b = ε a)
    (ha : ε' a = (ε b).map (v388146 (ε a))) (ho : ∀ i, i ≠ a → i ≠ b → ε' i = ε i) (v : V)
    (g : Order.v895175 (d + 2)) : v380217 ε' v (φ g) = v380217 ε v g := by
  have hgen : ∀ (i : Fin (d + 2)) (v : V), v380217 ε' v (φ (gen i)) = v388146 (ε i) v := by
    intro i v
    by_cases hia : i = a
    · subst hia
      rw [hφ.2.1, w788426 hw, hb]
    by_cases hib : i = b
    · subst hib
      rw [hφ.2.2.1, w784523 hw, w784523 hw, w788426 hw, w788426 hw, w788426 hw, hb, ha, w737370]
      simp [Perm.mul_apply, v828228]
    rw [(hφ.2.2.2 i hia hib), w788426 hw, ho i hia hib]
  have key : ∀ (l : List (Fin (d + 2))) (v : V), v380217 ε' v (φ (v333374 l)) = v380217 ε v (v333374 l) := by
    intro l
    induction l with
    | nil => intro v; simp [v333374, w413248 hw]
    | cons i l ih =>
      intro v
      rw [w121886, map_mul, w784523 hw, w784523 hw, hgen, w788426 hw, ih]
  rw [← (w753337 hN g).2]
  exact key _ v

end Swap

end w439130.w705092.v256363.w817163

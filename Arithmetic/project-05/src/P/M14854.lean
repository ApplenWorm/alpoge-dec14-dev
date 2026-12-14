module
public import P.M90933
public import P.M33429
public import P.M69208

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

variable {r : ℕ} {B : Finset (Fin (r + 1))}

abbrev w421540 (r : ℕ) (B : Finset (Fin (r + 1))) : Type :=
  Unit ⊕ Fin (r + 1) ⊕ (Fin (r + 1) × B) ⊕ (Fin (r + 1) × B) ⊕ B

def w421540.v384309 : w421540 r B := Sum.inl ()

def w421540.v724479 (l : Fin (r + 1)) : w421540 r B := Sum.inr (Sum.inl l)

def w421540.v687809 (l : Fin (r + 1)) (b : B) : w421540 r B := Sum.inr (Sum.inr (Sum.inl (l, b)))

def w421540.shift (l : Fin (r + 1)) (b : B) : w421540 r B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))

def w421540.v589447 (b : B) : w421540 r B := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def w821796 (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (w421540 r B) ℤ :=
  rename (fun o : Option (Fin (r + 1)) => o.elim w421540.v384309 w421540.v724479) q

theorem w102465 :
    Fintype.card (w421540 r B) =
      1 + (r + 1 + ((r + 1) * B.card + ((r + 1) * B.card + B.card))) := by
  simp [w421540, Fintype.card_sum, Fintype.card_prod]

theorem w807436 {G : ℕ → ℕ} (hG : w767388 G) {g : ℕ} (hr : r + 1 ≤ g) :
    Fintype.card (w421540 r B) ≤ G g := by
  have hB : B.card ≤ r + 1 := by simpa using B.card_le_univ
  have h3 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hm : (r + 1) * B.card ≤ g * g := Nat.mul_le_mul hr (hB.trans hr)
  rw [w102465]
  nlinarith

theorem w806740 {A : Type} [CommRing A] (v : w421540 r B → A)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval v (w821796 q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (v w421540.v384309)
      fun l => v (w421540.v724479 l)) q := by
  rw [w821796, aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

def w363168 (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    (o : Fin (r + 1)) : w421540 r B → MvPolynomial (w421540 r B) ℤ
  | Sum.inl () => rename (fun _ => w421540.v384309) μ
  | Sum.inr (Sum.inl l) => if l = o then X (w421540.v724479 l) - 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (l, b))) =>
    X (w421540.v687809 l b) * X (w421540.v724479 b.1) - X (w421540.v724479 l)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
    X (w421540.shift l b) - 1 - X (w421540.v687809 l b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
    X (w421540.v589447 b) * X (w421540.v724479 b.1) ^ e - w821796 qs

def w005433 (o : Fin (r + 1)) : Finset (w421540 r B) :=
  (Finset.univ.erase o).image w421540.v724479

def w553900 {F : Type} [Field F] (t : F) (ζ : Fin (r + 1) → F) (e : ℕ) (σ : F) :
    w421540 r B → F
  | Sum.inl () => t
  | Sum.inr (Sum.inl l) => ζ l
  | Sum.inr (Sum.inr (Sum.inl (l, b))) => ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) => 1 + ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => σ / ζ b ^ e

def w441508 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[16] m

end w618655

end w387988.w607049

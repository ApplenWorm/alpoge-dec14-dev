module

public import P.M36623
public import P.M39982

@[expose] public section

open Filter Finsupp
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ}

def w390125 (G : w943200 p m) : w943200 p m :=
  G.map (w876644 p m (2 * · + 1) - w876644 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • w876644 p m (2 * ·))

theorem w143491 (G G' : w943200 p m) : w390125 (G ⊔ G') = w390125 G ⊔ w390125 G' := by
  simp only [w390125, Submodule.map_sup, sup_sup_sup_comm]

private theorem w545501 {r : ℕ → ℕ} {S : Set ℕ} (h : ∀ l, r l ∈ S) (y : w617383 p m) :
    w876644 p m r y ∈ w777565 p m S :=
  w257459.2 fun _ hl => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hl (hk ▸ h k)

def w987627 (y : w617383 p m) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  (Finsupp.lapply 0).smulRight (w876644 p m (2 * · + 1) y) +
    (Finsupp.lapply 1).smulRight (w876644 p m (2 * ·) y)

theorem w403365 (y v : w617383 p m) :
    w987627 y v = v 0 • w876644 p m (2 * · + 1) y + v 1 • w876644 p m (2 * ·) y := rfl

theorem w773072 (y : w617383 p m) : (w353116 0 0 1 (-1)).map (w987627 y) = w390125 (v657442 y) := by
  simp only [w353116, w390125, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [w403365, Finsupp.single_apply, sub_eq_add_neg]

theorem w749766 (y : w617383 p m) :
    w420888 (w987627 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  rintro (_ | _ | l) <;> simp [w403365, Finsupp.single_apply] <;>
    exact w545501 (fun _ => by simp <;> omega) _

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

namespace w248723.w756613

theorem w369259 {G : w943200 p m} (hG : G.FG) : X.w756613 (fun l => (l % 2 : ℕ)) (w390125 G) := by
  induction G, hG using Submodule.fg_induction with
  | singleton y =>
    have := (w756613.w806026 (B := w353116 0 0 1 (-1))
      ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.w489467 (Nat.zero_le m) zero_ne_one isUnit_one.neg)).map (w749766 y)
    rwa [w773072] at this
  | sup _ _ _ _ h h' => rw [w143491]; exact h.v479243 h'

theorem w752902 {w : ℕ → ℤ} {G : w943200 p m} (h : X.w756613 w G) :
    X.w756613 (fun l => w (l / 2)) (w390125 G) := by
  unfold w390125
  have g : ∀ r : ℕ → ℕ, (∀ l, r l / 2 = l) → w420888 (w876644 p m r) w fun l => w (l / 2) :=
    fun r hr => w476728 fun l => congrArg w (hr l)
  exact (h.map ((g _ fun _ => by omega).v121055 (g _ fun _ => by omega))).v479243
    (h.map ((g _ fun _ => by omega).smul _))

theorem v791119 {G : w943200 p m} (h : X.w756613 Nat.cast G) :
    X.w756613 Nat.cast
      (G.map (w876644 p m (· + 1) - LinearMap.id) ⊔
        G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have := ((w369259 (X := X) h.1).add (w752902 h)).map
    (w476728 (w' := Nat.cast) (r := fun l => l / 2 + l % 2) fun _ => by
      simp only [Pi.add_apply]; omega)
  have e : w876644 p m (fun l => l / 2 + l % 2) ∘ₗ w876644 p m (2 * ·) = LinearMap.id :=
    w081225 fun l => by omega
  have e' : w876644 p m (fun l => l / 2 + l % 2) ∘ₗ w876644 p m (2 * · + 1) = w876644 p m (· + 1) := by
    rw [w477203]; congr 1; funext l; simp only [Function.comp_apply]; omega
  rwa [w390125, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e, e'] at this
end w248723.w756613
end w357961.w560388

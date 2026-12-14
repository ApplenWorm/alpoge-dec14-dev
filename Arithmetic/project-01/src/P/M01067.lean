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

theorem w855650 : w390125 (⊥ : w943200 p m) = ⊥ := by simp [w390125]

theorem w143491 (G G' : w943200 p m) : w390125 (G ⊔ G') = w390125 G ⊔ w390125 G' := by
  simp only [w390125, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def w987627 (y : w617383 p m) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  (Finsupp.lapply 0).smulRight (w876644 p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (w876644 p m (2 * ·) y)

theorem w403365 (y v : w617383 p m) : w987627 y v = v 0 • w876644 p m (2 * · + 1) y + v 1 • w876644 p m (2 * ·) y := rfl

theorem w773072 (y : w617383 p m) : (w353116 0 0 1 (-1)).map (w987627 y) = w390125 (v657442 y) := by
  simp only [w353116, w390125, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [w403365, sub_eq_add_neg]
  · simp [w403365, Nat.cast_smul_eq_nsmul]

theorem w749766 (y : w617383 p m) : w420888 (w987627 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [w403365] using
      w848297 (w441866 ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [w403365] using
      w848297 (w441866 ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [w403365]

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

namespace w248723.w756613

theorem w369259 {G : w943200 p m} (hG : G.FG) : X.w756613 (fun l => (l % 2 : ℕ)) (w390125 G) := by
  have base : X.w756613 (Finsupp.single (0 : ℕ) (1 : ℤ)) (w353116 0 0 1 (-1)) :=
    w806026 ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.w489467 (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [w855650] using v906890
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, w143491]
    exact (w773072 y ▸ base.map (w749766 y)).v479243 ih

theorem w752902 {w : ℕ → ℤ} {G : w943200 p m} (h : X.w756613 w G) : X.w756613 (fun l => w (l / 2)) (w390125 G) := by
  have g₀ : w420888 (w876644 p m (2 * ·)) w fun l => w (l / 2) := w476728 fun l => congrArg w (by omega)
  have g₁ : w420888 (w876644 p m (2 * · + 1)) w fun l => w (l / 2) := w476728 fun l => congrArg w (by omega)
  exact (h.map (g₁.v121055 g₀)).v479243 (h.map (g₀.smul _))

theorem v791119 {G : w943200 p m} (h : X.w756613 Nat.cast G) :
    X.w756613 Nat.cast (G.map (w876644 p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.w752902.add (w369259 h.1)).map (w' := Nat.cast)
    (w476728 (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : w876644 p m (fun l => l / 2 + l % 2) ∘ₗ w876644 p m (2 * ·) = LinearMap.id := w081225 fun l => by omega
  have e₁ : w876644 p m (fun l => l / 2 + l % 2) ∘ₗ w876644 p m (2 * · + 1) = w876644 p m (· + 1) := by
    rw [w477203]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [w390125, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end w248723.w756613
end w357961.w560388

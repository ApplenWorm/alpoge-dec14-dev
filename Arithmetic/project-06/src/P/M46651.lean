module

public import P.M33991
public import P.M41337

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev w359708 (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def v493246 (T : (∀ v, X v) → ℚ) (x : w359708 T) : ℚ := T x.1

def w803705 (T : (∀ v, X v) → ℚ) (v : V) : Setoid (w359708 T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem w801007 (hT : T ≠ 0) : Nonempty (w359708 T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem w183610 (hT : T ≠ 0) : v493246 T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem w438802 {x x' : w359708 T} (h : ∀ v, w803705 T v x x') : x = x' := Subtype.ext (funext h)

private theorem w938663 {P : Type} [Fintype P] (π : P → V) :
    (w536946 (v493246 T) fun p x => x.1 (π p)) = w536946 T fun p x => x (π p) := by
  classical
  funext z
  rw [w536946, w536946, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem w814000 [Nonempty V] (y : V → v297605) : G.val (w156992 T y) = w255801 G (v493246 T) y (w803705 T) := by
  have h : (w536946 T fun v x => x v) = T := funext fun z => by
    rw [w536946, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← w938663 fun v => v, w803547]
  rfl

theorem w901070 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → v297605) :
    G.val (w156992 (w598649 T A) y) = w255801 G (v493246 T) y fun p => w803705 T p.1 := by
  have h : w598649 T A = w536946 T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => w229764 Iff.rfl
  rw [h, ← w938663 Prod.fst, w803547]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem w927832 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : w539481 T v = v923614 (w803705 T v) := by
  classical
  rw [w539481, v923614, w803705, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def w398169 (h : w462933 T ξ Y Γ ρ) : MulAction Γ (w359708 T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem w732984 (h : w462933 T ξ Y Γ ρ) (e : E) : w803705 T (.inl false) ≤ w803705 T (.inr e) :=
  fun x x' hx => h.w030617 x.1 x'.1 x.2 x'.2 hx e

theorem w291849 (h : w462933 T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : w803705 T (.inr e) ≤ w803705 T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem w924032 (h : w462933 T ξ Y Γ ρ) (g : Γ) (x : w359708 T) :
    letI := w398169 h; v493246 T (g • x) = v493246 T x := h.inv g x.1

theorem w699225 (h : w462933 T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := w398169 h; w285412 Γ (w803705 T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem w967187 (h : w462933 T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := w398169 h; v746880 Γ (w803705 T v) := by
  let := w398169 h
  have end' : ∀ s, v746880 Γ (w803705 T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (w732984 h e)]

end chain

end w357961.v174784.v921000

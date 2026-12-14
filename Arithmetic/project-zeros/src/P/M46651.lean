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
  let ⟨x, hx⟩ := Function.ne_iff.mp hT; ⟨⟨x, hx⟩⟩

theorem w183610 (hT : T ≠ 0) : v493246 T ≠ 0 :=
  fun h => (w801007 hT).elim fun x => x.2 (congrFun h x)

theorem w438802 {x x' : w359708 T} (h : ∀ v, w803705 T v x x') : x = x' := Subtype.ext (funext h)

private theorem w938663 {P : Type} [Fintype P] (π : P → V) :
    (w536946 (v493246 T) fun p x => x.1 (π p)) = w536946 T fun p x => x (π p) := by
  funext z
  unfold w536946 v493246
  rw [← sum_filter_of_ne (p := (T · ≠ 0)) fun x _ => mt fun h => by simp [h],
    ← sum_subtype_eq_sum_filter, subtype_univ]

open Classical in
private theorem w271013 : w536946 T (fun v (x : ∀ v, X v) => x v) = T := by
  funext z
  refine (Fintype.sum_eq_single z fun x hx => ?_).trans (by simp)
  exact if_neg fun h => hx (funext h).symm

variable (G : Flat)

theorem w814000 [Nonempty V] (y : V → v297605) : G.val (w156992 T y) = w255801 G (v493246 T) y (w803705 T) := by
  have h := w803547 G (v493246 T) (fun v x => x.1 v) y
  rwa [w938663, w271013] at h

theorem w901070 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (y : V × A → v297605) :
    G.val (w156992 (w598649 T A) y) = w255801 G (v493246 T) y fun p => w803705 T p.1 := by
  have h : w598649 T A = w536946 T fun (p : V × A) x => x p.1 :=
    funext fun z => sum_congr rfl fun x _ => w229764 Iff.rfl
  rw [h, ← w938663 Prod.fst]
  apply w803547

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem w927832 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) :
    w539481 T v = v923614 (w803705 T v) := by
  unfold w539481 v923614
  congr 2
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)).trans
    (Nat.card_congr (Setoid.quotientKerEquivRange fun x : w359708 T => x.1 v)).symm

@[reducible] def w398169 (h : w462933 T ξ Y Γ ρ) : MulAction Γ (w359708 T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x :=
    Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem w732984 (h : w462933 T ξ Y Γ ρ) (e : E) :
    w803705 T (.inl false) ≤ w803705 T (.inr e) :=
  fun x x' hx => h.w030617 x.1 x'.1 x.2 x'.2 hx e

theorem w291849 (h : w462933 T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') :
    w803705 T (.inr e) ≤ w803705 T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem w924032 (h : w462933 T ξ Y Γ ρ) (g : Γ) (x : w359708 T) :
    letI := w398169 h; v493246 T (g • x) = v493246 T x :=
  h.inv g x.1

theorem w699225 (h : w462933 T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := w398169 h; w285412 Γ (w803705 T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem w967187 (h : w462933 T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := w398169 h; v746880 Γ (w803705 T v) := by
  letI := w398169 h
  have ho (s : Bool) : v746880 Γ (w803705 T (.inl s)) := fun x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [ho s, (ho false).mono (w732984 h e)]

end chain

end w357961.v174784.v921000

module

public import P.M46990

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388

inductive w689164 (α : Type)
  | atom (a : α)
  | sup (x y : w689164 α)
  | inf (x y : w689164 α)

namespace w689164
variable {α β γ : Type}
instance : Max (w689164 α) := ⟨sup⟩
instance : Min (w689164 α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : w689164 α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def v011456 (f : α → w689164 β) : w689164 α → w689164 β
  | atom a => f a
  | sup x y => sup (x.v011456 f) (y.v011456 f)
  | inf x y => inf (x.v011456 f) (y.v011456 f)
def map (f : α → β) (x : w689164 α) : w689164 β := x.v011456 fun a => atom (f a)
def v783589 (q : α → Prop) : w689164 α → Prop
  | atom a => q a
  | sup x y => x.v783589 q ∧ y.v783589 q
  | inf x y => x.v783589 q ∧ y.v783589 q
def v350108 (x₀ : w689164 α) (l : List (w689164 α)) : w689164 α := l.foldr sup x₀
def v978533 (x₀ : w689164 α) (l : List (w689164 α)) : w689164 α := l.foldr inf x₀

section w002978
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem w328088 (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem w325544 (x y : w689164 α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem w148012 (x y : w689164 α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem w902125 (q : α → Prop) (a : α) : (atom a).v783589 q ↔ q a := Iff.rfl
@[simp] theorem w927662 (g : α → w689164 β) (a : α) : (atom a).v011456 g = g a := rfl
@[simp] theorem w730700 (g : α → w689164 β) (x y : w689164 α) : (x ⊔ y).v011456 g = x.v011456 g ⊔ y.v011456 g := rfl
@[simp] theorem w198461 (g : α → w689164 β) (x y : w689164 α) : (x ⊓ y).v011456 g = x.v011456 g ⊓ y.v011456 g := rfl
theorem w979088 (h : β → L) (g : α → w689164 β) (x : w689164 α) : (x.v011456 g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem v803917 (h : β → L) (g : α → β) (x : w689164 α) : (x.map g).eval h = x.eval (h ∘ g) := w979088 h _ x
theorem w426254 (g : α → w689164 β) (h : β → w689164 γ) (x : w689164 α) : (x.v011456 g).v011456 h = x.v011456 fun a => (g a).v011456 h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem v783589.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : w689164 α} (hx : x.v783589 q) : x.v783589 q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem v783589.v011456 {q : α → Prop} {q' : β → Prop} {g : α → w689164 β} (h : ∀ a, q a → (g a).v783589 q') {x : w689164 α}
    (hx : x.v783589 q) : (x.v011456 g).v783589 q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem v783589.v132512 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : w689164 α}
    (hx : x.v783589 fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem w103885 (q : α → Prop) (x₀ : w689164 α) (l : List (w689164 α)) : (v350108 x₀ l).v783589 q ↔ x₀.v783589 q ∧ ∀ x ∈ l, x.v783589 q := by
  induction l with
  | nil => simp [v350108]
  | cons y l ih => simp only [v350108, List.foldr_cons, v783589, List.forall_mem_cons] at ih ⊢; tauto
theorem w681540 (q : α → Prop) (x₀ : w689164 α) (l : List (w689164 α)) : (v978533 x₀ l).v783589 q ↔ x₀.v783589 q ∧ ∀ x ∈ l, x.v783589 q := by
  induction l with
  | nil => simp [v978533]
  | cons y l ih => simp only [v978533, List.foldr_cons, v783589, List.forall_mem_cons] at ih ⊢; tauto
theorem w945229 {x₀ : w689164 α} {l : List (w689164 α)} {b : L} :
    (v350108 x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [v350108]
  | cons y l ih => simp only [v350108, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem w940768 {x₀ : w689164 α} {l : List (w689164 α)} {b : L} :
    b ≤ (v978533 x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [v978533]
  | cons y l ih => simp only [v978533, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem w362030 (g : α → w689164 β) (x₀ : w689164 α) (l : List (w689164 α)) :
    (v350108 x₀ l).v011456 g = v350108 (x₀.v011456 g) (l.map (v011456 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem w707566 (g : α → w689164 β) (x₀ : w689164 α) (l : List (w689164 α)) :
    (v978533 x₀ l).v011456 g = v978533 (x₀.v011456 g) (l.map (v011456 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end w002978
end w689164

abbrev w300491 (A : Type) := Fin 7 → A
abbrev w036615 (n : ℕ) := Option (Fin 6 × Fin n)
def w036615.v153197 {n : ℕ} : w036615 n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def w036615.v879376 {n : ℕ} : w036615 n → ℕ
  | none => 0
  | some q => q.2
abbrev w536022 (n : ℕ) := w036615 n × Bool
abbrev w654877 (n : ℕ) := w536022 n × Fin n → ℝ≥0

def v099498 {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : w300491 A) (E : w536022 n → M) : w536022 n → M
  | (β, false) => E (β, false) + y β.v153197 • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : w036615 n → ℝ≥0) : w654877 n := fun q =>
  if (q.2 : ℕ) = q.1.1.v879376 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def o097893 (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : w036615 n => β.v153197 ∈ T).card

structure v995607 (V : Type) (n : ℕ) where
  y : V
  s : w036615 n → ℝ≥0
  t : w036615 n → ℝ≥0
  β : ℝ
def v995607.map {V V' : Type} {n : ℕ} (f : V → V') (x : v995607 V n) : v995607 V' n := ⟨f x.y, x.s, x.t, x.β⟩
def v995607.v010796 {V : Type} {n : ℕ} (x : v995607 V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def w616971 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} (ζ : w075803.w745122 W n)
    (E : w536022 n → w075803.w131897 → ZMod (p ^ n)) (σ : ℝ) (x : v995607 (w300491 (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (v099498 x.y E) (wt x.s x.t)).step (x.β * σ)

inductive w667447 (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def w667447.map {V V' : Type} (f : V → V') : w667447 V → w667447 V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def w667447.v364617 {V : Type} : w667447 V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure w816080 where
  A : ℝ
  ε : ℝ
  w722946 : 0 < A
  ε_pos : 0 < ε

namespace w816080
variable (s : w816080) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem w161285 : 0 < s.N := div_pos s.ε_pos s.w722946
def w907786 (β : w036615 n) (α : ℝ) : v995607 V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def v036057 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : v995607 V n := ⟨0, 0, fun β => ω β.v153197, γ * s.N⟩
def w305471 (z : V) (T : Finset (Fin 7)) (θ : ℝ) : v995607 V n :=
  ⟨z, fun β => if β.v153197 ∈ T then 1 else 0, 0, o097893 n T * s.A - θ * s.N⟩
def M : w689164 (v995607 V n) :=
  .v978533 (.atom (w907786 n none s.A)) ((Finset.univ : Finset (w036615 n)).toList.map fun β =>
    .atom (w907786 n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def v129527 : w689164 (v995607 V n) :=
  s.M n ⊓ .v350108 (.atom (s.v036057 n 1 1)) ((Finset.univ : Finset (w036615 n)).toList.map fun β =>
    .atom (w907786 n β (s.A + s.ε * s.N)))
def S : w667447 V → w689164 (v995607 V n)
  | .t z T θ => (s.M n ⊓ .atom (s.w305471 n z T θ)) ⊔ s.v129527 n
  | .c ω γ => (s.M n ⊓ .atom (s.v036057 n ω γ)) ⊔ s.v129527 n
end w816080

end w357961.w560388

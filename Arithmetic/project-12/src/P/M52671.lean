module

public import P.M84332
public import P.M41727

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

def w756867 {α : Type} : w689164 α → ℕ
  | .atom _ => 1
  | .sup x y => w756867 x + w756867 y
  | .inf x y => w756867 x + w756867 y
theorem w935253 {α β : Type} (f : α → β) (x : w689164 α) : w756867 (x.map f) = w756867 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [w694147 L] [w694147 L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem w548518 (x : w689164 α) : 1 ≤ w756867 x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem w091668 {q : α → Prop} {x : w689164 α} (hx : x.v783589 q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem w725146 (a a' b b' : L) : w919496.v560712 (a ⊔ b) (a' ⊔ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w886451 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [w919496.w654087 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), w919496.w886451 a a' b]

private theorem w191230 (a a' b b' : L) : w919496.v560712 (a ⊓ b) (a' ⊓ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w899867 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [w919496.w654087 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), w919496.w899867 a a' b]

private theorem w812591 (a a' b b' : L) :
    |w919496.rel a b - w919496.rel a' b'| ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  rw [w919496.w189959, w919496.w189959, abs_le]
  constructor <;> linarith [w919496.w668624 a a' b, w919496.w668624 a' b' b, w919496.w668624 a' a b',
    w919496.w668624 a b b', w919496.w858848 a a', w919496.w858848 a' a, w919496.w858848 b b',
    w919496.w858848 b' b]

private theorem w619665 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : w919496.v560712 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [w919496.w640794, w919496.w217093 (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [w919496.w391512 S S', w919496.w391512 (f S) (f S')]

theorem w871926 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : w689164 α}
    (hx : x.v783589 fun a => (O ≤ s a ∧ s a ≤ M) ∧ w919496.v560712 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ w919496.v560712 (f (x.eval s)) (x.eval b) ≤ (5 * w756867 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := w091668 hx
    exact (w919496.w678893 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [w756867]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨w382937, w287158⟩ := ih hx.1
    obtain ⟨my, w738747⟩ := ih' hx.2
    refine ⟨⟨w382937.1.trans le_sup_left, sup_le w382937.2 my.2⟩, ?_⟩
    have h₁ := w619665 inf len w382937 my
    have h₂ := w725146 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := w919496.w654087 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [w689164.eval, w756867]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨w382937, w287158⟩ := ih hx.1
    obtain ⟨my, w738747⟩ := ih' hx.2
    refine ⟨⟨le_inf w382937.1 my.1, inf_le_left.trans w382937.2⟩, ?_⟩
    have h₂ := w191230 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [w689164.eval, w756867, inf _ _ my.1]
    push_cast
    linarith

theorem w110972 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : w689164 α}
    (hx : x.v783589 fun a => (O ≤ s a ∧ s a ≤ M) ∧ w919496.v560712 (f (s a)) (b a) ≤ e)
    (hy : y.v783589 fun a => (O ≤ s a ∧ s a ≤ M) ∧ w919496.v560712 (f (s a)) (b a) ≤ e) :
    |w919496.rel (x.eval s) (y.eval s) - w919496.rel (x.eval b) (y.eval b)| ≤ 5 * (w756867 x + w756867 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := w091668 hx
    exact (w919496.w678893 ..).trans ha
  obtain ⟨w382937, w287158⟩ := w871926 inf len hx
  obtain ⟨my, w738747⟩ := w871926 inf len hy
  have e₁ := abs_le.1 (len _ w382937.1 w382937.2)
  have e₂ := abs_le.1 (len _ (le_inf w382937.1 my.1) (inf_le_left.trans w382937.2))
  have e₃ := abs_le.1 (w812591 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [w919496.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end w357961.w560388.w779380

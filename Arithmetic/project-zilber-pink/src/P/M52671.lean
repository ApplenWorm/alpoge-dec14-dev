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
  induction x <;> simp_all [w756867, w689164.map, w689164.v011456]

variable {L L' : Type} [w694147 L] [w694147 L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type}
  {s : α → L} {b : α → L'}

theorem w548518 (x : w689164 α) : 1 ≤ w756867 x := by
  induction x <;> simp only [w756867] <;> omega

private theorem w725146 (a a' b b' : L) :
    w919496.v560712 (a ⊔ b) (a' ⊔ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w886451 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [w919496.w654087 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), w919496.w886451 a a' b]

private theorem w191230 (a a' b b' : L) :
    w919496.v560712 (a ⊓ b) (a' ⊓ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w899867 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [w919496.w654087 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), w919496.w899867 a a' b]

private theorem w812591 (a a' b b' : L) :
    |w919496.rel a b - w919496.rel a' b'| ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  rw [abs_le, w919496.w189959, w919496.w189959]
  constructor <;> linarith [w919496.w668624 a a' b, w919496.w668624 a' b' b,
    w919496.w668624 a' a b', w919496.w668624 a b b', w919496.w858848 a a',
    w919496.w858848 a' a, w919496.w858848 b b', w919496.w858848 b' b]

private theorem w619665 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L}
    (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) :
    w919496.v560712 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  obtain ⟨⟨hO, hM⟩, w494166, hM'⟩ := And.intro h h'
  have mono : ∀ {T U : L}, T ≤ U → O ≤ U → f T ≤ f U := fun hTU hU =>
    inf_eq_left.1 (by rw [← inf _ _ hU, inf_eq_left.2 hTU])
  have hU : O ≤ S ⊔ S' := le_sup_of_le_left hO
  rw [w919496.w640794, w919496.w217093 (sup_le (mono le_sup_left hU) (mono le_sup_right hU))]
  have m₁ := w919496.w391512 (f S) (f S')
  have m₂ := w919496.w391512 S S'
  rw [← inf S S' w494166] at m₁
  obtain ⟨-, l₁⟩ := abs_le.1 (len _ hU (sup_le hM hM'))
  obtain ⟨-, l₂⟩ := abs_le.1 (len _ (le_inf hO w494166) (inf_le_left.trans hM))
  obtain ⟨l₃, -⟩ := abs_le.1 (len _ hO hM)
  obtain ⟨l₄, -⟩ := abs_le.1 (len _ w494166 hM')
  linarith

private theorem w270443 {x : w689164 α}
    (hx : x.v783589 fun a => (O ≤ s a ∧ s a ≤ M) ∧ w919496.v560712 (f (s a)) (b a) ≤ e) : 0 ≤ e := by
  induction x with
  | atom a => exact (w919496.w678893 _ _).trans hx.2
  | sup x y ih _ | inf x y ih _ => exact ih hx.1

theorem w871926 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : w689164 α}
    (hx : x.v783589 fun a => (O ≤ s a ∧ s a ≤ M) ∧ w919496.v560712 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧
      w919496.v560712 (f (x.eval s)) (x.eval b) ≤ (5 * w756867 x - 4) * e := by
  induction x with
  | atom a => exact ⟨hx.1, by simp only [w689164.eval, w756867]; push_cast; linarith [hx.2]⟩
  | sup x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, w287158⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, w738747⟩ := ihy hx.2
    refine ⟨⟨le_sup_of_le_left hX, sup_le hX' hY'⟩, ?_⟩
    simp only [w689164.eval, w756867]; push_cast
    linarith [w619665 inf len ⟨hX, hX'⟩ ⟨hY, hY'⟩, w725146 (f (x.eval s)) (x.eval b)
      (f (y.eval s)) (y.eval b), w919496.w654087 (f (x.eval s ⊔ y.eval s))
      (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)]
  | inf x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, w287158⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, w738747⟩ := ihy hx.2
    have := w191230 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have := w270443 hx.1
    refine ⟨⟨le_inf hX hY, inf_le_left.trans hX'⟩, ?_⟩
    simp only [w689164.eval, w756867]; rw [inf _ _ hY]; push_cast; linarith

theorem w110972 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : w689164 α}
    (hx : x.v783589 fun a => (O ≤ s a ∧ s a ≤ M) ∧ w919496.v560712 (f (s a)) (b a) ≤ e)
    (hy : y.v783589 fun a => (O ≤ s a ∧ s a ≤ M) ∧ w919496.v560712 (f (s a)) (b a) ≤ e) :
    |w919496.rel (x.eval s) (y.eval s) - w919496.rel (x.eval b) (y.eval b)| ≤
      5 * (w756867 x + w756867 y) * e := by
  obtain ⟨⟨hX, hX'⟩, w287158⟩ := w871926 inf len hx
  obtain ⟨⟨hY, hY'⟩, w738747⟩ := w871926 inf len hy
  obtain ⟨h₁, h₂⟩ := abs_le.1 (w812591 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (len _ hX hX')
  obtain ⟨l₃, l₄⟩ := abs_le.1 (len _ (le_inf hX hY) (inf_le_left.trans hX'))
  have := w270443 hx
  rw [abs_le]; unfold w919496.rel at *; rw [← inf _ _ hY] at h₁ h₂; push_cast
  constructor <;> linarith

end w357961.w560388.w779380

import P.M07340

namespace w595962.v531393

open w814108 w826873 w588922
open private w907116 from P.M85154

attribute [local irreducible] Computable

attribute [local fun_prop] w571240 w020505 w637368
  w688893 w537898 w161433 w907116

@[fun_prop] theorem w543478 : Computable w166684 :=
  w217432.w686899.w980339 (w217432.w686899.map w935250 (w217432.w686899.v563674 .snd))

@[fun_prop] theorem w575801 : Computable w404639 := by
  unfold w404639
  fun_prop

@[fun_prop] theorem w205628 : Computable w401342 := by
  unfold w401342
  fun_prop

@[fun_prop] theorem w713218 : Computable w032286 := by
  unfold w032286
  fun_prop

@[fun_prop] theorem w061056 : Computable w194263 := by
  unfold w194263
  fun_prop

@[fun_prop] theorem w026252 : Computable w179816 := by
  unfold w179816
  fun_prop

@[fun_prop] theorem w712511 : Computable w157836 := by
  unfold w157836
  fun_prop

@[fun_prop] theorem w103139 : Computable w081561 := by
  unfold w081561
  fun_prop

@[fun_prop] theorem w119703 : Computable w710886 := by
  unfold w710886
  fun_prop

@[fun_prop] theorem w039601 : Computable w090824 := by
  unfold w090824
  fun_prop

@[fun_prop] theorem w079048 : Computable w764206 := by
  unfold w764206
  fun_prop

@[fun_prop] theorem w902700 : Computable w168538 := by
  unfold w168538
  fun_prop

@[fun_prop] theorem w792285 : Computable w596692 := by
  unfold w596692
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem w693525 : Computable fun a => w871670 (b a) (S a) := by
  unfold w871670
  fun_prop

@[fun_prop] theorem w292788 : Computable fun a => w100696 (b a) (S a) := by
  unfold w100696
  fun_prop

@[fun_prop] theorem w595236 : Computable fun a => w764789 (b a) (S a) := by
  unfold w764789
  fun_prop

@[fun_prop] theorem w609145 : Computable fun a => w660788 (b a) (S a) := by
  unfold w660788
  fun_prop

@[fun_prop] theorem w105223 : Computable fun a => w657636 (b a) (S a) := by
  unfold w657636 w249687
  fun_prop

@[fun_prop] theorem w044731 (hk : Computable k) : Computable fun a => w254969 (b a) (S a) (k a) := by
  unfold w254969 w591203
  fun_prop

@[fun_prop] theorem w475836 (hk : Computable k) : Computable fun a => w015496 (b a) (S a) (k a) := by
  simp only [w015496, ← w166684.eq_1]
  fun_prop

@[fun_prop] theorem w217756 (hk : Computable k) :
    Computable fun a => w254775 (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [w254775, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem w012552 : Computable fun a => w385343 (b a) (n a) (S a) := by
  simp only [w385343]
  fun_prop

@[fun_prop] theorem w773867 (hk : Computable k) :
    Computable fun a => w419404 (b a) (n a) (k a) (S a) := by
  unfold w419404
  fun_prop

@[fun_prop] theorem w857285 (hk : Computable k) :
    Computable fun a => w334599 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + w710886 B := by fun_prop
  have v : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (w352827 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by fun_prop
  have w : Computable fun a => w254969 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [w334599] using u.comp (w217432.w686899.add (w217432.w686899.add (v.comp (hn.pair d))
    (v.comp (hn.pair (w713218.comp (w217432.w686899.add hb hk))))) w)

theorem w999748 : Computable fun a => w866604 (b a) (n a) (S a) := by
  unfold w866604
  fun_prop

theorem w773343 : Computable fun a => w966917 (b a) (n a) (S a) := by
  have k := w217432.w686899.v038148 (w105223 hb hS)
  have l := w609145 hb k
  have B := w857285 hb hS hn l
  have D := w217432.w686899.add (w217432.w686899.add (w773867 hb B hn k)
    (w217432.w686899.mul (w217432.w686899.mul hn B) (w217432.w686899.mul (.const 2) (w217432.w686899.pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [w966917] using
    w217432.w686899.add (u.comp (w217432.w686899.pow (.const 3) (w217432.w686899.mul D D))) (w217432.w686899.add (w217432.w686899.add k D) D)

theorem w041307 : Computable fun a => v487260 (b a) (n a) (S a) := by
  unfold v487260
  fun_prop

end w595962.v531393

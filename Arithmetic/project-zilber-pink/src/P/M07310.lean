import P.M63005
import P.M86607
import P.M32157
import P.M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Matrix Filter w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l m m' m'' p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : w151962 n m R} {b : w151962 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : w427199 n A} {u : Fin m → A}
namespace w636364
variable (o : w636364 p H Λ a)
include o
variable (hp : p.Prime) (h : w544874 p I π)
include hp h
variable (w457948 : v974137 (.span {π}) x x')
include w457948
variable (t : w568236 H a I x x' Y)
include t
end w636364
theorem w742225 : w372996 := fun _ _ H s => (w056184 s).v817128 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h w457948 => by
  have o := w254398 ok
  refine ⟨o.w649965 hp h w457948, fun Y t => ?_⟩
  obtain ⟨w747348, w583709⟩ := o.w609755 hp h w457948 t
  have := h.2.2.1
  exact ⟨w747348, fun i j => Ideal.mem_span_singleton.2 (w583709 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).w988505 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) w747348 (low (e ▸ w583709)), fun _ _ => o.w948337 hp h w457948 t⟩⟩
theorem w558112 : w123242 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ w594483 fl _ _ _ _ _ _ h w457948 t =>
  (w254398 ok).w812350 hp h w457948 t (w254398 w594483) fl⟩
theorem w081747 : w010274 := fun _ _ H s => (w056184 s).v817128 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa w384715 => by
  have o := w254398 ok
  have h := w206300 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have w457948 := fun x : R →+* A => w411717 (x := x) w384715 ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.w649965 hp h (w457948 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨w747348, w583709⟩ := o.w609755 hp h (w457948 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).w988505 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) w747348 (low w583709)
  obtain ⟨k, w456038, w475049⟩ := ok.wn
  refine ⟨⟨_, w939312 c1 (w179757 w456038 x), by rw [w475049, Matrix.map_mul, w449680, ← mul_assoc, c2, mul_assoc]⟩, fun d => w126605
    (o.w933898 h.2.2.2.1 (w251474 ok) d) (o.w589231 hp h (w457948 x) t (d.map_natCast p) (w560396 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have w066881 : v974137 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.w649965 hp h w066881
  have z' := w660661 φ (v011502 φ) z
  have t₃ := o.w948337 hp h w066881 t₂ (w457948 x') t₁
  rw [w697109, mul_assoc, ← o.w812350 hp h z.1 z o (w251474 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.w649965 hp h t₃.1).unique t₃ (o.w948337 hp h (w457948 x) t z'.1 z')]⟩
theorem w035795 : w186554 := fun _ _ H s => (w056184 s).v817128 fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.w076561.elim fun e he => (w254398 ok).w542260 hp h G e he x, fun _ => G.w100519 h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end w581521.w568236

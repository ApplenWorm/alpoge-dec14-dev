import P.M60232
import P.M86607
import P.M79009
import P.M07310
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w926680
open Matrix w380013 w380013.w559729
open w581521.w568236 (w636364 w254398 w660661 w126605 w411717 v011502 w206300 w251474 w862183 w809764)
open w692049 (w555103)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : w151962 n m R} {b : w151962 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : w427199 n A}
  {Z Z' : w295602 n A}
theorem w422338 (s : w476069.Std H) : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 3) w399838.Y.w943200 fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → w613442 p H μ := by
  obtain ⟨c, c0, h⟩ := w056184 s
  obtain ⟨c1, -, h1⟩ := w581521.w568236.w081747 _ _ H s
  obtain ⟨c2, -, h2⟩ := w581521.w568236.w035795 _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P w384715 f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P w384715).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (w206300 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have w042391 : IsUnit (2 * 3 : A) := by convert E.w042391 using 1; norm_num
  have γ : w476069.w161820 H A := ⟨isUnit_of_mul_isUnit_left w042391, isUnit_of_mul_isUnit_right w042391, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.w778835 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from w476069.w689330 i] at this
    rw [w476069.w689330]; exact this⟩
  obtain ⟨g', -, e⟩ := w476069.v011509.w086024 γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), w476069.v011509.w165530 γ h⟩, fun i j z => by_contra fun c =>
    z (w476069.v011509.w433694 h i j c)⟩
theorem w300476 {Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop}
    (h : ∀ p n l (H : w555103 n l) μ Λ c, w613442 p H μ → Q p H μ Λ c) : w453426 (w185926 := (Nat.mul 30 (w399838.Y.v836415 4))) (Sₜ := w399838.Y.w632472.top) Q :=
  fun n l H s => (w422338 s).v817128 fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩
namespace w613442
variable (K : w613442 p H μ) (ok : a.v364617 p H μ Λ) (P : w590302 p A)
include K ok P
end w613442
theorem w314807 : w367044 := w581521.w380013.w063171.up ( w300476 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ w594483 fl f c _ _ _ _ P _ => K.w666010 ok P w594483 fl f c)
end w581521.w556393.w926680

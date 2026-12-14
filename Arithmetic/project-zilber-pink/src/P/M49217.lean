import P.M33219
import P.M86607
import P.M12420
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w960598
open Matrix w380013 w380013.w559729 w579530
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : w798693 p W m}
  {β : A →+* B}
def w190108 : Prop := w453426 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], w590302 p A → w380013.w559729.w161820 H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ v885827 p H μ σ N,
  w925180 H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem w500291 : w190108 := fun _ _ H s => (w056184 s).v817128 fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : w476069.w161820 H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.w042391),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.w042391), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.w778835 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from w476069.w689330 i] at this
      rw [w476069.w689330]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨w318516 (w885129 _) (w733844 fun i j => not_imp_comm.1 ((γ.w484050 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, w906207, w225860, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (w141970 ((γ.w667625 h).1.map j.mapMatrix)).isRegular⟩
end w581521.w556393.w960598

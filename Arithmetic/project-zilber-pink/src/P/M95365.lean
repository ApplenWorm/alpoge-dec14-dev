import P.M90463
import P.M86607
import P.M22567
import P.M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 IsLocalRing
open w692049 (w555103)
section
variable {n l : ℕ} {H : w555103 n l}
theorem w289932 (w109143 : w476069.w271660) (σ : w476069.Std H) : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 2) w399838.Y.w943200 fun c => w239167 H c := by
  obtain ⟨c, -, h⟩ := σ.w226299
  obtain ⟨c', -, h'⟩ := w109143 n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have w338389 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → w476069.v364617 c' (⊤ : Subring R) := fun u =>
    (w338389 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : w427199 n R}, IsUnit ((c + c').factorial : R) → g ∈ w476069.G H Λ ⊤ →
      w231902 H Λ g ∧ g⁻¹ ∈ w476069.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.w667625 m, fun i j z => by_contra fun k => z (w476069.v011509.w433694 m i j k)⟩,
    ((h _ u).1.w086024 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (w433939 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((w860305 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (w179757 a τ).1
  rw [w476069.w749008 (h _ u').1.two] at q'
  rw [w476069.w749008 t] at q
  obtain ⟨δ, ⟨d1, k, w456038, w475049⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', w303567, w824431⟩, -⟩ := (q 1).1 (w835229 (Λ := ⊤)).1
  have mp : ∀ {δ : w427199 n ℤ} {g k : w427199 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, w476069.w558780 τ t w456038, mp w475049⟩ ⟨d2, _, mul_mem (w476069.w558780 τ t w303567) m, by
    rw [← mul_assoc, ← mp w824431, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from w766342 (w338389 u).isRegular (by
    rw [w475049, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, w824431, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 (a1 u w303567).1)])]
  exact mul_mem (a1 u w303567).2 w456038
end
variable {p m m' : ℕ} {e : Loc p} {Λ : w476069.v574918 e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : w151962 e.s.N m R} {b : w151962 e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : w427199 e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : w427199 e.s.N R}
variable (v : w590302 p e.w.V)
include v
variable (K : w613442 p e.H e.μ Λ)
include K
variable (o : a.v364617 p e.H e.μ Λ)
include o
end w581521.w380013.w990750

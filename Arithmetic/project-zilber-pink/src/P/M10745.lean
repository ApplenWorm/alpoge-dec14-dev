import P.M85170
import P.M86607
import P.M01716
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
open MvPowerSeries
variable {ι : Type}
theorem w319663 : w579864 := w581521.w380013.w063171.up ( w300476 fun p n _ H μ Λ _ K _ R _ a ok A _ _ ι _ _ _ _ b N x y Γ Γ' P e f e1 e2 => by
  have : ∀ s, (∀ r, coeff s (y true r - y false r) = 0) ∧ ∀ i j, coeff s ((Γ true - Γ false) i j) = 0 := fun s => by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      obtain rfl | s0 := eq_or_ne s 0
      · exact ⟨fun r => (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (RingHom.congr_fun e1 r)), fun i j =>
          (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (congrFun (congrFun e2 i) j))⟩
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 s0
      obtain ⟨d, hd⟩ := w012213 (A := A) i
      have := P.2
      obtain ⟨w, hw⟩ := w581521.w568236.v032665 K.hp (mem_span_singleton_self (p : A)) hi
      have w849597 : ∀ c, d (C c) = 0 := fun c => MvPowerSeries.ext fun t => by
        classical
        rw [hd, coeff_C]; split_ifs with q <;> simp [q]
      exact v791119 (K.w113447 P) ok P constantCoeff (w226225 s) (coeff s).toAddMonoidHom w450368 d (hw ▸ (P.1.pow _).mul w.isRegular)
        (fun u => (hd u 0).trans (by simp)) (hd · s) (fun u q t l => by rw [hd, q t l, mul_zero]) (f _).1 (f _).1 ((f _).2 d w849597)
        ((f _).2 d w849597) (w464676 (g' := Γ'.map constantCoeff) (P.1.pow N) (by
          rw [← Matrix.map_mul, e]; ext i j; simp [one_apply, apply_ite constantCoeff])) e1 (fun r t l => (ih t l).1 r)
        fun i j t l => (ih t l).2 i j
  exact ⟨RingHom.ext fun r => sub_eq_zero.1 (MvPowerSeries.ext fun s => (this s).1 r),
    sub_eq_zero.1 (Matrix.ext fun i j => MvPowerSeries.ext fun s => (this s).2 i j)⟩)
end w581521.w556393.w926680

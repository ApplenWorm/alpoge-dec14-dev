import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def w849133 (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def w971688 (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section w538504

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 w223984 : L) (hx : x1 ∈ O) (hy : w223984 ∈ O)

def w801414 : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨w223984, hy⟩]

def w485854 : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (w801414 O x1 w223984 hx hy))

instance w485854.v659508 : (w485854 O x1 w223984 hx hy).IsPrime := RingHom.ker_isPrime _

def w617383 : Type := Localization.AtPrime (w485854 O x1 w223984 hx hy)

instance w617383.v799659 : CommRing (w617383 O x1 w223984 hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (w485854 O x1 w223984 hx hy)))

instance w617383.w194037 : Algebra (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (w485854 O x1 w223984 hx hy)))

instance w617383.w128610 : Algebra O (w617383 O x1 w223984 hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (w485854 O x1 w223984 hx hy)))

instance w617383.v903289 : IsLocalization (w485854 O x1 w223984 hx hy).primeCompl (w617383 O x1 w223984 hx hy) :=
  inferInstanceAs (IsLocalization (w485854 O x1 w223984 hx hy).primeCompl
    (Localization.AtPrime (w485854 O x1 w223984 hx hy)))

def w804643 : w617383 O x1 w223984 hx hy →+* O :=
  IsLocalization.lift (M := (w485854 O x1 w223984 hx hy).primeCompl) (g := w801414 O x1 w223984 hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def v395442 : w617383 O x1 w223984 hx hy := algebraMap (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) (MvPolynomial.X 0)

def w989778 : w617383 O x1 w223984 hx hy := algebraMap (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) (MvPolynomial.X 1)

def w053395 : w617383 O x1 w223984 hx hy :=
  v395442 O x1 w223984 hx hy - w989778 O x1 w223984 hx hy ^ 2 * Ring.inverse (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1))

def w095404 (u : w617383 O x1 w223984 hx hy) : w617383 O x1 w223984 hx hy := (derivative (w971688 (w053395 O x1 w223984 hx hy))).eval u

noncomputable def w265440 : ℕ → w617383 O x1 w223984 hx hy × w617383 O x1 w223984 hx hy
  | 0 => (0, 0)
  | 1 => (v395442 O x1 w223984 hx hy, w989778 O x1 w223984 hx hy)
  | 2 =>
    let ℓ := w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy)
    ((w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX (v395442 O x1 w223984 hx hy) (v395442 O x1 w223984 hx hy) ℓ,
      (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addY (v395442 O x1 w223984 hx hy) (v395442 O x1 w223984 hx hy)
        (w989778 O x1 w223984 hx hy) ℓ)
  | n + 3 =>
    let q := w265440 (n + 2)
    let ℓ := (q.2 - w989778 O x1 w223984 hx hy) * Ring.inverse (q.1 - v395442 O x1 w223984 hx hy)
    ((w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX q.1 (v395442 O x1 w223984 hx hy) ℓ,
      (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addY q.1 (v395442 O x1 w223984 hx hy) q.2 ℓ)

def w147219 (N : ℕ) : w617383 O x1 w223984 hx hy := (w265440 O x1 w223984 hx hy (N - 1)).1 - v395442 O x1 w223984 hx hy

def w380183 (N : ℕ) : Fin 5 → w617383 O x1 w223984 hx hy :=
  let l := w053395 O x1 w223984 hx hy
  let x := fun i => (w265440 O x1 w223984 hx hy i).1
  let a2 := -(1 + l)
  let w986635 := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, w095404 O x1 w223984 hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (w971688 l).eval (x i) + x i * w095404 O x1 w223984 hx hy (x i))
  let n : w617383 O x1 w223984 hx hy := N
  let p := (a2 * Ring.inverse 3 - w986635) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end w538504

def w713127 {L : Type} [Field L] (O : ValuationSubring L) (w702372 : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation w702372 = 1 ∧
    O.valuation (1 - w702372) = 1

def w754644 {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev w061356 {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def w633438 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (w702372 x1 w223984 : L)
    (h : (w651222 w702372).toAffine.Nonsingular x1 w223984) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 w223984 h) = N → w713127 O w702372 N →
      ∃ (hx : x1 ∈ O) (hy : w223984 ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * w989778 O x1 w223984 hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((w265440 O x1 w223984 hx hy i).1 - v395442 O x1 w223984 hx hy)) ∧
        IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)) ∧
        ((w804643 O x1 w223984 hx hy (w053395 O x1 w223984 hx hy) : O) : L) = w702372 ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : w617383 O x1 w223984 hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular (α (v395442 O x1 w223984 hx hy))
              (α (w989778 O x1 w223984 hx hy)))
            (hi : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular (α (w265440 O x1 w223984 hx hy i).1)
              (α (w265440 O x1 w223984 hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def w864513 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (w702372 x1 w223984 : L)
    (h : (w651222 w702372).toAffine.Nonsingular x1 w223984) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 w223984 h) = N → w713127 O w702372 N →
      ∀ (hx : x1 ∈ O) (hy : w223984 ∈ O),
        ∃ d : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy), w754644 (O := O) d ∧
          d (v395442 O x1 w223984 hx hy) = 2 * w989778 O x1 w223984 hx hy ∧
          d (w989778 O x1 w223984 hx hy) = w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) ∧
          d (w053395 O x1 w223984 hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (w265440 O x1 w223984 hx hy i).1 = 2 * (i : w617383 O x1 w223984 hx hy) * (w265440 O x1 w223984 hx hy i).2 ∧
            d (w265440 O x1 w223984 hx hy i).2 = (i : w617383 O x1 w223984 hx hy) * w095404 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy i).1) ∧
          w804643 O x1 w223984 hx hy (w147219 O x1 w223984 hx hy N) = 0 ∧
          ((w804643 O x1 w223984 hx hy (d (w147219 O x1 w223984 hx hy N)) : O) : L) = -2 * (N : L) * w223984 ∧
          IsUnit (w804643 O x1 w223984 hx hy (d (w147219 O x1 w223984 hx hy N)))

open Classical in
def w000853 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (w702372 x1 w223984 : L)
    (h : (w651222 w702372).toAffine.Nonsingular x1 w223984) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 w223984 h) = N → w713127 O w702372 N →
      ∀ (hx : x1 ∈ O) (hy : w223984 ∈ O),
        (∃ w231127 : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy), w754644 (O := O) w231127 ∧
          w231127 (w053395 O x1 w223984 hx hy) = 1 ∧ w231127 (w147219 O x1 w223984 hx hy N) = 0) ∧
        ∀ w231127 : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy), w754644 (O := O) w231127 →
          w231127 (w053395 O x1 w223984 hx hy) = 1 → w231127 (w147219 O x1 w223984 hx hy N) = 0 →
            let Φ := w733392.G.w015023 w231127 ((algebraMap O L).comp (w804643 O x1 w223984 hx hy))
            Φ (w147219 O x1 w223984 hx hy N) = 0 ∧
            Φ (w053395 O x1 w223984 hx hy) = PowerSeries.C w702372 + PowerSeries.X ∧
            ∃ hT : (w651222 (w061356 (Φ (w053395 O x1 w223984 hx hy)))).toAffine.Nonsingular
                (w061356 (Φ (v395442 O x1 w223984 hx hy))) (w061356 (Φ (w989778 O x1 w223984 hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, w061356 (Φ (w380183 O x1 w223984 hx hy N i)) =
                w219778 (w061356 (Φ (w053395 O x1 w223984 hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (w380183 O x1 w223984 hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def v972529 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (w702372 x1 w223984 l' w870831 w481983 : F) (h : (w651222 w702372).toAffine.Nonsingular x1 w223984)
    (h' : (w651222 l').toAffine.Nonsingular w870831 w481983),
    5 ≤ N → addOrderOf (Point.some x1 w223984 h) = N → addOrderOf (Point.some w870831 w481983 h') = N →
    Core.w034681 w (2 * (N : F)) = 1 → Core.w034681 w 3 = 1 → Core.w034681 w (k.factorial : F) = 1 →
    Core.w034681 w w702372 = 1 → Core.w034681 w (1 - w702372) = 1 → Core.w034681 w l' = 1 → Core.w034681 w (1 - l') = 1 →
    Core.w034681 w (w870831 - x1) < 1 → Core.w034681 w (w481983 - w223984) < 1 → l' ≠ w702372 →
      Core.v621234 w (w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h)))
        (w219778 l' (AddSubgroup.zmultiples (Point.some w870831 w481983 h'))) k

def w556393 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (w702372 x1 w223984 : F)
    (h : (w651222 w702372).toAffine.Nonsingular x1 w223984),
    w702372 ≠ 0 → w702372 ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 w223984 h) = N →
      Core.w426908 (w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h))) M → N ≤ 16 * M ^ 9

end

end w733392.L

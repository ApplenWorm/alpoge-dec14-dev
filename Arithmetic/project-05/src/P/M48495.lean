module
public import P.M56582
public import P.M55729
public import P.M51785
public import P.M61466
public import P.M38069
public import P.M72485
public import P.M34658
public import P.M24559
public import P.M11547
public import P.M74263
public import P.M62301
public import P.M98381
public import P.M01020
public import P.M87994
public import P.M25817
public import P.M64850
public import P.M43907
public import P.M48553
public import P.M31268
public import P.M23376
public import P.M19129
public import P.M87096
public import P.M43836
public import P.M32930
public import P.M68089
public import P.M50288
public import P.M87179
public import P.M77381
public import P.M83820
public import P.M28456
public import P.M06964

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial w439130.w409989.w451509

variable {T : ℕ → ℕ → ℕ}

theorem w946035 (hT : w710278 T) : w793295 (w218176 T) :=
  w541840 w144070 w754088 w879242 T hT

theorem w367833 (hT : w710278 T) : w086084 (w430385 T) :=
  w347511 w144070 w754088 w256926 T hT

theorem w052091 (hT : w710278 T) : w540967 (w825112 T) (w313165 T) :=
  w948950 w902784
    (w586170 (w069387 w675385) (w929907 w052854 w680524)
      w895585)
    (w644521 (w872768 w229247 w217464) (w947700 w009767)
      (w655200 w348395) w348395
      (w143831 (w955875 w456428 (w318378 w797368 w276556)
        w931739 w911239) w585842)
      (w904464 w585842) (w046311 w801958) w801958) hT

theorem w264626 : w110967 := w908288

theorem w447249 (hT : w710278 T) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hl : w669161 f) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact w019178 hsep hr hl hA

theorem w703658 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => w218176 T x.1 x.2.1 x.2.2) ∧ Computable₂ (w430385 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w825112 T x.1 x.2.1 x.2.2) ∧ Computable (w313165 T) :=
  w227264 (w176439 w792001 w200963)
    w849946 hT

end w439130.w859866.w451509

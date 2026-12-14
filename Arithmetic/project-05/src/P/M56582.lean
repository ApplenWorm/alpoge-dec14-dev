module
public import P.M17103
public import P.M17854
public import P.M01553
public import P.M00949
public import P.M29790

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial w439130.w409989.w451509

theorem w948950 (hF : w489639) (hB : w267550) (hS : w558093) {T : ℕ → ℕ → ℕ}
    (hT : w710278 T) : w540967 (w825112 T) (w313165 T) := by
  intro f H k hsep hr hH hk X
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact hF w812922 w839403 hB hS f H k _ hsep hr hH hk hA X

theorem w227264 (hF : w592498) (hM : w849099)
    {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => w218176 T x.1 x.2.1 x.2.2) ∧ Computable₂ (w430385 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w825112 T x.1 x.2.1 x.2.2) ∧ Computable (w313165 T) :=
  ⟨(w922666 hT).1, (hM T hT).1, hF T hT, (hM T hT).2⟩

end w439130.w859866.w451509

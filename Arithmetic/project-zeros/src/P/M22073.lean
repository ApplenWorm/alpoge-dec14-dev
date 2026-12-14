module
public import P.M10891
public import P.M93060
public import P.M96062

@[expose] public section

noncomputable section
namespace w883580.Field.w507421
open w357961 w903466
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w584141 {z : M.F} {R' : ℕ} (h : w904492.w327685 z R') : w904492.w327685 (Z.w420401 z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [w345391, w345391, h1 a]
  · rw [w345391, h2]
    exact w362072 Z
  · rw [w345391, h3]
    exact w350110 Z

theorem w388566 (z : M.F) (R' : ℕ) : w904492.w022620 (Z.w420401 z) R' = Z.red (w904492.w022620 z R') := by
  unfold w904492.w022620
  rw [w445812]
  simp only [w345391]

end w883580.Field.w507421

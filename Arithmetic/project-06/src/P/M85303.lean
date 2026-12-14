import P.M69035

noncomputable section
namespace w439130.w906888.w731238.w893160
open w439130.w906888

namespace w670465

theorem w805728 (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : v608917 p → v608917 p) := by
  have h := (WittVector.frobeniusEquiv p (w357961.w080701.w702044 p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end w670465

theorem w220298 : w670465 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : w357961.w560388.w846893.v973332 dep, ∃ x : v608917 p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (w670465.w805728 p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end w439130.w906888.w731238.w893160

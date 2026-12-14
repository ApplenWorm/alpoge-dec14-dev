import P.M06183
import P.M06266
import P.M06210

set_option autoImplicit false
namespace w399838.w624951
open w581521 w693945
def w972052 (F : ℕ → ℕ) (S : w911996) : Prop := ∀ D R, w224615 D R → w102134 F (S.C D) (F R)
def w166422 : Prop := ∀ F S, w265480 F → w451509 F S → w276988.w296332 F → w463310.w609263 F → w463310.w026662 F S → w463310.w108483 F S → w972052 (w733626^[3] F) S
variable {F : ℕ → ℕ} {S : w911996}
theorem w777485 (w942729 : w481345) (g : w265480 F) (i : w972052 F S) : X.w084010 (w733626 (w733626 F)) S := fun D R s => by
  obtain ⟨ζ, a, z, m, l, c, l', h⟩ := w942729 F g D _ _ (i D R s)
  have e : w733626 F (F R) ≤ w733626 (w733626 F) R := ((J.w308532 g).mono (J.w671028 g R)).trans (J.w844177 (J.w308532 g) (a := 2) (b := 99) (by decide) R)
  exact ⟨ζ, w658188 a e, z, m, l.trans e, c, l'.trans e, h⟩
theorem w012026 (w962180 : w876214) (g : w265480 F) (i : w972052 F S) : X.w876214 (w733626 F) S := fun D R k s f =>
  (w962180 F D _ _ k (i D R s) f).imp fun _ h => ⟨w658188 h.1 (w620359 g (by decide)), h.2⟩
end w399838.w624951

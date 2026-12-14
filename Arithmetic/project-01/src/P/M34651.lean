import P.M89221
import P.M55724
set_option autoImplicit false

namespace w341306
open MvPolynomial
theorem w759547 : w711768 → w564828 → w378233 := fun w582664 sh n d L _ F d3 ho w942729 => w203788.fin fun Γ i j h inj => by
  obtain ⟨Ω, _, π, O, c, o⟩ := w203788.v798554 inj
  have a : subst Γ.val (map (Pi.constRingHom ℕ L) F) = map (Pi.constRingHom ℕ L) F := MvPolynomial.ext _ _ fun α => funext fun m => by
    obtain ⟨g, q, e⟩ := h m
    have u : map (Pi.evalRingHom (fun _ => L) m) (map (Pi.constRingHom ℕ L) F) = F := (map_map _ _ F).trans (map_id F)
    have v := ((w582664 n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) m)).1 Γ.val
    rw [e, u, show subst g.val F = F from q] at v
    exact (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α).symm.trans ((congrArg (·.coeff α) (v.trans u.symm)).trans (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α))
  have b := ((w582664 n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 Ω π).1 Γ.val
  rw [a, map_map] at b
  have g : w966096 O (map (π.comp (Pi.constRingHom ℕ L)) F) :=
    ⟨map ((π.comp (Pi.constRingHom ℕ L)).codRestrict O c) F, map_map _ _ F, ((w582664 n L F).2.2.2.2.2.1 O _).2.2.2.2 w942729⟩
  exact o (sh n d Ω O _ (Matrix.GeneralLinearGroup.map π Γ) d3 (ho.map _) g ((congrArg (w966096 O) b).mp g) i j).1
end w341306

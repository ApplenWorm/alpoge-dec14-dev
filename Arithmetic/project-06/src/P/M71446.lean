import P.M47644
import P.M66907
import P.M17721

noncomputable section
namespace w439130.w906888.w042895
open MvPolynomial w439130.w000119

namespace w541874

theorem w551248 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end w541874

open w541874 in
theorem w948340 : w541874 := by
  intro F _ _ p _ σ q G w965044 u w hq hG hrel hg hΔ
  have w000881 : w009707 (map σ G) 0 1 = σ (eval ![0, 1] G) := w551248 σ G
  have w428092 : u.map σ * w193011 (map σ G) + w.map σ * Polynomial.derivative (w193011 (map σ G)) =
      Polynomial.C (σ w965044) := by
    rw [w608369.w507568, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := w080047 p q (map σ G) hq (hG.map σ) (w000881 ▸ hg) (σ w965044) (u.map σ) (w.map σ) hΔ w428092
  exact ⟨θ, hinj, by rw [hfac, w000881]; rfl⟩

end w439130.w906888.w042895

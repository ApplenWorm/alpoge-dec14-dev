import P.M58340
import P.M55651
import P.M21636
import P.M77774

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (w467740 g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w465689 (H : v405338) (st : w468293) (w456816 : w784697) (w743280 : w008834) (w747348 : w971503) (hb : w701186) (w177911 : w752158) : w692578 H := by
  intro g n M c 𝒯 G D Γ h hh
  obtain ⟨f, hf, e⟩ := w696289.w743841 H st w456816 w747348 w177911 G (hb g _ M c 𝒯 G) D (Γ := Γ) (w517287 := w517287 H Γ n) (fun _ a => a.1.1)
    (fun γ₀ a x => by simpa only [Int.cast_zero, zero_smul] using w976467 (n := n) H a x) hh
  refine ⟨f, hf, fun p hp => (e p hp).trans (exists_congr fun γ => and_congr_right fun a => ?_)⟩
  obtain ⟨x, t, k⟩ := w718370 H w177911 a hp
  have m := (w276972 H w177911 hp).1
  exact (w858241 hh ((w511466 H w743280 D (H.w688049 a.1.1 m) (w276972 H w177911 x).1).2 ⟨1, one_mem _, t, by
    rw [w047994.v834731 H.w079641, k, w889794 H a.1.1 m]⟩)).symm

theorem w109273 (w085608 : w952054) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (w844132 : w858415)
    (w745251 : w122004) (tr : w925875) (w747348 : w971503) (go : w101002) (hb : w701186) (mu' : w559053) (w914363 : w665054) (al : w289549) (w959335 : w588623) : w254435 :=
  have H : v405338 := ⟨w085608.w586532, w085608.w524808, m1, w066881, w894543, w258653⟩
  w981721 H (w410360 w085608.w586532) w743280 w085608 w399601 tr w747348 go hb mu' w914363 al w959335 (w892377 w085608 m1 w066881 w894543 w258653 w743280 w399601 w605206 w844132 w745251 w747348 hb)
    (w465689 H w085608.w075484 w085608.w519032 w743280 w747348 hb (w410360 w085608.w586532))

end w228282.v542856

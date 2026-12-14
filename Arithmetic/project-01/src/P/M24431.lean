import P.M55354
import P.M67057

set_option autoImplicit false
namespace w258468.w982976
open MvPolynomial Set
theorem w783326 (w119720 : w258468.w546095) (w347583 : w258468.w448447) (w676138 : w803620.w846000) : w258468.w229264 := by
  intro n P ir
  obtain ⟨K, _, _, z, h, t⟩ := gen ir.prime
  obtain ⟨s, hs⟩ := v072991 ir.prime h t
  have fg : (⊤ : IntermediateField ℂ K).FG := t ▸ IntermediateField.fg_adjoin_of_finite (finite_range z)
  obtain ⟨M, x, w296434, t', hx⟩ := w119720 ℂ K n s hs fg
  obtain ⟨D, w357546, -⟩ := (w676138 ℂ K fg (Fin n) s hs).1
  have tg := fun c => w347583 ℂ K fg (Fin n) s D w357546 (Fin (M + 1)) _ (v343061 w296434 t' (hx c).1) (hx c).2
  obtain ⟨A, g, f, h1, h2⟩ := v537254 ir.prime h t w296434 t' fun c => (hx c).1
  obtain ⟨w277002, hb⟩ := v758983 fun c => w955610.w001567 ℂ fun i => x i / x c
  obtain ⟨w747348, d1⟩ := Finite.exists_le fun i => (A i).totalDegree
  obtain ⟨w583709, d2⟩ := Finite.exists_le fun o : Option (Fin (n + 1)) => (o.elim g f).totalDegree
  obtain ⟨F, w506766, hF⟩ := hb (M + w277002 + w747348 + w583709) (by omega)
  refine ⟨M + w277002 + w747348 + w583709, M, by omega, A, fun o => o.elim g f, F, fun i => (d1 i).trans (by omega), fun o => (d2 o).trans (by omega), w506766, h1,
    fun w q k => (h2 w 0 q k.1 k.2.1 k.2.2).1 rfl, fun w c q k l => (h2 w c q k.1 k.2.1 k.2.2).2 _ ((hF c).le (Ideal.subset_span ⟨l, rfl⟩)), fun c q k => ?_⟩
  obtain ⟨J, w513829⟩ := tg c q fun G hG => (w142141 k G ((hF c).ge hG)).1
  exact ⟨J, fun w hw => w513829 w fun G hG => (w142141 k G ((hF c).ge hG)).2 w hw⟩
end w258468.w982976

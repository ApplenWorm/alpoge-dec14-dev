import P.M61470
import P.M86264
import P.M81389
set_option autoImplicit false

namespace w258468.w589727.C
open w258468.C
theorem w547041 (w988774 : w258468.C.w605964) (w676138 : w803620.w846000) : w258468.C.w491596 := by
  intro n B h k K _ _ _ _ fg σ _ _ z D w357546 _ μ l w733864 _ cd p w379032 lw
  obtain ⟨F, _, _, _, _, _, _, f1, f2, ge, tb, w726233⟩ := w220534 w848704.w687479 w733864 fg (GT.w283778.w642101 le_top fg)
  obtain ⟨D', w605472, -⟩ := (w676138 F K f2 σ z ((tb _ z).1 w357546.tb)).1
  obtain ⟨c, c0, hc⟩ := (w988774 k K fg σ z D w357546).2.2 F σ z D' w605472
  have e : ∀ m g, g * c ^ m ∈ w608293 D' μ m ↔ g ∈ w608293 D μ m := fun m g => (((w988774 F K f2 σ z D' w605472).1 μ m).1 _).trans (Iff.trans (forall_congr' fun O =>
    (imp_congr_left (w726233 O).symm).trans (imp_congr_right fun d => forall₂_congr fun π _ => by
      rw [mul_right_comm]
      exact hc O ((w726233 O).1 d) _ _ _)) (((w988774 k K fg σ z D w357546).1 μ m).1 g).symm)
  have w : ∀ m, Lw D' μ m ↔ Lw D μ m := fun m => and_congr_right fun _ => ⟨fun ⟨y, g, a, b, d⟩ => ⟨y, g / c ^ m, (tb _ y).2 a, div_ne_zero b (pow_ne_zero _ c0), fun x u => (e m _).1 (by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ c0)]
    exact d x u)⟩, fun ⟨y, g, a, b, d⟩ => ⟨y, g * c ^ m, (tb _ y).1 a, mul_ne_zero b (pow_ne_zero _ c0), fun x u => by
      rw [mul_right_comm]
      exact (e m _).2 (d x u)⟩⟩
  exact (h F K f2 σ z D' w605472 μ l f1 (fun _ => ge) cd p (w379032.imp fun _ t O d => t O ((w726233 O).2 d)) ((w l).2 lw)).imp fun m a => ⟨a.1, (w m).1 a.2⟩
end w258468.w589727.C

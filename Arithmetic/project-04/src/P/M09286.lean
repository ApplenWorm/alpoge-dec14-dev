import P.M16746
import P.M69354
import P.M73880
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w258468.w818016.Y
open w756626 w258468.W
theorem v663616 (w085426 : w258468.Y.v805736) (w455305 : w756626.w316072) (w712678 : w756626.w314714) (ids : w756626.w511577) (w807418 : w803620.w825979) : w258468.Y.w380013 := by
  obtain ⟨C, hC, w085426⟩ := w085426
  refine ⟨fun g => U 4 (C (U 40 (g + g)) + U 40 (g + g)), fun g => ?_, fun g K σ _ _ _ w s gt nb => ?_⟩
  · have a := w488775.v987712 (k := 19) (w258468.w838288.W.w847157 40 (g + g)) (.add (j := 0) (x := g) .v570375 .v570375)
    exact (w488775.v987712 (w258468.w838288.W.w847157 4 _) (.add (.v987712 (hC _) a) (a.mono (Nat.le_add_left _ _)))).mono
  · have l : g ≤ U 40 (g + g) := le_self_add.trans (w187501 _ _)
    have l1 : U 1 g ≤ U 40 (g + g) := w185369
    let e := (Fintype.equivFin σ).symm
    obtain ⟨E, _, _, n, x, T, a1, a2, a3, w560602, i, h⟩ := v452872 ids w807418 s gt nb e
    obtain ⟨P, p1, p2, w042049⟩ := v122109 w455305 w712678 (f := e ∘ T) (g := C (U 40 (g + g)) + U 40 (g + g)) i (s.1.trans (l.trans le_add_self))
    refine ⟨P, p1, p2, fun y m le => w042049 y ?_⟩
    obtain ⟨F, _, _, φ, f1, f2, w207706, w816711⟩ := w086941 g
    choose y' hy using fun i => w207706 _ (m (e i))
    refine (w085426 _ E _ (s.1.trans l) _ x T a1 a2 a3 w560602 F y' (f1.trans l1) (f2.trans l1) (h y le F φ y' (funext hy))).imp (fun a => ?_) fun a => ?_
    · have := w930540.w266739 (le_self_add (b := U 40 (g + g))) (w930540.w851393.w461332 φ a)
      rwa [show φ ∘ y' ∘ T = y ∘ e ∘ T from funext fun i => hy (T i)] at this
    · have := w816711 (y' (T 0)) (C (U 40 (g + g)) + U 40 (g + g)) (l.trans le_add_self) ((a _).trans (Nat.cast_le.2 le_self_add))
      rwa [hy] at this
end w258468.w818016.Y

import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750 v879065

theorem w168068 : w244567 := by
  rintro A ⟨hA, -, loc, free⟩ G' hG'
  have k := w439130.v262029.w374723.w374404.w519636
  have s := w439130.v262029.w374723.w374404.w214765
  have t := w439130.v262029.w374723.w374404.w233444
  have h₃ := hA.w812168 3
  have pole : w830295 (w126701^[3] A)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.w683356 s.level _ _ _ _ (w149455 hA 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 (free _ fun _ => le_rfl) (w218304 t hA loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, w582664⟩ := (w059877 (w577203 hA loc 3)).at h₃ (0 + 1)
  have top : ∀ b, w126701 (w126701^[3] A) b ≤ G' b := fun b => by
    rw [← Function.iterate_succ_apply' w126701 3 A]
    exact hG' b
  exact t.w719260 s.mono _ _ (h₃.w059522 (0 + 1) fun b => (h₃.w111181 (by norm_num) b).trans (top b)) la va cf
    le pole w582664

end w439130.v262029.w374723.w410618

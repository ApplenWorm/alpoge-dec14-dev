import P.M61470
import P.M71183
import P.M75534
set_option autoImplicit false

namespace w258468.w351154.C
open w803620

theorem w621878 (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w840570 : w803620.w931621) (w988774 : w258468.C.w605964) : w258468.C.w031809 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f _ F w w579066
  have w398963 : ∀ O : ValuationSubring M, w927134 k O → (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)) := fun O d =>
    have _ := d.1
    w803620.w657534.w433116 (algebraMap K M) O
  refine ⟨fun g h O d n ϖ p => ?_, fun ι κ _ b g m m0 w277002 _ hg O d j o => ?_⟩
  · have e : w ⌈/⌉ w = 1 := le_antisymm ((ceilDiv_le_iff_le_mul w579066).2 (mul_one w).ge) (Nat.pos_of_ne_zero fun t => w579066.not_ge ((ceilDiv_le_iff_le_mul w579066).1 t.le))
    show w588642 E O w (_ * ϖ ^ (w - w ⌈/⌉ w)) 1
    rw [e]
    exact ((v233583 f F w676138 w824676 w102785 w840570 d (w398963 O d) w579066 w579066 (h _)).1 ϖ p).2 n
  · obtain ⟨a, c⟩ := v233583 f F w676138 w824676 w102785 w840570 d (w398963 O d) m0 (μ := w258468.C.w841755 D w b (O.comap (algebraMap K M))) (lt_max_of_lt_left one_pos)
      ((((w988774 k K f.fg σ z D f).1 _ m).1 _).1 (hg j) _)
    refine ⟨fun ϖ p => ?_, c ι b w w579066 w277002 (fun r w575353 h => max_le w575353 (Nat.sInf_le ⟨w575353, h⟩)) o⟩
    show w588642 E O m (_ * ϖ ^ (m - m ⌈/⌉ 0)) 1
    rw [ceilDiv_zero]
    exact (a ϖ p).1
end w258468.w351154.C

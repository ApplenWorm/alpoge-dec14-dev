import P.M23792
import P.M12365
import P.M48846
import P.M42647
import P.M19516

namespace w595962

theorem w786694 (h : v918386) : w134734 := by
  refine ⟨fun _ => w939134, fun ⟨e, C, w290733⟩ => ?_, fun ⟨e, C, he, hC, w290733⟩ => ?_⟩
  · obtain ⟨M, C', t, -⟩ := (h e C w290733).1
    obtain ⟨D, -, p⟩ := w427358
    exact ⟨w877986 w013556 t, fun g => ⟨_, (t g).1, (t g).2.1, fun d k z => ⟨_, _, p g _ d k _ _ (t g).1 (t g).2.1 z
      (t g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩, w025149.1 (w877986 w013556 t)⟩
  · obtain ⟨M, C', hM, hC', t⟩ := (h e C w290733).2 he hC
    exact ⟨w296488 w013556 t hM hC', w025149.2.1 (w296488 w013556 t hM hC'),
      w025149.2.2 M C' w427358 hM hC' t⟩

end w595962

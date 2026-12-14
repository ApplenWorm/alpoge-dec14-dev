import P.M83051
import P.M32220

namespace w439130.w902588

theorem w018049 (hN : w666434) (hI : w312677) (hC : w620385) {k F : Type} [Field k] [Field F]
    [Algebra k F] [w030724 k F] : Module.finrank k (w169090 k (0 : v211053 k F)) = 1 := by
  have h : w169090 k (0 : v211053 k F) = Submodule.span k {(1 : F)} := by
    apply le_antisymm
    · intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f (fun P => by simpa using hf P)
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have := w990532 hI hC (F := F) (1 : k)
      simpa using this
  rw [h, finrank_span_singleton one_ne_zero]

theorem w299396 : w578496 := by
  intro w181890 hN hI hL hC k F _ _ _ _ Φ
  have h0 := w181890 k F Φ 0
  have hK := w181890 k F Φ Φ.K
  rw [sub_zero, w018049 hN hI hC] at h0
  rw [sub_self, w018049 hN hI hC] at hK
  have hd : (0 : v211053 k F).v957260 = 0 := by unfold v211053.v957260; simp
  rw [hd] at h0
  push_cast at h0 hK
  linarith

end w439130.w902588

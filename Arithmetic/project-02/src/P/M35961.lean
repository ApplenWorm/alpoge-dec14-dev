import P.M04593
import P.M32220

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w675934 (cl : w325526) (or : w930170) {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]
    {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : v782116 X b) (L : ℕ) : (w623496 X b L).Finite := by
  obtain ⟨-, -, -, h, -⟩ := or k K X s b hb
  refine (Set.finite_iUnion fun t : Fin s × Fin s × Fin (L + 1) => h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).subset ?_
  rintro y ⟨h1, -, i, j, l, hl, h2⟩
  exact Set.mem_iUnion.mpr ⟨(i, j, ⟨l, by omega⟩), h2 ▸ cl.w701526 k K y _ h1⟩

theorem w331569 : w578287 := by
  intro cl or k K _ _ _ _ X s b hb L
  obtain ⟨M, Q, -, hQ⟩ := (w675934 cl or hb L).fin_param
  exact ⟨M, Q, hQ⟩

end w439130.w893729.v999155

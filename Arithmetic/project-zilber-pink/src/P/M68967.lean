import Mathlib
import P.M34023
import P.M63547

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

open Filter Topology MvPolynomial w510821.B
open w211692.Z (w964983 w091487)

noncomputable section

theorem w454274 : w303248 → w364640 → w938007 := by
  intro hE hΦ
  unfold w938007
  intro n k x J T1 I hP
  classical
  obtain ⟨z, w588651, hj, hrel, hcst, w114136⟩ := w582961 hΦ k x J T1 I hP
  choose! o c0 c1 c2 w915672 ho hmo using w114136
  have hdom : IsDomain w964983 := w211692.Z.w878467.w333833
  have w604003 : w211692.Z.w694838 := w211692.Z.w878467.w902846
  obtain ⟨w109557, hD0, w441061⟩ := @w604003 hdom
  obtain ⟨s0⟩ : Nonempty w091487 := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let w991681 : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, w915672 i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing w964983) (w529675 n) Empty (w616670 z w588651 w991681)
    (fun j => w109557 (w616670 z w588651 w991681 j)) Empty.elim hP.w361913 fun G hG => by rw [← w910366 w109557 _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing w964983) = w616670 z w588651 w991681 j := fun j => (hy j).1
  have w239942 : ∀ j, (l' j : FractionRing w964983) = w109557 (w616670 z w588651 w991681 j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (w682809 q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (w455322 z w588651 w991681 hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨w492916 z w588651 w991681 w109557 hD0 φ D y' l' hy1 w239942 hD s0 i, (w436668 z w588651 w991681 w109557 w441061 φ D y' l' w239942 hD i).trans (hcst i),
        w282048 z w588651 w991681 w109557 φ D y' l' w239942 hD i, fun hi =>
          ⟨ho i hi, w258146 z w588651 w991681 φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end w510821

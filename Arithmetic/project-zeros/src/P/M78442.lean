module

public import P.M87576
public import P.M42866
public import P.M25634

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w625313
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w753664 (hH : v690086.w416668 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : w131897 → w778835 E.w.D F.q,
      w369767 (fun ω => (X₀ ω, fun k => F.w220291 k ω)) →
      (E.ℛ.w293067 F.y F.q X₀, E.ℛ.w293067 F.v116123 F.q X₀) ∈ w156205 E.ℛ E.g ∧
        w355524 E.w.toExt {E.ℛ.w293067 F.y F.q X₀, E.ℛ.w293067 F.v116123 F.q X₀} {F.w660904, w244122 F} := by
  intro κ
  obtain ⟨c2, h2⟩ := w621177.w141112 (L := L)
  obtain ⟨w915672, h3⟩ := w920300.w541013.w641658 (L := L)
  refine ⟨max c2 w915672, fun E hE F _ X₀ hU => ?_⟩
  have w238992 : E.v364617 c2 := hE.mono (le_max_left _ _)
  have w303042 : E.v364617 w915672 := hE.mono (le_max_right _ _)
  have w042980 : E.w323743 F.m F.v116123 F.q := (h3 E w303042 F).1 F.v116123 (by simp) F.q (by simp)
  have hy₁ : E.w323743 F.m F.y F.q₁ := h2 E w238992 F.m 0 F.q F.q₁ F.y F.w844991 F.w521807 F.w722937
  have hs₁ : E.w323743 F.m F.s F.q₁ := h2 E w238992 F.m 0 F.q F.q₁ F.s F.w026731 F.w521807 F.w722937
  obtain ⟨hX, hXs, -⟩ := (w250976 (E := X₀) (E' := fun ω k => F.w220291 k ω)).1 hU
  obtain ⟨w123109, -⟩ := (w834876 (E := F.w220291)).1 hXs
  have w050328 : ∀ {a : w354910 L} {q : ℕ}, E.w323743 F.m a q → w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have hfix : ∀ a : w354910 L, E.w323743 F.m a F.q₁ →
      v050344 (fun ω j => F.w220291 j ω) (w381257 Finset.univ fun j => E.ℛ.w293067 a F.q₁ (F.w220291 j)) := fun a ha =>
    v476373.w185167 hXs _ (fun j => E.ℛ.w252960 (F.w220291 j) (w050328 ha) ha.2.2.2.2 (w123109 j))
      (fun j => E.ℛ.fix (F.w220291 j) (w050328 ha) ha.2.2.2.2 (w123109 j))
  refine ⟨⟨F.m, F.q, inferInstance, F.y, F.v116123, X₀, F.w562341, F.m_le_n, F.w844991.2.2.2.1, w042980.2.2.2.1, F.adm, hX,
    rfl⟩, ?_⟩
  refine w379801.w640158 hU ?_ ?_
  · intro y hy
    rcases hy with rfl | hy
    · exact E.ℛ.fix X₀ (w050328 F.w844991) F.adm hX
    · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix X₀ (w050328 w042980) F.adm hX
  · intro z hz
    rcases hz with rfl | hz
    · exact hfix F.y hy₁
    · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁

end w920300.w541013.w415458.w625313

end

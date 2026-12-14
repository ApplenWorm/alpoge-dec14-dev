import P.M38855

noncomputable section

open w439130.V.w052580

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w164239 {Y : v827334 k K} (w961230 : ∀ b, Ideal (Y.w667821 b)) {R e : ℕ} (g : Fin R → K)
    (a : ∀ b, Fin R → Y.w667821 b) (ha : ∀ b l, (a b l : K) = g l / Y.x b ^ e)
    (w513829 : ∀ b, w961230 b = Ideal.span (Set.range (a b))) (w713276 : ∃ l, g l ≠ 0) :
    ∃ G : w941028 Y, ∀ b, w961230 b = Ideal.span (Set.range (G.a b)) := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun l => g l ≠ 0) with hS
  have w901280 : S.Nonempty := by
    obtain ⟨l, hl⟩ := w713276
    exact ⟨l, by simp [hS, hl]⟩
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr w901280)
  set f := S.orderEmbOfFin hR' with hf
  have w296595 : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hR' i
  have hfg : ∀ i, g (f i) ≠ 0 := fun i => by
    have := w296595 i
    simpa [hS] using this
  refine ⟨⟨R', e, fun i => g (f i), hfg, fun b i => a b (f i), fun b i => ha b (f i)⟩,
    fun b => ?_⟩
  rw [w513829 b]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : g l = 0
    · have h0 : a b l = 0 := by
        apply Subtype.ext
        rw [ha b l, hl, zero_div]
        rfl
      rw [h0]
      exact Ideal.zero_mem _
    · have w604852 : l ∈ Set.range f := by
        rw [hf, Finset.range_orderEmbOfFin]
        simp [hS, hl]
      obtain ⟨i, rfl⟩ := w604852
      exact Ideal.subset_span ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨f i, rfl⟩

end w439130.w772194.w631018

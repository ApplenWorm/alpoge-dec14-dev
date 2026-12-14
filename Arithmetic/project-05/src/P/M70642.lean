import P.M42243

noncomputable section
namespace w439130.v861911.v633830
open NumberField Height w313156

theorem w671393 : w911101 := by
  intro hB κ τ F _ _ _ _ _ _ c z D q e
  obtain ⟨hc, hz, -⟩ := hB κ τ F c z ∅
  classical
  have hsum : ∑ s : {s // s ∉ D}, w485692 Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) =
      ∑ s, if s ∉ D then w485692 Sum.isLeft (Sum.elim c z) (Sum.isLeft s) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun s => s ∉ D) (fun _ => by simp)
      fun s => w485692 Sum.isLeft (Sum.elim c z) (Sum.isLeft s)).symm
  rw [hsum, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, hc, hz]
  gcongr
  · calc ∑ k : κ, (if Sum.inl k ∉ D then logHeight c else 0) ≤ ∑ _k : κ, logHeight c :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> simp [logHeight_nonneg]
      _ = Fintype.card κ * logHeight c := by simp
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Fintype.card_congr e,
      Fintype.card_fin]
    push_cast
    rfl

end w439130.v861911.v633830

import P.M06805

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

theorem w762110 (S : AddSubmonoid ℕ) {a d n g : ℕ} (ha : a ∈ S) (ha' : a + 1 ∈ S) (hd : 0 < d)
    (h : ∀ᶠ m in atTop, {i | i ∈ S ∧ i ≤ m * d}.ncard + g = m * n + 1) : {i | i ∉ S}.encard = g := by
  have w641148 : ∀ i, a * a ≤ i → i ∈ S := fun i hi => by
    have key : (i / a - i % a) • a + (i % a) • (a + 1) = i := by
      rcases a.eq_zero_or_pos with rfl | h0
      · simp
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt i h0).le.trans ((Nat.le_div_iff_mul_le h0).2 hi))
      have := Nat.div_add_mod i a
      rw [hc] at this ⊢
      simp only [smul_eq_mul, Nat.add_sub_cancel_left]
      linarith
    exact key ▸ add_mem (nsmul_mem ha _) (nsmul_mem ha' _)
  have count : ∀ N, a * a ≤ N → {i | i ∈ S ∧ i ≤ N}.ncard + {i | i ∉ S}.ncard = N + 1 ∧ {i | i ∉ S}.Finite :=
    fun N hN => by
    have hu : {i | i ∈ S ∧ i ≤ N} ∪ {i | i ∉ S} = Set.Iic N := Set.ext fun i =>
      ⟨fun h => h.elim And.right fun h => le_of_not_ge fun hi => h (w641148 i (hN.trans hi)),
        fun h => (em (i ∈ S)).imp (⟨·, h⟩) id⟩
    have hf := Set.finite_union.1 (hu ▸ Set.finite_Iic N)
    have := (Set.ncard_union_eq · hf.1 hf.2) (by exact Set.disjoint_left.2 fun i h h' => h' h.1)
    exact ⟨by simp [← this, hu], hf.2⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  have h1 := hM (M + a * a) (by omega)
  have h2 := hM (M + a * a + 1) (by omega)
  have c1 := count ((M + a * a) * d) (by nlinarith)
  have c2 := count ((M + a * a + 1) * d) (by nlinarith)
  obtain rfl : d = n := by linarith [c1.1, c2.1]
  rw [← c1.2.cast_ncard_eq, show {i | i ∉ S}.ncard = g by linarith [c1.1]]

end w439130.w705092.Field

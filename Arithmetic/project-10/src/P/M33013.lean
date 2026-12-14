module
public import P.M84184

@[expose] public section

namespace w439130.w966260.Loc

theorem w882555 {G : Type} [AddCommGroup G] {h : AddSubgroup G} {q m : ℕ}
    (hq : q.Prime) (hm0 : 0 < m) (w125084 : m < q) {x : G} (w255491 : q • x ∈ h) (w978027 : m • x ∈ h) :
    x ∈ h := by
  obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm0 w125084)).symm
  have hx : x = a • ((m : ℤ) • x) + b • ((q : ℤ) • x) := by
    rw [← mul_smul, ← mul_smul, ← add_smul, hab, one_smul]
  rw [hx]
  exact h.add_mem (h.zsmul_mem (by rwa [natCast_zsmul]) a) (h.zsmul_mem (by rwa [natCast_zsmul]) b)

theorem w275435 {G : Type} [AddCommGroup G] {q : ℕ} (hq : q.Prime)
    (H : Finset (AddSubgroup G)) (hcard : H.card < q) (hH : ∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) :
    ∃ g : G, ∀ h ∈ H, g ∉ h := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert h₁ s hnot ih =>
    have hs : s.card < q := lt_of_le_of_lt (Finset.card_le_card (Finset.subset_insert _ _)) hcard
    obtain ⟨x, hx⟩ := ih hs fun h hh => hH h (Finset.mem_insert_of_mem hh)
    obtain ⟨w713276, -⟩ := hH h₁ (Finset.mem_insert_self _ _)
    by_cases hx1 : x ∈ h₁
    · obtain ⟨y, hy⟩ : ∃ y, y ∉ h₁ := by
        by_contra hc
        exact w713276 (eq_top_iff.mpr fun y _ => by_contra fun hy => hc ⟨y, hy⟩)
      have hdiff : ∀ h : AddSubgroup G, ∀ k k' : ℕ, k < k' → y + k • x ∈ h → y + k' • x ∈ h →
          (k' - k) • x ∈ h := by
        intro h k k' hlt h1 h2
        have e : y + k' • x = (y + k • x) + (k' - k) • x := by
          rw [add_assoc, ← add_nsmul, Nat.add_sub_of_le hlt.le]
        have e2 : (k' - k) • x = (y + k' • x) - (y + k • x) := by rw [e]; simp
        rw [e2]
        exact h.sub_mem h2 h1
      have w373821 : (s.biUnion fun h => (Finset.range q).filter fun k => y + k • x ∈ h).card <
          (Finset.range q).card := by
        rw [Finset.card_range]
        refine lt_of_le_of_lt Finset.card_biUnion_le (lt_of_le_of_lt
          (Finset.sum_le_card_nsmul s _ 1 fun h hh => ?_) (by simpa using hs))
        rw [Finset.card_le_one]
        intro k hk k' hk'
        simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
        have w255491 := (hH h (Finset.mem_insert_of_mem hh)).2 x
        by_contra w058584
        apply hx h hh
        rcases lt_or_gt_of_ne w058584 with hlt | hlt
        · exact w882555 hq (by omega) (by omega) w255491 (hdiff h k k' hlt hk.2 hk'.2)
        · exact w882555 hq (by omega) (by omega) w255491 (hdiff h k' k hlt hk'.2 hk.2)
      obtain ⟨k, hk, w855472⟩ := Finset.exists_mem_notMem_of_card_lt_card w373821
      refine ⟨y + k • x, fun h hh => ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hh
      · intro hmem
        apply hy
        simpa using h.sub_mem hmem (h.nsmul_mem hx1 k)
      · intro hmem
        exact w855472 (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨hk, hmem⟩⟩)
    · refine ⟨x, fun h hh => ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hx1
      · exact hx h hh

theorem v207764 : w615724 := fun _ _ _ H hq hcard hH => w275435 hq H hcard hH

end w439130.w966260.Loc

module
public import P.M88718
public import P.M83437

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial

namespace w925267

theorem w309803 {f : w260135} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hS' : v899157 f S') :
    v899157 f S := by
  obtain ⟨c, hc, hc'⟩ := hS'
  exact ⟨c, hc, fun z hz => hc' z (h hz)⟩

theorem w417316 {f : w260135} {S S' : Set (ℚ × ℚ)} (hS : v899157 f S) (hS' : v899157 f S') :
    v899157 f (S ∪ S') := by
  obtain ⟨c, hc, h⟩ := hS
  obtain ⟨c', hc', h'⟩ := hS'
  refine ⟨min c c', lt_min hc hc', fun z hz m hm => ?_⟩
  have hmono : 0 ≤ |z.1| ^ m 0 * |z.2| ^ m 1 := by positivity
  rcases hz with hz | hz
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmono).trans (h z hz m hm)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmono).trans (h' z hz m hm)

end w925267

open w925267 in
theorem w503792 : w876538 := by
  intro w911307 f lam μ htop w605702
  obtain ⟨m₀, hm₀, hw₀, ht₀, w159613⟩ := w233913 htop
  have w578022 : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀ := by
    intro m hm
    rw [hw₀]
    exact htop.1 m hm
  by_cases w869464 : ∃ m ∈ f.support, m 0 < m₀ 0 ∧ m₀ 1 < m 1
  · right
    obtain ⟨m₁, w719402, hmax⟩ := Finset.exists_max_image
      (f.support.filter fun m => m 0 < m₀ 0 ∧ m₀ 1 < m 1)
      (fun m => ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0))
      (by
        obtain ⟨m, hm, h⟩ := w869464
        exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    obtain ⟨hm₁, w519175, w092126⟩ := Finset.mem_filter.1 w719402
    set w952561 : ℚ := ((m₁ 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m₁ 0) with w547970
    have hd : (0 : ℚ) < (m₀ 0 : ℚ) - m₁ 0 := sub_pos.2 (by exact_mod_cast w519175)
    have hn : (0 : ℚ) < (m₁ 1 : ℚ) - m₀ 1 := sub_pos.2 (by exact_mod_cast w092126)
    have hpos : 0 < w952561 := div_pos hn hd
    have w595613 : w952561 * ((m₀ 0 : ℚ) - m₁ 0) = (m₁ 1 : ℚ) - m₀ 1 := div_mul_cancel₀ _ hd.ne'
    have hlt : w952561 < lam := by
      have hw1 : wt lam m₁ < wt lam m₀ := by
        refine lt_of_le_of_ne (w578022 m₁ hm₁) fun h => ?_
        have := w159613 m₁ hm₁ (h.trans hw₀)
        omega
      simp only [wt] at hw1
      rw [w547970, div_lt_iff₀ hd]
      linarith
    have hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + w952561 * (m₀ 0 - m 0) := by
      intro m hm h0
      have hd' : (0 : ℚ) < (m₀ 0 : ℚ) - m 0 := sub_pos.2 (by exact_mod_cast h0)
      by_cases h1 : m₀ 1 < m 1
      · have hle : ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0) ≤ w952561 :=
          hmax m (Finset.mem_filter.2 ⟨hm, h0, h1⟩)
        rw [div_le_iff₀ hd'] at hle
        linarith
      · push Not at h1
        have w860464 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h1
        linarith [mul_pos hpos hd']
    have hright : ∀ m ∈ f.support, m₀ 0 < m 0 → wt w952561 m < wt w952561 m₀ := by
      intro m hm h0
      have hw := w578022 m hm
      simp only [wt] at hw ⊢
      have hd' : (0 : ℚ) < (m 0 : ℚ) - m₀ 0 := sub_pos.2 (by exact_mod_cast h0)
      linarith [mul_pos (sub_pos.2 hlt) hd']
    have w521264 : v256876 f w952561 (wt w952561 m₀) := by
      refine ⟨fun m hm => ?_, m₀, hm₀, rfl⟩
      rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
      · have := hleft m hm h
        simp only [wt]
        linarith
      · have hw := w578022 m hm
        simp only [wt] at hw ⊢
        rw [h] at hw ⊢
        linarith
      · exact (hright m hm h).le
    have hw₁ : wt w952561 m₁ = wt w952561 m₀ := by
      simp only [wt]
      linarith
    refine ⟨w952561, wt w952561 m₀, hpos, hlt, w521264, ?_, ?_, ?_⟩
    · rw [← ht₀]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_contra w713276
        obtain ⟨m, hm, hw, h0⟩ := w194963 w713276
        have := hright m hm (by omega)
        linarith
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [w766019 hm₀ rfl]
        exact mem_support_iff.1 hm₀
    · rw [← ht₀]
      calc _ ≤ m₁ 0 := by
            apply Polynomial.natTrailingDegree_le_of_ne_zero
            rw [w766019 hm₁ hw₁]
            exact mem_support_iff.1 hm₁
        _ < m₀ 0 := w519175
    · obtain ⟨κ, C, hκ, hC, hdom⟩ := w505105 hm₀ w578022 hleft
      refine ⟨κ, hκ, fun κ' hκ' => ?_⟩
      obtain ⟨c₀, hc₀, hD⟩ := w911307 f w952561 (wt w952561 m₀) κ' C w521264 hpos hκ'
      refine ⟨max C c₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      refine w309803 ?_ (w417316 (hdom C (max C c₀) le_rfl (le_max_left _ _)) hD)
      intro z hz
      simp only [w960669, w566830, w447486, w173384, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨w922698, w962052, w100591⟩, hnot⟩ := hz
      have w625777 : c₀ < (z.2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) w100591
      by_cases hA : C * (z.2 : ℝ) ^ (w952561 : ℝ) ≤ z.1
      · exact Or.inl ⟨w922698, w962052, w100591, hA⟩
      · refine Or.inr ⟨⟨w922698, (not_le.1 hA).le, w625777⟩, ?_⟩
        rintro (⟨-, h2, -⟩ | ⟨a, ha, hm, h1, -⟩)
        · exact hnot (Or.inl ⟨w922698, h2, w100591⟩)
        · exact hnot (Or.inr ⟨a, ha, hm, h1, w100591⟩)
  · left
    push Not at w869464
    obtain ⟨κ, C, hκ, hC, hdom⟩ := w505105 (w952561 := 0) hm₀ w578022 fun m hm h0 => by
      have h1 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast w869464 m hm h0
      linarith
    refine ⟨(⌈C⌉₊ : ℚ), κ, C, hκ, by linarith, ?_⟩
    change v899157 f (w960669 lam κ C ∩ {z | ((⌈C⌉₊ : ℕ) : ℚ) < z.1})
    refine w309803 ?_ (hdom ((⌈C⌉₊ : ℕ) : ℚ) C ?_ le_rfl)
    · intro z hz
      simp only [w960669, w173384, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨w922698, w962052, w100591⟩, w338755⟩ := hz
      refine ⟨w922698, w962052, w100591, ?_⟩
      have w737432 : (((⌈C⌉₊ : ℕ) : ℚ) : ℝ) < (z.1 : ℝ) := by exact_mod_cast w338755
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      exact w737432.le
    · simp only [Rat.cast_natCast]
      exact Nat.le_ceil C

end w439130.v648205.w626428

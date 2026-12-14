import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w818215 : w646773 := by
  intro hS L _ S w093986 conn
  obtain ⟨hd, -, -, w965006, w357076, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.w076362, β ∈ S.v259673 := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.w076362, 0 < S.d β.1 := fun β h => (mem_filter.1 h).2
  have hfe := fun β h => ((w357076 w093986 β (hn β h)).2 h).2
  have one : ∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) →
      ∃ β ∈ S.w076362, β.1 ∉ s ∧ (S.w278090 β).1 ∈ s := by
    rintro s ⟨i, w674330, w399631⟩ ⟨j, w630743, w367541⟩
    by_contra h
    push Not at h
    have := conn {k | k ∉ s ∧ 0 < S.d k ∨ ∃ β ∈ S.w076362, β.1 ∉ s ∧ (S.w224517 β).1 = k} ⟨j, .inl ⟨w630743, w367541⟩⟩ fun γ hγ => by
      by_cases n : γ ∈ S.v259673
      · rcases hγ with ⟨a, b⟩ | ⟨β, a, b, c⟩
        · exact .inr ⟨γ, mem_filter.2 ⟨n, b⟩, a, rfl⟩
        · rcases ((w965006 β (hn β a) ((w357076 w093986 β (hn β a)).2 a).1).2.2.2 γ n).1 c.symm with rfl | rfl <;>
            rw [S.w460929]
          · exact .inl ⟨b, hp β a⟩
          · exact .inl ⟨h β a b, hp _ (hfe β a)⟩
      · rwa [S.w104225.1 n]
    rcases this.ge (Set.mem_univ i) with ⟨a, -⟩ | ⟨β, a, -, rfl⟩
    · exact a w674330
    · exact (hp β a).ne' ((w093986.2 β (hn β a)).2 w399631)
  have alt : ∀ i, 0 < S.d i → S.d i = ∑ j, S.d j ∨ ∃ β ∈ S.w076362, β.1 ≠ i ∧ (S.w278090 β).1 = i := fun i hi =>
    or_iff_not_imp_left.2 fun h => one {i} ⟨i, rfl, hi⟩ (by_contra fun h' => h (sum_eq_single i
      (fun j _ hj => (w093986.1 j).1.eq_or_lt.elim .symm fun k => (h' ⟨j, hj, k⟩).elim) (by simp)).symm)
  refine ⟨one, fun h i => (w093986.1 i).1.lt_of_ne fun e => ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have := hd i
    rw [← e, (w093986.1 i).2 e.symm, w753444.val, h] at this
    simp at this
  · obtain ⟨γ, hγ⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨β, hβ⟩ : ∃ β, β ∈ S.w076362 := by_contra fun k => k ⟨_, (w357076 w093986 γ hγ).1.2 fun e => k ⟨_, e⟩⟩
    exact (alt _ (hp β hβ)).elim (fun e => ⟨β, hβ, .inr e⟩) fun ⟨δ, a, b, c⟩ => ⟨δ, a, .inl (c ▸ b.symm)⟩
  · rw [← sum_subset (subset_univ (S.w076362.image (·.1))) fun i _ hi => (w093986.1 i).1.eq_or_lt.elim .symm fun k =>
      (alt i k).elim (fun e => ((h1 i).not_ge (e ▸ h2)).elim) fun ⟨β, a, _, c⟩ =>
        (hi (mem_image.2 ⟨_, hfe β a, c⟩)).elim]
    refine (sum_le_card_nsmul _ _ c fun i _ => (h1 i).le).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) ((w093986.1 S.pos.some).1.trans (h1 _).le)

end w439130.w902588.w526801

import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w646698 : w610716 := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n
  have hC := T.w537204.w482450
  have sk := T.loc.skel L S
  have key : 2 ≤ n → ∀ y ∈ S.w380327 n 0, ∃ s ∈ v142819 X b.1 n, ∀ β : S.w931005, β.2.v494659 0 (y β.1 * S.gen β ^ (n : ℤ)) ∧
      ∃ u, u ≠ 0 ∧ β.2.v121985 u = 0 ∧ (β ∈ S.v259673 → β.2.val u = 1) ∧ v951689 X M n β s = y β.1 * S.gen β ^ (n : ℤ) * u :=
    fun hn y hy => by
    obtain ⟨q, w087246, w105579, rfl⟩ := T.w537204.form.w069986 L Ω F t₀ hB hg X b S M hM hS n (by omega) y hy
    refine ⟨q, ⟨w087246, w105579⟩, fun β => ⟨?_, ?_⟩⟩
    · have := β.2.w058150 hC.w633397 ((hC.w335429 _ _ _ _).mp (((sk.2.2.2.2.2.1 n 0 _ fun _ _ => rfl).mp hy).1 β.1) β.2)
        (.inr (β.2.w674486 hC.w633397 (sk.2.2.1 β).1 n).ge)
      refine β.2.w826404 (le_of_eq ?_) this
      simp [(sk.2.2.1 β).2, mul_add]
    · obtain ⟨u, u0, u1, w780697, w991243⟩ := (T.w537204.form.w702814 L Ω F t₀ hB X b S M hM.pre β n q).2.2.2
      rw [(T.w537204.form.w460837 L Ω F t₀ hB X b S M hM.pre n (by omega) q w087246).2, Finset.sup_le_iff] at w105579
      exact ⟨u, u0, u1, w780697, by rw [v951689, ← zpow_natCast, w991243 (w105579 _ (Finset.mem_univ _))]⟩
  have w951490 := fun (β : S.w931005) {a a'} => β.2.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (a := a) (b := a')
  refine ⟨fun hn γ => ?_, fun hn E e1 e2 l => ?_, fun hn γ hγ => ?_⟩
  · obtain ⟨y, w223984, y2⟩ := h3 L S γ n hS (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y w223984
    obtain ⟨g, u, u0, u1, -, e⟩ := s2 γ
    refine ⟨s, s1, ?_⟩
    rw [e, w951490 γ g (.inr u1.ge)]
    exact mul_ne_zero y2 ((γ.2.v385516 hC u0 (.inr u1.ge)).mpr u1)
  · obtain ⟨y, w223984, y2⟩ := h1 L S E n l hS e1 e2 (by omega)
    obtain ⟨s, s1, s2⟩ := key hn y w223984
    refine ⟨s, s1, fun β h => ?_⟩
    obtain ⟨g, u, -, u1, w780697, e⟩ := s2 β
    rw [e, w951490 β g (.inr u1.ge), w780697 (Finset.mem_filter.mp (e1 h)).1, mul_one, y2 β h]
  · obtain ⟨y, w223984, y2, w501625⟩ := (h2 L S γ n hγ).2 (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y w223984
    refine ⟨s, s1, ?_, fun β h h' => ?_⟩
    · obtain ⟨-, u, u0, u1, -, e⟩ := s2 γ
      rw [e, hC.w633397 _ _ _ _ _ (fun h => by simp only [h, w877358.v511322, zero_ne_one] at y2) u0, y2, u1, add_zero]
    · obtain ⟨-, u, -, u1, -, e⟩ := s2 β
      rw [e]
      exact β.2.w826404 (by omega) (β.2.w058150 hC.w633397 (w501625 β h h') (.inr u1.ge))

end w439130.w893729.Loc

module
public import P.M65462

public section

namespace w439130.w409989.w451509

open scoped Nat

namespace w171172

theorem w886935 (m : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (w337904 : ∀ a ∈ s, ∀ b ∈ s, b ≤ a + m) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (m + 1) ∧ D.card = s.card ∧
      ∃ x ∈ s, ∏ d ∈ D, (x + d) = ∏ a ∈ s, a := by
  have w713276 : s.Nonempty := Finset.card_pos.1 (by omega)
  have w159613 : ∀ a ∈ s, s.min' w713276 ≤ a := fun a ha => s.min'_le a ha
  have hinj : Set.InjOn (fun a => a - s.min' w713276) (s : Set ℕ) := by
    intro a ha b hb hab
    have := w159613 a ha
    have := w159613 b hb
    simp only at hab
    omega
  refine ⟨s.image (fun a => a - s.min' w713276), ?_, Finset.card_image_of_injOn hinj,
    s.min' w713276, s.min'_mem w713276, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    have := w337904 _ (s.min'_mem w713276) a ha
    rw [Finset.mem_range]
    omega
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun a ha => Nat.add_sub_cancel' (w159613 a ha)

theorem w658642 (s : Finset ℕ) (n : ℕ) (w728137 : ∏ a ∈ s, a = n !) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  by_contra h0
  have w579418 : ∏ a ∈ s, a = 0 := Finset.prod_eq_zero (i := x) hx (by omega)
  rw [w728137] at w579418
  exact (Nat.factorial_pos n).ne' w579418

end w171172

open w171172 in
theorem w238936 : w171172 := by
  intro K hK m n hn s hs w728137
  by_contra w965006
  push Not at w965006
  obtain ⟨D, hsub, hcard, x, hx, hD⟩ := w886935 m s hs fun a ha b hb => w965006 a ha b hb
  have hle := hK m s.card hs D hsub hcard x n (w658642 s n w728137 hx) (hD.trans w728137)
  have hlt : s.card < m + 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at this
    omega
  have hsum := Finset.single_le_sum (f := fun k => w559856 m k (K (k - 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
  unfold w547443 at hn
  omega

end w439130.w409989.w451509

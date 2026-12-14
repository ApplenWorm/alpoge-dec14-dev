module
public import P.M49717

@[expose] public section

namespace w387988.w703637

open Finset

private theorem w526722 (S : Finset ℤ) (a : ℤ) (H l J i : ℕ) (hi : i < J)
    (hS : S ⊆ Ioc a (a + H)) :
    #S ≤
      #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) | m + ((i * l : ℕ) : ℤ) ∈ S} := by
  refine card_le_card_of_injOn (fun s => s - ((i * l : ℕ) : ℤ)) ?_ ?_
  · intro s hs
    have h := hS hs
    rw [mem_Ioc] at h
    have w425870 : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right l hi.le
    have h0 : (0 : ℤ) ≤ ((i * l : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc, sub_add_cancel]
    exact ⟨⟨by linarith, by linarith⟩, hs⟩
  · intro x _ y _ h
    simpa using h

theorem w851077 : w014649 := by
  intro S a H l J j _ hS
  set M := Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) with w357003
  set c : ℤ → ℕ := fun m => #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} with hc
  have w725415 : J * #S ≤ ∑ m ∈ M, c m := by
    calc J * #S = ∑ _i ∈ range J, #S := by simp
      _ ≤ ∑ i ∈ range J, #{m ∈ M | m + ((i * l : ℕ) : ℤ) ∈ S} :=
        sum_le_sum fun i hi => w526722 S a H l J i (mem_range.mp hi) hS
      _ = ∑ m ∈ M, c m := by
        simp only [hc, card_filter]
        exact sum_comm
  have hM : #M = H + J * l := by
    have h : a + (H : ℤ) - (a - ((J * l : ℕ) : ℤ)) = ((H + J * l : ℕ) : ℤ) := by
      push_cast; ring
    rw [w357003, Int.card_Ioc, h, Int.toNat_natCast]
  have hsplit := (sum_filter_add_sum_filter_not M (fun m => j < c m) c).symm
  have w373821 : ∑ m ∈ M with j < c m, c m ≤ #{m ∈ M | j < c m} * J := by
    have := sum_le_card_nsmul (M.filter fun m => j < c m) c J fun m _ =>
      (card_filter_le _ _).trans (card_range J).le
    simpa [smul_eq_mul] using this
  have w926297 : ∑ m ∈ M with ¬ j < c m, c m ≤ #M * j := by
    have := sum_le_card_nsmul (M.filter fun m => ¬ j < c m) c j fun m hm =>
      Nat.le_of_not_lt (mem_filter.mp hm).2
    calc _ ≤ #{m ∈ M | ¬ j < c m} * j := by simpa [smul_eq_mul] using this
      _ ≤ #M * j := Nat.mul_le_mul_right _ (card_filter_le _ _)
  rw [hM] at w926297
  have w220838 : ∑ m ∈ M with j < c m, c m ≤
      #{m ∈ M | j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} * J := w373821
  nlinarith [w725415, hsplit, w220838, w926297]

end w387988.w703637

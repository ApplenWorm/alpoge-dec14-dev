import P.M08415

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w458571

theorem w991889 : w793205 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : w038336 fun (m : ℕ) (w : v973332 dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (w824084 D β.1.2), hw.2⟩) (F.v459462 hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := w913582 hc.zero (β.1.2 + 1) (-w474281 p i ξ) (n β i)
  rw [hg]
  refine w713358 (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.v027533 β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end w439130.w906888.w731238.w853034

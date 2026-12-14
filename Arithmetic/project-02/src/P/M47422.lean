import P.M83199

namespace w439130.w705092.w151119.w438592.v100749.w368080

theorem w781011 (δ : ℕ) :
    ((Finset.range δ).sigma fun k => Finset.Ioo 0 k).card = w236986 δ := by
  rw [Finset.card_sigma, w236986]
  simp only [Nat.card_Ioo]
  induction δ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1]
      simp
      omega

end w439130.w705092.w151119.w438592.v100749.w368080

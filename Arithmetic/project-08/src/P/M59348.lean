module

public import P.M19127

@[expose] public section

namespace w357961.w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem w859819 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (w264436 U).map T ≤ w264436 U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 U _).2 fun i => ?_
  have e : (fun _ : Unit => v089970 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [v089970]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((w380618 U x).1 hx j))

theorem w499495 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (w264436 U).v663963 T = w264436 U := by
  refine le_antisymm (fun x hx => (w380618 U x).2 fun i => ?_) fun x hx => w859819 hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => v089970 M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [v089970, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((w380618 U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end w357961.w904492

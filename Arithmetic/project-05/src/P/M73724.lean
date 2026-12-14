import P.M39432

noncomputable section

namespace w439130.v861911.w418408

open MvPolynomial

namespace w381934

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

def w192970 (w : ι → L) : MvPolynomial ι L := ∑ a, C (w a) * X a

theorem w784291 (w x : ι → L) : eval x (w192970 w) = ∑ a, w a * x a := by
  simp [w192970]

theorem w550758 {w : ι → L} (hw : w ≠ 0) : w192970 w ≠ 0 := by
  classical
  intro h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  apply hb
  have := congrArg (eval (Pi.single b 1)) h
  simpa [w784291, Pi.single_apply] using this

theorem w624229 (w : ι → L) (i : ι) : (w192970 w).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> omega

end w381934

open w381934 in
theorem w496137 : w381934 := by
  classical
  intro K L _ _ _ ι _ m s c hc h0
  let e : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  let P : MvPolynomial ι L := ∏ w ∈ c, w192970 w
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
    w550758 fun h => h0 (h ▸ hw)
  have w795580 : ∀ i, P.degreeOf i < (Finset.univ.map (s.trans e)).card := fun i => by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((degreeOf_prod_le i c _).trans ?_)
    exact (Finset.sum_le_card_nsmul c _ 1 fun w _ => w624229 w i).trans (by simpa using hc)
  by_contra w713276
  push Not at w713276
  refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.map (s.trans e)) w795580 fun x hx => ?_)
  choose u hu using fun a => Finset.mem_map.mp (hx a)
  obtain ⟨w, hw, w579418⟩ := w713276 u
  rw [map_prod]
  refine Finset.prod_eq_zero hw ?_
  rw [w784291]
  rw [← w579418]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← (hu a).2]
  rfl

end w439130.v861911.w418408

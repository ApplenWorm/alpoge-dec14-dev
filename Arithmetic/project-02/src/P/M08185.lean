import P.M59725

namespace w439130.w902588.v581810

open Module
open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : w753444 L} (M : w289150 Ω F S)

theorem w483589 (E : v211053 Ω F) (β : S.w931005) :
    M.push E β.1 β.2 = E.sum fun x k => if M.sp x = β then k else 0 := by
  refine v211053.w436091 _ (((E.support.image M.sp).finite_toSet.preimage
    (sigma_mk_injective (β := fun i => w877358 L (S.K i)) (i := β.1)).injOn).subset fun P hP => ?_) _
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by by_contra h'; exact h (if_neg h')⟩)

theorem w000150 (E E' : v211053 Ω F) : M.push (E + E') = M.push E + M.push E' := by
  funext i
  ext P
  rw [Pi.add_apply, Finsupp.add_apply, w483589 M _ ⟨i, P⟩, w483589 M _ ⟨i, P⟩, w483589 M _ ⟨i, P⟩]
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp

theorem w234658 : M.push 0 = 0 := by simpa using w000150 M 0 0

theorem w078182 (γ β : S.w931005) (j : ℤ) :
    (Pi.single γ.1 (Finsupp.single γ.2 j) : ∀ i, v211053 L (S.K i)) β.1 β.2 = if γ = β then j else 0 := by
  obtain ⟨i, P⟩ := γ
  obtain ⟨i', P'⟩ := β
  by_cases h : i = i'
  · subst h
    simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg fun e => h (congrArg Sigma.fst e)]
    rfl

theorem w950225 (x : w877358 Ω F) (j : ℤ) :
    M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j) := by
  funext i
  ext P
  rw [w483589 M _ ⟨i, P⟩, w078182 _ ⟨i, P⟩, Finsupp.sum_single_index (by simp)]

theorem w121670 (E : v211053 Ω F) (i : S.ι) :
    (M.push E i).v957260 = E.sum fun x k => if (M.sp x).1 = i then k else 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp [w234658, v211053.v957260]
  | add E E' h h' =>
    rw [w000150, Pi.add_apply, v211053.w763942, h, h']
    exact (Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp).symm
  | single x j =>
    rw [w950225, Finsupp.sum_single_index (by simp)]
    split_ifs with h
    · subst h
      simp [v211053.v957260]
    · simp [Pi.single_eq_of_ne (Ne.symm h), v211053.v957260]

theorem w896961 (E : v211053 Ω F) : ∑ i, (M.push E i).v957260 = E.v957260 := by
  simp only [w121670, Finsupp.sum]
  rw [Finset.sum_comm]
  simp [v211053.v957260, Finsupp.sum]

theorem w303875 {E : v211053 Ω F} (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.v259673) {β : S.w931005} (hβ : β ∈ S.v259673) :
    M.push E β.1 β.2 = 0 := by
  rw [w483589]
  exact Finset.sum_eq_zero fun x hx => if_neg fun h : M.sp x = β => hE x (Finsupp.mem_support_iff.1 hx) (h ▸ hβ)

theorem w642469 {α : Type} (D : Finset α) (m : ℤ) (p : α → Prop) [DecidablePred p] :
    ((∑ x ∈ D, Finsupp.single x m).sum fun x k => if p x then k else 0) = ∑ x ∈ D, if p x then m else 0 := by
  rw [Finsupp.sum_of_support_subset _ (s := D) _ _ (by simp)]
  · exact Finset.sum_congr rfl fun x hx => by rw [w002687, if_pos hx]
  · intro x hx
    by_contra h
    exact Finsupp.mem_support_iff.1 hx (by rw [w002687, if_neg h])

theorem w697051 {D : Finset (w877358 Ω F)} (hD : Set.InjOn M.sp D) (m : ℤ) (β : S.w931005) :
    M.push (∑ x ∈ D, Finsupp.single x m) β.1 β.2 = if β ∈ D.image M.sp then m else 0 := by
  rw [w483589, w642469 D m fun x => M.sp x = β, ← Finset.sum_image (f := fun γ => if γ = β then m else 0) hD]
  simp

variable [Algebra L Ω] [w030724 Ω F] {t : Ω} {X : Frame Ω F} {b : w267866 L t} {M}

theorem v379560 (cl : w325526) (w222759 : w792033) (w590779 : w738162) (rr : w527604) (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F)
    (hM : w887255 X b.1 M) (n : ℤ) (E : v211053 Ω F) (T : Set S.ι) (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.v259673)
    (h1 : ∀ i ∈ T, S.d i = 0 ∧ w236986 L (S.K i) = 0 ∧ 0 ≤ (M.push E i).v957260)
    (h2 : ∀ β ∈ S.v259673, β.1 ∈ T → (S.w224517 β).1 ∉ T) (h3 : ∀ i ∉ T, 0 < (n - 1) * S.d i + (M.push E i).v957260)
    (h4 : 0 < (n - 1) * (2 * w236986 Ω F - 2) + E.v957260) :
    (finrank L (S.w380327 n (M.push E)) : ℤ) = (2 * n - 1) * (w236986 Ω F - 1) + E.v957260 ∧
      ∀ y ∈ S.w380327 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.w393737 X n i q ≤ 1) ∧ M.w785338 X n q = y := by
  have e1 := (rr L S n _ T (fun β hβ => w303875 M hE hβ) h1 h2 h3).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w896961,
    w222759.degree L Ω F t ht X b S M hM.pre] at e1
  have e2 : (n • X.K + E).v957260 = n * (2 * w236986 Ω F - 2) + E.v957260 := by
    rw [v211053.w763942, v211053.w276862, cl.w350606]
  have w694113 := cl.w556807 Ω F (n • X.K + E) (by linarith)
  refine ⟨by linarith, ((w590779 L Ω F t ht hg X b S M hM).2.2.2.2 n E hE).2 ?_⟩
  zify
  rw [Frame.R]
  linarith

end w439130.w902588.v581810

import P.M62711
import P.M94162
set_option autoImplicit false

open w249175 w249175.P.w591806 Matrix in
theorem w249175.P.w395834 (w661475 : w249175.w573538) (hk : w249175.w678707) (w553964 : w249175.w062234) (w031609 : w249175.w435401) : w249175.w864606 := by
  classical
  intro α ι _ k R H Y fd w229224 H0 hY
  obtain ⟨M, d0, m1, w066881⟩ := v072991 Y
  have w582664 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), (∀ j, y j = 0 ∨ ∃ i, y j = x i) → ht y ≤ ht x := fun x y h =>
    (hk _ _ x y).2.2.2.2.2.1 fun j => (h j).imp_right fun ⟨i, e⟩ => ⟨i, 1, IsOfFinOrder.one, e.trans (one_mul _).symm⟩
  have w617143 : ∀ {κ : Type} [Fintype κ] (y : κ → Q), (∀ j, y j = 0 ∨ y j = 1) → ht y ≤ 0 := fun y h => by
    have e := (hk _ _ y y).2.2.2.2.1 0
    rw [Nat.cast_zero, zero_mul] at e
    exact (w582664 (v454453 0 y) y fun j => (h j).imp_right fun q => ⟨Fin.elim0, q.trans (Fin.prod_univ_zero _).symm⟩).trans e.le
  have row : ∀ s, w231743 k (M s) ∧ ht (v122109 (M s)) ≤ H := fun s => by
    obtain ⟨a, e⟩ | ⟨l, e⟩ := m1 s <;> rw [e]
    · exact hY a
    · have : ∀ i, (Pi.single l 1 : ι → Q) i = 0 ∨ (Pi.single l 1 : ι → Q) i = 1 := fun i => by rw [Pi.single_apply]; split <;> simp
      refine ⟨fun i => (this i).elim (fun q => by rw [q]; exact zero_mem k) fun q => by rw [q]; exact one_mem k, (w617143 _ ?_).trans H0⟩
      rintro (_ | i)
      exacts [.inr rfl, this i]
  have w581994 : ∀ S : Finset ι, ht (v122109 fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) ≤ S.card * H := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      refine (w617143 _ ?_).trans (by simp)
      rintro (_ | p)
      exacts [.inr rfl, .inl (by simp [v122109])]
    | insert s S n ih =>
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_mul, one_mul]
      refine (w582664 (v122109 (Sum.elim (fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) (M s))) _ ?_).trans (((hk _ _ _ _).2.2.2.2.2.2.1).trans (add_le_add ih (row s).2))
      rintro (_ | p)
      · exact .inr ⟨none, rfl⟩
      · by_cases e : p.1 = s
        · exact .inr ⟨some (.inr p.2), by simp [v122109, e]⟩
        · exact .inr ⟨some (.inl p), by simp [v122109, e]⟩
  have h1 : ht (v122109 fun p : ι × ι => M p.1 p.2) ≤ Fintype.card ι * H := by simpa using w581994 Finset.univ
  have h2 := w553964 _ _ _ (v122109 fun _ : Unit => M.det⁻¹) (v122109 fun p : ι × ι => M p.1 p.2) (fun _ : Unit => 1) M.det 1 (Fintype.card ι) (Fintype.card ι).factorial d0
    (fun e => one_ne_zero (congrFun e none)) (fun e => one_ne_zero (congrFun e ())) (Nat.factorial_pos _) fun v => by
      have le : ∀ o, v (v122109 (fun p : ι × ι => M p.1 p.2) o) ≤ v558972 v (v122109 fun p : ι × ι => M p.1 p.2) := fun o =>
        le_ciSup (f := fun o => v (v122109 (fun p : ι × ι => M p.1 p.2) o)) (Finite.bddAbove_range _) o
      have l1 : 1 ≤ v558972 v (v122109 fun p : ι × ι => M p.1 p.2) := (map_one v).ge.trans (le none)
      have w079641 : ∀ i j, v (M i j) ≤ v558972 v (v122109 fun p : ι × ι => M p.1 p.2) := fun i j => le (some (i, j))
      have e : v558972 v (fun _ : Unit => (1 : Q)) = 1 := by simp [v558972]
      generalize v558972 v (v122109 fun p : ι × ι => M p.1 p.2) = m at l1 w079641
      have w247127 : 1 ≤ wt v (Fintype.card ι).factorial := by
        unfold wt
        split
        exacts [le_rfl, Nat.one_le_cast.2 (Nat.factorial_pos _)]
      have w187560 : v M.det ≤ wt v (Fintype.card ι).factorial * m ^ Fintype.card ι := by
        unfold wt
        split
        · rw [one_mul]; exact w713375 ‹_› M (zero_le_one.trans l1) w079641
        · exact (det_le w079641).trans (nsmul_eq_mul _ _).le
      rw [pow_one, e, mul_one, ← le_div_iff₀' (v.pos d0)]
      refine ciSup_le ?_
      rintro (_ | _) <;> rw [le_div_iff₀' (v.pos d0), ← v.map_mul]
      · exact (congrArg v (mul_one _)).le.trans w187560
      · exact ((congrArg v (mul_inv_cancel₀ d0)).trans (map_one v)).le.trans (one_le_mul_of_one_le_of_one_le w247127 (one_le_pow₀ l1))
  have h3 := w617143 (fun _ : Unit => (1 : Q)) fun _ => .inr rfl
  have h4 := (hk _ _ (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹).2.2.2.2.2.2.1
  have h5 := Real.log_le_self (Nat.cast_nonneg (Fintype.card ι).factorial)
  have w911673 := (v952775 w229224).trans ((Nat.factorial_le (Nat.le_self_pow (by positivity) _)).trans (w661475.2.2.1 0 R (R + 2) (le_trans (by omega) (w661475.2.1 0 R))))
  rw [zero_add] at w911673
  generalize w731930 1 R = W at w911673 ⊢
  obtain ⟨N, n0, n1, w570428⟩ := w031609 _ k (Sum.elim (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹) fd (by
    rintro (p | _)
    exacts [(row _).1 _, inv_mem (v509008 k M fun i j => (row i).1 j)])
  refine ⟨N, n0, n1.trans ?_, fun v w173738 e i j h y m w253539 => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Nat.cast_nonneg _)
    have h7 : (Fintype.card ι : ℝ) + Fintype.card ι * Fintype.card ι + (Fintype.card ι).factorial ≤ W := by exact_mod_cast w911673
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ (Fintype.card ι).factorial := Nat.cast_nonneg _
    rw [Nat.cast_one, one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_right h7 H0, mul_nonneg c1 H0, mul_nonneg c0 c0]
  · obtain ⟨c, rfl, hc⟩ := w066881 y m
    have t := w570428 v w173738 e
    refine v807956 w173738 M d0 (fun i j => t (.inl (i, j))) (t (.inr ())) c i j (fun s n => ?_) w253539
    obtain ⟨a, q⟩ := hc s n
    rw [q]
    exact h a fun l => q ▸ t (.inl (s, l))

module
public import P.M02563
public import P.M89840

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130 w439130.w966260.Core NumberField IsDedekindDomain

namespace w704683
variable {L : Type} [Field L] [NumberField L] {w : w682678 L} {q : ℕ}

theorem w076531 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : w628036 w q (y * y') = w628036 w q y + w628036 w q y' :=
  (w738162.w438466 L w q hw).2.1 y y' hy hy'

theorem w751316 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : w628036 w q (y / y') = w628036 w q y - w628036 w q y' := by
  rw [eq_sub_iff_add_eq, ← w076531 hw (div_ne_zero hy hy') hy', div_mul_cancel₀ _ hy']

theorem w356236 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : w.valuation L y ≤ w.valuation L y') :
    w628036 w q y' ≤ w628036 w q y := by
  rw [← sub_nonneg, ← w751316 hw hy hy', ← ((w738162.w438466 L w q hw).2.2 _ (div_ne_zero hy hy')).1, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem w389472 (hw : Over w q) {ι : Type} (s : Finset ι) {y : ι → L} (hy : ∀ i, y i ≠ 0) :
    w628036 w q (∏ i ∈ s, y i) = ∑ i ∈ s, w628036 w q (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((w738162.w438466 L w q hw).2.2 1 one_ne_zero).2.1 (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, w076531 hw (hy a) (Finset.prod_ne_zero_iff.2 fun i _ => hy i), ih]

theorem w516535 (hw : Over w q) {d : ℕ} (hd : d < q) : w628036 w q (d.factorial : L) = 0 := by
  rw [w628036, w738162.w785858 hw fun h => (hw.1.dvd_factorial.1 h).not_gt hd]
  simp

omit [NumberField L] in
theorem w396701 {s : ℕ} (c : Fin s → L) (r : Fin s → Fin s → L) :
    (Matrix.of fun a => c a • r a).det = (∏ a, c a) * (Matrix.of r).det := Matrix.det_mul_column c (Matrix.of r)

omit [NumberField L] in
theorem w586958 {y : L} (h : y ≠ 0 ∧ y ≠ 1) (u : Fin 3) : w228258 u y ≠ 0 ∧ w172581 u y ≠ 0 := by
  fin_cases u <;> simp [w228258, w172581, h.1, sub_ne_zero, h.2.symm]

theorem w017558 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : w228258 u (γ y) = γ (w228258 u y) := by
  fin_cases u <;> simp [w228258]

theorem v718188 {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)} (h : w140551 ζ x γ π) (i : Fin d)
    (j : ℕ) : x ((π ^ j) i) = (γ ^ j) (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, ← ih, h.2]

theorem v429643 {γ : L ≃ₐ[ℚ] L} (h : ∀ y, w.valuation L (γ y) = w.valuation L y) (j : ℕ) (y : L) :
    w.valuation L ((γ ^ j) y) = w.valuation L y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end w704683
open w704683

theorem w761926 : w685483 := by
  classical
  intro w285893 w159501 w044080 w943622 w604275 w683842 L _ _ _ d s ζ x g A w q γ π e hgen hw hd hγ hact he w557112
  choose u hu1 hu2 hu3 using fun a => w604275 L w q (x (A a)) (hgen.ne _).1 (hgen.ne _).2 hw
  have w314287 : (d.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have w993186 := fun a => w586958 (hgen.ne (A a)) (u a)
  have hsum : (Matrix.of fun a => ∑ k, (w887333 π (u a) (A a) k).w466165 ζ x g).det =
      (∏ a, (d.factorial : L) * w172581 (u a) (x (A a))) * (Matrix.of fun a => g (A a)).det := by
    simp only [fun a => (w159501 L ζ x g π (u a) (A a) hgen.prim).2, smul_smul]
    exact w396701 _ _
  have p0 : ∀ a, (d.factorial : L) * w172581 (u a) (x (A a)) ≠ 0 := fun a => mul_ne_zero w314287 (w993186 a).2
  have P0 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => p0 a
  obtain ⟨κ, hG, w573381⟩ := w943622 L w (fun a k => (w887333 π (u a) (A a) k).w466165 ζ x g) (hsum ▸ mul_ne_zero P0 w557112)
  set H : Fin s → v719381 d := fun a => w887333 π (u a) (A a) (κ a) with hH
  have w277002 : ∀ a, (H a).v929462 ζ x ≠ 0 := fun a => hgen.w118474 _ fun h =>
    hG (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h j)
  have w575353 : ∀ a, (d.factorial : L) / (H a).v929462 ζ x ≠ 0 := fun a => div_ne_zero w314287 (w277002 a)
  have w669257 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => w575353 a
  have w083319 : v882934 ζ x g H = (∏ a, (d.factorial : L) / (H a).v929462 ζ x) * (Matrix.of fun a => (H a).w466165 ζ x g).det :=
    w396701 _ _
  refine ⟨H, fun a => ⟨rfl, fun h => Bool.noConfusion h⟩, w083319 ▸ mul_ne_zero w669257 hG, ?_⟩
  have h1 := w356236 hw (hsum ▸ mul_ne_zero P0 w557112) hG w573381
  rw [hsum, w076531 hw P0 w557112, w389472 hw _ p0] at h1
  rw [w083319, w076531 hw w669257 hG, w389472 hw _ w575353]
  simp only [fun a => w076531 hw w314287 (w993186 a).2, fun a => w751316 hw w314287 (w277002 a), w516535 hw hd, zero_add, zero_sub,
    Finset.sum_neg_distrib, hu2] at h1 ⊢
  have w059429 : ∀ a j, w.valuation L (w228258 (u a) (x ((π ^ j) (A a)))) = w.valuation L (w228258 (u a) (x (A a))) :=
    fun a j => by rw [v718188 hact, w017558, v429643 (w285893 L w γ hγ.1)]
  have w618944 : w.valuation L ζ ≤ 1 :=
    (pow_le_one_iff d.factorial_ne_zero).1 (by rw [← map_pow, hgen.prim.pow_eq_one, map_one])
  have vb : ∀ a, w.valuation L ((H a).v929462 ζ x) ≤ w.valuation L (w228258 (u a) (x (A a))) := fun a => by
    simp only [hH, v719381.v929462, w887333, Bool.false_eq_true, ite_false, add_zero]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow, w059429]
    exact mul_le_of_le_one_left' (pow_le_one' w618944 _)
  have e1 : ∀ a, 1 / (e (A a) : ℝ) ≤ 1 := fun a =>
    (div_le_one (Nat.cast_pos.2 (he _).1)).2 (Nat.one_le_cast.2 (he _).1)
  set w542240 : Fin s → ℝ := fun a => w628036 w q ((H a).v929462 ζ x) - w628036 w q (w228258 (u a) (x (A a))) +
    if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1 with w648310
  have s0 : ∀ a, 0 ≤ w542240 a := fun a => by
    refine add_nonneg (sub_nonneg.2 (w356236 hw (w277002 a) (w993186 a).1 (vb a))) ?_
    split_ifs
    exacts [sub_nonneg.2 (e1 a), zero_le_one]
  have s1 : ∀ a, w.valuation L ((H a).v929462 ζ x) ≠ 1 → 1 ≤ w542240 a := fun a ha => by
    have low := w356236 hw (w277002 a) (w993186 a).1 (vb a)
    simp only [w648310]
    split_ifs with hc
    · rw [hu3 a hc] at low ⊢
      obtain ⟨w648953, w641148⟩ := w044080 w683842 L ζ x w q γ π (u a) (A a) (κ a) (e (A a)) hgen.prim hact
      suffices 1 / (e (A a) : ℝ) ≤ w628036 w q ((H a).v929462 ζ x) by linarith
      by_cases hk : (κ a : ℕ) = 0
      · rw [hk, pow_zero, one_mul] at w648953
        have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H a).v929462 ζ x) := w648953
        obtain ⟨n, hn⟩ := w683842 L w q _ hw fun h hh => (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
        have pos : 0 < w628036 w q ((H a).v929462 ζ x) :=
          low.lt_of_ne fun h => ha (((w738162.w438466 L w q hw).2.2 _ (w277002 a)).2.2 h.symm)
        rw [hn] at pos ⊢
        exact (e1 a).trans (by exact_mod_cast pos)
      · refine w641148 hw hd hγ hk (he _).1 (fun j => ?_) (fun j => (w059429 a j).trans_le (hu1 a)) (w277002 a)
        rw [v718188 hact, ← AlgEquiv.mul_apply, pow_mul_comm, AlgEquiv.mul_apply, (he _).2]
    · linarith
  have key : w401505 ζ x w H ≤ ∑ a, w542240 a := by
    rw [w401505]
    split_ifs with w264725
    · exact Finset.sum_nonneg fun a _ => s0 a
    · obtain ⟨a, ha⟩ := not_forall.1 w264725
      exact (s1 a ha).trans (Finset.single_le_sum (fun a _ => s0 a) (Finset.mem_univ a))
  simp only [w648310, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linarith

end w439130.w966260.w930355

import Mathlib

set_option linter.deprecated false

noncomputable section

open Matrix

namespace w675311.K.v532899

variable {L ι σ Λ α : Type} [Field L] {v : AbsoluteValue L ℝ}

theorem v094816 (s : Finset α) {x : α → L} (h : ∀ a, v (x a) ≤ 1) : v (∏ a ∈ s, x a) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun a _ => h a

theorem w668941 [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {k k' : Matrix ι ι L} (e : k' * k = 1) (x : (α → ι) → L) (I : α → ι) :
    ∑ J : α → ι, (∏ s, k' (I s) (J s)) * ∑ K : α → ι, (∏ s, k (J s) (K s)) * x K = x I := by
  simp only [Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have : ∀ K : α → ι, ∑ J : α → ι, ∏ s, k' (I s) (J s) * k (J s) (K s) = ∏ s, (1 : Matrix ι ι L) (I s) (K s) := fun K => by
    simp only [← e, mul_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [← Finset.sum_mul, this]
  rw [Finset.sum_eq_single I (fun K _ n => ?_) fun h => (h (Finset.mem_univ I)).elim]
  · simp
  · obtain ⟨s, n⟩ := Function.ne_iff.1 n
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ s) (by exact one_apply_ne' n)) _

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

omit [DecidableEq ι] in
theorem v891008 (k : Matrix ι ι L) (S : Matrix ι σ L) (I : σ → ι) :
    ((k * S).submatrix I id).det = ∑ J : σ → ι, (∏ s, k (I s) (J s)) * (S.submatrix J id).det := by
  have : (k * S).submatrix I id = fun s => ∑ j, k (I s) j • S j := by
    ext s t
    simp [mul_apply]
  rw [this]
  refine (detRowAlternating.toMultilinearMap.map_sum fun s j => k (I s) j • S j).trans (Finset.sum_congr rfl fun J _ => ?_)
  exact detRowAlternating.toMultilinearMap.map_smul_univ (fun s => k (I s) (J s)) fun s => S (J s)

omit [DecidableEq ι] in
theorem v015178 {S : Matrix ι σ L} (h : LinearIndependent L Sᵀ) : ∃ I : σ → ι, (S.submatrix I id).det ≠ 0 := by
  have := Submodule.exists_fun_fin_finrank_span_eq L (Set.range S.row)
  rw [← rank_eq_finrank_span_row, ← rank_transpose, LinearIndependent.rank_matrix (M := Sᵀ) h] at this
  obtain ⟨g, m, -, li⟩ := this
  choose I e using m
  rw [← funext e] at li
  exact ⟨I ∘ Fintype.equivFin σ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (li.comp _ (Fintype.equivFin σ).injective))).ne_zero⟩

omit [Fintype ι] [DecidableEq ι] in
theorem only {S : Matrix ι σ L} {f : σ → ι} (h : ∀ i ∉ Set.range f, S i = 0) (I : σ → ι) : v (S.submatrix I id).det ≤ v (S.submatrix f id).det := by
  by_cases z : (S.submatrix I id).det = 0
  · rw [z, map_zero]
    exact v.nonneg _
  choose t e using fun s => show I s ∈ Set.range f from by_contra fun n => z (det_eq_zero_of_row_eq_zero s (congrFun (h _ n)))
  have j : Function.Injective t := fun a b u => by_contra fun n => z (det_zero_of_row_eq n (congrArg S ((e a).symm.trans ((congrArg f u).trans (e b)))))
  rw [← funext e, show (S.submatrix (fun s => f (t s)) id) = (S.submatrix f id).submatrix (Equiv.ofBijective t j.bijective_of_finite) id from rfl, det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective t j.bijective_of_finite)) with u | u <;> simp [u]

variable (w173738 : IsNonarchimedean v)
include w173738

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem v812981 (s : Finset α) {x : α → L} {B : ℝ} (b : 0 ≤ B) (h : ∀ a, v (x a) ≤ B) : v (∑ a ∈ s, x a) ≤ B :=
  Finset.sum_induction x (fun y => v y ≤ B) (fun a c p q => (w173738 a c).trans (max_le p q)) (v.map_zero.trans_le b) fun a _ => h a

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem v281426 [Fintype α] {c : α → α → L} (h : ∀ a b, v (c a b) ≤ 1) (x : α → L) : ⨆ a, v (∑ b, c a b * x b) ≤ ⨆ a, v (x a) :=
  have p := Real.iSup_nonneg fun a => v.nonneg (x a)
  Real.iSup_le (fun a => v812981 w173738 _ p fun b => (v.map_mul _ _).trans_le ((mul_le_of_le_one_left (v.nonneg _) (h a b)).trans
    (le_ciSup (f := fun a => v (x a)) (Finite.bddAbove_range _) b))) p

omit [Fintype σ] [DecidableEq σ]

theorem v743440 {k : Matrix ι ι L} (h : ∀ i j, v (k i j) ≤ 1) : v k.det ≤ 1 := by
  rw [det_apply']
  refine v812981 w173738 _ zero_le_one fun p => ?_
  rw [map_mul]
  refine mul_le_one₀ ?_ (v.nonneg _) (v094816 _ fun i => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with u | u <;> simp [u]

theorem v709357 {k : Matrix ι ι L} (h : ∀ i j, v (k i j) ≤ 1) (d : v k.det = 1) : (∀ i j, v (k⁻¹ i j) ≤ 1) ∧ v k⁻¹.det = 1 := by
  refine ⟨fun i j => ?_, by rw [det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, d, inv_one]⟩
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀, d, inv_one, one_mul, adjugate_apply]
  refine v743440 w173738 fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [h]

theorem v574921 [Fintype α] [DecidableEq α] {k : Matrix ι ι L} (h : ∀ i j, v (k i j) ≤ 1) (d : v k.det = 1) (x : (α → ι) → L) :
    ⨆ I : α → ι, v (∑ J : α → ι, (∏ s, k (I s) (J s)) * x J) = ⨆ I, v (x I) := by
  refine le_antisymm (v281426 w173738 (c := fun I J : α → ι => ∏ s, k (I s) (J s)) (fun I J => v094816 _ fun s => h (I s) (J s)) x) ?_
  have u : IsUnit k.det := Ne.isUnit fun z => by simp [z] at d
  exact (iSup_congr fun I => congrArg v (w668941 (nonsing_inv_mul k u) x I).symm).trans_le
    (v281426 w173738 (c := fun I J : α → ι => ∏ s, k⁻¹ (I s) (J s)) (fun I J => v094816 _ fun s => (v709357 w173738 h d).1 (I s) (J s)) fun J : α → ι => ∑ K : α → ι, (∏ s, k (J s) (K s)) * x K)

omit w173738
variable (v) (F : Subfield L) (κ : ι → Λ)

def v364617 (b : Matrix ι ι L) : Prop := ∀ i j, b i j ∈ F ∧ (κ i ≠ κ j → b i j = 0)
def v667774 (g b : Matrix ι ι L) : Prop := v364617 F κ b ∧ ∃ k, g = k * b ∧ v364617 F κ k ∧ (∀ i j, v (k i j) ≤ 1) ∧ v k.det = 1

variable {v F κ}
include w173738

theorem v667774.trans {a b c : Matrix ι ι L} (h : v667774 v F κ a b) (h' : v667774 v F κ b c) : v667774 v F κ a c := by
  obtain ⟨-, k, rfl, w456038, w475049, w303567⟩ := h
  obtain ⟨o, l, rfl, l1, w079641, w166225⟩ := h'
  refine ⟨o, k * l, (Matrix.mul_assoc _ _ _).symm, fun i j => ⟨sum_mem fun t _ => mul_mem (w456038 i t).1 (l1 t j).1, fun n => Finset.sum_eq_zero fun t _ => ?_⟩,
    fun i j => v812981 w173738 _ zero_le_one fun t => (v.map_mul _ _).trans_le (mul_le_one₀ (w475049 i t) (v.nonneg _) (w079641 t j)), by rw [det_mul, map_mul, w303567, w166225, mul_one]⟩
  exact mul_eq_zero.2 ((eq_or_ne (κ i) (κ t)).symm.imp (w456038 i t).2 fun e => (l1 t j).2 fun u => n (e.trans u))

omit w173738 in
theorem v602622 {b : Matrix ι ι L} (o : v364617 F κ b) (p : ι) (w : ι → L) (w579066 : w p = 0) (h : ∀ i, w i ∈ F ∧ v (w i) ≤ 1 ∧ (κ i ≠ κ p → w i = 0)) :
    v667774 v F κ b (of fun i c => b i c - w i * b p c) := by
  refine ⟨fun i c => ⟨sub_mem (o i c).1 (mul_mem (h i).1 (o p c).1), fun n => ?_⟩, (1 : Matrix ι ι L).updateCol p (Pi.single p 1 + w), ?_, ?_, ?_, ?_⟩
  · rw [of_apply, (o i c).2 n, mul_eq_zero.2 ((eq_or_ne (κ i) (κ p)).symm.imp (h i).2.2 fun e => (o p c).2 fun u => n (e.trans u)), sub_zero]
  · ext i c
    have : ∀ t, (1 : Matrix ι ι L).updateCol p (Pi.single p 1 + w) i t = (if i = t then 1 else 0) + if t = p then w i else 0 := fun t => by
      rw [updateCol_apply, one_apply]
      split_ifs with a e e <;> simp_all
    simp [mul_apply, this, add_mul, Finset.sum_add_distrib, w579066]
  · intro i j
    rw [updateCol_apply, one_apply, Pi.add_apply, Pi.single_apply]
    have := h i
    split_ifs with a e e <;> simp_all
  · intro i j
    rw [updateCol_apply, one_apply, Pi.add_apply, Pi.single_apply]
    have := h i
    split_ifs with a e e <;> simp_all
  · rw [← cramer_apply, cramer_one]
    simp [w579066]

theorem w881442 (n : ι → ℕ) (U : Finset ι) : (∀ i, ∀ j ∈ U, n i < n j → i ∈ U) → ∀ b, v364617 F κ b → (∀ i, ∀ j ∉ U, i ∈ U ∨ n i < n j → b i j = 0) →
    ∃ c, v667774 v F κ b c ∧ ∀ i j, n i < n j → c i j = 0 := by
  have w785338 : ∀ b, v364617 F κ b → v667774 v F κ b b := fun b o => ⟨o, 1, (Matrix.one_mul b).symm, fun i j => by rw [one_apply]; split_ifs with e <;> simp [e],
    fun i j => by rw [one_apply]; split_ifs <;> simp, by simp⟩
  induction U using Finset.induction_on_max_value n with
  | empty => exact fun _ b o z => ⟨b, w785338 b o, fun i j l => z i j (Finset.notMem_empty j) (.inr l)⟩
  | insert j U w887069 w382937 ih =>
    intro lo b o z
    have w353001 := Finset.mem_insert_self j U
    obtain ⟨b, r, z, top⟩ : ∃ c, v667774 v F κ b c ∧ (∀ i, ∀ t ∉ insert j U, i ∈ insert j U ∨ n i < n t → c i t = 0) ∧ ∀ i ∈ U, v (c i j) ≤ v (c j j) := by
      obtain ⟨p, mp, hp⟩ := (insert j U).exists_max_image (fun i => v (b i j)) ⟨j, w353001⟩
      rcases le_or_gt (v (b p j)) (v (b j j)) with l | l
      · exact ⟨b, w785338 b o, z, fun i m => (hp i (Finset.mem_insert_of_mem m)).trans l⟩
      have pj : p ≠ j := fun e => l.ne (by rw [e])
      have w374330 : κ p = κ j := by_contra fun e => ((v.nonneg _).trans_lt l).ne' (by rw [(o p j).2 e, map_zero])
      refine ⟨_, v602622 o p (Pi.single j 1) (Pi.single_eq_of_ne pj 1) fun i => ?_, fun i t m u => by rw [of_apply, z i t m u, z p t m (.inl mp), mul_zero, sub_zero], fun i m => ?_⟩
      · rw [Pi.single_apply]
        split_ifs with e <;> simp [e, w374330]
      · rw [of_apply, of_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem m w887069), Pi.single_eq_same, zero_mul, sub_zero, one_mul]
        have := w173738 (b j j) (-(b j j - b p j))
        rw [← sub_eq_add_neg, sub_sub_cancel, v.map_neg] at this
        exact (hp i (Finset.mem_insert_of_mem m)).trans ((le_max_iff.1 this).resolve_left l.not_ge)
    have s := v602622 (v := v) r.1 j (fun i => if i ∈ U then b i j / b j j else 0) (if_neg w887069) fun i => by
      split_ifs with m
      · exact ⟨div_mem (r.1 i j).1 (r.1 j j).1, (map_div₀ v _ _).trans_le (div_le_one_of_le₀ (top i m) (v.nonneg _)), fun e => by rw [(r.1 i j).2 e, zero_div]⟩
      · simp
    have lo' : ∀ i t, t ∈ insert j U → n t ≤ n j → n i < n t → i ∈ U := fun i t m a l => (Finset.mem_insert.1 (lo i t m l)).resolve_left fun e => (l.trans_le a).ne (by rw [e])
    obtain ⟨c, t, e⟩ := ih (fun i t m => lo' i t (Finset.mem_insert_of_mem m) (w382937 t m)) _ s.1 fun i t m u => by
      rcases eq_or_ne t j with rfl | w210497
      · have m768693 := u.elim id (lo' i t w353001 le_rfl)
        rw [of_apply, if_pos m768693]
        by_cases q : b t t = 0
        · rw [q, mul_zero, sub_zero]
          exact v.nonpos_iff.1 ((top i m768693).trans_eq (by rw [q, map_zero]))
        · rw [div_mul_cancel₀ _ q, sub_self]
      · have m' : t ∉ insert j U := fun w => (Finset.mem_insert.1 w).elim w210497 m
        rw [of_apply, z i t m' (u.imp_left Finset.mem_insert_of_mem), z j t m' (.inl w353001), mul_zero, sub_zero]
    exact ⟨c, (r.trans w173738 s).trans w173738 t, e⟩

end w675311.K.v532899

import Mathlib

namespace w595962.v834990

open Height Matrix Module

variable {L : Type} [Field L] [NumberField L]

theorem w465102 {α : Type} [Fintype α] {ι : Type} [Finite ι] (x : α → ι → L) :
    logHeight (fun I : α → ι => ∏ a, x a (I a)) ≤ ∑ a, logHeight (x a) := by
  by_cases h : ∀ a, x a ≠ 0
  · exact (logHeight_fun_prod_eq (ι := fun _ => ι) h).le
  · obtain ⟨a, ha⟩ := not_forall.1 h
    have e : (fun I : α → ι => ∏ a, x a (I a)) = 0 :=
      funext fun I => Finset.prod_eq_zero (Finset.mem_univ a) (congrFun (not_not.1 ha) _)
    rw [e, logHeight_zero]
    exact Finset.sum_nonneg fun a _ => logHeight_nonneg _

theorem w862901 {α : Type} [Fintype α] {ι : Type} [Finite ι] (x : α → ι → L) (hx : ∀ a, ∃ j, x a j = 1) :
    logHeight (fun s : α × ι => x s.1 s.2) ≤ ∑ a, logHeight (x a) := by
  classical
  choose j hj using hx
  refine le_trans (le_of_eq ?_)
    ((logHeight_comp_le (fun s : α × ι => Function.update j s.1 s.2) _).trans (w465102 x))
  congr 1
  funext s
  rw [Function.comp_apply, Finset.prod_eq_single s.1 (fun b _ hb => by rw [Function.update_of_ne hb, hj]) (by simp),
    Function.update_self]

private theorem w593304 {ι : Type} [Finite ι] {x : ι → L} (hx : x ^ 3 = x) : logHeight x = 0 := by
  have e := logHeight_pow x 3
  rw [hx, Nat.cast_ofNat] at e
  linarith

theorem w835236 {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n L) (j : n) :
    logHeight (fun m => B.adjugate m j) ≤ Fintype.card n * Fintype.card n * finrank ℚ L + ∑ i, logHeight (B i) := by
  let A : n × Equiv.Perm n → L := fun s => if s.2 j = s.1 then ((s.2.sign : ℤ) : L) else 0
  let T : Equiv.Perm n → L := fun σ => ∏ i, B.updateRow j 1 i (σ i)
  have e : (fun m => B.adjugate m j) = fun m => ∑ σ, A (m, σ) * T σ := funext fun m => by
    rw [adjugate_apply, ← det_transpose, det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [A, T, transpose_apply]
    split_ifs with h
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases eq_or_ne i j with rfl | hi
      · simp [h]
      · simp [hi]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]), mul_zero, zero_mul]
  have hA : logHeight A = 0 := w593304 <| funext fun s => by
    simp only [A, Pi.pow_apply]
    split_ifs
    · rcases Int.units_eq_one_or s.2.sign with h | h <;> rw [h] <;> norm_num
    · norm_num
  have hT : logHeight T ≤ ∑ i, logHeight (B i) := by
    refine ((logHeight_comp_le (fun σ : Equiv.Perm n => (σ : n → n)) _).trans
      (w465102 fun i => B.updateRow j 1 i)).trans (Finset.sum_le_sum fun i _ => ?_)
    rcases eq_or_ne i j with rfl | hi
    · rw [updateRow_self, logHeight_one]
      exact logHeight_nonneg _
    · rw [updateRow_ne hi]
  have hn : Real.log (Nat.card (Equiv.Perm n)) ≤ Fintype.card n * Fintype.card n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    refine (Real.log_le_log (Nat.cast_pos.2 (Nat.factorial_pos _))
      (Nat.cast_le.2 (Nat.factorial_le_pow _))).trans ?_
    rw [Nat.cast_pow, Real.log_pow]
    gcongr
    exact Real.log_le_self (Nat.cast_nonneg _)
  have h := logHeight_linearMap_apply_le A T
  rw [NumberField.totalWeight_eq_finrank, hA] at h
  rw [e]
  nlinarith [Nat.cast_nonneg (α := ℝ) (finrank ℚ L)]

omit [NumberField L] in
private theorem w616040 {n Λ : Type} [Fintype n] [DecidableEq n] (r : Λ → n → L) :
    ∃ B : Matrix n n L, B.det ≠ 0 ∧ (∀ j, B j ∈ Set.range r ∨ ∃ m, B j = Pi.single m 1) ∧
      ∀ l, r l ∈ Submodule.span L (Set.range r ∩ Set.range B) := by
  obtain ⟨s, hs, w477261, hli⟩ := exists_linearIndependent L (Set.range r)
  have ht : ⊤ ≤ Submodule.span L (s ∪ Set.range (Pi.basisFun L n)) :=
    (Pi.basisFun L n).span_eq.ge.trans (Submodule.span_mono Set.subset_union_right)
  let b := Basis.extendLe (K := L) hli Set.subset_union_left ht
  let c := b.reindex (b.indexEquiv (Pi.basisFun L n))
  have hc : Set.range c = Set.range b := b.range_reindex _
  refine ⟨of c, ?_, fun j => ?_, fun l => ?_⟩
  · exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 c.linearIndependent)).ne_zero
  · refine (Basis.extendLe_subset hli Set.subset_union_left ht (hc ▸ Set.mem_range_self j)).imp (fun h => hs h) ?_
    rintro ⟨m, hm⟩
    exact ⟨m, hm.symm.trans (Pi.basisFun_apply _ _ _)⟩
  · refine Submodule.span_mono (Set.subset_inter hs ?_) (w477261 ▸ Submodule.subset_span (Set.mem_range_self l))
    exact (Basis.subset_extendLe hli Set.subset_union_left ht).trans hc.ge

theorem w696618 {n Λ : Type} [Fintype n] (i : L →+* ℂ) (r : Λ → n → L) {h : ℝ} (h0 : 0 ≤ h)
    (hr : ∀ l, logHeight (r l) ≤ h) (c w : n → ℂ) (hw : ∀ l, ∑ m, w m * i (r l m) = 0) (hc : ∑ m, w m * c m ≠ 0) :
    ∃ v : n → L, (∀ l, ∑ m, v m * r l m = 0) ∧ ∑ m, i (v m) * c m ≠ 0 ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card n * (Fintype.card n * finrank ℚ L + h) := by
  classical
  obtain ⟨B, hB, w581994, w477261⟩ := w616040 r
  have e : (c ᵥ* B.adjugate.map i) ⬝ᵥ (B.map i *ᵥ w) = i B.det * ∑ m, w m * c m := by
    rw [← dotProduct_mulVec, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, smul_one_eq_diagonal,
      diagonal_map (map_zero i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mulVec_diagonal]; ring
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (e.trans_ne (mul_ne_zero ((map_ne_zero i).2 hB) hc))
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hj
  obtain ⟨m₀, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hm₀ : B.adjugate m₀ j ≠ 0 := (map_ne_zero i).1 (right_ne_zero_of_mul hm)
  have kill : ∀ x ∈ Submodule.span L (Set.range r ∩ Set.range B), x ⬝ᵥ (fun m => B.adjugate m j) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨l, hl⟩, k, rfl⟩ := hx
      have hk : k ≠ j := by
        rintro rfl
        refine h2 (Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (hw l))
        rw [hl, mul_comm]
        rfl
      exact (congrFun (congrFun (mul_adjugate B) k) j).trans (by simp [hk])
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  refine ⟨(B.adjugate m₀ j)⁻¹ • fun m => B.adjugate m j, fun l => ?_, ?_, ⟨m₀, inv_mul_cancel₀ hm₀⟩, ?_⟩
  · change _ ⬝ᵥ r l = 0
    rw [smul_dotProduct, dotProduct_comm, kill _ (w477261 l), smul_zero]
  · refine Eq.trans_ne ?_ (mul_ne_zero ((map_ne_zero i).2 (inv_ne_zero hm₀)) h1)
    simp only [vecMul, dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, map_apply]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [logHeight_smul_eq_logHeight _ (inv_ne_zero hm₀)]
    have hs : ∑ k, logHeight (B k) ≤ ∑ _k : n, h := Finset.sum_le_sum fun k _ => by
      rcases w581994 k with ⟨l, hl⟩ | ⟨m, hm⟩
      · exact hl ▸ hr l
      · rw [hm, w593304 (funext fun a => by simp [Pi.single_apply])]
        exact h0
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    linarith [w835236 B j]

end w595962.v834990

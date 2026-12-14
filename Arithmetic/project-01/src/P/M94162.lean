import Mathlib
set_option autoImplicit false

namespace w249175.P.w591806
open Matrix Submodule
variable {F α ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
theorem v072991 (Y : α → ι → F) : ∃ M : Matrix ι ι F, M.det ≠ 0 ∧ (∀ s, (∃ a, M s = Y a) ∨ ∃ l, M s = Pi.single l 1) ∧
    ∀ y ∈ span F (Set.range Y), ∃ c : ι → F, y = c ᵥ* M ∧ ∀ s, c s ≠ 0 → ∃ a, M s = Y a := by
  obtain ⟨b₁, s1, sp, li⟩ := exists_linearIndependent F (Set.range Y)
  obtain ⟨b, s2, w624511, w886459, w079641⟩ := exists_linearIndepOn_id_extension (K := F) (s := b₁) li (Set.subset_union_left (t := Set.range (Pi.basisFun F ι)))
  have w166225 : LinearIndependent F (Subtype.val : b → ι → F) := w079641
  have w504903 : ⊤ ≤ span F (Set.range (Subtype.val : b → ι → F)) := by
    rw [Subtype.range_coe, ← (Pi.basisFun F ι).span_eq]
    exact span_le.2 (Set.subset_union_right.trans w886459)
  let e := (Module.Basis.mk w166225 w504903).indexEquiv (Pi.basisFun F ι)
  refine ⟨of fun s => (e.symm s).1, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (w166225.comp _ e.symm.injective))).ne_zero,
    fun s => (s2 (e.symm s).2).imp (fun m => (s1 m).imp fun a q => q.symm) fun ⟨l, q⟩ => ⟨l, q.symm.trans (Pi.basisFun_apply F ι l)⟩, fun y m => ?_⟩
  rw [← sp] at m
  induction m using span_induction with
  | mem x m =>
    have q : (e.symm (e ⟨x, w624511 m⟩)).1 = x := by rw [e.symm_apply_apply]
    refine ⟨Pi.single (e ⟨x, w624511 m⟩) 1, by rw [single_one_vecMul]; exact q.symm, fun s n => ?_⟩
    obtain rfl : s = e ⟨x, w624511 m⟩ := by_contra fun o => n (Pi.single_eq_of_ne o 1)
    exact (s1 m).imp fun a r => q.trans r.symm
  | zero => exact ⟨0, (zero_vecMul _).symm, fun s n => (n rfl).elim⟩
  | add x y _ _ p q =>
    obtain ⟨c, rfl, p⟩ := p
    obtain ⟨c', rfl, q⟩ := q
    exact ⟨c + c', (add_vecMul _ _ _).symm, fun s n => by_contra fun o => n (by
      rw [Pi.add_apply, not_not.1 (mt (p s) o), not_not.1 (mt (q s) o), add_zero])⟩
  | smul t x _ p =>
    obtain ⟨c, rfl, p⟩ := p
    exact ⟨t • c, (smul_vecMul _ _ _).symm, fun s n => p s (right_ne_zero_of_mul n)⟩
theorem v509008 {S : Type} [SetLike S F] [SubringClass S F] (k : S) (M : Matrix ι ι F) (h : ∀ i j, M i j ∈ k) : M.det ∈ k := by
  rw [det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => h _ _)
variable {v : AbsoluteValue F ℝ} (w173738 : IsNonarchimedean v)
include w173738
omit [Fintype ι] [DecidableEq ι] in
theorem v812981 (s : Finset α) (x : α → F) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ i ∈ s, v (x i) ≤ c) : v (∑ i ∈ s, x i) ≤ c :=
  Finset.sum_induction x (fun y => v y ≤ c) (fun a b ha hb => (w173738 a b).trans (max_le ha hb)) (by simpa using c0) h
theorem w713375 (M : Matrix ι ι F) {x : ℝ} (x0 : 0 ≤ x) (h : ∀ i j, v (M i j) ≤ x) : v M.det ≤ x ^ Fintype.card ι := by
  rw [det_apply']
  refine v812981 w173738 _ _ (pow_nonneg x0 _) fun σ _ => ?_
  have : v (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F) = 1 := by obtain e | e := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [e]
  rw [v.map_mul, this, one_mul, v.map_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exact h _ _
theorem v807956 (M : Matrix ι ι F) (d0 : M.det ≠ 0) (h : ∀ i j, v (M i j) ≤ 1) (hd : v M.det⁻¹ ≤ 1) (c : ι → F) (i j : ι) (q : ∀ s, c s ≠ 0 → v (M s i - M s j) < 1)
    (n : c ᵥ* M ≠ 0) : v ((c ᵥ* M) i - (c ᵥ* M) j) < ⨆ l, v ((c ᵥ* M) l) := by
  have le : ∀ l, v ((c ᵥ* M) l) ≤ ⨆ l, v ((c ᵥ* M) l) := fun l => le_ciSup (f := fun l => v ((c ᵥ* M) l)) (Finite.bddAbove_range _) l
  obtain ⟨l₀, h0⟩ := Function.ne_iff.1 n
  have p := (v.pos h0).trans_le (le l₀)
  generalize ⨆ l, v ((c ᵥ* M) l) = m at le p
  have co : ∀ s, v (c s) ≤ m := fun s => by
    have e : (c ᵥ* M) ᵥ* M.adjugate = M.det • c := by rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    have e' : c s = M.det⁻¹ * ∑ l, (c ᵥ* M) l * M.adjugate l s := (eq_inv_mul_iff_mul_eq₀ d0).2 (congrFun e s).symm
    rw [e', v.map_mul]
    refine (mul_le_of_le_one_left (v.nonneg _) hd).trans (v812981 w173738 _ _ p.le fun l _ => ?_)
    rw [v.map_mul, adjugate_apply]
    refine (mul_le_of_le_one_right (v.nonneg _) ((w713375 w173738 _ zero_le_one fun a b => ?_).trans (one_pow _).le)).trans (le l)
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]; split <;> simp
    · exact h a b
  have e : (c ᵥ* M) i - (c ᵥ* M) j = ∑ s, c s * (M s i - M s j) := by simp [vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine Finset.sum_induction _ (fun y => v y < m) (fun a b ha hb => (w173738 a b).trans_lt (max_lt ha hb)) (by simpa using p) fun s _ => ?_
  by_cases z : c s = 0
  · simpa [z] using p
  · rw [v.map_mul]
    exact (mul_lt_of_lt_one_right (v.pos z) (q s z)).trans_le (co s)
omit w173738 in
theorem v952775 {n R : ℕ} (h : n ≤ R) : n + n * n + n.factorial ≤ (R + 2).factorial := by
  have := Nat.factorial_pos n
  refine le_trans ?_ (Nat.factorial_le (Nat.add_le_add_right h 2))
  rw [Nat.factorial_succ, Nat.factorial_succ]
  nlinarith [Nat.mul_le_mul_left (n * n) this, Nat.mul_le_mul_left n this]
end w249175.P.w591806

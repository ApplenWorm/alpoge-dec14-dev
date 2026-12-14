module
public import P.M88359
import P.M99787

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module w351061 Matrix

private theorem w097210 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w080101 (g a) (∑ i ∈ s, g i)]

private theorem w728821 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∏ i ∈ s, g i) ≤ ∑ i ∈ s, ht (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [w748277 (g a) (∏ i ∈ s, g i)]

private theorem w915946 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) {H : ℝ} (hM : ∀ i j, ht (M i j) ≤ H) :
    ht M.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * H + Real.log 2) := by
  rw [Matrix.det_apply]
  refine (w097210 _ _).trans ?_
  have w220495 : ∀ π : Equiv.Perm ι, ht (Equiv.Perm.sign π • ∏ i, M (π i) i) ≤
      Fintype.card ι * H := by
    intro π
    have h1 : ht (Equiv.Perm.sign π • ∏ i, M (π i) i) = ht (∏ i, M (π i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, Units.smul_def, w120988]
    rw [h1]
    refine (w728821 _ _).trans ?_
    calc ∑ i, ht (M (π i) i) ≤ ∑ _i : ι, H := Finset.sum_le_sum fun i _ => hM _ _
      _ = Fintype.card ι * H := by simp
  calc ∑ π, (ht (Equiv.Perm.sign π • ∏ i, M (π i) i) + Real.log 2)
      ≤ ∑ w423293 : Equiv.Perm ι, (Fintype.card ι * H + Real.log 2) :=
        Finset.sum_le_sum fun π _ => by linarith [w220495 π]
    _ = (Fintype.card ι).factorial * (Fintype.card ι * H + Real.log 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem w276269 {F : Type} [Field F] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) F) (b : Fin p → F) (hb : ∃ x, A *ᵥ x = b) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (C : Matrix κ κ F) (d : κ → F)
      (x : Fin q → F), Fintype.card κ ≤ q ∧ (∀ k l, ∃ i j, C k l = A i j) ∧
      (∀ k, ∃ i, d k = b i) ∧ A *ᵥ x = b ∧
      ∀ j, x j = 0 ∨ ∃ k, x j = (C.updateCol k d).det / C.det := by
  classical
  obtain ⟨x₀, hx₀⟩ := hb
  obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent' F A.col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have w598188 : b ∈ Submodule.span F (Set.range A.col) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨x₀, ?_⟩
    rw [← hx₀]
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
  rw [← w477261, Submodule.mem_span_range_iff_exists_fun] at w598188
  obtain ⟨c, hc⟩ := w598188
  let M : Matrix (Fin p) κ F := Matrix.of fun i k => A i (a k)
  have w610718 : M.col = A.col ∘ a := rfl
  have hrank : M.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols, w610718, finrank_span_eq_card hli]
  obtain ⟨ρ, r₀, hr₀, w487726, w382661⟩ := exists_linearIndependent' F M.row
  have : Finite ρ := Finite.of_injective r₀ hr₀
  let _ : Fintype ρ := Fintype.ofFinite ρ
  have hcard : Fintype.card ρ = Fintype.card κ := by
    rw [← finrank_span_eq_card w382661, w487726, ← rank_eq_finrank_span_row, hrank]
  let e : κ ≃ ρ := Fintype.equivOfCardEq hcard.symm
  let C : Matrix κ κ F := Matrix.of fun k l => A (r₀ (e k)) (a l)
  let d : κ → F := fun k => b (r₀ (e k))
  have w933040 : C.row = (M.row ∘ r₀) ∘ e := rfl
  have w201533 : IsUnit C := by
    rw [← linearIndependent_rows_iff_isUnit, w933040]
    exact w382661.comp e e.injective
  have w557112 : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp w201533).ne_zero
  have w190810 : C *ᵥ c = d := by
    funext k
    have h := congrFun hc (r₀ (e k))
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col, smul_eq_mul] at h
    simp only [C, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have w350116 : ∀ k, c k = (C.updateCol k d).det / C.det := by
    intro k
    have h : C.det • c = C.cramer d := by
      rw [← w190810, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h k
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at h2
    rw [← h2, mul_div_cancel_left₀ _ w557112]
  let x : Fin q → F := fun j => ∑ k, if a k = j then c k else 0
  refine ⟨κ, inferInstance, inferInstance, C, d, x, ?_, fun k l => ⟨_, _, rfl⟩,
    fun k => ⟨_, rfl⟩, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective a ha
  · funext i
    have h := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col, smul_eq_mul] at h
    rw [← h]
    simp only [x, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_comm _ _
  · intro j
    by_cases hj : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨k, ?_⟩
      simp only [x, ha.eq_iff]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp [w350116 k]
    · left
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right_iff]
      exact fun h => (hj ⟨k, h⟩).elim

private theorem w921733 {n N : ℕ} (h : n + 2 ≤ N) :
    2 * (n + 1).factorial ≤ N ^ N := by
  have hN : 2 ≤ N := by omega
  calc 2 * (n + 1).factorial ≤ 2 * (n + 1) ^ (n + 1) :=
        Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ ≤ N * N ^ (n + 1) := Nat.mul_le_mul hN (Nat.pow_le_pow_left (by omega) _)
    _ = N ^ (n + 2) := by ring
    _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) h

theorem w214746 : w545693 := by
  intro F _ _ p q A b H hH hA hb w050337
  obtain ⟨κ, _, _, C, d, x, hcard, hC, hd, hx, hxj⟩ := w276269 A b w050337
  refine ⟨x, hx, fun j => ?_⟩
  set n := Fintype.card κ with hn
  have w618489 : ∀ k l, ht (C k l) ≤ H := fun k l => by
    obtain ⟨i, j, h⟩ := hC k l
    rw [h]
    exact hA i j
  have w959747 : ∀ k, ∀ i l, ht (C.updateCol k d i l) ≤ H := fun k i l => by
    rw [Matrix.updateCol_apply]
    split_ifs
    · obtain ⟨i', h⟩ := hd i
      rw [h]
      exact hb i'
    · exact w618489 i l
  have w463900 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w083233 : ((2 * (n + 1).factorial : ℕ) : ℝ) ≤ ((p + q + 2 : ℕ) : ℝ) ^ (p + q + 2) := by
    exact_mod_cast w921733 (by omega)
  push_cast at w083233
  rw [Nat.factorial_succ] at w083233
  push_cast at w083233
  have hfac : (0 : ℝ) ≤ n.factorial := by positivity
  have hbound : 2 * (n.factorial * (n * H + Real.log 2)) ≤
      ((p : ℝ) + q + 2) ^ (p + q + 2) * (1 + H) := by
    have h1 : (n : ℝ) * H + Real.log 2 ≤ (n + 1) * (1 + H) := by nlinarith
    calc 2 * (n.factorial * (n * H + Real.log 2))
        ≤ 2 * (n.factorial * ((n + 1) * (1 + H))) := by gcongr
      _ = 2 * ((n + 1) * n.factorial) * (1 + H) := by ring
      _ ≤ ((p : ℝ) + q + 2) ^ (p + q + 2) * (1 + H) := by gcongr
  rcases hxj j with h | ⟨k, h⟩
  · rw [h, w158926]
    have : (0 : ℝ) ≤ ((p : ℝ) + q + 2) ^ (p + q + 2) := by positivity
    nlinarith
  · rw [h]
    calc ht ((C.updateCol k d).det / C.det)
        ≤ ht (C.updateCol k d).det + ht C.det := w879351 _ _
      _ ≤ n.factorial * (n * H + Real.log 2) + n.factorial * (n * H + Real.log 2) :=
          add_le_add (w915946 _ (w959747 k)) (w915946 _ w618489)
      _ = 2 * (n.factorial * (n * H + Real.log 2)) := by ring
      _ ≤ _ := hbound

end w387988.w897473

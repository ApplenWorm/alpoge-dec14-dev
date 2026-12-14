import P.M40789
import P.M76858
import P.M08536

section

namespace w403962.w820376.w552837
open w439130 Matrix

section
variable {L ι : Type} [Field L] {n : ℕ} (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n)

theorem w470561 {m : ℕ} (h : m ≤ n) (f : Fin n → L) (hf : ∀ j : Fin n, m ≤ j → f j = 0) :
    ∑ b : Fin m, f (b.castLE h) = ∑ j, f j :=
  Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _
    (fun j hj => hf j (not_lt.1 fun hl => hj ⟨⟨j, hl⟩, rfl⟩)) fun _ => rfl

theorem w414413 {c : Fin n → L} (h₁ : c i = 1) (h₂ : ∀ j, i < j → c j = 0)
    (h₃ : ∀ a < i, ∑ j, M (τ a) j * c j = 0) (l : ι) :
    v015178 M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j := by
  let P : Matrix (Fin (i + 1)) (Fin (i + 1)) L :=
      M.submatrix (Function.update τ i l ∘ Fin.castLE i.2) (Fin.castLE i.2)
  have key := det_updateCol_sum P (Fin.last i) fun b => c (b.castLE i.2)
  have row : ∀ a : Fin i, Function.update τ i l (Fin.castLE i.2 a.castSucc) =
      τ (Fin.castLE i.2.le a) := fun a =>
    Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _
  have col : ∀ a, ∑ b, c (Fin.castLE i.2 b) • P a b = ∑ j,
      M (Function.update τ i l (Fin.castLE i.2 a)) j * c j := fun a => by
    rw [← w470561 i.2 _ fun j hj => by rw [h₂ j hj, mul_zero]]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [show c (Fin.castLE i.2 (Fin.last i)) = 1 from h₁, one_smul, det_succ_column _ (Fin.last _),
      Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun a _ => by rw [updateCol_self, col, row, h₃ _ a.2, mul_zero, zero_mul],
                                       zero_add, updateCol_self,
    col, show Fin.castLE i.2 (Fin.last i) = i from rfl, Function.update_self,
    Even.neg_one_pow ⟨_, rfl⟩, one_mul, Fin.succAbove_last] at key
  refine key.symm.trans ((mul_comm _ _).trans (congrArg (· * _) (congrArg det ?_)))
  ext a b
  rw [submatrix_apply, updateCol_ne (Fin.castSucc_lt_last b).ne]
  exact congrArg (M · _) (row a)

theorem w841397 : v015178 M τ i (τ i) = lead M τ i.succ := by rw [v015178, Function.update_eq_self]

theorem w420624 (h : lead M τ i.castSucc ≠ 0) :
    ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧ ∀ a < i, ∑ j, M (τ a) j * c j = 0 := by
  let N : Matrix (Fin i) (Fin i) L := M.submatrix (τ ∘ Fin.castLE i.2.le) (Fin.castLE i.2.le)
  obtain ⟨d, hd⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 (Ne.isUnit h))
    fun a => -M (τ (a.castLE i.2.le)) i
  refine ⟨fun j => (if h : j < i then d ⟨j, h⟩ else 0) + if j = i then 1 else 0, by simp,
    fun j hj => by simp [hj.ne', hj.not_gt], fun a ha => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [← w470561 i.2.le _ fun j hj => by
      rw [dif_neg (show ¬ j < i from not_lt.2 hj), mul_zero], add_eq_zero_iff_eq_neg]
  exact (Finset.sum_congr rfl fun b _ => by
      rw [dif_pos (show Fin.castLE i.2.le b < i from b.2)]; rfl).trans (congrFun hd ⟨a, ha⟩)
end

theorem w985723 : w652294 := fun _ _ _ _ M τ i h =>
  let ⟨c, h₁, h₂, h₃⟩ := w420624 M τ i h
  ⟨c, h₁, h₂, w414413 M τ i h₁ h₂ h₃⟩

theorem w167067 : w255620 := by
  classical
  intro L ι _ w n M τ₀ h₀
  have := Finite.of_equiv _ τ₀
  have : Nonempty (Fin n ≃ ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n ≃ ι => toLex fun i : Fin n =>
      w (lead M τ i.succ)
  have congr : ∀ (τ τ' : Fin n → ι) (i : Fin (n + 1)), (∀ a : Fin n, (a : ℕ) < i → τ a = τ' a) →
      lead M τ i = lead M τ' i :=
    fun τ τ' i h => congrArg (fun f => (M.submatrix f _).det) (funext fun a => h _ a.2)
  have w053006 : ∀ i a : Fin n, i ≤ a → w (v015178 M τ i (τ a)) ≤ w (lead M τ i.succ) :=
      fun i a hia => by
    have low : ∀ b < i, ((Equiv.swap i a).trans τ) b = τ b := fun b hb => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le hia).ne]
    refine not_lt.1 fun hlt => (hτ ((Equiv.swap i a).trans τ)).not_gt ⟨i, fun j hj => congrArg w
      (congr _ _ _ fun b hb => (low b (lt_of_le_of_lt (Nat.le_of_lt_succ hb) hj)).symm),
      hlt.trans_eq (congrArg w ?_)⟩
    refine congr _ _ _ fun b hb => ?_
    rcases (show b ≤ i from Nat.le_of_lt_succ hb).eq_or_lt with rfl | hb
    · rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_left]
    · rw [Function.update_of_ne hb.ne, low b hb]
  have step : ∀ i : Fin n, lead M τ i.castSucc ≠ 0 → lead M τ i.succ ≠ 0 ∧ ∀ l, w (v015178 M τ i l) ≤
      w (lead M τ i.succ) := by
    intro i h
    obtain ⟨c, h₁, h₂, h₃⟩ := w420624 M τ i h
    have le : ∀ l, w (v015178 M τ i l) ≤ w (lead M τ i.succ) := fun l => by
      obtain ⟨a, rfl⟩ := τ.surjective l
      rcases lt_or_ge a i with ha | ha
      · rw [w414413 M τ i h₁ h₂ h₃, h₃ a ha, mul_zero, map_zero]
        exact w.nonneg _
      · exact w053006 i a ha
    refine ⟨fun e => one_ne_zero (h₁.symm.trans
        (congrFun (eq_zero_of_mulVec_eq_zero h₀ (v := c) (funext fun a => ?_)) i)), le⟩
    have := le (τ₀ a)
    rw [e, map_zero, w414413 M τ i h₁ h₂ h₃] at this
    exact (mul_eq_zero.1 (w.eq_zero.1 (le_antisymm this (w.nonneg _)))).resolve_left h
  have ne : ∀ i, lead M τ i ≠ 0 := Fin.induction (det_fin_zero.trans_ne one_ne_zero) fun i h =>
      (step i h).1
  refine ⟨τ, ne, fun i => ⟨(step i (ne _)).2, fun B hB => ?_⟩⟩
  have red : ∀ j : ℕ, j ≤ i → ∃ c : Fin n → L, c i = 1 ∧ (∀ k, i < k → c k = 0) ∧
      (∀ a : Fin n, (a : ℕ) < j → ∑ k, M (τ a) k * c k = 0) ∧ ∀ l, w (∑ k, M l k * c k) ≤
        2 ^ j * B ∧ (IsNonarchimedean w → w (∑ k, M l k * c k) ≤ B) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨Pi.single i 1, by simp, fun k hk => by simp [hk.ne'], fun _ h =>
          absurd h (Nat.not_lt_zero _),
        fun l => by simp [Pi.single_apply, hB l]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, h₁, h₂, h₃, h₄⟩ := ih (by omega)
      let j' : Fin n := ⟨j, by omega⟩
      obtain ⟨d, d₁, d₂, d₃⟩ := w420624 M τ j' (ne _)
      have hd := w414413 M τ j' d₁ d₂ d₃
      have e : ∀ l, ∑ k, M l k * (c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k) = ∑ k, M l k * c k +
              -((∑ k, M (τ j') k * c k) * (v015178 M τ j' l / lead M τ j'.succ)) := fun l => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (M l _), ← Finset.mul_sum, hd]
        ring
      have b : ∀ l, w (-((∑ k, M (τ j') k * c k) * (v015178 M τ j' l / lead M τ j'.succ))) ≤
          w (∑ k, M (τ j') k * c k) :=
        fun l => by
          rw [w.map_neg, map_mul, map_div₀]
          exact mul_le_of_le_one_right (w.nonneg _)
              (div_le_one_of_le₀ ((step j' (ne _)).2 l) (w.nonneg _))
      refine ⟨fun k => c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k,
        by simp only [h₁, d₂ i hj, mul_zero, sub_zero],
        fun k hk => by simp only [h₂ k hk, d₂ k (lt_trans hj hk), mul_zero, sub_zero], fun a ha =>
                         ?_, fun l => ?_⟩
      · rw [e]
        rcases (show a ≤ j' from Nat.le_of_lt_succ ha).eq_or_lt with rfl | ha
        · rw [w841397, div_self (ne _), mul_one, add_neg_cancel]
        · rw [h₃ a ha, hd, d₃ a ha, mul_zero, zero_div, mul_zero, neg_zero, add_zero]
      · rw [e, pow_succ]
        exact ⟨(w.add_le _ _).trans (by linarith [(h₄ l).1, (h₄ (τ j')).1, b l]),
          fun hw => (hw _ _).trans (max_le ((h₄ l).2 hw) ((b l).trans ((h₄ _).2 hw)))⟩
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := red i le_rfl
  rw [← w841397, w414413 M τ i h₁ h₂ h₃, map_mul, mul_comm]
  exact ⟨mul_le_mul_of_nonneg_right ((h₄ _).1.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two i.2.le) ((w.nonneg _).trans
        (hB (τ i))))) (w.nonneg _), fun hw => mul_le_mul_of_nonneg_right ((h₄ _).2 hw) (w.nonneg _)⟩

open MvPolynomial in
theorem w463889 : w247201 := by
  classical
  rintro s e m J t w513829 ⟨H, H0, hd, hc, w891873⟩
  have w858269 : 0 ≤ J / ((m * (e + 1) ^ s : ℕ) + 1) := by positivity
  obtain ⟨N, x, w314287, hx, -, hl, -⟩ := w564828.w317629 H.support (fun a => H.coeff a) _
    (fun a => by simpa [w351061.ht] using hc a) w858269
  let P : MvPolynomial (Fin s) ℤ := ∑ a : H.support, monomial a.1 (x a)
  have hP : P.map (Int.castRingHom ℚ) = C (N : ℚ) * H := by
    conv_rhs => rw [H.as_sum, Finset.mul_sum, ← Finset.sum_coe_sort]
    simp only [P, map_sum, map_monomial, C_mul_monomial, eq_intCast, hx]
  have w018519 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 w314287.ne'
  have co : ∀ a, (P.coeff a : ℚ) = N * H.coeff a := fun a => by
    rw [← coeff_C_mul, ← hP, coeff_map, eq_intCast]
  have supp : P.support = H.support := by
    ext a
    rw [mem_support_iff, mem_support_iff, ← Int.cast_ne_zero (α := ℚ), co, mul_ne_zero_iff_left w018519]
  have w237790 : P.totalDegree ≤ e := by rwa [totalDegree, supp]
  refine ⟨P, fun h => H0 (support_eq_empty.1 (by rw [← supp, h, support_zero])),
      ⟨w237790, fun a => ?_⟩, ?_⟩
  · by_cases ha : a ∈ H.support
    · have card : (Fintype.card H.support : ℝ) ≤ ((e + 1) ^ s : ℕ) := by
        rw [Fintype.card_coe, ← supp]
        exact Nat.cast_le.2 (w759676.w095991.w797177 w237790)
      rw [show P.coeff a = x ⟨a, ha⟩ from Int.cast_injective ((co a).trans (hx ⟨a, ha⟩).symm)]
      refine (mul_le_mul_of_nonneg_left ((hl _).trans (mul_le_mul_of_nonneg_right card w858269))
          m.cast_nonneg).trans ?_
      rw [← mul_assoc, ← Nat.cast_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · rw [notMem_support_iff.1 (supp ▸ ha)]
      simpa [w439130.v023688] using w513829
  · rw [aeval_def, eval₂_eq_eval_map, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, hP, map_mul,
        w891873, mul_zero]

end w403962.w820376.w552837

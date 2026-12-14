module

public import P.M65761
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L)

private theorem w097888 (j : ℕ) : 0 ≤ E.w368455 j := by
  unfold w368455
  have := E.g.w751549
  positivity

private theorem w691721 (j : ℕ) : E.g.β ≤ E.w368455 j := by
  unfold w368455
  have hb := E.g.w751549
  have hη := E.g.w890138
  have h1 : 1 ≤ Real.exp (j * E.N₁ * E.g.η) := Real.one_le_exp (by positivity)
  nlinarith

private theorem w725787 {i j : ℕ} (h : i ≤ j) : E.w368455 i ≤ E.w368455 j := by
  unfold w368455
  have hb := E.g.w751549
  have hη := E.g.w890138
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

private theorem w185924 : (5 : ℝ) ≤ E.P := by
  have := E.w982104
  exact_mod_cast this

private theorem w210596 (j : ℕ) : E.w368455 (j + E.m₁) = E.P * E.w368455 j := by
  unfold w368455
  have hP : (0 : ℝ) < E.P := by linarith [w185924 E]
  push_cast
  rw [show ((j : ℝ) + E.m₁) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + E.N₁ * E.m₁ * E.g.η by ring, Real.exp_add,
    E.w484530, Real.exp_log hP]
  ring

private theorem w530581 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) :
    V.2 < E.w646443 ∧ E.w646443 - 1 - V.2 < E.m₁ := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
  have hx2 : x.2 < E.w646443 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
  have hm : 0 < E.m₁ := E.w132638
  have h1 := Nat.div_add_mod (E.w646443 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.w646443 - 1 - x.2) hm
  simp only [w889942]
  rw [mul_comm] at h1
  generalize (E.w646443 - 1 - x.2) / E.m₁ * E.m₁ = M at h1 ⊢
  omega

private theorem w254551 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.w059872 V) : k * E.m₁ ≤ V.2 := by
  unfold w059872 at hk
  exact (Nat.le_div_iff_mul_le E.w132638).1 (by omega)

private theorem w416714 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) {k : ℕ}
    (hk : k < E.w059872 V) : E.w134352 (E.w811641 V k).2 = k := by
  obtain ⟨hV2, hVr⟩ := w530581 E hV
  have w815056 := w254551 E hk
  have hm : 0 < E.m₁ := E.w132638
  simp only [w134352, w811641]
  have e : E.w646443 - 1 - (V.2 - k * E.m₁) = (E.w646443 - 1 - V.2) + k * E.m₁ := by
    generalize k * E.m₁ = M at w815056 ⊢
    omega
  rw [e, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hVr, zero_add]

private theorem w538544 (f : ℕ → ℕ) {h j : ℕ} (hj : j < v349236.v601317.w686796 f h) :
    ∃ i < h, v349236.v601317.w686796 f i ≤ j ∧ j < v349236.v601317.w686796 f (i + 1) := by
  induction h with
  | zero => simp [v349236.v601317.w686796] at hj
  | succ h ih =>
    by_cases hlt : j < v349236.v601317.w686796 f h
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨h, by omega, by omega, hj⟩

private theorem w878134 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) :
    E.w368455 (E.w811641 V k).2 / E.P ≤ E.w242356 f V k ∧
      E.w242356 f V k ≤ E.w368455 (E.w811641 V k).2 := by
  have hP : (1 : ℝ) ≤ E.P := by linarith [w185924 E]
  have h0 := w097888 E (E.w811641 V k).2
  have hd : E.w368455 (E.w811641 V k).2 / E.P ≤ E.w368455 (E.w811641 V k).2 := div_le_self h0 hP
  unfold w242356
  split_ifs
  · exact ⟨le_rfl, hd⟩
  · exact ⟨hd, le_rfl⟩

theorem w311133 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) {k : ℕ} (hk : k < E.w059872 V) :
    E.w889942 (E.w811641 V k) = V ∧ (E.w811641 V k).2 < E.w646443 := by
  obtain ⟨hV2, -⟩ := w530581 E hV
  have w815056 := w254551 E hk
  have hn := w416714 E hV hk
  refine ⟨?_, ?_⟩
  · change (E.w196953⁻¹ ^ E.w134352 (E.w811641 V k).2 * (E.w811641 V k).1,
      (E.w811641 V k).2 + E.w134352 (E.w811641 V k).2 * E.m₁) = V
    rw [hn]
    simp only [w811641]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, inv_mul_cancel_left]
    · exact Nat.sub_add_cancel w815056
  · simp only [w811641]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hV2

theorem w269284 (x : (L ≃ₐ[ℚ] L) × ℕ) (hx : x.2 < E.w646443) :
    E.w811641 (E.w889942 x) (E.w134352 x.2) = x ∧ E.w134352 x.2 < E.w059872 (E.w889942 x) := by
  have hm : 0 < E.m₁ := E.w132638
  refine ⟨?_, ?_⟩
  · simp only [w811641, w889942, w134352]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, mul_inv_cancel_left]
    · exact Nat.add_sub_cancel _ _
  · simp only [w059872, w889942, w134352]
    rw [Nat.add_mul_div_right _ _ hm]
    generalize x.2 / E.m₁ = A
    generalize (E.w646443 - 1 - x.2) / E.m₁ = B
    omega

theorem w210455 (f : w263970 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) :
    v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V) = E.w454603 f V := by
  unfold v349236.v601317.w686796 w454603
  refine Finset.sum_nbij' (E.w811641 V) (fun x => E.w134352 x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < E.w059872 V := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := w311133 E hV hk'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨h2, h1⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (w269284 E x hx.1).2
    rw [hx.2] at h
    exact Finset.mem_range.2 h
  · intro k hk
    exact w416714 E hV (Finset.mem_range.1 hk)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (w269284 E x hx.1).1
    rw [hx.2] at h
    exact h
  · intro k hk
    simp only [w582732, if_pos (Finset.mem_range.1 hk)]

theorem w842665 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : 0 ≤ E.w242356 f V k := by
  exact le_trans (div_nonneg (w097888 E _) (Nat.cast_nonneg _)) (w878134 E f V k).1

theorem w958156 (f : w263970 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) {k k' : ℕ} (w058584 : k ≤ k')
    (hk' : k' < E.w059872 V) : E.w242356 f V k' ≤ E.w242356 f V k := by
  have hP : (0 : ℝ) < E.P := by linarith [w185924 E]
  have hkm' := w254551 E hk'
  have hkk' : k * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ w058584
  have hle : E.w368455 (E.w811641 V k').2 ≤ E.w368455 (E.w811641 V k).2 :=
    w725787 E (Nat.sub_le_sub_left hkk' _)
  unfold w242356
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hle hP.le
  · exact absurd (fun k'' hk'' => h1 k'' (lt_of_lt_of_le hk'' w058584)) h2
  · have hlt : k < k' := by
      rcases lt_or_eq_of_le w058584 with h | h
      · exact h
      · subst h
        exact absurd h2 h1
    have w578897 : (k + 1) * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at w578897
    simp only [w811641]
    have e1 : V.2 - k * E.m₁ = (V.2 - k * E.m₁ - E.m₁) + E.m₁ := by
      generalize k * E.m₁ = M at w578897 hkk' ⊢
      generalize k' * E.m₁ = M' at w578897 hkk' hkm' ⊢
      omega
    have e2 : V.2 - k' * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
      generalize k * E.m₁ = M at w578897 hkk' ⊢
      generalize k' * E.m₁ = M' at w578897 hkk' hkm' ⊢
      omega
    rw [e1, w210596, le_div_iff₀ hP]
    have := w725787 E e2
    nlinarith
  · exact hle

theorem w715730 (f : w263970 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) {j : ℕ}
    (hj : E.w454603 f V ≤ j) : E.w784329 f V j = 0 := by
  unfold w784329
  apply v349236.v601317.w381923
  rw [w210455 E f hV]
  exact hj

theorem w528282 (f : w263970 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) :
    Antitone (E.w784329 f V) ∧ ∀ j, 0 ≤ E.w784329 f V j := by
  have hμ : ∀ i < E.w059872 V, 0 ≤ E.w242356 f V i := fun i _ => w842665 E f V i
  exact ⟨v349236.v601317.w662067 hμ, fun j => v349236.v601317.w218546 hμ j⟩

theorem w479674 (f : w263970 L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.w646443) (w790002 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) (j : ℕ) :
    (E.w784329 f V j - E.w784329 f V (j + 1) = 0 ∨
        E.g.β / E.sc.T ≤ E.w784329 f V j - E.w784329 f V (j + 1)) ∧
      E.w784329 f V j - E.w784329 f V (j + 1) ≤ E.w368455 (E.w646443 - E.m₁) := by
  have w460004 := w185924 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.w751549
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have w970169 := w097888 E (E.w646443 - E.m₁)
  unfold w784329
  by_cases hj : v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V) ≤ j
  · rw [v349236.v601317.w381923 hj, v349236.v601317.w381923 (le_trans hj (Nat.le_succ j))]
    exact ⟨Or.inl (by ring), by linarith⟩
  · push_neg at hj
    obtain ⟨i, hi, h1, h2⟩ := w538544 (E.w582732 f V) hj
    rw [v349236.v601317.w409773 hi h1 h2]
    have hdi : E.w582732 f V i ≠ 0 := by
      rw [v349236.v601317.w235258] at h2
      omega
    have hfi : f (E.w811641 V i).1 (E.w811641 V i).2 ≠ 0 := by
      simpa only [w582732, if_pos hi] using hdi
    have hbelow := hf _ _ hfi
    obtain ⟨hs1, w344415⟩ := w878134 E f V i
    refine ⟨Or.inr ?_, ?_⟩
    · have hbl := w691721 E (E.w811641 V i).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.w368455 (E.w811641 V i).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    · exact w344415.trans (w725787 E (by omega))

theorem w097801 {ι : Type} [Fintype ι] {f : ι → w263970 L} {n m F : ℕ} {Λ : ℝ}
    (h : E.w745515 f n m F Λ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) (j : ℕ) :
    E.w784329 (w755153 f) V j ≤ F * Λ / E.P := by
  have w460004 := w185924 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hΛ := h.w715459
  have w974735 : ∀ k < E.w059872 V, E.w582732 (w755153 f) V k ≠ 0 →
      E.w368455 ((E.w811641 V k).2 + 1) ≤ Λ := by
    intro k hk hdk
    have hsum : ∑ a, f a (E.w811641 V k).1 (E.w811641 V k).2 ≠ 0 := by
      simpa only [w582732, if_pos hk, w755153] using hdk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact h.w418468 a _ _ ha
  have w347990 : ∀ i < E.w059872 V, E.w582732 (w755153 f) V i ≠ 0 → E.w242356 (w755153 f) V i ≤ Λ / E.P := by
    intro i hi hdi
    unfold w242356
    split_ifs with w623877
    · exact div_le_div_of_nonneg_right ((w725787 E (Nat.le_succ _)).trans (w974735 i hi hdi)) hP.le
    · push_neg at w623877
      obtain ⟨k, hk, hdk⟩ := w623877
      have w815056 := w254551 E hi
      have w578897 : (k + 1) * E.m₁ ≤ i * E.m₁ := Nat.mul_le_mul_right _ hk
      rw [add_mul, one_mul] at w578897
      have hk' := w974735 k (lt_trans hk hi) hdk
      simp only [w811641] at hk' ⊢
      have e1 : E.w368455 (V.2 - k * E.m₁) = E.P * E.w368455 (V.2 - k * E.m₁ - E.m₁) := by
        rw [← w210596]
        congr 1
        generalize k * E.m₁ = M at w578897 ⊢
        generalize i * E.m₁ = M' at w578897 w815056 ⊢
        omega
      have e2 : V.2 - i * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
        generalize k * E.m₁ = M at w578897 ⊢
        generalize i * E.m₁ = M' at w578897 w815056 ⊢
        omega
      have h3 := w725787 E e2
      have h4 := w725787 E (Nat.le_succ (V.2 - k * E.m₁))
      rw [le_div_iff₀ hP]
      nlinarith
  calc E.w784329 (w755153 f) V j ≤ E.w784329 (w755153 f) V 0 :=
        (w528282 E (w755153 f) hV).1 (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range (E.w059872 V), (E.w582732 (w755153 f) V i : ℝ) * E.w242356 (w755153 f) V i := by
        unfold w784329
        exact v349236.v601317.w947725
    _ ≤ ∑ i ∈ Finset.range (E.w059872 V), (E.w582732 (w755153 f) V i : ℝ) * (Λ / E.P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hd : E.w582732 (w755153 f) V i = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (w347990 i (Finset.mem_range.1 hi) hd) (Nat.cast_nonneg _)
    _ = (E.w454603 (w755153 f) V : ℝ) * (Λ / E.P) := by
        rw [← Finset.sum_mul, ← w210455 E (w755153 f) hV]
        unfold v349236.v601317.w686796
        push_cast
        rfl
    _ ≤ F * (Λ / E.P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.w233219 V) (div_nonneg hΛ hP.le)
    _ = F * Λ / E.P := by ring

theorem w028224 (f : w263970 L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.w646443) (w790002 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) {k : ℕ} (hk : k < E.w059872 V) (w715245 : E.w582732 f V k ≠ 0) :
    (∀ j, E.w726304 f V k j ≤ E.w784329 f V j) ∧ (∀ j, E.w454603 f V ≤ j → E.w726304 f V k j = 0) ∧
      ∀ j, E.w726304 f V k j - E.w726304 f V k (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ E.w726304 f V k j - E.w726304 f V k (j + 1) ∧
          E.w726304 f V k j - E.w726304 f V k (j + 1) ≤ E.w368455 (E.w811641 V k).2) := by
  have w460004 := w185924 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.w751549
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hμ : ∀ i < E.w059872 V, 0 ≤ E.w242356 f V i := fun i _ => w842665 E f V i
  have hanti : ∀ i k, i ≤ k → k < E.w059872 V → E.w242356 f V k ≤ E.w242356 f V i :=
    fun i k hik hk => w958156 E f hV hik hk
  have hle : ∀ j, E.w726304 f V k j ≤ E.w784329 f V j := fun j =>
    (v349236.v601317.w940962 (hμ k hk) j).trans (v349236.v601317.w529233 hμ hanti hk j)
  refine ⟨hle, fun j hj => ?_, fun j => ?_⟩
  · have h1 := hle j
    rw [w715730 E f hV hj] at h1
    have h0 : 0 ≤ E.w726304 f V k j := le_max_left _ _
    linarith
  · have ht : 0 < E.g.β / E.sc.T := div_pos hb hT
    obtain ⟨hs1, w344415⟩ := w878134 E f V k
    have htμ : E.g.β / E.sc.T ≤ E.w242356 f V k := by
      have hbl := w691721 E (E.w811641 V k).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.w368455 (E.w811641 V k).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    rcases v349236.v601317.w485513 hμ ht hk htμ j with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2.trans w344415⟩

end w920300.w541013

end

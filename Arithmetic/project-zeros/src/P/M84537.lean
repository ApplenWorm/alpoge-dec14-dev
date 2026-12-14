module
public import P.M34069
public import P.M71440
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

theorem w309892 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : w211475 η m g) :
    ∀ α k, g α k ≠ 0 → 0 ≤ k ∧ k < w355499 η := by
  intro α k hk
  obtain ⟨h1, h2⟩ := hg.2 α k hk
  have w652902 : (1.33 : ℝ) = 133 / 100 := by norm_num
  have w699129 : (1.47 : ℝ) = 147 / 100 := by norm_num
  have w643135 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [w652902] at h1
  rw [w699129] at h2
  have w532320 : 0 < (k : ℝ) * η := by
    by_contra h
    push_neg at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_zero] at this
    linarith
  have w306636 : (0 : ℝ) < k := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨by exact_mod_cast w306636.le, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 1.8 := by
    have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (((k : ℝ) + 1) * η) < 1.8 by rw [w643135]; linarith)
    rwa [Real.log_exp] at this
  unfold w355499
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem w717778 {η : ℝ} {r m : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < w355499 η) (l : ℕ) : (w476590 r g l).v364617 m 0 (w355499 η) := by
  have key : ∀ n : ℕ, n ≤ 10 * r → (n : ℝ≥0) / (10 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [w476590]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [w476590]
    split_ifs
    · exact key _ (by omega)
    · exact zero_le_one
  · intro j k hj
    simp only [w476590]
    rw [if_neg (by have := hg k; omega)]
  · intro j k w713276
    simp only [w476590] at w713276
    split_ifs at w713276 with h
    · exact hs k (by omega)
    · exact absurd rfl w713276

theorem w647256 {η : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (w684653 r η k₀ i).v364617 r k₀ ⌈Real.log 2 / η⌉ := by
  have key : ∀ n : ℕ, n ≤ 5 * r → (n : ℝ≥0) / (5 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  have hC : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [w684653]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [w684653]
    split_ifs <;> first
      | exact le_refl _
      | exact zero_le_one
      | exact _root_.zero_le
      | exact key _ (by omega)
  · intro j k hj
    simp only [w684653]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [show r - (i + j) = 0 by omega]; simp)
  · intro j k w713276
    simp only [w684653] at w713276
    split_ifs at w713276 <;> first
      | exact absurd rfl w713276
      | exact ⟨by omega, by omega⟩

theorem w947348 {cp η : ℝ} {m r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hP : w876736 cp m η f)
    (hf : ∀ ℓ k, f ℓ k ≤ m) : w211475 η m (fun α : w761229 m r Λ => w285698 f α) := by
  refine ⟨fun α k => ?_, fun α k w713276 => ?_⟩
  · simp only [w285698]
    have := hf α.1.1 k
    have := α.1.2.isLt
    omega
  · simp only [w285698] at w713276
    have w029106 : f α.1.1 k ≠ 0 := by
      have := α.1.2.isLt
      omega
    exact hP.2 _ _ w029106

theorem w594557 {cp η β : ℝ} {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hcp : 0 < cp) (hη : 0 < η)
    (w387727 : η ≤ 1 / 10000) (hβ : 0 < β) (w195375 : β ≤ 1 / 500) (hP : w876736 cp m η f) :
    ∀ (α : w761229 m ⌊cp * m / 2⌋₊ Λ) (k : ℤ), w314079 η β k → ⌊cp * m / 2⌋₊ ≤ w285698 f α k := by
  intro α k hk
  obtain ⟨hlo, hhi⟩ := hk
  have w428469 : (1.4 : ℝ) = 7 / 5 := by norm_num
  have e1 : Real.exp (((k : ℝ) + 1) * η) = Real.exp ((k : ℝ) * η) * Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((k : ℝ) * η) = Real.exp (((k : ℝ) + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have w974735 : Real.exp η ≤ 1 + 2 * η := by
    have h1 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp η * (1 - η) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le).trans h1.le
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 - η)
    nlinarith
  have hL : 1.4 * (1 - 1 / 400) ≤ Real.exp ((k : ℝ) * η) := by
    have ha : 7 / 5 * (1 - 1 / 500) ≤ Real.exp (((k : ℝ) + 1) * η) := by nlinarith
    have hb : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-η) := by linarith
    have w728137 := mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
    rw [e2, w428469]
    linarith
  have hU : Real.exp (((k : ℝ) + 1) * η) ≤ 1.4 * (1 + 1 / 400) := by
    have hb : Real.exp ((k : ℝ) * η) ≤ 7 / 5 * (1 + 1 / 500) := by nlinarith
    have hc : Real.exp η ≤ 1 + 2 / 10000 := by linarith
    have w728137 := mul_le_mul hb hc (Real.exp_pos _).le (by norm_num)
    rw [e1, w428469]
    linarith
  have hf := hP.1 α.1.1 k hL hU
  have hr : (⌊cp * m / 2⌋₊ : ℝ) ≤ cp * m / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hcp.le (Nat.cast_nonneg _)) (by norm_num))
  have w492960 : 2 * ⌊cp * m / 2⌋₊ ≤ f α.1.1 k := by
    have : ((2 * ⌊cp * m / 2⌋₊ : ℕ) : ℝ) ≤ (f α.1.1 k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have w028350 := α.2
  simp only [w285698]
  omega

end w920300.v599355.w148757

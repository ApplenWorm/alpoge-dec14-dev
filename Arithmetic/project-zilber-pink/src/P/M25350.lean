module
public import P.M19182
public import P.M60849
public import P.M38826
public import P.M74114
public import P.M41307
public import P.M36656

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086.w993584
open w883580

variable {g : w566519}

def w484201 (g : w566519) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

def w014325 (A B : v088177 g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ w484201 g i ∧ w484201 g (i + 1) ≤ hi)

def w218061 (g : w566519) (f : ℕ → ℕ) : v088177 g where
  φ := fun _ => 1
  f := f
  w438614 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def w740515 (g : w566519) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

def w439960 (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

def w201748 (g : w566519) (n iA w563421 j : ℕ) : v088177 g :=
  if j ≤ n then g.w368565 iA w563421 else w218061 g fun _ => 0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w078492 (g : w566519) (σ : L ≃ₐ[ℚ] L) (n iA w563421 iL : ℕ) (S : v088177 g) (j : ℕ) : (L ≃ₐ[ℚ] L) → v088177 g :=
  w148808 σ (w201748 g n iA w563421 j) (w218061 g (w439960 n iL S.f j))

namespace w225066

theorem w483709 {A B : v088177 g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [v088177.mk.injEq]
  exact ⟨hφ, hf⟩

theorem w136579 (g : w566519) {i k : ℕ} (h : i ≤ k) : w484201 g i ≤ w484201 g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.w890138.le)) g.w751549.le

theorem w747474 (g : w566519) (i : ℕ) : g.β ≤ w484201 g i :=
  le_mul_of_one_le_right g.w751549.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le))

theorem w166918 (g : w566519) (n iA w563421 j i : ℕ) :
    (w201748 g n iA w563421 j).f i = if j ≤ n then (if iA ≤ i ∧ i < w563421 then 1 else 0) else 0 := by
  unfold w201748
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj]; rfl

open Classical in
theorem w636018 (g : w566519) (σ : L ≃ₐ[ℚ] L) (n iA w563421 iL : ℕ) (S : v088177 g) (j : ℕ) (τ' : L ≃ₐ[ℚ] L)
    (i : ℕ) : (w078492 g σ n iA w563421 iL S j τ').f i =
      (if τ' = 1 then (w201748 g n iA w563421 j).f i else 0) + (if τ' = σ then w439960 n iL S.f j i else 0) :=
  rfl

theorem w331906 {g : w566519} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA w563421 iL : ℕ} {S : v088177 g} {j i : ℕ} :
    (w078492 g σ n iA w563421 iL S j σ).f i = w439960 n iL S.f j i := by
  rw [w636018, if_neg hσ, if_pos (rfl : σ = σ), zero_add]

theorem w145604 {g : w566519} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA w563421 iL : ℕ} {S : v088177 g} {j i : ℕ} :
    (w078492 g σ n iA w563421 iL S j 1).f i = (w201748 g n iA w563421 j).f i := by
  rw [w636018, if_pos (rfl : (1 : L ≃ₐ[ℚ] L) = 1), if_neg (Ne.symm hσ), add_zero]

theorem w126241 {g : w566519} {σ τ' : L ≃ₐ[ℚ] L} (h1 : τ' ≠ 1) (h2 : τ' ≠ σ) {n iA w563421 iL : ℕ}
    {S : v088177 g} {j i : ℕ} : (w078492 g σ n iA w563421 iL S j τ').f i = 0 := by
  rw [w636018, if_neg h1, if_neg h2, add_zero]

end w225066

theorem w820735 (g : w566519) (σ : L ≃ₐ[ℚ] L) (n iA w563421 iL : ℕ) (S : v088177 g) :
    w078492 g σ n iA w563421 iL S 0 = w148808 σ (g.w368565 iA w563421) S := by
  funext τ'
  have h1 : w201748 g n iA w563421 0 = g.w368565 iA w563421 := if_pos (Nat.zero_le n)
  have hd : ∀ i, w439960 n iL S.f 0 i = S.f i := fun i => by
    unfold w439960
    rw [if_pos (Nat.zero_le n)]
    split_ifs <;> rfl
  refine w225066.w483709 rfl (funext fun i => ?_)
  rw [w225066.w636018, h1, hd]
  rfl

theorem w637195 (g : w566519) (σ : L ≃ₐ[ℚ] L) (n iA w563421 iL : ℕ) (S : v088177 g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (w078492 g σ n iA w563421 iL S (2 * n + 1) τ').f i = 0 := by
  have hn : ¬ 2 * n + 1 ≤ n := by omega
  have hd : w439960 n iL S.f (2 * n + 1) i = 0 := by
    have := hS i
    unfold w439960
    rw [if_neg hn]
    split_ifs <;> omega
  rw [w225066.w636018, w225066.w166918, if_neg hn, hd]
  simp

theorem w049669 (g : w566519) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA w563421 iL : ℕ) (S : v088177 g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → w078492 g σ n iA w563421 iL S (j + 1) τ' = w078492 g σ n iA w563421 iL S j τ') ∧
      w014325 (w078492 g σ n iA w563421 iL S j σ) (w078492 g σ n iA w563421 iL S (j + 1) σ) g.β (w484201 g iL) := by
  have hj1 : j ≤ n := hj.le
  have hj2 : j + 1 ≤ n := hj
  refine ⟨fun τ' hτ' => w225066.w483709 rfl (funext fun i => ?_), ?_⟩
  · rw [w225066.w636018, w225066.w636018, if_neg hτ', if_neg hτ', w225066.w166918,
      w225066.w166918, if_pos hj1, if_pos hj2]
  · intro i
    rw [w225066.w331906 hσ, w225066.w331906 hσ]
    unfold w439960
    rw [if_pos hj1, if_pos hj2]
    refine ⟨rfl, ?_, ?_, fun w713276 => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · exact ⟨w225066.w747474 g i, w225066.w136579 g hi⟩
      · rw [if_neg hi, if_neg hi] at w713276
        exact absurd rfl w713276

theorem w084784 (g : w566519) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA w563421 iL : ℕ) (S : v088177 g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → w078492 g σ n iA w563421 iL S (n + 1) τ' = w078492 g σ n iA w563421 iL S n τ') ∧
      w014325 (w078492 g σ n iA w563421 iL S n 1) (w078492 g σ n iA w563421 iL S (n + 1) 1) (w484201 g iA) (w484201 g w563421) := by
  have hn1 : ¬ n + 1 ≤ n := by omega
  refine ⟨fun τ' hτ' => w225066.w483709 rfl (funext fun i => ?_), ?_⟩
  · by_cases h2 : τ' = σ
    · rw [h2, w225066.w331906 hσ, w225066.w331906 hσ]
      have := hS i
      unfold w439960
      rw [if_pos (le_refl n), if_neg hn1]
      split_ifs <;> omega
    · rw [w225066.w126241 hτ' h2, w225066.w126241 hτ' h2]
  · intro i
    rw [w225066.w145604 hσ, w225066.w145604 hσ, w225066.w166918,
      w225066.w166918, if_pos (le_refl n), if_neg hn1]
    refine ⟨rfl, Nat.zero_le _, ?_, fun w713276 => ?_⟩
    · split_ifs <;> omega
    · by_cases hi : iA ≤ i ∧ i < w563421
      · exact ⟨w225066.w136579 g hi.1, w225066.w136579 g hi.2⟩
      · rw [if_neg hi] at w713276
        exact absurd rfl w713276

theorem w380878 (g : w566519) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA w563421 iL : ℕ) (S : v088177 g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → w078492 g σ n iA w563421 iL S (n + 2 + r) τ' = w078492 g σ n iA w563421 iL S (n + 1 + r) τ') ∧
      w014325 (w078492 g σ n iA w563421 iL S (n + 1 + r) σ) (w078492 g σ n iA w563421 iL S (n + 2 + r) σ)
        (w484201 g iL) (w484201 g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ' hτ' => w225066.w483709 rfl (funext fun i => ?_), ?_⟩
  · by_cases h3 : τ' = 1
    · rw [h3, w225066.w145604 hσ, w225066.w145604 hσ, w225066.w166918,
        w225066.w166918, if_neg h1, if_neg h2]
    · rw [w225066.w126241 h3 hτ', w225066.w126241 h3 hτ']
  · intro i
    rw [w225066.w331906 hσ, w225066.w331906 hσ]
    unfold w439960
    rw [if_neg h1, if_neg h2]
    refine ⟨rfl, ?_, ?_, fun w713276 => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · rw [if_pos hi, if_pos hi] at w713276
        exact absurd rfl w713276
      · rw [if_neg hi, if_neg hi] at w713276
        have w050955 : i < iA := by
          by_contra hc
          have := hS0 i (by omega)
          omega
        exact ⟨w225066.w136579 g (by omega), w225066.w136579 g w050955⟩

theorem w305737 (g : w566519) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA w563421 iL : ℕ) (S : v088177 g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (w078492 g σ n iA w563421 iL S j σ).f i ≤ n ∧ (w078492 g σ n iA w563421 iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (w078492 g σ n iA w563421 iL S j τ').f i = 0 := by
  rw [w225066.w331906 hσ, w225066.w145604 hσ, w225066.w166918]
  refine ⟨?_, ?_, fun τ' h1 h2 => w225066.w126241 h1 h2⟩
  · have := hS i
    unfold w439960
    split_ifs <;> omega
  · split_ifs <;> omega

theorem w700633 (g : w566519) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * w484201 g iA / P ≤ w484201 g (w740515 g iA P) ∧
      (0 < w740515 g iA P → w484201 g (w740515 g iA P) ≤ 5 * w484201 g iA / P) := by
  have hβ := g.w751549
  have hη := g.w890138
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have w368823 : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have w307765 : (0 : ℝ) < (P : ℝ) / 4 := by positivity
  have w463900 : 0 ≤ Real.log ((P : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hy0 : 0 ≤ Real.log ((P : ℝ) / 4) / g.η := div_nonneg w463900 hη.le
  unfold w740515 w484201
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊ with hk
  have w578897 : (k : ℝ) * g.η ≤ Real.log ((P : ℝ) / 4) := (le_div_iff₀ hη).mp (Nat.floor_le hy0)
  have w053627 : Real.log ((P : ℝ) / 4) < ((k : ℝ) + 1) * g.η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hX1 : Real.exp ((k : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
    (Real.exp_le_exp.mpr w578897).trans (Real.exp_log w307765).le
  have hX2 : (P : ℝ) / 4 < Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by
    calc (P : ℝ) / 4 = Real.exp (Real.log ((P : ℝ) / 4)) := (Real.exp_log w307765).symm
      _ < Real.exp (((k : ℝ) + 1) * g.η) := Real.exp_lt_exp.mpr w053627
      _ = Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp g.η ≤ 5 / 4 := (w691037 g).trans (by norm_num)
  have w437185 := Real.exp_pos ((k : ℝ) * g.η)
  have hE := Real.exp_pos ((iA : ℝ) * g.η)
  have w550553 : 0 ≤ g.β * Real.exp ((iA : ℝ) * g.η) := (mul_pos hβ hE).le
  by_cases hki : k ≤ iA
  · have hc : ((iA - k : ℕ) : ℝ) = (iA : ℝ) - k := Nat.cast_sub hki
    have hsplit : Real.exp (((iA - k : ℕ) : ℝ) * g.η) =
        Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    have w081952 : 4 / (P : ℝ) ≤ Real.exp (-((k : ℝ) * g.η)) := by
      rw [Real.exp_neg, div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ w437185]
      linarith
    have hZ2 : Real.exp (-((k : ℝ) * g.η)) ≤ 5 / (P : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ hP0, inv_mul_eq_div, div_le_iff₀ w437185]
      linarith [mul_le_mul_of_nonneg_left he w437185.le]
    rw [hsplit]
    refine ⟨?_, fun _ => ?_⟩
    · calc 4 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P = (g.β * Real.exp ((iA : ℝ) * g.η)) * (4 / P) := by
            ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) :=
            mul_le_mul_of_nonneg_left w081952 w550553
        _ = g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η))) := by ring
    · calc g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)))
            = (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) := by ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * (5 / P) := mul_le_mul_of_nonneg_left hZ2 w550553
        _ = 5 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P := by ring
  · have h0 : iA - k = 0 := by omega
    rw [h0]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    have w400209 : Real.exp ((iA : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iA ≤ k)) hη.le)).trans hX1
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, div_le_iff₀ hP0]
    linarith [mul_le_mul_of_nonneg_left w400209 hβ.le]

def w054848 (g : w566519) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

def w564402 (g : w566519) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.w771401 (iA + 1) (w054848 g iA Q)

theorem w962778 (g : w566519) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ w604244 1 (w564402 g iA Q) ∧ w849085 1 (w564402 g iA Q) ∧
      (∀ m μ, w564402 g iA Q m μ ≤ 1) ∧
      (∀ m μ, w564402 g iA Q m μ ≠ 0 → w484201 g (iA + 1) < μ ∧ μ ≤ w484201 g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.w751549
  have hη := g.w890138
  have w307765 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx0 : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ) hη.le
  set m := ⌊Real.log Q / g.η⌋₊ with hm
  have hm1 : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le hx0)
  have w304552 : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have htop : w054848 g iA Q = iA + m - 1 := rfl
  have hoff : ∀ j μ, j ≠ 0 → w564402 g iA Q j μ = 0 := fun j μ hj => by
    simp [w564402, w566519.w771401, hj]
  have hemp : ¬ iA + 1 ≤ w054848 g iA Q → ∀ μ, w564402 g iA Q 0 μ = 0 := fun hI μ => by
    have : Finset.Ico (iA + 1) (w054848 g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [w564402, w566519.w771401, this]
  have hcast : iA + 1 ≤ w054848 g iA Q → ((w054848 g iA Q : ℕ) : ℝ) + 1 = iA + m := fun hI => by
    have : w054848 g iA Q + 1 = iA + m := by rw [htop] at hI ⊢; omega
    exact_mod_cast this
  have w399561 : ∀ j μ, w564402 g iA Q j μ ≤ 1 := by
    intro j μ
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ w054848 g iA Q
      · rw [← NNReal.coe_le_coe, NNReal.coe_one, w564402, w613055.w585026 g hI]
        unfold Set.indicator
        split_ifs <;> norm_num
      · rw [hemp hI μ]; exact zero_le_one
    · rw [hoff j μ hj]; exact zero_le_one
  have hsupp : ∀ j μ, w564402 g iA Q j μ ≠ 0 → iA + 1 ≤ w054848 g iA Q ∧
      μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((w054848 g iA Q : ℝ) * g.η)) := by
    intro j μ h
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ w054848 g iA Q
      · refine ⟨hI, ?_⟩
        have h' : ((w564402 g iA Q 0 μ : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast h
        rw [w564402, w613055.w585026 g hI] at h'
        by_contra hc
        exact h' (by rw [Set.indicator_apply, if_neg hc])
      · exact absurd (hemp hI μ) h
    · exact absurd (hoff j μ hj) h
  have hst : w849085 1 (w564402 g iA Q) := by
    unfold w849085
    refine ⟨fun j => w086738.w490983 g _ _ j, ⟨1, w399561⟩, fun j μ => ?_,
      fun j hj => funext fun μ => hoff j μ (by omega)⟩
    rw [hoff (j + 1) μ (Nat.succ_ne_zero j)]
    positivity
  refine ⟨?_, hst, w399561, fun j μ h => ?_⟩
  · simp only [w604244, Finset.sum_range_one]
    by_cases hI : iA + 1 ≤ w054848 g iA Q
    · have hc := hcast hI
      have w971163 : 0 < g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
      have w475534 : g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) ≤
          g.β * Real.exp ((w054848 g iA Q : ℝ) * g.η) := w225066.w136579 g hI
      have hsub : Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((w054848 g iA Q : ℝ) * g.η)) ⊆ Set.Ioi 0 := fun μ hμ => lt_trans w971163 hμ.1
      have w990265 : ∀ μ : ℝ, ((w564402 g iA Q 0 μ : ℝ≥0) : ℝ) / μ =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((w054848 g iA Q : ℝ) * g.η))).indicator (fun μ => μ⁻¹) μ := fun μ => by
        rw [w564402, w613055.w585026 g hI]
        by_cases hμ : μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((w054848 g iA Q : ℝ) * g.η))
        · simp only [Set.indicator_apply, if_pos hμ, one_div]
        · simp only [Set.indicator_apply, if_neg hμ, zero_div]
      simp_rw [w990265]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le w475534, integral_inv_of_pos w971163 (w971163.trans_le w475534),
        mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp]
      have e1 : (w054848 g iA Q : ℝ) * g.η - ((iA + 1 : ℕ) : ℝ) * g.η = (m : ℝ) * g.η - 2 * g.η := by
        push_cast
        rw [show (w054848 g iA Q : ℝ) = iA + m - 1 by linarith]
        ring
      have e2 : ((m : ℝ) + 1) * g.η = (m : ℝ) * g.η + g.η := by ring
      linarith
    · simp only [hemp hI, NNReal.coe_zero, zero_div, MeasureTheory.integral_zero]
      have w078760 : m ≤ 1 := by rw [htop] at hI; omega
      have w220255 : (m : ℝ) + 1 ≤ 2 := by
        have : (m : ℝ) ≤ 1 := by exact_mod_cast w078760
        linarith
      have := mul_le_mul_of_nonneg_right w220255 hη.le
      linarith
  · obtain ⟨hI, h1, h2⟩ := hsupp j μ h
    have hc := hcast hI
    refine ⟨h1, h2.trans ?_⟩
    have hR : w484201 g iA * Q * Real.exp (-g.η) = g.β * Real.exp ((iA : ℝ) * g.η + Real.log Q - g.η) := by
      unfold w484201
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log w307765]
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have e1 : (w054848 g iA Q : ℝ) * g.η = ((iA : ℝ) + m) * g.η - g.η := by rw [← hc]; ring
    have e2 : ((iA : ℝ) + m) * g.η = (iA : ℝ) * g.η + (m : ℝ) * g.η := by ring
    linarith

end w883580.Field.v690086.w993584


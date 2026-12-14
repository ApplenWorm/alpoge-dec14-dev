module
public import P.M26888
public import P.M21008
public import P.M25350
public import P.M91243
public import P.M16074
public import P.M42796
public import P.M47615

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w171778
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem w136579 (g : w566519) {i j : ℕ} (h : i ≤ j) : w484201 g i ≤ w484201 g j := by
  unfold w484201
  apply mul_le_mul_of_nonneg_left _ g.w751549.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.w890138.le

theorem w515497 (g : w566519) (i k : ℕ) : w484201 g (i + k) = w484201 g i * Real.exp (k * g.η) := by
  unfold w484201
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

def w715235 (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem w220862 (g : w566519) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (w218061 g (w715235 i₀ i₁)).w321324 = g.w771401 i₀ i₁ := by
  funext m μ
  simp only [v088177.w321324, w218061, w566519.w771401, one_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    have hsub : Finset.Ico i₀ i₁ ⊆ Finset.range g.K := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [w715235, hi]
    · intro i _ hi
      simp [w715235, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < w715235 i₀ i₁ i := by
      unfold w715235
      split_ifs <;> omega
    simp [this]

theorem w391928 (g : w566519) : (w218061 g fun _ => 0).w321324 = 0 := by
  funext m μ
  simp [v088177.w321324, w218061]

theorem w180387 (K : w446630 w c cF sc g w465045 σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      w440013 (g := g) (w178017.w140335 (Sum.inl : κ → κ ⊕ Unit) σ fun α => w564402 g (K.iA α) (w998438 p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.w751549
  have hη := g.w890138
  have w387727 : g.η ≤ 1 := le_trans g.w551512 (by norm_num)
  have w533739 := K.w509209
  have hT := sc.w487912
  have hP2 : (2 : ℝ) ≤ (w147085 p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := w452650 (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (w575112 p.1.ι)
  have hfd : w852458 p ≤ Fintype.card w.D := by
    rw [w.v462080]
    exact (w219854 p).2.2
  have hf' : 0 < w852458 p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (w147085 p : ℝ) * w998438 p := by
    rw [hcard]
    unfold w998438
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have w146387 : 1 ≤ w998438 p := one_le_pow₀ (by linarith)
  have w869645 : w998438 p ≤ w465045 :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.w534064
  have w751899 : Real.exp (K.iA α₀ * g.η) ≤ w465045 := by
    have := K.w164483 α₀
    exact le_of_mul_le_mul_left this hβ
  have w535232 : Real.exp g.η ≤ w465045 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr w387727
    have h2 := Real.exp_one_lt_d9
    linarith
  have w619423 : g.β * w465045 * w465045 ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := w998438 p with hQ
  set iU := w054848 g a Q with hiU
  have w140581 : iU ≤ g.K := K.w531057 α₀
  have w945664 : w484201 g (a + 1) = w484201 g a * Real.exp g.η := by
    rw [w515497]; simp
  have w357534 : w484201 g a ≤ w484201 g (a + 1) := w136579 g (Nat.le_succ a)
  have w671926 : 0 < w484201 g a := by unfold w484201; positivity
  have w971163 : 0 < w484201 g (a + 1) := by unfold w484201; positivity
  have htop : w484201 g iU ≤ w484201 g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold w054848; omega
    refine le_trans (w136579 g h1) ?_
    rw [w515497]
    apply mul_le_mul_of_nonneg_left _ w671926.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg w146387) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨w484201 g (a + 1), max (w484201 g (a + 1)) (w484201 g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold w484201
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [w945664]
      calc w484201 g a * Real.exp g.η ≤ g.β * w465045 * w465045 := by
            apply mul_le_mul (K.w164483 α₀) w535232 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := w619423
    · calc w484201 g a * Q ≤ g.β * w465045 * w465045 := by
            apply mul_le_mul (K.w164483 α₀) w869645 (by linarith) (by positivity)
        _ ≤ _ := w619423
  · rw [div_le_iff₀ w971163, hq]
    have w857782 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (w147085 p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (w147085 p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc w484201 g a * Q ≤ w484201 g (a + 1) * Q := mul_le_mul_of_nonneg_right w357534 (by linarith)
        _ ≤ w484201 g (a + 1) * ((w147085 p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ w971163.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then w218061 g (w715235 (a + 1) iU) else w218061 g fun _ => 0,
      fun _ => w218061 g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [w178017.w140335, if_true]
        rw [Sum.inl_injective.extend_apply, w220862 g w140581]
        rfl
      · simp only [w178017.w140335, h, if_false, w391928]
    · intro τ'
      simp only [w178017.w140335, w391928]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [w218061]
    · intro i
      simp only [if_true, w218061]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold w715235; split_ifs <;> omega
      · intro w713276
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact w713276 (by simp [w715235, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨w136579 g hi.1, ?_⟩
        exact le_trans (w136579 g hi.2) (le_trans htop (le_max_right _ _))

end w883580.Field.v690086.w993584.w171778

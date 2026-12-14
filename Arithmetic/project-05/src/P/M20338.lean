module
public import P.M11679

@[expose] public section

namespace w000636

open w351061 w387988 Polynomial

private theorem w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private theorem w293640 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ w647290 x := by
  unfold w647290
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

theorem w800575 {d : ℕ} {ε ε' A A' : ℝ} (h : w588642 d ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    w588642 d ε' A' := by
  intro F _ _ hd x hx0 hx1
  have h1 := h F hd x hx0 hx1
  have hn := w293640 x
  have hD : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
    linarith [w441119 F]
  have h2 : (1 + ε) * w647290 x ≤ (1 + ε') * w647290 x :=
    mul_le_mul_of_nonneg_right (by linarith) hn
  have h3 : A * (1 + Real.log |(NumberField.discr F : ℝ)|) ≤
      A' * (1 + Real.log |(NumberField.discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right hA hD
  linarith

theorem w369293 {ε : ℝ} (h : w838212 ε) : ∃ a : ℕ → ℕ, ∀ d, w588642 d ε (a d) := by
  choose A hA using h
  exact ⟨fun d => ⌈A d⌉₊, fun d => w800575 (hA d) le_rfl (Nat.le_ceil _)⟩

theorem w658315 (h : v419420) : ∃ A : ℕ → ℕ → ℕ, w043280 A := by
  have hU : ∀ n : ℕ, w838212 (1 / ((n : ℝ) + 1)) := fun n => h _ (by positivity)
  choose A hA using fun d n => hU n d
  exact ⟨fun d n => ⌈A d n⌉₊, fun d n => w800575 (hA d n) le_rfl (Nat.le_ceil _)⟩

theorem w097040 {s : ℕ → ℕ → ℕ} (h : w070140 s) :
    w115607 := by
  intro f hf
  refine ⟨s f.natDegree (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs),
    fun x y m hy hfx => h _ _ f le_rfl (fun i => ?_) hf x y m hy hfx⟩
  rw [Int.abs_eq_natAbs]
  by_cases hi : i ≤ f.natDegree
  · have := Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact_mod_cast this
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp only [Int.natAbs_zero, Nat.cast_zero]
    positivity

theorem w888767 (h : w593162) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ w043280 A := by
  obtain ⟨A, hA, w552858⟩ := h
  exact ⟨A, hA, fun d n => by simpa using w552858 d n⟩

end w000636

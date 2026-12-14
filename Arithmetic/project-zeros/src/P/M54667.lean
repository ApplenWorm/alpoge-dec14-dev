module
public import P.M26065
public import P.M07945
public import P.M50049

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w134787
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

variable {w : w883580.w178017}

section w451227

private theorem w760663 {g : w566519} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.w158275 a → μ ∈ g.w158275 b → False := by
    intro a b hab ha hb
    unfold w566519.w158275 at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.w890138.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.w751549.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

open Classical in
private theorem w513181 (g : w566519) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (10 * r : ℝ≥0) * w200977 g f r l j μ = v795985.w229600 r (w710799 g f) l j μ := by
  have w754179 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold w200977 v795985.w229600 w710799
  by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
    have hoff : ∀ i ∈ Finset.range g.K, i ≠ i₀ → μ ∉ g.w158275 i := fun i _ w713276 w494011 =>
      w713276 (w760663 w494011 hμ₀)
    rw [Finset.sum_eq_single i₀ (fun i hi w713276 => by
      split_ifs
      · rw [Set.indicator_of_notMem (hoff i hi w713276), _root_.smul_zero]
      · rfl) (fun h => absurd hi₀ h)]
    rw [Finset.sum_eq_single i₀ (fun i hi w713276 => by rw [if_neg (hoff i hi w713276)]) (fun h => absurd hi₀ h)]
    rw [if_pos hμ₀]
    split_ifs with hj
    · rw [Set.indicator_of_mem hμ₀, Pi.one_apply, smul_eq_mul, mul_one, mul_div_cancel₀ _ w754179]
    · exact mul_zero _
  · push_neg at hμ
    have h0 : ∀ i ∈ Finset.range g.K, (if μ ∈ g.w158275 i then f i else 0) = 0 := fun i hi => by
      rw [if_neg (hμ i hi)]
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun i hi => by
      split_ifs
      · rw [Set.indicator_of_notMem (hμ i hi), _root_.smul_zero]
      · rfl)]
    simp

open Classical in
private theorem w181393 (g : w566519) (f : ℕ → ℕ) {r n : ℕ} (w044520 : ∀ i, f i ≤ n) (l : Fin (r + 1)) :
    w849085 n (v795985.w229600 r (w710799 g f) l) := by
  have hmeas : Measurable (w710799 g f) := by
    unfold w710799
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (by unfold w566519.w158275; exact measurableSet_Ioc) measurable_const measurable_const
  have hle : ∀ μ, w710799 g f μ ≤ n := by
    intro μ
    unfold w710799
    by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.w158275 i
    · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
      rw [Finset.sum_eq_single i₀ (fun i _ w713276 => by
        rw [if_neg (fun w494011 => w713276 (w760663 w494011 hμ₀))]) (fun h => absurd hi₀ h), if_pos hμ₀]
      exact w044520 i₀
    · push_neg at hμ
      rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (hμ i hi)]]
      exact Nat.zero_le _
  refine ⟨fun j => ?_, ⟨(6 * r : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v795985.w229600
    exact (measurable_from_nat (f := fun d : ℕ => if j < d then
      (((5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - d) : ℕ) : ℝ≥0)) else 0)).comp hmeas
  · unfold v795985.w229600
    split_ifs
    · have : (5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - w710799 g f μ) : ℕ) ≤ 6 * r := by omega
      exact_mod_cast this
    · exact zero_le'
  · unfold v795985.w229600
    split_ifs with h1 h2
    · have : (5 * r + (r - ((l : ℕ) + (j + 1))) - ((l : ℕ) + (j + 1) + 1 - w710799 g f μ) : ℕ) ≤
          5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - w710799 g f μ) := by omega
      exact_mod_cast this
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold v795985.w229600
    rw [if_neg (by have := hle μ; omega)]
    rfl

private theorem w874428 (g : w566519) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (w044520 : ∀ i, f i ≤ n)
    (l : Fin (r + 1)) : w849085 n (w200977 g f r l) := by
  have w754179 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have heq : w200977 g f r l = fun j μ => (10 * r : ℝ≥0)⁻¹ * v795985.w229600 r (w710799 g f) l j μ := by
    funext j μ
    rw [← w513181 g f hr l j μ, ← mul_assoc, inv_mul_cancel₀ w754179, one_mul]
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := w181393 g f w044520 l
  rw [heq]
  refine ⟨fun j => (h1 j).const_mul _, ⟨(10 * r : ℝ≥0)⁻¹ * B, fun j μ => mul_le_mul_of_nonneg_left (hB j μ) zero_le'⟩,
    fun j μ => mul_le_mul_of_nonneg_left (h3 j μ) zero_le', fun j hj => ?_⟩
  funext μ
  show (10 * r : ℝ≥0)⁻¹ * v795985.w229600 r (w710799 g f) l j μ = 0
  rw [h4 j hj]
  simp

end w451227

theorem w265323 (g : w566519) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (w044520 : ∀ i, f i ≤ n) (P : Nat.Primes)
    {E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    (10 * r : ℝ≥0) • v173046.w720366 (w := w) P n (fun _ : Unit => fun l : Fin (r + 1) => w200977 g f r l) E (some 0) =
      w142633 (w := w) n (v795985.w229600 r (w710799 g f)) P E := by
  unfold v173046.w720366 w142633
  split_ifs with h7
  · have w046396 : ∀ u : Unit → (w.core P).W'.M.F, w381257 Finset.univ u = u () := by
      intro u
      unfold w381257
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [w903466.w360789]
    rw [w046396]
    show (10 * r : ℝ≥0) • w085783 (w.sys P h7) n (fun l : Fin (r + 1) => w200977 g f r l)
      (fun o l => E o ((), l)) 0 = _
    unfold w085783
    have w352566 : (fun ω => w786356 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold w786356
      rw [w920300.w047857.w582252, Matrix.one_mulVec]
    rw [w352566]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : w369767 fun ω l => E ω ((), l) := w063112.w523873 hE e
    rw [← w883580.Cone.w273869 (S := w.sys P h7) (hA := fun l => w874428 g f hr w044520 l) (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    exact w513181 g f hr l j μ
  · simp

end w920300.v359527.w134787

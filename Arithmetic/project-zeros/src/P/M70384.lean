module
public import P.M26065
public import P.M07945
public import P.M13136
public import P.M52190
public import P.M73284
public import P.M69373
public import P.M50049
public import P.M01645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w984647
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

variable {w : w883580.w178017}

open Classical in
theorem w026159 {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) (i : Fin (m + 1)) :
    w849085 n (v795985.w313887 r m k d i) := by
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v795985.w313887
    exact (measurable_from_nat (f := fun e : ℕ => if (i : ℕ) + j < e then
      ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hdm
  · unfold v795985.w313887
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - j) ≤ 5 * r + m)
    · exact zero_le'
  · unfold v795985.w313887
    split_ifs with h1 h2
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - (j + 1)) ≤ 5 * r - k + (m - (i : ℕ) - j))
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold v795985.w313887
    rw [if_neg (by have := hdn μ; omega)]
    rfl

theorem w510778 {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) :
    w192414 n (v795985.w313887 r m k d) := fun i => w026159 hdm hdn i

theorem w537940 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) :
    w849085 n (fun j μ => a j μ / c) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun j => ?_, ⟨B / c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (h1 j).mul_const _
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB j μ) zero_le'
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h3 j μ) zero_le'
  · funext μ
    simp [h4 j hj]

theorem w606667 {r n : ℕ} (k : ℕ) (g : w566519) {f : ℕ → ℕ} (w044520 : ∀ i, f i ≤ n) :
    w192414 n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) :=
  v795985.w803240 (w510778 (w664613.w556148 g f) (w664613.w190630 g w044520))

def w242568 (r k : ℕ) (g : w566519) (f : ℕ → ℕ) : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  fun α j μ => v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f)) α.2 j μ / (10 * r : ℝ≥0)

theorem w851866 {r n : ℕ} (k : ℕ) (g : w566519) {f : ℕ → ℕ} (w044520 : ∀ i, f i ≤ n) (α : Unit × Fin (r + 1)) :
    w849085 n (w242568 r k g f α) := by
  exact w537940 (w606667 k g w044520 α.2) (10 * r : ℝ≥0)

theorem w323547 {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : w566519) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) (j : ℕ)
    (μ : ℝ) : w242568 r k g f α j μ ≤ 1 := by
  have w754179 : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have w248363 : ∀ i j μ, v795985.w313887 r (r - k) k (w710799 g f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    intro i j μ
    unfold v795985.w313887
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (r - k - (i : ℕ) - j) ≤ 6 * r)
    · exact zero_le'
  have w618899 : v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f)) α.2 j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    unfold v795985.w687120
    split_ifs
    · exact w248363 _ _ _
    · exact zero_le'
  unfold w242568
  rw [div_le_one w754179]
  exact w618899.trans (by exact_mod_cast (by omega : 6 * r ≤ 10 * r))

theorem w396604 (r k : ℕ) (g : w566519) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) : g.w616240 (w242568 r k g f α) := by
  constructor
  · intro m i hi μ hμ μ' hμ'
    unfold w242568 v795985.w687120 v795985.w313887
    rw [w920300.w322900.w601533 g f hi hμ, w920300.w322900.w601533 g f hi hμ']
  · intro m μ hμ
    unfold w242568 v795985.w687120 v795985.w313887
    rw [w920300.w322900.w673392 g f hμ]
    simp

theorem w069567 {r k n : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : w566519) {f : ℕ → ℕ} (w044520 : ∀ i, f i ≤ n)
    (P : Nat.Primes) {E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    (10 * r : ℝ≥0) • v173046.w720366 (w := w) P n (fun φ l => w242568 r k g f (φ, l)) E (some 0) =
      w142633 (w := w) n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P E := by
  have w754179 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold v173046.w720366 w142633
  split_ifs with h7
  · have w046396 : ∀ u : Unit → (w.core P).W'.M.F, w381257 Finset.univ u = u () := by
      intro u
      unfold w381257
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [w903466.w360789]
    rw [w046396]
    show (10 * r : ℝ≥0) • w085783 (w.sys P h7) n (fun l : Fin (r + 1) => w242568 r k g f ((), l))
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
    rw [← w883580.Cone.w273869 (S := w.sys P h7) (hA := fun l => w851866 k g w044520 ((), l))
      (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    show (10 * r : ℝ≥0) * w242568 r k g f ((), l) j μ = _
    unfold w242568
    exact mul_div_cancel₀ _ w754179
  · simp

theorem w338885 {r k n : ℕ} (g : w566519) {f : ℕ → ℕ} (w044520 : ∀ i, f i ≤ n) (P : Nat.Primes) :
    Eqv (w142633 (w := w) n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [w142633, dif_pos h]
    exact (w883580.Cone.w339247 (w.sys P h) (w606667 k g w044520)).eqv γ _ (w664613.w505723 hE)
  · simp only [w142633, dif_neg h]
    first
    | exact w834850 γ
    | simp

theorem w295095 (g : w566519) {f : ℕ → ℕ} {n : ℕ} (w044520 : ∀ i, f i ≤ n) : w849085 n (w501028 g f) := by
  exact w920300.w322900.w035634 g f w044520

theorem w334869 (g : w566519) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : w501028 g f j μ ≤ 1 := by
  rw [w920300.w322900.w845175]
  unfold v795985.v777704
  split_ifs <;> simp

end w920300.v359527.w984647

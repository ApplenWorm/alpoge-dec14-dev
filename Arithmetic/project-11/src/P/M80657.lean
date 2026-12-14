import P.M97494

section

noncomputable section
namespace w403962.w820376.v625783
open Polynomial w820376.w552837

section Defs
variable {L : Type} [Field L] [CharZero L]

def w899317 (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ w552837.v446644 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (w285178 s) ≤ 1

def w115514 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ w552837.v446644 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (w285178 s - ρ * e) < 1

def w602151 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → w899317 w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (w285178 x) ≤ B

def w294188 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → w899317 w n g →
    w115514 w q ρ n g → ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (w285178 x - ρ * e) < 1

end Defs

def w477578 : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
    PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
        (∑ k ∈ Finset.range (g.natDegree + 1), (k : L) * (PowerSeries.coeff 0
            ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * w285178 y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * w285178
            ((hasseDeriv k g).eval a) = 0

def w086557 : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
  P.Monic → (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def w957166 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def w935396 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ w552837.v446644 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (w254519 n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (w364608 n k g).eval ((hasseDeriv k g).eval a) = 0)

def w495495 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
  (m d : ℕ), m ≤ d → max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def w595779 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
  (e : ℕ → ℚ) (y : L), q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 →
      ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def w137372 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z w399938 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (w399938 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * w399938 i = 0 →
  w (j - ρ * (f : L)) < 1

def w748882 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → w602151 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    w602151 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def w737236 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → w602151 w n 1 →
      w602151 w (n + 1) 1

def w726465 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (q n : ℕ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    w294188 w q ρ n → w294188 w q ρ (n + 1)

def w312774 : Prop := w951292 → w558153 → w086557 → w935396
def w548288 : Prop := w569701 → w086557 → w477578 → w957166 → w935396 →
    w495495 → w748882
def w252836 : Prop := w569701 → w086557 → w477578 → w957166 → w935396 →
    w737236
def w149502 : Prop :=
  w569701 → w086557 → w477578 → w957166 → w935396 → w595779 → w137372 →
      w726465

section w198344
variable {L : Type} [Field L] [CharZero L]

private theorem w306071 (w : AbsoluteValue L ℝ) (B : ℝ) : w602151 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem w174128 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    w294188 w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end w198344

theorem w746498 (h₁ : w477578) (h₂ : w086557) (h₃ : w957166)
    (h₄ : w312774)
    (h₅ : w495495) (h₆ : w595779) (h₇ : w137372) (h₈ : w548288) (h₉ : w252836)
    (h₁₀ : w149502) :
    w764074 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have w684822 := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg w795580 hx hx0 hsym
    have bound : ∀ m ≤ d, w602151 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact w306071 w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have w602365 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 → ∀ m ≤ d, w294188 w q ρ m := by
      intro q ρ hq w877104 hna hwq hρ m
      induction m with
      | zero => intro _; exact w174128 w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg w795580 hsym x hx hx0, ?_⟩
    intro q ρ hq w877104 hna hwq hρ hcong
    exact w602365 q ρ hq w877104 hna hwq hρ n hn g hg w795580 hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg w795580 hx hna hd hsym
    have w050328 : ∀ m ≤ d, w602151 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact w306071 w _
      | succ m ih => intro hm; exact w684822 L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [w285178]
    · exact w050328 n hn g hg w795580 hsym x hx hx0

end w403962.w820376.v625783

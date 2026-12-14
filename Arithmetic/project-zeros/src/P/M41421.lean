module

public import P.M61141

@[expose] public section

namespace w357961.v810778.v900361.v895175
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D w886607 : Type} [Fintype D] [Fintype w886607]

def v073241 (b : Bool) (p : Fin 5) (g : w161820 D w886607) : w161820 D w886607 :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma w818996 (b p) : Function.Involutive (v073241 (D := D) (w886607 := w886607) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev w236054 := (ℕ × ℕ) × (Bool → ℕ)
def w910061 (s : ℕ × ℕ) := min s.1 s.2 / 4
def v341924 (b : Bool) (s : w236054) : Fin 5 → ℕ :=
  ![w910061 s.1 * 4, w910061 s.1 * 4, s.2 (!b), s.1.1 - w910061 s.1 * 4, s.1.2 - w910061 s.1 * 4]
def v844005 (μ : w161820 D w886607 → w236054) (b : Bool) (g : w161820 D w886607) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else v341924 b (μ (v073241 b p g)) p : ℕ) : ℝ)
def w353121 (μ : w161820 D w886607 → w236054) (b : Bool) : ℝ := ∑ g, v844005 μ b g ^ 2
def opt (μ : w161820 D w886607 → w236054) : Bool := decide (w353121 μ true < w353121 μ false)
lemma w145016 (s : ℕ × ℕ) : w910061 s * 4 ≤ min s.1 s.2 := by
  exact Nat.div_mul_le_self _ _
lemma w884372 (μ : w161820 D w886607 → w236054) (b : Bool) : w353121 μ (opt μ) ≤ w353121 μ b := by
  by_cases h : w353121 μ true < w353121 μ false <;> cases b <;> simp [opt, h] <;> linarith
lemma w011199 {c J w s : ℝ} (w513829 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg w513829 (sub_nonneg.2 hc), mul_nonneg w513829 hw, mul_nonneg w513829 hs,
    mul_nonneg (w513829.trans hc) w513829, mul_nonneg (w513829.trans hc) hw, mul_nonneg (w513829.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg (w - 8),
    sq_nonneg (s - 8),
    sq_nonneg c, sq_nonneg w, sq_nonneg s]
lemma w863258 (μ : w161820 D w886607 → w236054) :
    4 * w353121 μ true ≤ ∑ g, 17 / 2 * ((v341924 true (μ g) 1 : ℝ) ^ 2 +
      ((v341924 true (μ g) 2 : ℝ) ^ 2 + 16 * (v341924 true (μ g) 3 : ℝ) ^ 2) +
      16 * (v341924 true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 16 * c), sq_nonneg (a - 16 * d),
      sq_nonneg (b - 16 * c), sq_nonneg (b - 16 * d), sq_nonneg (c - d)]
  rw [w353121, Finset.mul_sum]
  refine (Finset.sum_le_sum fun g _ => cs (v341924 true (μ g) 1) (v341924 true (μ (v073241 true 2 g)) 2)
    (v341924 true (μ (v073241 true 3 g)) 3) (v341924 true (μ (v073241 true 4 g)) 4) _ ?_).trans_eq ?_
  · simp [v844005, Fin.sum_univ_five, sd, v073241]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
      fun p => (w818996 (D := D) (w886607 := w886607) true p).bijective.sum_comp
        fun g => (v341924 true (μ g) p : ℝ) ^ 2]
lemma w949211 (μ : w161820 D w886607 → w236054)
    (h : ∀ g, ∃ J : ℕ, J ≤ w910061 (μ g).1 ∧ (μ g).2 true + J = 8 * w910061 (μ g).1 ∧
    (μ g).2 false = 3 * w910061 (μ g).1 + 5 * J) : w353121 μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (w161820 D w886607) := by
  have w475049 : 316 * w353121 μ false + 4 * w353121 μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add le_rfl (w863258 μ)).trans ?_
    rw [w353121, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨J, w513829, h1, h2⟩ := h g
    have := w011199 (c := w910061 (μ g).1) (J := J) (w := ((μ g).1.1 - w910061 (μ g).1 * 4 : ℕ))
      (s := ((μ g).1.2 - w910061 (μ g).1 * 4 : ℕ)) (by positivity) (by exact_mod_cast w513829) (by positivity)
      (by positivity) (by unfold w910061; norm_cast; omega)
    simp [v844005, Fin.sum_univ_five, sd, v341924, v073241, h2, show (μ g).2 true = 8 * w910061 (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * w910061 (μ g).1),
      Nat.cast_sub ((w145016 (μ g).1).trans (min_le_left _ _)),
      Nat.cast_sub ((w145016 (μ g).1).trans (min_le_right _ _))] at this ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at w475049
  linarith [w884372 μ true, w884372 μ false, (by positivity : (0 : ℝ) ≤ card (w161820 D w886607))]
def w974096 (s : w236054) (f : ℕ) : w236054 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma w293724 (μ : w161820 D w886607 → w236054) (f : w161820 D w886607 → ℕ) (b g) :
    v844005 μ b g ≤ v844005 (fun g => w974096 (μ g) (f g)) b g + 5 * f (v073241 b 2 g) := by
  unfold v844005
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, v341924, w974096] <;> omega
lemma w478010 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  nlinarith [mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b)), (by
    linear_combination (δ * a ^ 2 - 2 * a * b) * inv_mul_cancel₀ hδ.ne' :
      δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2)]
lemma w966590 {δ : ℝ} (hδ : 0 < δ) (μ : w161820 D w886607 → w236054) (f : w161820 D w886607 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ w910061 (μ g).1 ∧ (μ g).2 true + J = 8 * w910061 (μ g).1 ∧
      (μ g).2 false = 3 * w910061 (μ g).1 + 5 * J + 5 * f g) : w353121 μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (w161820 D w886607)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  have w456038 := w949211 (fun g => w974096 (μ g) (f g)) fun g => by
    obtain ⟨J, h1, h2, h3⟩ := h g
    exact ⟨J, h1, h2, by simp only [w974096, cond_false]; omega⟩
  have w475049 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (w293724 μ f (opt fun g => w974096 (μ g) (f g)) g) 2).trans
    (w478010 hδ)
  have w303567 := w884372 μ (opt fun g => w974096 (μ g) (f g))
  simp only [w353121, w974096, Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow,
    fun b => (w818996 (D := D) (w886607 := w886607) b 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    at w456038 w475049 w303567 ⊢
  nlinarith [w475049, mul_le_mul_of_nonneg_left w456038 (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_nonneg (by linarith [inv_pos.2 hδ] : (0 : ℝ) ≤ 1 + δ⁻¹)
      (by positivity : (0 : ℝ) ≤ ∑ g, (f g : ℝ) ^ 2)]
end
end w357961.v810778.v900361.v895175

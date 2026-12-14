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
lemma w818996 (b p) : Function.Involutive (v073241 (D := D) (w886607 := w886607) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev w236054 := (ℕ × ℕ) × (Bool → ℕ)
def w910061 (s : ℕ × ℕ) := min s.1 s.2 / 4
def v341924 (b : Bool) (s : w236054) : Fin 5 → ℕ := ![w910061 s.1 * 4, w910061 s.1 * 4, s.2 (!b), s.1.1 - w910061 s.1 * 4, s.1.2 - w910061 s.1 * 4]
def v844005 (μ : w161820 D w886607 → w236054) (b : Bool) (g : w161820 D w886607) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else v341924 b (μ (v073241 b p g)) p : ℕ) : ℝ)
def w353121 (μ : w161820 D w886607 → w236054) (b : Bool) : ℝ := ∑ g, v844005 μ b g ^ 2
def opt (μ : w161820 D w886607 → w236054) : Bool := decide (w353121 μ true < w353121 μ false)
lemma w145016 (s : ℕ × ℕ) : w910061 s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma w884372 (μ : w161820 D w886607 → w236054) (b : Bool) : w353121 μ (opt μ) ≤ w353121 μ b := by
  by_cases h : w353121 μ true < w353121 μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma w011199 {c J w s : ℝ} (w513829 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg w513829 (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg w513829 (sub_nonneg.2 hc), mul_nonneg w513829 h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 w513829, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma w863258 (μ : w161820 D w886607 → w236054) : 4 * w353121 μ true ≤ ∑ g, 17 / 2 * ((v341924 true (μ g) 1 : ℝ) ^ 2 +
    ((v341924 true (μ g) 2 : ℝ) ^ 2 + 16 * (v341924 true (μ g) 3 : ℝ) ^ 2) + 16 * (v341924 true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (w818996 true 2).bijective.sum_comp (fun g => _ + _),
    ← (w818996 true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, w353121, v844005]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, v073241]
  generalize (v341924 _ _ 1 : ℝ) = x, (v341924 _ _ 2 : ℝ) = y, (v341924 _ _ 3 : ℝ) = u, (v341924 _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma w949211 (μ : w161820 D w886607 → w236054) (h : ∀ g, ∃ J : ℕ, J ≤ w910061 (μ g).1 ∧ (μ g).2 true + J = 8 * w910061 (μ g).1 ∧
    (μ g).2 false = 3 * w910061 (μ g).1 + 5 * J) : w353121 μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (w161820 D w886607) := by
  have h2 : 316 * w353121 μ false + 4 * w353121 μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (w863258 μ) _).trans ?_
    rw [w353121, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, w630743, w367541, w030712⟩ := h g
    have w082772 : ((μ g).2 true : ℝ) = 8 * w910061 (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast w367541
    have w456038 := w145016 (μ g).1
    have w475049 : min _ _ < w910061 (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [v844005, Fin.sum_univ_five, sd, v073241, v341924, w082772, w030712]
    generalize w910061 (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [w011199 J.cast_nonneg (Nat.cast_le.2 w630743) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (w161820 D w886607) := by positivity
  linarith [w884372 μ false, w884372 μ true]

def w974096 (s : w236054) (f : ℕ) : w236054 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma w293724 (μ : w161820 D w886607 → w236054) (f : w161820 D w886607 → ℕ) (b g) :
    v844005 μ b g ≤ v844005 (fun g => w974096 (μ g) (f g)) b g + 5 * f (v073241 b 2 g) := by
  unfold v844005
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, v341924, w974096] <;> omega
lemma w478010 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma w966590 {δ : ℝ} (hδ : 0 < δ) (μ : w161820 D w886607 → w236054) (f : w161820 D w886607 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ w910061 (μ g).1 ∧ (μ g).2 true + J = 8 * w910061 (μ g).1 ∧
      (μ g).2 false = 3 * w910061 (μ g).1 + 5 * J + 5 * f g) : w353121 μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (w161820 D w886607)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : w161820 D w886607 → w236054, μ' = fun g => w974096 (μ g) (f g) := ⟨_, rfl⟩
  have h1 := w949211 μ' fun g => by
    obtain ⟨J, w630743, w367541, w030712⟩ := h g
    exact ⟨J, by simpa [hμ', w974096] using w630743, by simpa [hμ', w974096] using w367541, by simp [hμ', w974096, w030712]⟩
  have h2 : w353121 μ (opt μ') ≤ (1 + δ) * w353121 μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (w818996 (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [w353121, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ w293724 μ f _ g) 2) ((w478010 hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [w884372 μ (opt μ')]

end
end w357961.v810778.v900361.v895175

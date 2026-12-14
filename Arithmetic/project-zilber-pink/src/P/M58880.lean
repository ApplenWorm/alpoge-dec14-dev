module

public import P.M45845

@[expose] public section

namespace w883580

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem w238839.w043297 [Nonempty Γ] (w800729 : w909312 sh) {𝒬 : Set ℕ} {δ : ℝ}
    (w472162 : δ ≤ 1) (h : w238839 sh 𝒬 δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → ∀ c : Γ,
        w356871 (sh c) (1 / Fintype.card Γ) (t + Real.log q) -
          w356871 (sh c) (1 / Fintype.card Γ) t ≤ C * rexp (-δ * t) := by
  obtain ⟨A, hA1, hCB⟩ := h
  refine ⟨A, hA1, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hCB B
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  choose K hK using fun c => w263815 (w800729.1 c) (w800729.v815630 c) hα hα'
  refine ⟨C + ∑ c, |K c|, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht w846707 q w445647
    w004919 w713750 c
  set x := rexp t with hx
  have hx1 : 1 ≤ x := Real.one_le_exp w846707
  have hx0 : 0 < x := Real.exp_pos t
  have hxA : x ^ A = rexp (A * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have hxB : x ^ B = rexp (B * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have w319412 : x ^ (-δ) = rexp (-δ * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have w094685 : (1 : ℝ) ≤ q := le_trans (by rw [← hxA]; exact Real.one_le_rpow hx1 (by linarith)) w004919
  have w190203 : (0 : ℝ) < q := by linarith
  have hxx : x ≤ q * x := by nlinarith
  have hbound := ht q w445647 (by rw [hxA]; exact w004919) (by rw [hxB]; exact w713750) c
  have w424931 := hK c x (q * x) hx1 hxx
  have w502370 : Real.log x = t := Real.log_exp t
  have w203211 : Real.log (q * x) = t + Real.log q := by
    rw [Real.log_mul w190203.ne' hx0.ne', w502370, add_comm]
  have w317100 : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [w502370, w203211, w317100] at w424931
  have w939748 : ∑' p : Nat.Primes, sh c p * Real.log p *
      (w873176 (x / p) / x - w873176 (q * x / p) / (q * x)) ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
    have h0 : 0 ≤ 4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
      simpa using hbound ∅ (by simp)
    refine tsum_le_of_sum_le' h0 fun s => ?_
    classical
    have w428092 := hbound (s.image Subtype.val) (by
      intro p hp
      obtain ⟨p', _, rfl⟩ := Finset.mem_image.1 hp
      exact p'.2)
    refine (le_of_eq ?_).trans w428092
    have e := Finset.sum_image (s := s) (g := (Subtype.val : Nat.Primes → ℕ))
      (f := fun p : ℕ => sh c p * Real.log p *
        (w873176 (x / p) / x - w873176 (q * x / p) / (q * x)))
      fun a _ b _ hab => Subtype.val_injective hab
    exact e.symm
  have w182131 : K c / x ≤ (∑ c, |K c|) * x ^ (-δ) := by
    have h1 : K c ≤ ∑ c, |K c| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun c _ => abs_nonneg (K c)) (Finset.mem_univ c))
    have h2 : 1 / x ≤ x ^ (-δ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : 0 ≤ ∑ c, |K c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    calc K c / x ≤ (∑ c, |K c|) / x := div_le_div_of_nonneg_right h1 hx0.le
      _ = (∑ c, |K c|) * (1 / x) := by ring
      _ ≤ (∑ c, |K c|) * x ^ (-δ) := mul_le_mul_of_nonneg_left h2 h3
  rw [← w319412]
  have habs := (abs_le.1 w424931).2
  have h4 : 4 * (1 / (Fintype.card Γ : ℝ)) * Real.log q = 4 / Fintype.card Γ * Real.log q := by
    ring
  rw [h4] at habs
  nlinarith [w939748, w182131, habs]

end w883580

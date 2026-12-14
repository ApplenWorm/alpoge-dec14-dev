module

public import P.M23067
public import P.M35879
public import P.M65956
public import P.M36123
public import P.M17033
public import P.M58125
public import P.M99878
public import P.M00188
public import P.M71103
public import P.M11882

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

variable {Γ : Type} [Fintype Γ]

private theorem w268270 {N : ℕ} {u : Fin N → w.A.M.F} {R D c s : ℝ} (hu : ∀ i, IsRat w.d (u i) R D)
    (hn : ∀ i, w225675 (u i) ≤ c)
    (w967129 : ∫ t, Real.exp (s * t) ∂(w381257 Finset.univ u).v008408 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).v008408)
    (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂(w381257 Finset.univ u).v008408 ≤ Real.exp (N * (s ^ 2 * c ^ 2)) := by
  have hm := w280452 w.A
  have w313712 : ∀ i, ∫ t, Real.exp (s * t) ∂(u i).v008408 ≤ Real.exp (s ^ 2 * c ^ 2) := by
    intro i
    haveI := w400859.w586212 hm (u i)
    refine w400859.w945652 (w400859.w733195 hm (hu i).range)
      (by rw [w400859.w428582]; exact (hu i).mean) ?_ hs
    rw [← w560912.w748461]
    exact pow_le_pow_left₀ (w603083 _) (hn i) 2
  rw [w967129]
  calc ∏ i, ∫ t, Real.exp (s * t) ∂(u i).v008408 ≤ ∏ _i : Fin N, Real.exp (s ^ 2 * c ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le) fun i _ => w313712 i
    _ = Real.exp (N * (s ^ 2 * c ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
theorem w772143 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) {y : w889322 w Γ} {R D o ν : ℝ} {N : ℕ}
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : v542217 y R D o) (hν : w117493 y ≤ ν)
    (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    v542217 (w889322.v361912 fun _ : Fin N => y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
      (N * D + S₁ ^ 5 * Real.log S) (Real.sqrt N * o + 1 / S₁) := by
  intro X₀ w640087
  obtain ⟨X, hX, u, hu, hdu, w247376, hrange, w850081, hdist, w967129⟩ := w400859.w427422 h N X₀ w640087
  refine w228739 _ X hX ?_ X₀ w640087
  have hm := w280452 w.A
  have hS := hr.w414919
  have hS₁ := hr.w890057
  have w648064 := hr.w163366
  have w622743 := hr.w252365
  have w807230 : 0 < S₁ := by linarith
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w706862 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le w807230]
    linarith [Real.exp_one_lt_d9]
  set B := w381257 Finset.univ u with w332491
  set Y := (w889322.v361912 fun _ : Fin N => y).Y X
  rcases Nat.eq_zero_or_pos N with w595136 | w128625
  ·
    subst w595136
    have hB0 : B = 0 := by simp [w332491, w381257]
    refine ⟨B, ?_, ?_⟩
    · rw [hB0]
      exact (IsRat.v665726 w.w727006).mono (by simp) (by simp; positivity)
    · have := hdist
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at this ⊢
      have : (0 : ℝ) ≤ 1 / S₁ := by positivity
      linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast w128625
  have w507653 : 1 ≤ S₁ := by linarith
  have w521764 : S₁ ≠ 0 := w807230.ne'
  have w945393 : (N : ℝ) ≠ 0 := by linarith
  have w896916 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have w886000 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have w221876 : 0 ≤ R := (hu ⟨0, w128625⟩).range.v827238 hm
  have w116903 : 0 ≤ o := le_trans dist_nonneg (hdu ⟨0, w128625⟩)
  have w378879 : R ≤ Real.sqrt N := le_trans (le_abs_self R) (Real.abs_le_sqrt hN)
  set c := ν + o with hc
  have hnc : ∀ i, w225675 (u i) ≤ c := fun i => by have := w247376 i; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hpos : 0 < Real.sqrt N * (c + 1) := mul_pos (by linarith) hc1
  set s : ℝ := 1 / (Real.sqrt N * (c + 1)) with w039754
  have hs0 : 0 < s := by rw [w039754]; exact one_div_pos.2 hpos
  have w048101 : s * R ≤ 1 := by
    rw [w039754, div_mul_eq_mul_div, one_mul, div_le_one hpos]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt N by linarith) (show (0 : ℝ) ≤ c by linarith)]
  have hK : (N : ℝ) * (s ^ 2 * c ^ 2) ≤ 1 := by
    have w679712 : (N : ℝ) * s ^ 2 = 1 / (c + 1) ^ 2 := by
      have w720581 : c + 1 ≠ 0 := hc1.ne'
      rw [w039754, div_pow, mul_pow, w886000]
      field_simp
    calc (N : ℝ) * (s ^ 2 * c ^ 2) = c ^ 2 * (N * s ^ 2) := by ring
      _ = c ^ 2 / (c + 1) ^ 2 := by rw [w679712]; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
  have hp := w268270 hu hnc (w967129 s) (by rw [abs_of_pos hs0]; exact w048101)
  have hq := w268270 hu hnc (w967129 (-s)) (by rw [abs_neg, abs_of_pos hs0]; exact w048101)
  rw [neg_sq] at hq
  set T : ℝ := 9 * Real.sqrt N * (c + 1) * Real.log S₁ with w954161
  have w728137 : 1 ≤ Real.sqrt N * (c + 1) * Real.log S₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w896916 (by linarith)) w706862
  have w404670 : 0 ≤ T := by rw [w954161]; linarith
  have w941848 : s * T = 9 * Real.log S₁ := by
    rw [w039754, w954161, div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne']
    ring
  have w409173 := w400859.w016133 hm hrange hs0 hp hq T.toNNReal
  rw [Real.coe_toNNReal _ w404670, w941848] at w409173
  have w321754 : Real.exp (9 * Real.log S₁) = S₁ ^ 9 := by
    rw [show (9 : ℝ) * Real.log S₁ = ((9 : ℕ) : ℝ) * Real.log S₁ by norm_num, Real.exp_nat_mul,
      Real.exp_log w807230]
  have w053404 : Real.exp (N * (s ^ 2 * c ^ 2)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 hK) (by linarith [Real.exp_one_lt_d9])
  have w751008 : (N : ℝ) * R ≤ S₁ ^ 2 := by
    have := mul_le_mul hN₁ hR w221876 w807230.le
    rw [sq]
    exact this
  have w472393 : 0 ≤ (N : ℝ) * R := by positivity
  have w264695 : 0 < S₁ ^ 9 := pow_pos w807230 9
  set w599387 := T.toNNReal with w536135
  set ε := dist B (B.v311397 w599387) with w262948
  have hε2 : ε ^ 2 ≤ 6 / S₁ ^ 5 := by
    rw [Real.exp_neg, w321754] at w409173
    have hinv : 0 ≤ (S₁ ^ 9)⁻¹ := (inv_pos.2 w264695).le
    calc ε ^ 2 ≤ (N * R) ^ 2 * (2 * Real.exp (N * (s ^ 2 * c ^ 2)) * (S₁ ^ 9)⁻¹) := w409173
      _ ≤ (S₁ ^ 2) ^ 2 * (2 * 3 * (S₁ ^ 9)⁻¹) := by
          apply mul_le_mul (pow_le_pow_left₀ w472393 w751008 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hinv
      _ = 6 / S₁ ^ 5 := by field_simp; ring
  have hε : ε ≤ 1 / (100 * S₁) := by
    have w190203 : 0 ≤ 1 / (100 * S₁) := (one_div_pos.2 (by linarith)).le
    have w423175 : 6 / S₁ ^ 5 ≤ (1 / (100 * S₁)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos w807230 5) (by positivity)]
      have h3 : (6 * 10 ^ 4 : ℝ) ≤ S₁ ^ 3 := by
        have := le_self_pow₀ w507653 (show 3 ≠ 0 by norm_num)
        linarith
      have h5 : S₁ ^ 5 = S₁ ^ 3 * S₁ ^ 2 := by ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos w807230 2).le]
    by_contra hlt
    push_neg at hlt
    have h₁ := mul_self_lt_mul_self w190203 hlt
    rw [← pow_two, ← pow_two] at h₁
    linarith
  obtain ⟨ω, hω⟩ := hr.w644784
  have hΛ : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hω
  have w868476 : D ≤ S := by
    rcases le_or_gt D 0 with hd | hd
    · linarith
    · have := mul_le_mul_of_nonneg_right hn1 hd.le
      linarith
  obtain ⟨v, w573381, w847921, -⟩ := w883580.w529899 w.w727006 ω hS (le_refl (1 / S))
    (by rw [div_le_one (by linarith)]; linarith) Finset.univ (by simp; linarith)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => by linarith) (fun _ _ => w868476) hΛ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w573381
  have hz := IsRat.v311397 w.w727006 w573381 w599387
  have d2 : dist (v.v311397 w599387) (B.v311397 w599387) ≤ 1 / S := by
    have := (w560912.w743507 w599387).dist_le_mul v B
    simp only [NNReal.coe_one, one_mul] at this
    linarith
  have w495259 : |(v.v311397 w599387).v463997| ≤ 1 / S + ε := by
    have h₁ := w560912.w869930 hm (v.v311397 w599387) B
    rw [w850081, sub_zero] at h₁
    have h₂ := dist_triangle (v.v311397 w599387) (B.v311397 w599387) B
    rw [dist_comm (B.v311397 w599387) B] at h₂
    linarith
  have d1 : dist (v.v311397 w599387).w219048 (v.v311397 w599387) = |(v.v311397 w599387).v463997| := by
    rw [dist_comm]
    exact w075803.w352097.w979750 hm _
  have w088852 : 100 * S₁ ≤ S := by
    have h₁ : 100 * S₁ ≤ S₁ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) w807230.le
    have h₂ : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ w507653 (by norm_num)
    linarith
  have w729437 : 1 / S ≤ 1 / (100 * S₁) := one_div_le_one_div_of_le (by linarith) w088852
  have w740289 : 1 / (100 * S₁) ≤ 1 / S₁ / 100 := by rw [div_div, mul_comm]
  have w018517 : 1 / S₁ ≤ 1 := by rw [div_le_one w807230]; linarith
  refine ⟨(v.v311397 w599387).w219048, hz.mono ?_ ?_, ?_⟩
  · rw [w536135, Real.coe_toNNReal _ w404670, w954161]
    linarith
  · have hb : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) ≤ S₁ ^ 5 := by
      have w363782 : (N : ℝ) * (N * R) ≤ S₁ * S₁ ^ 2 := mul_le_mul hN₁ w751008 w472393 w807230.le
      have w575649 : S₁ ≤ S₁ ^ 3 := le_self_pow₀ w507653 (by norm_num)
      have h₀ : S₁ * S₁ ^ 2 = S₁ ^ 3 := by ring
      have h₁ : (N : ℝ) * (N * R + 1) ≤ 2 * S₁ ^ 3 := by
        have h₈ : (N : ℝ) * (N * R + 1) = N * (N * R) + N := by ring
        linarith only [h₈, w363782, h₀, w575649, hN₁]
      have hS2 : (4 * 10 ^ 5 : ℝ) ≤ S₁ ^ 2 := by
        have h₉ := le_self_pow₀ w507653 (show 2 ≠ 0 by norm_num)
        linarith only [h₉, hS₁]
      have h₅ : S₁ ^ 5 = S₁ ^ 2 * S₁ ^ 3 := by ring
      have h₆ := mul_le_mul_of_nonneg_right hS2 (pow_pos w807230 3).le
      have h₇ : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) = 2 * 10 ^ 5 * (N * (N * R + 1)) := by ring
      rw [h₇, h₅]
      nlinarith only [h₁, h₆, pow_pos w807230 3]
    have h₁₀ := mul_le_mul_of_nonneg_right hb w702144
    linarith only [h₁₀]
  · have h₃ := dist_triangle4 (v.v311397 w599387).w219048 (v.v311397 w599387) (B.v311397 w599387) B
    have h₄ := dist_triangle (v.v311397 w599387).w219048 B Y
    rw [dist_comm (B.v311397 w599387) B] at h₃
    linarith only [h₃, h₄, d1, d2, w495259, hε, w729437, w740289, hdist, w262948, (one_div_pos.2 w807230).le]

end v477383

end w920300

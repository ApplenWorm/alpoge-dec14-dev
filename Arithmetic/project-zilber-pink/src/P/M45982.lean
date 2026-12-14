module
public import P.M44372
public import P.M45469
public import P.M84546
public import P.M36386
public import P.M14498

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.v088177

namespace w631726

private theorem w107259 {g : w566519} {L : ℕ} (t : v298554 g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.w274817 L) ∧
      t.w114037 L = ∑ d ∈ Finset.range n', v108763 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.w486241 hn hL
    refine ⟨p, hmono, hβ, fun d => ?_, hsum⟩
    obtain ⟨i, w935669, hpi⟩ := hi d
    rw [hpi, w566519.w274817, w566519.w400052]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast w935669) g.w890138.le)) g.w751549.le
  · push_neg at hL
    have h0 : t.w785716 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have w579418 : ∀ i, t.w785716 i = 0 := fun i => Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : v298554 g 0 :=
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.w486241 (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d => ?_, ?_⟩
    · obtain ⟨i, w802658, hpi⟩ := hi d
      have w069362 : i = 0 := by omega
      subst w069362
      rw [hpi, w566519.w274817, w566519.w400052]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.w751549.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.w890138.le))
    · rw [← hsum]
      funext m μ
      simp [v298554.w114037, v298554.w721853, w579418]

end w631726

theorem w679706 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : w222413 L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (g : w566519) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : v298554 g Lp),
      w.w911064 κ ω g Lp m h k Y ℓ S G wd → t.n ≤ 2 * m → w755899 κ ω m ℓ S wd (2 * m) q →
      w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => t.w114037 Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := w883580.Field.v690086.w279126 L hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω β g Lp m h k Y q inst ℓ S G wd t hR w147913 hB
  obtain ⟨p, hmono, w746267, hpj, hsum⟩ := w631726.w107259 t w147913
  have w275217 : c ≤ c + 31 := by omega
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hR.1.w219248.1
  have w351207 : (m : ℝ) ^ (40 * (c + 31)) ≤ S := hR.1.w414919
  have w122429 : (0 : ℝ) ≤ ℓ := le_trans (by norm_num) hR.1.w378657
  have w364097 : ℓ ≤ m := by
    have w321437 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.1.w378657]
    calc ℓ ≤ 200 * ℓ := by linarith
      _ ≤ (200 * ℓ) ^ (c + 31) := le_self_pow₀ w321437 (by omega)
      _ ≤ m := hR.1.w182705
  have hpr : 1 ≤ g.w400052 Lp := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Lp) g.w890138.le)
  have hX1 : 1 ≤ S * g.w400052 Lp := one_le_mul_of_one_le_of_one_le hS1 hpr
  have w101389 : S ^ (c + 31) ≤ g.β :=
    le_trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _) hR.1.w911430
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ hS1) w101389
  have w670198 : g.β ≤ g.w274817 Lp := le_mul_of_one_le_right (by linarith) hpr
  have w349536 : ∀ e ≤ 40 * (c + 31) + 2, g.w274817 Lp * (m : ℝ) ^ e ≤ wd := fun e he =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) (by linarith)) hR.1.w622578
  have w061372 : g.w274817 Lp ≤ wd := by simpa using w349536 0 (Nat.zero_le _)
  have w655779 : 1 ≤ wd := by linarith
  have w304552 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have w689356 : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
  have w840784 : ∀ d, p d * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := fun d =>
    mul_le_mul_of_nonneg_right ((hpj d).trans (w061372.trans w689356)) (by linarith)
  have hp0 : ∀ d, 0 ≤ p d := fun d => by linarith [w746267 d]
  have w058502 : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d =>
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (w840784 d) c).trans (pow_le_pow_right₀ hA1 w275217)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := by
    by_contra w713276
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    have h1 := ω.w654244
    rw [w713276, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have w160793 : (0 : ℝ) < (P0 : ℕ) := by exact_mod_cast P0.2.pos
  have w498202 : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (hR.1.thin P0 hP0).1.le
  have w722820 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) hR.1.w024252
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w078760 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have w142431 : Real.log q ≤ (m : ℝ) ^ 3 := by
    have w788689 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ w122429 w364097 2
    calc Real.log q ≤ m * ℓ ^ 2 := hB.2
      _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left w788689 (by linarith)
      _ = (m : ℝ) ^ 3 := by ring
  have w621600 : (m : ℝ) ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) w351207
  have w316344 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have w264161 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith
    have hmw : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le w304552 w655779
    have w184525 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      calc 4 * S = 4 * 1 * S := by ring
        _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmw (by norm_num)) (by linarith)
    exact h4.trans ((pow_le_pow_left₀ (by linarith) w184525 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have w325597 : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤
      g.w274817 Lp * (m : ℝ) ^ (40 * c + 2) := by
    have w271595 : (2 : ℝ) * m ≤ (m : ℝ) ^ 2 := by nlinarith
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ ∑ _d ∈ Finset.range (2 * m), g.w274817 Lp * (m : ℝ) ^ (40 * c) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ = g.w274817 Lp * ((2 * (m : ℝ)) * (m : ℝ) ^ (40 * c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ g.w274817 Lp * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w271595 (by positivity)) (by linarith)
      _ = g.w274817 Lp * (m : ℝ) ^ (40 * c + 2) := by ring
  rw [hsum]
  refine w883580.Field.v690086.w178017.v753664.v319936 (hc w ω β S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.w219248 ?_ ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ => hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  ·
    exact hR.2.2.trans (w364097.trans (le_self_pow₀ hm1 (by norm_num)))
  ·
    exact le_trans (by norm_num) (le_trans hm (le_self_pow₀ hm1 (by norm_num)))
  ·
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hm1 (by omega)) w351207
  ·
    exact w178017.w183439.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 w275217)) hR.2.1
  ·
    have w194575 : Real.log (2 * Y) ≤ 2 * m := by
      have hl : Real.log (2 * Y) ≤ Real.log (2 * (P0 : ℕ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) w160793.ne'] at hl
      have := Real.log_two_lt_d9
      linarith [hR.1.w278835 P0 hP0]
    push_cast
    calc 2 * (m : ℝ) * Real.log (2 * Y) ≤ 2 * m * (2 * m) :=
          mul_le_mul_of_nonneg_left w194575 (by linarith)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith
      _ ≤ (m : ℝ) ^ 40 := w078760
  ·
    push_cast
    have : (m : ℝ) ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) w351207
    nlinarith
  ·
    exact w195375.trans (w746267 0)
  ·
    intro d _
    have hpd : 0 < p d := by linarith [w746267 d]
    have w775088 : S * p (d + 1) / p d ≤ S * g.w400052 Lp := by
      rw [div_le_iff₀ hpd]
      have h1 : p (d + 1) ≤ g.w400052 Lp * p d :=
        calc p (d + 1) ≤ g.w274817 Lp := hpj _
          _ = g.β * g.w400052 Lp := rfl
          _ ≤ p d * g.w400052 Lp := mul_le_mul_of_nonneg_right (w746267 d) (by linarith)
          _ = g.w400052 Lp * p d := mul_comm _ _
      calc S * p (d + 1) ≤ S * (g.w400052 Lp * p d) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = S * g.w400052 Lp * p d := by ring
    calc (S * p (d + 1) / p d) ^ c ≤ (S * g.w400052 Lp) ^ c :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) w775088 c
      _ ≤ (S * g.w400052 Lp) ^ (c + 31) := pow_le_pow_right₀ hX1 w275217
      _ ≤ g.β := hR.1.w911430
      _ ≤ p d := w746267 d
  ·
    exact (w058502 _).trans hR.1.w024252
  ·
    exact (w058502 _).trans hR.1.w148463
  ·
    calc (Y : ℝ) ^ (2 * m) * (p (2 * m) * S) ^ c
        ≤ ((P0 : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) w498202 _) (w058502 _)
            (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _) (by positivity)
      _ ≤ q := hB.1 P0 hP0
  ·
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log w190203).symm
      _ ≤ Real.exp ((m : ℝ) ^ 40) := Real.exp_le_exp.mpr (w142431.trans w078760)
  ·
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · have hd : (Fintype.card w.D : ℝ) ≤ m := w.w284840.trans (hR.2.2.trans w364097)
      have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have w881253 : 0 ≤ Real.log q := Real.log_nonneg w094685
      calc (Fintype.card w.D : ℝ) * Real.log q ≤ m * (m : ℝ) ^ 3 :=
            mul_le_mul hd w142431 w881253 (by positivity)
        _ = (m : ℝ) ^ 4 := by ring
        _ ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) w351207
    calc 4 * ((P : ℕ) : ℝ) ^ (2 * m) * S ^ 20 = ((P : ℕ) : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul_of_nonneg_left w316344 (by positivity)
      _ ≤ q := hB.1 P hP
  ·
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ g.w274817 Lp * (m : ℝ) ^ (40 * c + 2) := w325597
      _ ≤ wd := w349536 _ (by omega)
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := w689356
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ G := hR.1.w014980
  ·
    have w938736 : S ^ 30 ≤ g.w274817 Lp :=
      ((pow_le_pow_right₀ hS1 (by omega)).trans w101389).trans w670198
    have hj1 : g.w274817 Lp ≤ g.w274817 Lp * (m : ℝ) ^ (40 * c + 2) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c + S ^ 30
        ≤ 2 * (g.w274817 Lp * (m : ℝ) ^ (40 * c + 2)) := by linarith
      _ ≤ m * (g.w274817 Lp * (m : ℝ) ^ (40 * c + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = g.w274817 Lp * (m : ℝ) ^ (40 * c + 3) := by ring
      _ ≤ wd := w349536 _ (by omega)
      _ ≤ m * wd := le_mul_of_one_le_left (by linarith) hm1
  ·
    push_cast
    have w789486 : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ w789486.ne',
        one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      have w728164 : (m : ℝ) ^ 39 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) w351207
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by
          rw [← mul_assoc, inv_mul_cancel₀ w789486.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left w728164 (by positivity)
    linarith

end w883580.Field.v690086

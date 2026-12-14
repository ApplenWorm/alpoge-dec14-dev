import P.M04602
import P.M11882
import P.M89658
import P.M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560
open NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

set_option maxHeartbeats 800000 in
theorem w297272 : w989547 := by
  intro w072617 house move w081356 metric gram finish order swap full aux w014570 A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c w654594 step
    w727026 Y₁ hY lift Z w024166
  obtain ⟨y, ⟨fin, w501155, hD⟩, rep⟩ := lift Z w024166
  obtain ⟨K, k, un⟩ : ∃ K k, w638772.w626514 L K k := ⟨_, _, w638772.w849280 hN⟩
  obtain ⟨w510753, w806956, w900502, errs, a, fact, w959806, w035295⟩ := w479627.w849280 hN
  have M := w072617 L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => w654594.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o w654594.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, w322436, hT, below, -, -, -, w276988⟩ := un.height
  obtain ⟨-, -, w616537, space⟩ := un.w456622
  obtain ⟨-, -, ex, x1, w955980⟩ := un.range
  have w855044 := hN.w883062.1
  have w441057 : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := w654594.w361913; omega)
  have w121314 : ∑ β, o β ≤ L.U := le_of_add_le_left w654594.sum
  have w514260 : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 w121314
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left w654594.card
  have w837908 := hN.w987722.1
  have w873955 := un.w286316.1
  have w310890 : 0 ≤ L.μ₁ := by linarith
  have w450000 := L.S.w963999
  have w942649 : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right w441057 (by linarith))
  have w125023 : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right w441057 w310890)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w002935 : ∀ p, L.π ≤ p → L.S.w889322 Z p :=
      fun p hp P hP => ((w081356 Z _ L.x w024166).1 L.S w654594.w641148 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.w987722).trans hp)⟩
  have w972648 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have w800205 : w113447 L.S (w308158 (o ∘ Equiv.swap α γ)) 0 = w113447 L.S (w308158 o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, w961391, -⟩ := un.norm (w113447 L.S (w308158 o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left w450000 (by exact_mod_cast Nat.one_le_of_lt w972648))
        (sq ▸ mul_le_mul_of_nonneg_right w514260 w450000)
  have obj : A.v011500 L.ρ L.top y := ⟨fin, w501155, hD.trans (below D c w654594.ht (by linarith))⟩
  have w744651 := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.v011500 L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.w135607 x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans w510753),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans w806956)⟩
  have w118672 : w932892 (w060389 1 (v987712 id Z)) Z L.π :=
    le_trans (show v780494 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [w080701.v780494]) w837908.le
  have w451665 : w673423 id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, w619630⟩ := w727026 Z w024166
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have w933174 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have w482450 : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.w569116 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.v011500 (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.v892529 0) ∧
            L.S.w710721 Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          w308158 (o ∘ Equiv.swap α γ)) (C.v892529 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q w828684 hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.v129527) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) w828684).ne')
      ((house _ 0).2.1.trans ((house (0 : A.v129527) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : v608917 P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.v129527) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (w155615 (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ w121314)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, w188269⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP w654594.order).1 _ w188269).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := w619630 (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (w933174 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ w024166.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP w654594.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨w943938, w054653⟩ := hC 0 (by simpa using (house (0 : A.v129527) 0).2.2.2.2.2.2.1 0 (2 * L.J)
                                            (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.v129527, w025540 (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.v129527)) w' = w' from
      fun w' => by funext β l; simp [w025540]] at w054653
    refine ⟨C, w943938, M.mono (M.and w054653 unit) (by linarith) fun P hP ⟨h, _, w188269⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ w188269).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have w812146 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun w277002 hb =>
    (mul_le_mul fact hb w277002 (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, w453781, w370594⟩ := w482450 1 one_pos
      (w812146 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', w177215⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) w453781.1
    (w453781.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) w370594
        (w002935 _ le_rfl) w024166.1 w118672 w451665 card
    (weights.trans (sum' ▸ w514260))
  have w460537 : L.S.w135607 y := low ⟨fin, w501155, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (w002935 _ (by linarith)) w460537
      (low obj') rep w177215 (by linarith)
  have w479669 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (w002935 _ (by linarith)) (low obj')
      (low obj') w177215 w177215 (by linarith)).2.2.1
  rw [prods _ order', w800205, abs_le] at prod
  rw [w800205, abs_le] at w479669
  rw [abs_le] at ny
  obtain ⟨q, w866407, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c w024166
    ⟨w654594.card, w654594.w641148, w654594.order, w654594.sum, le_trans (by simp) w654594.ht,
        le_of_add_le_right w654594.w361913⟩
    (by have := w654594.w361913; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    w619630 hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (w933174 v) (by positivity)).trans (w812146 (by positivity) ex)⟩) obj'
          (by linarith [w479669.2])
    one_ne_zero (by simpa using (house (0 : A.v129527) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans w955980)))
  have w087246 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have w085608 : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' w085608).2 (w812146 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (w087246.le.trans first) w087246
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' w085608] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' w085608.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp w085608).2 fact]
  have w246276 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have w239648 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨w681197, w305471⟩ := twist m m0
  obtain ⟨C, w149628, w070409⟩ := w482450 ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.w771921.1.w464261 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (w501155.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show w029595 C 0 ((q : ℕ) ^ 0) = C.v892529
      0 by rw [w029595, v166225.w569116.v892529, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have w801263 : L.S.w135607 (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono w510753, by
    rw [← A.w577488 _ 0, A.w179796, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans w806956⟩
  have w560302 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (w002935 _ (by linarith))
      ⟨w149628.1, w149628.2.1.mono w510753, w149628.2.2.trans w806956⟩
    w801263 w070409 (M.mono w177215 le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at w560302
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have w043798 : ∀ a : w354531, A.D (a • y) = A.D y := fun a => A.w316874 a fin
  have total := w014570 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact w305471 v
                   ((mul_le_mul_of_nonneg_right (w933174 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) w681197
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => w043798 _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : w530770 y.w219048 y'.w219048 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - w225675 y.w219048 ^ 2 + 2 *
      (5 * (L.U * L.ε)) * w225675 y.w219048 ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast w972648) w450000
    rw [← sq] at drop
    generalize w113447 L.S (w308158 o) 0 = r at drop small w961391 ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ w225675 y.w219048 by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have w758661 := mul_le_mul_of_nonneg_right (show w225675 y.w219048 ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have w993495 : L.S.v159054 ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.v892529 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.w630835 + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket w239648
    have b₂ := mul_le_mul_of_nonneg_right w246276 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long w450000
    have e : L.w630835 = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [w140411.w630835]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, w162562, w515904⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) w149628.1 height w070409 (w002935 _ le_rfl) w024166.1
    w118672 w451665 card (weights.trans (sum' ▸ w514260))
  refine ⟨x, w162562, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at w515904

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

variable {A : v166225} {n : ℕ}

private theorem w745576 {L : w140411 A n} (hL : L.v502187) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have w462571 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul w462571 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem w312673 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.h := by
  have := w745576 hL
  unfold w140411.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem w828236 {L : w140411 A n} (hL : L.v502187) : L.w630835 = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.w883062.1; omega : 0 < L.U)
  unfold w140411.w630835 w140411.h
  field_simp

private theorem w942303 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.w630835 := by
  rw [w828236 hL]
  exact mul_nonneg (by positivity) (w312673 hL)

private theorem w405455 (L : w140411 A n) : 0 ≤ L.ε := by
  unfold w140411.ε
  positivity

private theorem w837146 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.w456622.2.2.1

private theorem w464360 {L : w140411 A n} (hL : L.v502187) : 2 * L.J ≤ L.μ₁ := by
  have w513829 := w745576 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w462571 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) w462571
  linarith [hL.w456622.2.2.1]

private theorem w479142 (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → v936915} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.w710721 Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.w710721 Z w a y e' p' m' := by
  unfold v501792.w710721 v501792.w953472 v501792.w557519 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.w943592)),
    fun P hP w982678 => ⟨(hq P hP w982678).1, fun E hE => ((hq P hP w982678).2 E ?_).trans he⟩⟩
  unfold w395727 at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem w977628 (hb : w932280) {L : w140411 A n} (hL : L.v502187) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → v936915} {z : 𝒜 → ℝ} (w512847 : w931289 Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.w889322 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w462571 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have w595136 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.w987722.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x w512847).1 L.S hz P hP
  unfold w395727 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem w758627 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    w272303 (w308158 (n := n) o) (w308158 o') = w308158 (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : w140411 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.v129527} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem w515348 (hlb : w777329) (hL : L.v502187) (hw : ∀ P, w999350 P w) :
    L.w564828 z w 0 0 0 := by
  classical
  have h0 : w308158 (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [w308158]
  unfold w140411.w564828
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem w084974 (hlb : w777329) (hL : L.v502187) (h : L.w564828 z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.w564828 z w o D' c' := by
  classical
  unfold w140411.w564828 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.w963999
  have h2 := mul_le_mul_of_nonneg_right hc' (w942303 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (w312673 hL)
  linarith

private theorem w535512 (hlb : w777329) (hL : L.v502187) (h : L.w564828 z w o D c) :
    L.w564828 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold w140411.w564828 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have w462571 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right w462571 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have w313145 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.w630835 := by
    unfold w140411.w630835
    rw [le_div_iff₀ w313145]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [w312673 hL]

private theorem w354661 (hlb : w777329) (hL : L.v502187) (h : L.w564828 z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.w564828 z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold w140411.w564828 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [w308158, ho q.1 hq]

private theorem w349599 [DecidableEq σ] (w062960 : w669826) (hb : w932280) (w437290 : w567247)
    (hL : L.v502187) (h : L.w564828 z w o D c) (g : Matrix σ σ A.v129527) (ho : ∀ α, o α ≤ n)
    (w557112 : g.det ≠ 0) (w463900 : w370835 g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.w564828 z (g * Matrix.of w) o D (c + 1) := by
  unfold w140411.w564828 w140411.Lift v501792.w710721 v501792.w557519 at *
  intro Z w512847
  obtain ⟨y, ⟨w971534, w761905, w738747⟩, hr⟩ := h Z w512847
  have w887369 := w977628 hb hL w512847 hz hN
  refine ⟨y, ⟨w971534, w761905, ?_⟩, ?_⟩
  · push_cast
    linarith [w942303 hL, w312673 hL]
  · have hunit := (w062960 L.S).unit g.det L.J w557112 w463900
    refine (w062960 L.S).mono ((w062960 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [w464360 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, w636585⟩ := w887369 P hP
      refine ⟨(w437290 L.S P w E₀ o g hP hfr w636585.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(w437290 L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [w405455 L]

private theorem w782676 (hb : w932280) (hf : v419745) (w392376 : w566316) (hL : L.v502187)
    (h : L.w564828 z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.v129527) (hf' : Function.Injective f) (hw : ∀ α v, v489398 w α v = v489398 w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.w564828 (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨w007733, -, -, -, -, -, -, w101481, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, w072029⟩ := w439130.E.w730737
  unfold w140411.w564828 w140411.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := w101481 ∅ z
  have hV0 : w931289 V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, w883264])⟩
  have w072954 : w931289 (V ∘ f) (z ∘ f) 0 := w007733 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := w072029 (V ∘ f) Z' (z ∘ f) 0 0 w072954 hZ'
  obtain ⟨y, ⟨w971534, -, w738747⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.w630835 + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [w942303 hL, w312673 hL]
  have hrep : L.S.w710721 V w ((1 : ℝ≥0) • w308158 o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact w479142 _ hr le_rfl (by linarith [hL.w987722.1]) le_rfl
  have hoff : w932892 (w060389 g (v987712 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold w932892 at hg ⊢
    exact hg.trans (by linarith [hL.w987722.1])
  have w169735 : w673423 (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (w308158 o q : ℝ) ≤ L.U := (w392376 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (w308158 o) y g 1 _ _ _ one_pos w971534 hD
    hrep (w977628 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff w169735 hcard hsum
  refine ⟨y', hy', w479142 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [w405455 L]
  · push_cast
    linarith [w837146 hL]

private theorem w164952 (hlb : w777329) (hls : w700974) (hL : L.v502187) (h : L.w564828 z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.v129527} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.w564828 z' w' o' D' c')
    (w112801 : L.v364617 (Sum.elim z z') (w308158 (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.w630835) (c + c')) :
    L.w564828 (Sum.elim z z') (w286084 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨w007733, -⟩ := w439130.E.w730737
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.w883062.1; omega : 2 ≤ L.U)
  have h0 := w312673 hL
  have w755921 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.w630835 / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [w828236 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') w112801.w361913
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) w112801.w361913
  unfold w140411.w564828 at *
  intro Z w512847
  have w718250 : w931289 (Z ∘ Sum.inl) z 0 := w007733 Z (Sum.elim z z') 0 w512847 Function.Embedding.inl
  have w509380 : w931289 (Z ∘ Sum.inr) z' 0 := w007733 Z (Sum.elim z z') 0 w512847 Function.Embedding.inr
  obtain ⟨y₁, ⟨w284153, -, w565229⟩, -⟩ := h _ w718250
  obtain ⟨y₂, ⟨w367303, -, w702232⟩, -⟩ := h' _ w509380
  have n₁ := A.w285291 w284153
  have n₂ := A.w285291 w367303
  have hl₁ : L.Lift z w (w308158 o) (L.S.κ * D + c * L.w630835 + L.w630835 / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [w942303 hL]) le_rfl
  have hl₂ : L.Lift z' w' (w308158 o') (L.S.κ * D' + c' * L.w630835 + L.w630835 / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [w942303 hL]) le_rfl
  have e : L.S.κ * D + c * L.w630835 + L.w630835 / 2 + (L.S.κ * D' + c' * L.w630835 + L.w630835 / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.w630835 := by
    push_cast
    ring
  have w501082 := w112801
  rw [← e, ← w758627 o o'] at w501082
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [w755921 c hc])
    (by linarith [w755921 c' hc']) w501082 hl₁ hl₂
  rw [e, w758627 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z w512847
  push_cast
  linarith [w942303 hL]

theorem w632645 : w542945 := by
  intro w062960 _ hb hf hlb hls w392376 w437290 A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨w515348 hlb hL, fun h => ⟨fun _ _ hD hc => w084974 hlb hL h hD hc,
    w535512 hlb hL h,
    fun g ho w557112 w463900 hg hz hN => w349599 w062960 hb w437290 hL h g ho w557112 w463900 hg hz hN,
    fun f hf' ho => w354661 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => w782676 hb hf w392376 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ w112801 h' => w164952 hlb hls hL h h' w112801⟩⟩

end w439130.w906888.w682013.v992012

end

end

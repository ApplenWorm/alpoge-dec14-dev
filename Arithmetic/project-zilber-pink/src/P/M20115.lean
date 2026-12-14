import P.M44289
import P.M11882

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560
open NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

set_option maxHeartbeats 800000 in
theorem w297272 : w989547 := by
  intro w072617 house move w081356 metric gram finish order swap full aux w014570 A n L hN 𝒜 σ _ _ _ _ z w o α γ Y D c w654594 step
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
  have w942649 : c * L.ε + 5 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right w441057 (by linarith))
  have w125023 : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right w441057 w310890)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w002935 : ∀ p, L.π ≤ p → L.S.w889322 Z p := fun p hp P hP => ((w081356 Z _ L.x w024166).1 L.S w654594.w641148 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.w987722).trans hp)⟩
  have w972648 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _) ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have w800205 : w113447 L.S (w308158 (o ∘ Equiv.swap α γ)) 0 = w113447 L.S (w308158 o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, w961391, -⟩ := un.norm (w113447 L.S (w308158 o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left w450000 (by exact_mod_cast Nat.one_le_of_lt w972648)) (sq ▸ mul_le_mul_of_nonneg_right w514260 w450000)
  have obj : A.v011500 L.ρ L.top y := ⟨fin, w501155, hD.trans (below D c w654594.ht (by linarith))⟩
  have w744651 := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by push_cast; ring
  have low : ∀ {x : A.M.F}, A.v011500 L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.w135607 x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans w510753),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans w806956)⟩
  have w118672 : w932892 (w060389 1 (v987712 id Z)) Z L.π :=
    le_trans (show v780494 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [w080701.v780494]) w837908.le
  have w451665 : w673423 id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, w619630⟩ := w727026 Z w024166
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) = -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have w933174 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _) ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have w482450 : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.w569116 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.v011500 (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.v892529 0) ∧ L.S.w710721 Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          w308158 (o ∘ Equiv.swap α γ)) (C.v892529 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q w828684 hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.v129527) (2 * L.J) (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) w828684).ne')
      ((house _ 0).2.1.trans ((house (0 : A.v129527) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : v608917 P.1) ∧ ∀ β, IsUnit (P.2 (Function.update (1 : σ → A.v129527) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (w155615 (Function.update 1 γ m) w) _ (fun _ : Unit => γ) (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ w121314) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, w188269⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP w654594.order).1 _ w188269).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := w619630 (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (w933174 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ w024166.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP w654594.order).2 α γ _ _ m ne (by omega) (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨w943938, w054653⟩ := hC 0 (by simpa using (house (0 : A.v129527) 0).2.2.2.2.2.2.1 0 (2 * L.J) (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.v129527, w025540 (fun _ : Unit => γ) (fun _ => α) (fun _ => (0 : A.v129527)) w' = w' from
      fun w' => by funext β l; simp [w025540]] at w054653
    refine ⟨C, w943938, M.mono (M.and w054653 unit) (by linarith) fun P hP ⟨h, _, w188269⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ w188269).1 h₁)).smul (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one, one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have w812146 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y := fun w277002 hb =>
    (mul_le_mul fact hb w277002 (Real.exp_pos _).le).trans (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, w453781, w370594⟩ := w482450 1 one_pos (w812146 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', w177215⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _ (pos_iff_ne_zero.2 Kne) w453781.1
    (w453781.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) w370594 (w002935 _ le_rfl) w024166.1 w118672 w451665 card
    (weights.trans (sum' ▸ w514260))
  have w460537 : L.S.w135607 y := low ⟨fin, w501155, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (w002935 _ (by linarith)) w460537 (low obj') rep w177215 (by linarith)
  have w479669 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (w002935 _ (by linarith)) (low obj') (low obj') w177215 w177215 (by linarith)).2.2.1
  rw [prods _ order', w800205, abs_le] at prod
  rw [w800205, abs_le] at w479669
  rw [abs_le] at ny
  obtain ⟨q, w866407, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α) (fun _ => γ) y y' g t 1 Y c w024166
    ⟨w654594.card, w654594.w641148, w654594.order, w654594.sum, le_trans (by simp) w654594.ht, le_of_add_le_right w654594.w361913⟩
    (by have := w654594.w361913; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => Nat.eq_sub_of_add_eq step⟩ obj rep
    w619630 hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (w933174 v) (by positivity)).trans (w812146 (by positivity) ex)⟩) obj' (by linarith [w479669.2])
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
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans lo).trans
      (Real.exp_le_exp.2 hY)
  have w239648 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨w681197, w305471⟩ := twist m m0
  obtain ⟨C, w149628, w070409⟩ := w482450 ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.w771921.1.w464261 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (w501155.smul m) (by omega) (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show w029595 C 0 ((q : ℕ) ^ 0) = C.v892529 0 by rw [w029595, v166225.w569116.v892529, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have w801263 : L.S.w135607 (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono w510753, by
    rw [← A.w577488 _ 0, A.w179796, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans w806956⟩
  have w560302 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (w002935 _ (by linarith)) ⟨w149628.1, w149628.2.1.mono w510753, w149628.2.2.trans w806956⟩
    w801263 w070409 (M.mono w177215 le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at w560302
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have w043798 : ∀ a : w354531, A.D (a • y) = A.D y := fun a => A.w316874 a fin
  have total := w014570 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _ (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact w305471 v ((mul_le_mul_of_nonneg_right (w933174 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) w681197
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero, Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => w043798 _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : w530770 y.w219048 y'.w219048 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - w225675 y.w219048 ^ 2 + 2 * (5 * (L.U * L.ε)) * w225675 y.w219048 ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast w972648) w450000
    rw [← sq] at drop
    generalize w113447 L.S (w308158 o) 0 = r at drop small w961391 ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith) (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ w225675 y.w219048 by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) (zero_le_one.trans e1)
    have w758661 := mul_le_mul_of_nonneg_right (show w225675 y.w219048 ≤ L.U * L.S.lam by linarith [ny.2]) (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have w993495 : L.S.v159054 ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε), mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.v892529 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.w630835 + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket w239648
    have b₂ := mul_le_mul_of_nonneg_right w246276 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long w450000
    have e : L.w630835 = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [w140411.w630835]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, w162562, w515904⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _ (pos_iff_ne_zero.2 Kne) w149628.1 height w070409 (w002935 _ le_rfl) w024166.1
    w118672 w451665 card (weights.trans (sum' ▸ w514260))
  refine ⟨x, w162562, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at w515904

end w439130.w906888.w682013.v992012

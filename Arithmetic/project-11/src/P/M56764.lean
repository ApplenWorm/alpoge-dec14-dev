import P.M78262
import P.M80197
import P.M78089

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201)

private theorem w993482 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W} {η l : ℝ}
    (L : w057328 D η l) (j : ℕ) : v645221 L 0 j = L.G j := by
  cases j <;> rfl

private theorem w837667 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ v489123 η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem w391594 (w352537 : w826989) (w549977 : w794693) (w752974 : w827872) :
    w625417 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V w104601 hV
  have hs : w439130.w181769.w885911 s := w439130.w181769.w412563.1 w439130.w181769.w803629 s adm.ok
  obtain ⟨w978317, w576902, -, unit, w637306, w929421, -, -⟩ := w549977 adm
  obtain ⟨y, eqv, w305471, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have w513829 := hs.J
  have w160814 := hs.w900349
  have hbase : 1 ≤ s.v929462 n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V w104601 fun ω => (hV ω).trans (by
    exact_mod_cast v887503.w622667 hbase (by unfold ex; omega))
  have w916621 : (1 : ℝ) ≤ w226739 n a s := by exact_mod_cast w978317
  have hΘ : 1 ≤ w464261 a s := by linarith
  have hε0 : 0 < v874003 n a s := hs.w317451 _
  have hinv : (v594492 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w316566 : v874003 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : v874003 n a s ≤ √(v594492 s * v874003 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have w227212 : w464261 a s ^ j ≤ w464261 a s ^ n := pow_le_pow_right₀ hΘ hj
  have w966046 : 0 ≤ w464261 a s ^ j * √(v594492 s * v874003 n a s) := by positivity
  have w433214 : w464261 a s ^ j * √(v594492 s * v874003 n a s) * w464261 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right w227212 (Real.sqrt_nonneg (v594492 s * v874003 n a s))
    nlinarith
  have w076856 : 0 < w485201 s a := hs.w317451 a
  have w400209 : w485201 s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have w553300 : v594492 s ^ a * w485201 s a = 1 := by
    rw [w439130.w181769.w485201, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : w464261 a s * w485201 s a ^ 2 = v594492 s ^ 2 := by
    calc w464261 a s * w485201 s a ^ 2 = v594492 s ^ 2 * (v594492 s ^ a * w485201 s a) ^ 2 := by rw [w464261]; ring
      _ = v594492 s ^ 2 := by rw [w553300]; ring
  have hXE : w464261 a s ^ j * √(v594492 s * v874003 n a s) * 10000 ≤ w485201 s a ^ 2 := by
    have : w464261 a s ^ j * √(v594492 s * v874003 n a s) * v594492 s ^ 2 ≤ w485201 s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have w512981 : w464261 a s ^ j * v874003 n a s ≤ w464261 a s ^ j * √(v594492 s * v874003 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have w789970 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have w076789 : 100 ≤ w485201 s a * s.lam := by
    have := adm.ok.w358736 w789970
    rw [pow_succ] at this
    nlinarith
  have w260820 : w464261 a s ^ j ≤ s.lam := by
    rw [w464261, ← pow_mul]
    refine adm.ok.w358736 ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : w353565 10 s.J, (w838105 (w464261 a s ^ j * √(v594492 s * v874003 n a s) * s.lam) (fun E => s.w900349 • (T.low p).G j E) (y p) ∧
      (w838105 (w464261 a s ^ j * √(v594492 s * v874003 n a s) * s.lam) (y p) fun E => s.w900349 • v645221 (T.high p) (j - j) j E) ∧
      ∀ E, w369767 E → w225675 (w962033 (y p E)) ≤ 2 * (w464261 a s ^ j * v874003 n a s * s.lam)) →
      ∀ E, w369767 E → dist (y p E) (s.w900349 • (T.low p).G j E) ≤ 3 / 5 * w485201 s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, w993482] at up
    have w707163 : 0 ≤ v066965 s := by unfold v066965; positivity
    have w727716 : v066965 s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have w497236 : (2 : ℝ) / w226739 n a s ≤ 2 := div_le_self (by norm_num) w916621
    have w974735 : 0 ≤ v489123 (w311880 n a s) :=
      w837667 (add_nonneg w707163 (by positivity)) (show v066965 s + 2 / w226739 n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ v594492 s := (w439130.w181769.w989761 n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have w526400 : (j : ℝ) * v066965 s ≤ 1 :=
      calc (j : ℝ) * v066965 s ≤ v594492 s * (v594492 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) w707163
        _ = (v594492 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have w169351 := w752974 (T.high p) (T.low p) (w352537 adm p).2.2.1 (w352537 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' w974735).trans w929421)
      ((mul_le_mul_of_nonneg_left hs.w433810 (Nat.cast_nonneg j)).trans w526400) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (v489123 (w311880 n a s) - v489123 (v066965 s)) ≤ w485201 s a ^ 2 / 4 := by
      rcases le_total 0 (v489123 (w311880 n a s) - v489123 (v066965 s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans w637306
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.w900349 • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at w169351 ⊢
    rw [w160814] at w169351
    set X := w464261 a s ^ j * √(v594492 s * v874003 n a s)
    have w308160 : 0 ≤ s.lam := by linarith [sq_nonneg (v594492 s)]
    have hν : X * s.lam + 2 * (w464261 a s ^ j * v874003 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right w512981 w308160]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) w076856.le w400209]
    have h₂ : (X * s.lam + 2 * (w464261 a s ^ j * v874003 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (w464261 a s ^ j * v874003 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * w485201 s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 w966046]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * w485201 s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * w485201 s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (w485201 s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * w485201 s a ^ 2) := by linarith
        _ ≤ (3 / 5 * w485201 s a * s.lam) ^ 2 := by linarith [sq_nonneg (w485201 s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have w308160 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < v594492 s) (by linarith : (0 : ℝ) < v594492 s)]
  have w048902 : s.w900349 ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at w160814; linarith
  have w135209 : w439130.w181769.w076961 𝒮 (9 * w464261 a s ^ j * v874003 n a s + 9 * w464261 a s ^ j * v874003 n a s)
      (w464261 a s ^ j * v874003 n a s + 3 / 5 * w485201 s a) (s.w900349⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine w953472.mono (w953472.v873474 lift w305471) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (w551233.w185481 hj hE.1)
    rw [← (𝒮 p).w739804, w379801.w460046] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := w903466.v039638 s.w900349 (A.w420401 p.1 (s.w900349⁻¹ • u)) ((𝒮 p).v133105 ((𝒮 p).T.G j E))
    rw [v746865.w817772, smul_smul, mul_inv_cancel₀ w048902, one_smul, w160814, ← v746865.w817772, T.link p j] at h₃
    show dist _ ((𝒮 p).v133105 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) w308160
  have w238992 : w485201 s a ^ 2 ≤ w485201 s a := pow_le_of_le_one w076856.le w400209 two_ne_zero
  have w873707 : 100 * w485201 s a ≤ 1 := hs.w952470 adm.accuracy
  obtain ⟨G, hG, w073079⟩ := w439130.w181769.w412563.1 (w439130.w181769.w769984 (n := n) hA (le_refl 10) 1
    (w439130.w181769.v836415 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.w804817 _ hj E hE).2, w439130.w181769.w412563.1 (w439130.w181769.w003574 n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.w907751 _ hj).w252960 E hE).v463997⟩) w104601 (by linarith) (by linarith) (hu.smul hA s.w900349⁻¹) w135209
  have hti : s.w109547 1 * (w485201 s a * s.lam) = w485201 s a := by
    rw [show s.w109547 1 * (w485201 s a * s.lam) = w485201 s a * (s.lam * s.w109547 1) by ring, hs.w424891, mul_one]
  have w829122 := mul_le_mul_of_nonneg_left w076789 (hs.w606793 1).le
  refine ⟨G, hG.mono le_rfl ?_, w073079.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, w160814]
  calc s.lam⁻¹ * (3 * w464261 a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.w641148]
    _ = s.lam ^ 256 := by ring
end w439130.E.w999802

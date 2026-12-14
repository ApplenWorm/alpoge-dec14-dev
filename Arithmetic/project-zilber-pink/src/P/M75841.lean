import P.M33635
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.V
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134
open W (w093127 w039537 v699051 w748115 w921278 w739545 w467740 w409063 w225675 w997872 w056596 w770704)
open w964983 (v930430 v376252 w731612 w379299)

def w753229 : Prop := w741866 fun c D => ∀ t z y k f (r ε : ℝ) (m : ℕ), w926680.v601406 D t z → y ∈ w409063 D t → D.w750543 f → (∀ x ∈ w409063 D t, w225675 D k f x ≤ 1) →
  c * v974390 D z y ≤ 1 → 0 < r → r ≤ 1 → (∀ x ∈ w409063 D t, w056596 D r x z → w225675 D k f x ≤ ε) →
    w225675 D k f y ≤ 2 * (2 ^ (c * k) * ε) / r ^ m + 2 ^ (c * k) / 2 ^ m
theorem w525304 (w595371 : w738794) (nm : w181703) (w562521 : w786125) (w881442 : w485109) : w753229 := fun n => by
  obtain ⟨⟨c₀, -, h0⟩, c₁, c1, h1⟩ := nm n, w562521 n
  refine ⟨16 * c₁ + c₀, by omega, fun D hn t z y k f r ε m w136914 hy hf b hc w575353 r1 hε => ?_⟩
  obtain ⟨d, -, -, β, χ, ch⟩ := h1 D hn t z w136914
  have w617143 := w136914.2.2.2
  have d0 : 0 ≤ v974390 D z y := w842308 w617143 _
  have d1 : c₁ * v974390 D z y ≤ (1 / 4) ^ 2 := by push_cast at hc; nlinarith [mul_nonneg c₀.cast_nonneg d0]
  obtain ⟨a, a1, rfl⟩ := ch.w069986.2 y hy (by linarith)
  have p0 := (ch.pt 0 (Metric.mem_ball_self one_pos)).2.2
  simp only [ch.w069986.1, zero_sub, norm_neg] at p0
  have a2 : ‖a‖ ≤ 1 / 4 := (le_abs_self _).trans (abs_le_of_sq_le_sq ((p0 a a1).1.trans d1) (by norm_num))
  have s1 : ∀ s : ℂ, ‖(4 * s) • a‖ ≤ ‖s‖ := fun s => by
    rw [norm_smul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg s]
  have s2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, (4 * s) • a ∈ Metric.ball (0 : Fin d → ℂ) 1 := fun s h =>
    mem_ball_zero_iff.2 ((s1 s).trans_lt (mem_ball_zero_iff.1 h))
  have w624511 : ∀ ρ ≤ 1, ∀ s ∈ Metric.ball (0 : ℂ) ρ, v974390 D z (χ ((4 * s) • a)) ≤ ρ ^ 2 := fun ρ h s o =>
    (p0 _ (s2 s (Metric.ball_subset_ball h o))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ((s1 s).trans (mem_ball_zero_iff.1 o).le) 2)
  have w499379 : ∀ g, D.w750543 g → DifferentiableOn ℂ (fun s : ℂ => g (χ ((4 * s) • a))) (Metric.ball 0 1) := fun g h => by
    obtain ⟨φ, w143137, w864767⟩ := ((w595371 D z w617143).1 g).1 h
    exact (w143137.comp (f := fun s : ℂ => β ((4 * s) • a)) (by fun_prop) fun s o => ⟨_, (ch.pt _ (s2 s o)).1.1, (ch.pt _ (s2 s o)).2.1⟩).congr
      fun s o => (w864767 _ (ch.pt _ (s2 s o)).1.1).trans (congrArg φ (ch.pt _ (s2 s o)).2.1)
  have q : ∀ s ∈ Metric.ball (0 : ℂ) 1, w225675 D k f (χ ((4 * s) • a)) ≤ ‖w321856 D k f z (χ ((4 * s) • a))‖ ∧
      ‖w321856 D k f z (χ ((4 * s) • a))‖ ≤ 2 ^ ((16 * c₁ + c₀) * k) * w225675 D k f (χ ((4 * s) • a)) := fun s o => by
    have x1 := (ch.pt _ (s2 s o)).1.1
    have w838305 := w624511 1 le_rfl s o
    generalize χ ((4 * s) • a) = x at *
    have w862646 : 0 ≤ v974390 D z x := w842308 w617143 _
    obtain ⟨n1, w570428, w074350, -⟩ := h0 D hn x x1 z w617143
    have w809400 : w687699 D x z ^ k ≤ 1 := pow_le_one₀ n1.le ((le_mul_of_one_le_right n1.le (le_add_of_nonneg_right (by positivity))).trans w570428)
    have w888237 : 1 ≤ 2 ^ (16 * c₁ + c₀) * w687699 D x z := w074350.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ one_le_two (by omega))) n1.le))
    have w539055 := one_le_pow₀ (n := k) w888237
    have w892391 : w687699 D x z ^ k ≤ √(w687699 D x z ^ k) := (Real.le_sqrt' (pow_pos n1 k)).2 (by nlinarith [pow_pos n1 k])
    rw [mul_pow, ← pow_mul] at w539055
    rw [w938658 D k f x z ((w595371 D z w617143).2.2.1 x x1).2.1 (norm_pos_iff.2 ((w595371 D z w617143).2.2.1 z w617143).2.1), mul_left_comm]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 w809400), le_mul_of_one_le_right (norm_nonneg _) (w539055.trans (by gcongr))⟩
  have := (q (1 / 4) (by norm_num)).1.trans (w881442 m (fun s => w321856 D k f z (χ ((4 * s) • a))) r _ _
    (((w499379 f hf).mul ((w499379 _ (w609422 D (w964983.w595371 D z))).pow k)).div_const _) w575353 r1
    (fun s o => (q s o).2.trans (mul_le_of_le_one_right (by positivity) (b _ (ch.pt _ (s2 s o)).1)))
    (fun s o => (q s (Metric.ball_subset_ball r1 o)).2.trans (mul_le_mul_of_nonneg_left (hε _ (ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1
      ⟨(ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1.1, w624511 r r1 s o⟩) (by positivity))) (1 / 4) (by norm_num))
  rwa [mul_one_div_cancel (by norm_num : (4 : ℂ) ≠ 0), one_smul] at this
theorem w923779 (X Y B k k₀ : ℕ) (h : X ≤ k₀) : ∃ M : ℕ, 2 ≤ M ∧ k ≤ M ∧ (M : ℝ) ≤ k₀ + k + Real.log (B + Y + 2) + 2 ∧
    X + Y + B + k + k₀ + 2 ≤ 2 ^ (3 * M) := by
  have h1 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (B + Y + 2)
  have h2 := Nat.pow_log_le_self 4 (show B + Y + 2 ≠ 0 by omega)
  generalize Nat.log 4 (B + Y + 2) = μ at *
  have h3 : (μ : ℝ) ≤ Real.log (B + Y + 2) := (Real.le_log_iff_exp_le (by positivity)).2 (by
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_d9]) μ).trans (by exact_mod_cast h2))
  refine ⟨k₀ + k + μ + 2, by omega, by omega, by push_cast; linarith, ?_⟩
  have h4 : 4 ^ μ.succ ≤ 2 ^ (2 * (k₀ + k + μ + 2)) := by rw [pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h5 := Nat.lt_two_pow_self (n := 2 * (k₀ + k + μ + 2))
  have w911673 := Nat.pow_le_pow_right two_pos (show 2 * (k₀ + k + μ + 2) + 1 ≤ 3 * (k₀ + k + μ + 2) by omega)
  omega
theorem w145241 (cn : w731612) (w595371 : w738794) (nm : w181703) (w562521 : w786125) (w881442 : w485109) (w377640 : w335350) (w361913 : w008321) (dec : w024916) (w994276 : w770704) (w794211 : w642604)
    (w341556 : w937025) (w261767 : w040726) : w864901 := fun D₀ y₀ t₀ C₀ n => by
  classical
  obtain ⟨⟨w010438, _, -, hB⟩, ⟨cN, _, -, hN⟩, ⟨w930378, hD⟩, ⟨w591178, hC⟩, ⟨w593578, hP⟩, ⟨w809109, hL⟩, ⟨w752463, -, hO⟩, w441057, -, hU⟩ :=
    w261767 D₀ y₀ t₀ C₀ n, w341556 D₀ y₀ t₀ C₀ n, dec n, w361913 n, w917848 w794211 n, w994276 n, w525304 w595371 nm w562521 w881442 n, nm n
  obtain ⟨c₁, p1⟩ : w497977 fun W => (W + (W ^ cN * 2 ^ w441057 + W ^ w010438)) ^ w593578 + W := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨a, p2⟩ : w497977 fun W => (w809109 * W + 1) * ((W + 1 + (W ^ w010438 + W ^ cN + w752463 + 1)) ^ w591178 + 3) ^ w593578 + (W + (W + 1 + W ^ w010438) ^ w930378) := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  obtain ⟨c₂, w042049⟩ : w497977 fun M => (3 * M * a + 1) * (w752463 * M + 3 * M * a * (cN * M) + 2 + 1) := by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c₁ + c₂, (), trivial, fun D ι X t s hn b E B k₀ hk => ?_⟩
  have hX := b.2.2.2.2.1
  replace hk := (p1 _ (by omega)).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hk)
  dsimp only at hk
  obtain ⟨-, w277002, -, w747348⟩ := hB D ι X t s hn b E
  obtain ⟨B', eB⟩ : ∃ B', B' = (X + B + 2) ^ w010438 + (X + 2) ^ cN + w752463 + 1 := ⟨_, rfl⟩
  obtain ⟨S, s1, s2⟩ := hC D X hn s hX _ 1 B' (w441847 D)
  obtain ⟨u, u1, w780697, w991243⟩ := hP D X hn s hX ((X + 2) ^ cN * 2 ^ w441057 + (X + 2) ^ w010438) k₀ ((insert (w039537 ι y₀) (S.image (·.2))).filter
    (w739545 D _)) (fun y m => (Finset.mem_filter.1 m).2) ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hk))
  have w624511 := (Finset.card_filter_le (insert (w039537 ι y₀) (S.image (·.2))) (w739545 D ((X + 2) ^ cN * 2 ^ w441057 + (X + 2) ^ w010438))).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans s1)))
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at w991243
  generalize Finset.card _ = N at w991243 w624511
  refine ⟨u, ⟨u1, _, w277002.1, w385314 (w991243 _ ⟨.inl rfl, w526998 w277002 (by omega)⟩)⟩, w780697, fun Γ Y k f C i l L w384715 h => ?_⟩
  obtain ⟨w674330, w399631, w514551⟩ := (w747348 i).2.2.2.2 B l w384715
  refine ⟨w236842 cn w595371 nm w377640 w361913 dec s L w674330 w514551 h (by omega) u1 w780697, fun w450000 hC => ?_⟩
  rcases le_or_gt C 0 with C0 | C0
  · obtain ⟨_, y, m, -⟩ := hC.nonempty
    exact ⟨y, m, C0.trans (mul_nonneg (Real.exp_pos _).le (w801086 _ _ _ _))⟩
  obtain ⟨g1, x, x1, w838305⟩ := v370353 hC C0
  have g := w184853 h ((C⁻¹ : ℝ) : ℂ)
  have w456816 := of_not_not fun n => ((hD D X hn s hX Γ Y l _ k 1 _ L w674330 w399631 w514551 w450000 g g1 x x1 n).trans w755921).not_gt w838305
  obtain ⟨y, w223984, y2, w501625⟩ := hN D ι X t s hn b E B _ k _ w450000 g.1.1 i l w384715 x x1 g1 w456816
  obtain ⟨γ, w674276, p, w087246, w105579, w358612, w862949⟩ := s2 l y w674330 (w278755 w514551 (by omega)) w223984.2 (w526998 y2 (by omega))
  have w780643 := (D.w499190 3).inv_mem w674276
  have w617143 := w676366 w780643 (w989168 w105579) ⟨w862949.1, w358612⟩
  have w020316 : w752463 * v974390 D (v089970 γ⁻¹ p.2) y ≤ 1 := by
    rw [((w595371 D _ w617143.1).2.2.1 y w223984.1).2.2.1, ← w268179 w674276, ← w964983.P.w963817, mul_inv_cancel, w964983.P.v834731]
    refine (mul_le_mul_of_nonneg_left w862949.2 w752463.cast_nonneg).trans ?_
    rw [_root_.one_div_pow, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast (show w752463 ≤ B' by omega).trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
  have w209388 := w991243 p.2 ⟨.inr ⟨p, w087246, rfl⟩, w526998 (T := (X + 2) ^ cN * 2 ^ w441057) ⟨w862949.1, fun v o => ((w367788 w674276 y2).2 v o).trans (by
    have w := (hU D hn _ (w893910 (v905798 w674276) w223984.1) _ w862949.1).2.2.2.1 (w729349 (w684624 v))
    have w247127 := w290344 w862949
    have w187560 := w842308 w862949.1 (w729349 (w684624 v))
    rw [((w595371 D _ w862949.1).2.2.1 _ (w893910 (v905798 w674276) w223984.1)).2.2.1] at w
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right ?_ w187560)) (Nat.cast_nonneg _)
    push_cast
    gcongr)⟩ (by omega)⟩
  rw [← w191001 cn w780643 w862949.1 (w492203 u1 w780643 w862949.1)] at w209388
  generalize v089970 γ⁻¹ p.2 = z at w617143 w020316 w209388
  obtain ⟨M, m1, w066881, w894543, w258653⟩ := w923779 X Y B k k₀ (by omega)
  have hW := (p2 _ (by omega)).trans (Nat.pow_le_pow_left w258653 a)
  have hM := w042049 M m1
  rw [← pow_mul] at hW
  dsimp only at hW hM
  generalize 3 * M * a = J at hW hM
  have r1 := Nat.pow_le_pow_left (show X + B + 2 ≤ X + Y + B + k + k₀ + 2 by omega) w010438
  have r2 := Nat.pow_le_pow_left (show X + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cN
  have w080042 : (w809109 * k₀ + 1) * (N + 2) ^ w593578 ≤ 2 ^ J := le_trans (Nat.mul_le_mul (by gcongr; omega) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (w624511.trans (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) _))) 2) _)) ((Nat.le_add_right _ _).trans hW)
  have w773159 : X + 2 + (X + Y + (X + B + 2) ^ w010438 + k + 1 + 2) ^ w930378 ≤ 2 ^ J :=
    le_trans (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) ((Nat.le_add_left _ _).trans hW)
  generalize (X + Y + (X + B + 2) ^ w010438 + k + 1 + 2) ^ w930378 = Z at w773159 w501625
  generalize (N + 2) ^ w593578 = H at w080042 w209388
  obtain ⟨m, em⟩ : ∃ m, m = w752463 * k + J * (cN * k) + 2 := ⟨_, rfl⟩
  have w126696 : (2 : ℝ) ^ ((J + 1) * (m + 1)) ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ (c₁ + c₂)) := by
    refine (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le
      (Real.exp_le_exp.2 (le_trans ?_ (pow_le_pow_left₀ M.cast_nonneg w894543 _))))
    exact_mod_cast le_trans (by rw [em]; gcongr) (hM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
  have w828684 : (0 : ℝ) < 2 ^ J := by positivity
  by_contra! H
  have := hO D hn _ z y k _ (1 / 2 ^ J) (1 / (2 * 2 ^ m * (2 ^ J) ^ m)) m ⟨w425014 w674330, w665867 w399631, w617143.2, w617143.1⟩ w223984 g.1.1 g1 w020316 (by positivity)
    ((div_le_one w828684).2 (one_le_pow₀ one_le_two)) fun x x1 w838305 => by
      have v1 := (abs_le.1 (hL D hn _ _ _ _ (w425014 w674330) (w665867 w399631) u1.1.1 (by omega) (by positivity) (fun y m => w780697 y m.1) x x1 z w617143 w838305)).1
      have v2 := (mul_le_mul_of_nonneg_right w126696 (w801086 _ _ _ _)).trans_lt (H x x1)
      have v3 : ((w809109 : ℝ) * k₀ + 1) * 1 ≤ 2 ^ J * w225675 D k₀ u z := (mul_le_mul_of_nonneg_left w209388 (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast w080042) (w801086 _ _ _ _)))
      have w490815 := mul_le_mul_of_nonneg_left v1 w828684.le
      rw [mul_neg, mul_one_div, mul_div_cancel₀ _ w828684.ne', mul_sub] at w490815
      have w269817 := mul_le_mul_of_nonneg_right (show 1 ≤ 2 ^ J * w225675 D k₀ u x by linarith) (w801086 D k f x)
      rw [w578968 C0, div_le_div_iff₀ C0 (by positivity), one_mul]
      refine le_trans ?_ v2.le
      rw [w387677, show ∀ a b : ℝ, 2 ^ ((J + 1) * (m + 1)) * (a * b) = 2 ^ J * a * b * (2 * 2 ^ m * (2 ^ J) ^ m) from fun a b => by ring]
      gcongr
      linarith
  have e : (2 : ℝ) ^ m = 2 ^ (w752463 * k) * (2 ^ J) ^ (cN * k) * 4 := by rw [em]; ring
  refine (w838305.trans_le (w501625.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (b := 2 ^ J) ?_ _) this (w801086 _ _ _ _)
    (by positivity)))).ne' ?_
  · exact_mod_cast le_trans (by omega) w773159
  · rw [e, _root_.one_div_pow]
    field_simp
    norm_num
end w581521.w569026.V

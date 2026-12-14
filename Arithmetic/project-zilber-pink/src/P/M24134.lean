import P.M72091
import P.M34702
import P.M32906

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.Ab
open Matrix Complex w581521.L w581521.w063846 w581521.H Metric
open w581521.v783488 (w207321 w541248)
open w810138.w527224 (w488775 w175802 w180132 w080124)
open w810138.w527224.G (w006661 w001993 w021302)
variable {g : w207321}

theorem v870094 (w525304 : w810138.w527224.w753229) {k n : ℕ} {a b : w901829 g} {f : w541248 g → ℂ} {M : ℝ} {Z : Finset ℂ} (ha : a.v014755)
    (hf : DifferentiableOn ℂ f g.X) (s : w175802 v393366 k a b) (hM : ∀ w ∈ g.X, ‖f w‖ ≤ M)
    (w512847 : ∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) (hn : n * 2 ^ k ≤ Z.card) :
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n := by
  obtain ⟨x, rfl, rfl, hx⟩ := s
  have h2 := fun (e : w901829 g) (o : e.v014755) => w525304 (fun t => f (e.β t)) e.c e.R M o.1 (hf.comp o.2.1.differentiableOn o.2.2)
    fun t ht => hM _ (o.2.2 (closedBall_subset_ball (half_lt_self o.1) ht))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (ha.2.2 (mem_ball_self ha.1)))
  have h3 : ∀ i j, i + j = k → ∀ t ∈ closedBall (x i).c ((x i).R / 18), ‖f ((x i).β t)‖ ≤ M * (1 / 4) ^ (n * 2 ^ j) := by
    intro i
    induction i with
    | zero =>
      intro j hj t ht
      obtain rfl : j = k := by omega
      exact ((h2 _ ha).2 Z w512847 t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) M0)
    | succ i ih =>
      intro j hj t ht
      obtain ⟨a1, a2, a3, w560602, w531508⟩ := hx i (by omega)
      have w747348 := a1.1
      have w583709 := a2.1
      have w462446 := a3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have w810668 := (abs_le.1 w560602).1
      have w623347 : t ∈ closedBall (x i).c ((x i).R / 6) := by
        have := dist_triangle_right t (x i).c (x (i + 1)).c
        rw [mem_closedBall] at ht ⊢
        rw [dist_eq_norm (x i).c] at this
        linarith
      have w355749 := (h2 _ a1).1 _ (ih (j + 1) (by omega)) t w623347
      rw [← w531508 ⟨closedBall_subset_ball (by linarith) w623347, closedBall_subset_ball (by linarith) ht⟩]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (w355749.trans_eq ?_)
      rw [pow_succ 2 j, ← mul_assoc, pow_mul]
      ring
  exact fun t ht => by simpa using h3 k 0 rfl t ht

theorem v952775 (c₀ n K : ℕ) : ∃ p c : ℕ, K ≤ p ∧ ∀ Y R : ℝ, 2 ≤ Y → Real.exp (-Y) ≤ R → ∃ J Q : ℕ, 0 < Q ∧ J ≤ Q ∧
    (J : ℝ) / Q ≤ R / 18 ∧ (3 * Real.exp Y ^ p) ^ n * (Real.exp Y ^ p) ^ 4 ≤ J ∧ (Y + Real.log Q) ^ c₀ ≤ Y ^ c ∧
      (Y + Real.log Q) ^ c₀ * Real.exp Y ^ K ≤ Real.exp Y ^ p := by
  obtain ⟨m, hm⟩ := w180132 (c₀ * (n + 4)) ((K + c₀) * (n + 4) + n + 6)
  obtain ⟨p, hp⟩ : ∃ p, p = (m + 1) * c₀ + K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (p + 1) * n + p * 4 := ⟨_, rfl⟩
  have w293545 : (d + 6 : ℝ) ≤ 2 ^ m := by
    have : d + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hd, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c, hc⟩ := w021302 ((d + 6) ^ c₀) c₀
  refine ⟨p, c, by omega, fun Y R hY hR => ?_⟩
  have e0 := Real.add_one_le_exp Y
  have e1 : 1 ≤ R * Real.exp Y := (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] : Real.exp (-Y) * Real.exp Y = 1).ge.trans
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos Y).le)
  have w669257 := (Real.exp_pos _).trans_le hR
  have e2 : ∀ x : ℝ, 0 < x → x ≤ Real.exp Y ^ (4 + (d + 1)) → Y + Real.log x ≤ (d + 6) * Y := fun x x0 h => by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp x0] at h
    push_cast at h
    linarith
  generalize Real.exp Y = E at *
  have w465394 : 0 < E := by linarith
  have w087246 := Nat.le_ceil (18 * E)
  have q0 : 0 < ⌈18 * E⌉₊ := Nat.ceil_pos.2 (by positivity)
  have w847787 : 0 < ⌈E ^ d⌉₊ := Nat.ceil_pos.2 (by positivity)
  have a := pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _))
    (e2 (⌈18 * E⌉₊ * ⌈E ^ d⌉₊ : ℕ) (Nat.cast_pos.2 (mul_pos q0 w847787)) (by
      have a1 := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have a2 := (Nat.ceil_lt_add_one (show 0 ≤ E ^ d by positivity)).le
      have a3 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have w560602 : 1 ≤ E ^ d := one_le_pow₀ (by linarith)
      rw [pow_add, Nat.cast_mul, pow_succ E 3, pow_succ E d]
      exact mul_le_mul (by nlinarith) (by nlinarith) (Nat.cast_nonneg _) (by positivity))) c₀
  refine ⟨⌈E ^ d⌉₊, _, mul_pos q0 w847787, Nat.le_mul_of_pos_left _ q0, ?_, le_trans ?_ (Nat.le_ceil _),
    a.trans ((mul_pow _ _ _).trans_le (hc Y hY)), ?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.2 (mul_pos q0 w847787)), Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
  · rw [hd, pow_add E, pow_mul E, pow_mul E, pow_succ' E p]
    gcongr
    linarith
  · rw [hp, pow_add E, pow_mul E, pow_succ E m]
    exact mul_le_mul_of_nonneg_right (a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul
      (w293545.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith) (by positivity)) _)) (by positivity)

theorem w902116 : w753555 := fun w924829 w525304 eq ch w314679 w941228 w436702 D c₀ => by
  obtain ⟨w879939, hE⟩ := eq D
  obtain ⟨cH, hH⟩ := ch D
  obtain ⟨w593578, hP⟩ := w314679 D
  obtain ⟨cF, hF⟩ := w941228 D
  obtain ⟨c₂, h₂⟩ := w436702 D
  obtain ⟨K, hK⟩ : ∃ K, K = (cH + 1) * (2 * c₂ + 2) := ⟨_, rfl⟩
  obtain ⟨p, c, hp, hn⟩ := v952775 c₀ (Fintype.card (Fin D.n) * Fintype.card (Fin D.n)) (K * (w879939 + 1) * (w593578 + 1) + (2 * cF + 1 + c₂))
  refine ⟨c, fun g R Γ 𝒯 A a Y ⟨hY, F, gen, ⟨ok, c0, hR, mem⟩, ⟨k, hk, hch⟩, w596958⟩ hb => ?_⟩
  obtain ⟨J, Q, w828684, w755196, n1, w570428, w074350, w809400⟩ := hn Y a.R hY hR
  have w731930 : ∀ j : ℕ, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → (2 : ℝ) ^ ((cH + 1) * (j + 1)) ≤ Real.exp Y ^ K := fun j h => by
    refine (w810138.w527224.w557516.w217594 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hK]
    push_cast
    rw [mul_assoc]
    gcongr
  have e0 := Real.add_one_le_exp Y
  generalize Real.exp Y = E at *
  have up : ∀ {i j : ℕ}, i ≤ j → E ^ i ≤ E ^ j := pow_le_pow_right₀ (by linarith)
  have K1 : 1 ≤ K := hK ▸ Nat.mul_pos (by omega) (by omega)
  have w926895 : ∀ {j : ℕ}, 1 ≤ j → E ≤ E ^ j := fun h => (pow_one E).ge.trans (up h)
  have p1 : K * (w879939 + 1) ≤ p := by nlinarith [Nat.zero_le (K * (w879939 + 1) * w593578)]
  have p2 : K ≤ K * (w879939 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have E2 : 2 ≤ E := by linarith
  have w643057 : 2 ≤ E ^ p := E2.trans (w926895 (by omega))
  have w669257 := ok.1
  have w214124 : ∀ {b : w901829 g}, b.v014755 → ∀ t ∈ closedBall b.c (b.R / 18), b.β t ∈ g.X := fun o t h =>
    o.2.2 (closedBall_subset_ball (by linarith [o.1]) h)
  have cc : a.c ∈ closedBall a.c (a.R / 18) := mem_closedBall_self (by linarith)
  have w513829 : ∀ (j : ℕ) b, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → w175802 v393366 j a b → ∀ t ∈ closedBall b.c (b.R / 18),
      ‖R.pt false (b.β t)‖ ≤ E ^ (K * (w879939 + 1)) ∧ ∀ γ ∈ D.w499190 3, R.pt false (b.β t) = v089970 γ (R.pt false (a.β a.c)) →
        w488775 (E ^ p) γ.1 ∧ w488775 (E ^ p) γ⁻¹.1 := fun j b h s t ht => by
    obtain ⟨o, q⟩ := (hH g R j a ok).1 b s
    have := (((hE _ (R.mem false _ (w214124 ok _ cc)).1).2 _ (R.mem false _ (w214124 o t ht)).1).2 _
      (q t (closedBall_subset_closedBall (by linarith [o.1]) ht) false)).2 (E ^ K) (E2.trans (w926895 K1))
      ((pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ cH.le_succ)).trans (w731930 j h)) (c0 ▸ hb.trans (w926895 K1))
    have l := Nat.mul_le_mul_left K w879939.le_succ
    rw [← pow_mul] at this
    exact ⟨this.1.trans (up l), fun γ m e => (this.2 γ m e).imp (w006661 · (up (l.trans p1))) (w006661 · (up (l.trans p1)))⟩
  have c2 : (0 : ℝ) ≤ c₂ := c₂.cast_nonneg
  have h0 := w513829 0 a (by push_cast; nlinarith) ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have le : ∀ j < J, (j : ℝ) / Q ≤ a.R / 18 := fun j h =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 h.le) Q.cast_nonneg).trans n1
  have nb : ∀ j < J, (j : ℂ) / Q ∈ closedBall a.c (a.R / 18) := fun j h => by
    rw [c0, mem_closedBall_zero_iff, norm_div, norm_natCast, norm_natCast]
    exact le j h
  have key : ∀ j < J, ∃ v, w488775 (E ^ p) v ∧ ∃ U N, w261936 D U (R.pt false (a.β (j / Q))) ∧ D.v547096 U N v ∧ (N : ℝ) ≤ Y ^ c :=
    fun j h => by
    obtain ⟨N, ⟨U, a1, a2, a3⟩, w560602⟩ := w596958 j Q w828684 (h.le.trans w755196) (by linarith [le j h])
    obtain ⟨v, w573381⟩ := ((w924829 D U _ (w115923 a1)).2.1 N).1 a3
    refine ⟨v, w006661 ((hP U _ N v (w115923 a1) w573381).1 _ (E2.trans (w926895 (K1.trans p2))) (h0 _ (nb j h)).1) (le_trans ?_ w809400),
      U, N, ⟨a1, a2⟩, w573381, w560602.trans w074350⟩
    rw [← pow_mul]
    exact mul_le_mul w560602 (up ((Nat.mul_le_mul_left _ w593578.le_succ).trans (Nat.le_add_right _ _))) (by positivity)
      (N.cast_nonneg.trans w560602)
  choose! v w573381 using key
  obtain ⟨w, P, w087246, w105579⟩ : ∃ (w : w427199 D.n ℤ) (P : Finset ℕ), (E ^ p) ^ 4 ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    w080124 J v _ _ (by linarith) (by positivity) (fun j h => (w573381 j h).1) w570428
  obtain ⟨i, hi⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) w087246))
  obtain ⟨w997307, rfl⟩ := w105579 i hi
  obtain ⟨w462446, U, N, u1, w780697, w991243⟩ := w573381 i w997307
  have τ := mem (i / Q) (c0 ▸ closedBall_subset_ball (by linarith) (nb i w997307))
  have w396367 := (hP U _ N _ (w115923 u1.1) w780697).2.1
  obtain ⟨Φ, hΦ⟩ := hF (w678029 (v i))
  have w456038 : ((c₂ * (k + 1) + 1 : ℕ) + 1 : ℝ) ≤ (2 * c₂ + 2) * Y := by push_cast; nlinarith
  have w475049 := ((pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (cH * (c₂ * (k + 1) + 1 + 1))] :
    c₂ * (k + 1) + 1 ≤ _)).trans (w731930 _ w456038)).trans (up (p2.trans p1))
  have w303567 : ((2 * cF + 1 + c₂ : ℕ) : ℝ) ≤ E ^ p := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    ((pow_le_pow_left₀ zero_le_two E2 _).trans (up ((Nat.le_add_left _ _).trans hp)))
  refine ⟨_, τ, U, N, u1, ⟨w780697.1, fun a => ⟨_, w780697.2 a⟩⟩, w991243, fun t ht => ⟨(F.mem t ht).1 _, u1.1.2.1, (w396367 _).1
    (h₂ Γ _ 𝒯 A _ F gen w643057 ((E ^ p) ^ cF * ((E ^ p) ^ cF * E ^ p * (1 / 4) ^ (⌈E ^ p⌉₊ * (2 * cF + 1 + c₂)))) _
      (fun γ m => (w513829 k _ (by nlinarith) (hch γ m) _ cc).2 _ (R.ρ false γ).2 ((R.mem false _ (w214124 ok _ cc)).2 γ)) w462446 _ τ
      ((h0 _ (nb i w997307)).1.trans (up p1)) ((w396367 _).2 (w115923 u1.1).2.2) ?_ (fun γ m => ?_) t ht)⟩⟩
  · generalize E ^ p = B at w643057
    have : B ≤ 4 ^ ⌈B⌉₊ := (Nat.le_ceil B).trans (by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le)
    calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by ring
      _ ≤ (4 ^ ⌈B⌉₊) ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by gcongr
      _ = 1 := by rw [← pow_mul, ← mul_pow]; norm_num
  · have s := (hH g R k a ok).2 Γ A c₂ γ hch m
    have e := (R.mem false _ (w214124 ok _ (nb i w997307))).2 γ
    change w488775 _ (w387423 (v089970 (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) (v089970 (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) _)
    rw [← e]
    refine ((hΦ _ (e ▸ (F.mem _ ((F.mem _ τ).2 γ)).1 false)).2 _ _ w643057).2 ((w513829 _ _ w456038 s _ (nb i w997307)).1.trans (up p1)) fun b x y =>
      v870094 w525304 (f := fun z => MvPolynomial.eval (D.co D.y₀ (R.pt false z)) (Φ b x y))
        (Z := P.map ⟨fun j : ℕ => (j : ℂ) / Q, fun _ _ h => Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.2 w828684.ne')).1 h)⟩) ok
        (fun z h => (w810138.v028199.w274650 _ z (w581521.N.w019269.w402188.2 (R.w464246 false z h)) _).differentiableAt.differentiableWithinAt) s
        (fun z h => ((hΦ _ (R.mem false z h).1).2 _ _ w643057).1 (w001993.2 w462446) b x y) (fun z h => ?_) ?_ _ (nb i w997307)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨jJ, e⟩ := w105579 j hj
      obtain ⟨-, U', N', r1, r2, -⟩ := w573381 j jJ
      exact ⟨nb j jJ, congrFun₂ (congrFun ((hΦ _ r1.1.1).1
        (e ▸ ((hP U' _ N' _ (w115923 r1.1) r2).2.1 _).2 (w115923 r1.1).2.2)) b) x y⟩
    · rw [Finset.card_map, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
      generalize E ^ p = B at w643057 w475049 w303567 w087246
      have : (⌈B⌉₊ : ℝ) ≤ B ^ 2 := (Nat.ceil_lt_add_one (by linarith)).le.trans (by nlinarith)
      refine le_trans ?_ w087246
      rw [pow_succ B 3, pow_succ B 2]
      gcongr

end w581521.w399875.Ab

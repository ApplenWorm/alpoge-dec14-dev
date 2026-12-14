import P.M53268

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w006174
open w581521 w581521.w063846 Matrix Complex Metric Filter Topology K w399875.w497977
open v783488 (w122178)
variable {D : w063846} (c : w122178 D) {R b : ℕ}

def w859874 (u : ℝ) : Prop := ∀ v₀ v y, G c v₀ D.y₀ → G c v y → ‖v - v₀‖ ≤ u ∧ ∀ η : ℝ, u * ‖v - v₀‖ ≤ η → 2 * η ≤ 1 → ∀ x,
  x ⬝ᵥ D.w569409 y *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.w569409 D.y₀ *ᵥ x) ∧ x ⬝ᵥ D.w569409 D.y₀ *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.w569409 y *ᵥ x)
theorem w033666 : ∀ᶠ u in atTop, w859874 c u := by
  obtain ⟨K, -, h⟩ := v807956 c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (C + C)] with u l l' v₀ v y m m'
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (hC _ m'.v509008) (hC _ m.v509008)).trans l'), fun η k k' => ?_⟩
  exact m'.v749107 ▸ h v η (m.v811181 ▸ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans k) (by linarith)
theorem w485701 {s : Sc} [w439279 w309952 s] [w387423 s D 0] [K.w779472 ℝ s c.B 1] : w580425 (s.v836415 99) (w859874 c) := by
  unfold w859874
  exact w402775 s 99

theorem v791119 {K : ℝ} (K0 : 0 < K) (h : w859874 c K) (β : ℂ → w295602 D.n ℝ) (z : ℂ) (R : ℝ) (m : Set.MapsTo β (ball z R) D.X)
    (w464246 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R)) (t : ℂ) (ht : t ∈ ball z R) (l : K * K * (‖t - z‖ / R) ≤ 1 / 2) :
    H.Eqv D (1 + 2 * (K * K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨F, -, hF⟩ := v783488.w309628.left c
  obtain ⟨a, ha, e⟩ := v159054 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := w964983.P.w049875 ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (v392018 ha.1 _).1
  have k := fun u hu => h _ _ _ (w394425 v783488.w851393.w347119) (w394425 (ha'.2 (β u) (m hu)))
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((w234091.Ab.w301269 c L.w764984 L.w926741 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((v783488.w690583.v957874 F _).comp (w464246 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) d (fun u hu => by
    beta_reduce; rw [e']; exact mem_closedBall_iff_norm.2 (k u hu).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := w921794 ha.1 (y := D.y₀) (y' := a⁻¹ *ᵥ β t) (κ := 1 + 2 * (K * K * (‖t - z‖ / R)))
    ((k t ht).2 _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) (by linarith))
  rwa [e, (v392018 ha.1 _).2] at this

open H (Eqv) in
theorem v113546 {K : ℝ} (K0 : 0 < K) (h : ∀ (β : ℂ → w295602 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      H.Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t)) {c : ℕ} (hc : 2 * K ≤ c) : w815555 D c := fun β z R m w464246 t ht => by
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have w962180 : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [w962180] at l hn ⊢
  have w579066 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → H.Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact w106001
  | succ k ih =>
    have w456038 := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) w579066
    have w475049 : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have w575353 : 0 < r := by linarith
    have w669257 : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, w962180]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (w464246.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ w575353]; linarith)
    rw [add_sub_cancel_left] at this
    have := w149456 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (w318824 (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self w575353))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div w575353.ne', div_le_div_iff₀ w575353 r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ w575353.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]


theorem w269413 (h : w224615 D R) (l : A 208 R ≤ b) : w815555 D b := by
  obtain ⟨c, a⟩ := small h
  have h' := w899648 h (w693945.v381367 le_rfl (j := 106))
  have := v783589.w175094.w975141 h'.1
  have : w387423 (w975141 h'.1) D 0 := ⟨h'⟩
  have := w506046 (s := w975141 h'.1) (j := 0) a
  have K0 : (0 : ℝ) < A 206 R := Nat.cast_pos.2 (w693945.w220534 h.1 (a := 1) (by omega))
  refine v113546 (mul_pos K0 K0) (v791119 c K0 (w765904 (w693945.w641148 h'.1 (j := 99)) (w485701 c (s := w975141 h'.1)) (w033666 c) (by rw [w693945.w400815, w693945.w400815]))) ?_
  exact_mod_cast (o097893 (w975141 h.1) (2 * ((w975141 h.1).v836415 206 * (w975141 h.1).v836415 206)) 208).trans l
theorem w151179 {F : ℕ → ℕ} (g : w265480 F) : w607295 (w733626 F) := fun _ R _ h l => w269413 h ((w349825 g (n := 99) (by omega) R).trans l)

end w399838.w276988.w006174

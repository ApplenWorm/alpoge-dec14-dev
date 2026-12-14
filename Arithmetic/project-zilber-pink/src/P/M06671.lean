import P.M81285
import P.M67010
import P.M58449
import P.M62955
import P.M15518
import P.M12715
import P.M86458

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w575020 w879376 w225690)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w581521.w964983 (w379299)
open w581521.N (v298013)
open w581521.L (w656176)
variable {D : w063846} {y y' y'' : w295602 D.n ℝ} {κ κ' : ℝ} {a a' : w427199 D.n ℝ}

theorem v592540 (h : y ∈ D.X) : (D.w569409 y).PosDef := (L.w915505 h).2
theorem w374192 (h : y ∈ D.X) (x : w295602 D.n ℝ) : 0 ≤ x ⬝ᵥ D.w569409 y *ᵥ x :=
  let ⟨_, s0, hs⟩ := v783488.w309628.w201113 (v592540 h); (mul_nonneg s0.le (sq_nonneg _)).trans (hs x)
theorem w106001 : Eqv D 1 y y := fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩
theorem w203570 (h : Eqv D κ y y') : Eqv D κ y' y := fun x => (h x).symm
theorem w318824 (m : y ∈ D.X) (m' : y' ∈ D.X) (l : κ ≤ κ') (h : Eqv D κ y y') : Eqv D κ' y y' := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right l (w374192 m x)), (h x).2.trans (mul_le_mul_of_nonneg_right l (w374192 m' x))⟩
theorem w149456 (k : 0 ≤ κ) (k' : 0 ≤ κ') (h : Eqv D κ y y') (h' : Eqv D κ' y' y'') : Eqv D (κ * κ') y y'' := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 k').trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 k).trans_eq (by ring))⟩
theorem w366369 (h : v298013 D a) (y x : w295602 D.n ℝ) : x ⬝ᵥ D.w569409 (a *ᵥ y) *ᵥ x = (a⁻¹ *ᵥ x) ⬝ᵥ D.w569409 y *ᵥ (a⁻¹ *ᵥ x) := by
  rw [w964983.P.w713683 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
theorem w921794 (h : v298013 D a) (e : Eqv D κ y y') : Eqv D κ (a *ᵥ y) (a *ᵥ y') := fun x => by
  rw [w366369 h, w366369 h]; exact e _
theorem w938819 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) : w379299 D (w656176 ℝ γ) :=
  have k := (((L.w229411 D 3).1 γ).1 h).1
  ⟨⟨isUnit_det_of_right_inverse (L.w619373 γ).1, L.w787498 k⟩, fun y hy => k.2.subset ⟨y, hy, rfl⟩⟩
theorem w893910 (γ : D.w499190 3) (h : y ∈ D.X) : v089970 γ.1 y ∈ D.X := (w938819 γ.2).2 y h
theorem w829259 (γ : D.w499190 3) (e : Eqv D κ y y') : Eqv D κ (v089970 γ.1 y) (v089970 γ.1 y') := w921794 (w938819 γ.2).1 e
theorem w963817 {n : ℕ} (γ δ : w473129 n) (y : w295602 n ℝ) : v089970 (γ * δ) y = v089970 γ (v089970 δ y) :=
  (congrArg (· *ᵥ y) (L.w283727 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem v834731 {n : ℕ} (y : w295602 n ℝ) : v089970 1 y = y := (congrArg (· *ᵥ y) L.w533388).trans (one_mulVec y)
theorem w303234 {n : ℕ} (γ : w473129 n) (y : w295602 n ℝ) : v089970 γ⁻¹ (v089970 γ y) = y := by rw [← w963817, inv_mul_cancel, v834731]
theorem v159054 (h : y ∈ D.X) : ∃ a, w379299 D a ∧ a *ᵥ D.y₀ = y :=
  let ⟨Y, _, _, e⟩ := (L.w764984 _ D.L D.y₀ D.mem).2.2.2.2.2.1 y h; ⟨_, L.w445618 D Y, e.symm⟩
theorem v392018 (h : v298013 D a) (x : w295602 D.n ℝ) : a⁻¹ *ᵥ a *ᵥ x = x ∧ a *ᵥ a⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.1, mul_nonsing_inv _ h.1, one_mulVec, and_self]

theorem w547074 {n : ℕ} {u v : w295602 n ℝ} {A B : ℝ} (h : ∀ i, |u i| ≤ A) (h' : ∀ i, |v i| ≤ B) : |u ⬝ᵥ v| ≤ n * (A * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans_eq (by simp))

theorem w857491 (K : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨j + k, fun B h => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hj.le.trans (pow_le_pow_left₀ zero_le_two h j)) (by positivity)

theorem w536605 (D : w063846) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, v298013 D a → ∀ y ∈ D.X, ∀ i j, |a i j| ≤ K * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖)) := by
  obtain ⟨C, h⟩ := w964983.P.v818318 (D := D)
  refine ⟨D.n * C ^ 2, by positivity, fun a ha y m i j => ?_⟩
  obtain ⟨b, hb, rfl⟩ := v159054 m
  have := w547074 (fun k => (h (a * b) ⟨det_mul a b ▸ ha.1.mul hb.1.1, L.w954675.mul ha.2 hb.1.2⟩ i k).1) fun k => (h b hb.1 k j).2
  rw [← mulVec_mulVec] at this
  exact ((congrArg (fun M : w427199 D.n ℝ => |M i j|) (mul_nonsing_inv_cancel_right b a hb.1.1)).symm.trans_le this).trans_eq (by ring)

theorem low (D : w063846) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D.X, ∀ x, ‖x‖ ^ 2 ≤ K * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.w569409 y *ᵥ x) := by
  obtain ⟨C, h⟩ := w964983.P.v818318 (D := D)
  obtain ⟨s, s0, hs⟩ := v783488.w309628.w201113 (v592540 (D := D) v783488.w851393.w347119)
  refine ⟨(D.n * C) ^ 2 / s, by positivity, fun y m x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := v159054 m
  obtain ⟨w, rfl⟩ : ∃ w, b *ᵥ w = x := ⟨_, (v392018 hb.1 x).2⟩
  have := pow_le_pow_left₀ (norm_nonneg (b *ᵥ w)) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
    (w547074 (fun k => (h b hb.1 i k).1) (norm_le_pi_norm w)).trans (le_abs_self _)) 2
  rw [w366369 hb.1, (v392018 hb.1 w).1]
  refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hs w) (by positivity)))
  rw [sq_abs]
  field_simp

theorem v473848 (m : y ∈ D.X) (m' : y' ∈ D.X) (h : ad D.L ℝ y *ᵥ y' = 0) : y = y' := by
  have p := L.w915505 m
  obtain ⟨b, hb, e⟩ := (L.w062206 p).1.subset (L.w770728 m ▸ m')
  have e1 := (L.w392670 hb).1 e.symm
  have t : L.w178655 D.L y *ᵥ y' = y' := by
    rw [L.w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero]
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at e1
  have e2 := congrArg (L.w178655 D.L y *ᵥ ·) e1
  simp only [mulVec_sub, mulVec_add, (L.w582246 p.1).w059037, show L.w178655 D.L y *ᵥ b = -b from hb.1, t, L.w805931, L.w846479,
    neg_mulVec] at e2
  exact smul_right_injective _ (two_ne_zero' ℝ) (show (2 : ℝ) • y = (2 : ℝ) • y' by linear_combination (norm := module) -e1 - e2)

theorem w180622 : w231960 := fun D => by
  obtain ⟨K, K0, hK⟩ := low D
  obtain ⟨K', K1, hK'⟩ := w536605 D
  have w450000 := w374192 (D := D) v783488.w851393.w347119 D.y₀
  obtain ⟨c, hc⟩ := w857491 (K * 4 * (D.y₀ ⬝ᵥ D.w569409 D.y₀ *ᵥ D.y₀)) 3
  obtain ⟨c', hc'⟩ := w857491 (K' * 4) (c + 1)
  refine ⟨c + c', fun y m => ⟨v592540 m, fun y' m' => ⟨v473848 m m', fun κ e => ⟨fun γ h => w829259 ⟨γ, h⟩ e, fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have w747348 : 1 ≤ B := one_le_two.trans h1
  have w583709 := one_le_pow₀ w747348 (n := c)
  have n1 : ‖y'‖ ≤ B ^ c := by
    obtain ⟨b, hb, rfl⟩ := v159054 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [w366369 hb.1, (v392018 hb.1 _).1] at this
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ ≤ _ := hK y m _
      _ ≤ K * (2 * B) ^ 2 * (B * (D.y₀ ⬝ᵥ D.w569409 D.y₀ *ᵥ D.y₀)) := by
        gcongr
        · exact w374192 m _
        · linarith
        · exact this.trans (mul_le_mul_of_nonneg_right h2 w450000)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ _ := le_self_pow₀ w583709 two_ne_zero
  have w570428 : K' * ((1 + ‖y'‖) * (1 + ‖y‖)) ≤ B ^ (c + c') :=
    calc _ ≤ K' * ((2 * B ^ c) * (2 * B)) := by gcongr <;> linarith
      _ ≤ B ^ c' := le_trans (le_of_eq (by ring)) (hc' B h1)
      _ ≤ _ := pow_le_pow_right₀ w747348 (Nat.le_add_left _ _)
  refine ⟨n1.trans (pow_le_pow_right₀ w747348 (Nat.le_add_right _ _)), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact (hK' _ (w938819 h).1 y m i j).trans (e' ▸ w570428 :)
  · have := hK' _ (w938819 (inv_mem h)).1 y' m' i j
    rw [show w656176 ℝ γ⁻¹ *ᵥ y' = y from e' ▸ w303234 γ y, mul_comm (1 + ‖y‖)] at this
    exact this.trans w570428

theorem w589918 (D : w063846) : Nonempty (v783488.w122178 D) := v783488.w690583.ex L.w764984 L.w926741 w228282.w468798.Q.w088230 D

theorem v807956 (c : v783488.w122178 D) : ∃ K : ℝ, 0 < K ∧ ∀ v η, K * ‖v - c.cd D.y₀‖ ≤ η → η ≤ 1 / 2 → Eqv D (1 + 2 * η) D.y₀ (c.pt v) := by
  obtain ⟨m, e, -⟩ := c.bij.2 _ v783488.w851393.w347119
  obtain ⟨s, s0, hs⟩ := v783488.w309628.w201113 (v592540 (D := D) v783488.w851393.w347119)
  have w464246 : v783488.w690583.w841018 ℝ (fun v => D.w569409 (c.pt v)) (c.cd D.y₀) :=
    .v480196 (.mul (.const _) (.add (.const _) (.smul (.v728589 (.ad D.L (c.w464246.1 _ m))) 2)))
  obtain ⟨C, C0, h⟩ := (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (w464246 i) : AnalyticAt ℝ
    (fun v i j => D.w569409 (c.pt v) i j) _).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  refine ⟨D.n ^ 2 * C / s + 1 / δ, by positivity, fun v η h1 h2 x => ?_⟩
  have n := norm_nonneg (v - c.cd D.y₀)
  have n1 : 0 ≤ D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ := by positivity
  have w570428 : 0 ≤ 1 / δ * ‖v - c.cd D.y₀‖ := by positivity
  rw [add_mul] at h1
  have h3 := h (y := v) (by
    rw [dist_eq_norm, ← div_lt_one δ0, div_eq_inv_mul, ← one_div]; linarith)
  rw [e] at h3
  have h4 : |x ⬝ᵥ (D.w569409 (c.pt v) - D.w569409 D.y₀) *ᵥ x| ≤ _ := w547074 (norm_le_pi_norm x) fun i => w547074
    (fun j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h3)) (norm_le_pi_norm x)
  have h5 := h4.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul (show D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ ≤ η by linarith)
    (hs x) (by positivity) (by linarith)))
  rw [sub_mulVec, dotProduct_sub, abs_le] at h5
  have q0 := w374192 (D := D) v783488.w851393.w347119 x
  have w512593 : 0 ≤ η := by linarith
  have := mul_nonneg w512593 q0
  exact ⟨by linarith, by nlinarith [mul_nonneg this (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h5.1 w512593]⟩

theorem v791119 (D : w063846) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℂ → w295602 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨c⟩ := w589918 D
  obtain ⟨K, K0, h⟩ := v807956 c
  obtain ⟨F, -, hF⟩ := v783488.w309628.left c
  obtain ⟨ρ, w873201, hρ⟩ := c.op.2.2.1.subset_closedBall_lt 0 (c.cd D.y₀)
  refine ⟨K * ρ, by positivity, fun β z R m w464246 t ht l => ?_⟩
  obtain ⟨a, ha, e⟩ := v159054 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := w964983.P.w049875 ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (v392018 ha.1 _).1
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((w234091.Ab.w301269 c L.w764984 L.w926741 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((v783488.w690583.v957874 F _).comp (w464246 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ) d (fun u hu => by
    beta_reduce; rw [e']; exact hρ (c.bij.2 _ (ha'.2 _ (m hu))).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := w921794 ha.1 (h _ _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) l)
  rwa [e, (c.bij.2 _ (ha'.2 _ (m ht))).2.1, (v392018 ha.1 _).2] at this

theorem w151179 : w607295 := fun D => by
  obtain ⟨K, K0, h⟩ := v791119 D
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * K)
  refine ⟨c, fun β z R m w464246 t ht => ?_⟩
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have w962180 : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [w962180] at l hn ⊢
  have w579066 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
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

variable {g : w207321}
theorem w920725 {a : w901829 g} (ha : a.v014755) (γ : w467740 g) : (a.v481252 γ).v014755 :=
  ⟨ha.1, (w848867 γ).comp ha.2.1 ha.2.2, fun _ h => w075158 γ (ha.2.2 h)⟩
theorem w952314 {k : ℕ} {a b : w901829 g} (h : w175802 v393366 k a b) (γ : w467740 g) : w175802 v393366 k (a.v481252 γ) (b.v481252 γ) :=
  h.map (w901829.v481252 γ) fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨w920725 h1 γ, w920725 h2 γ, h3, h4, fun _ ht => congrArg (w177209 γ) (h5 ht)⟩
theorem w017987 {a b : w901829 g} (ha : a.v014755) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    v393366 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem w755921 (u : w607295) (D : w063846) : ∃ c : ℕ, ∀ (g : w207321) (R : w682678 D g) (a : w901829 g), a.v014755 → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := (u D).imp fun c h g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact w318824 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.w464246 j).comp ha.2.1 ha.2.2) t b)

theorem v157470 : w338331 := fun u _ D => (w755921 u D).imp fun c h g R k a ha => by
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, w569935, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => w575020.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := w879376.1 hb
      have r := h1.1
      have w911673 : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ w911673 j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) w911673, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact w149456 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : w175802 v393366 (L.length * (k + 1) + 1) a (a.v481252 L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact w225690.2 (w017987 ha rfl rfl fun t _ => (w463849 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (w569935 δ List.mem_cons_self)).trans (w952314 (ih fun x hx => w569935 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (w225690.2 (w017987 (b := a.v481252 (δ.1 * L.prod.1)) (w920725 (w920725 ha _) _) rfl rfl fun t ht =>
          (w230189 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.v758983 (by gcongr) (w017987 (w920725 ha _) rfl rfl fun _ _ => rfl)

end w581521.w399875.w497977

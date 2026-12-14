import P.M77963
import P.M72658

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w241030
open w581521 w581521.w063846 Matrix Metric
open v783488 (w122178)
variable {D : w063846} {c : w122178 D} {f : w295602 D.n ℝ → ℂ}
theorem w499379 (h : D.w750543 f) : DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨φ, p, q⟩ := h
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  exact (p.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr
    fun v m => (q _ (c.bij.1 v m).1).trans (congrArg φ (e v m))
theorem w895508 {R b₁ b₂ b₃ b₄ T b : ℕ} (w669257 : 0 < R) (l₁ : 2 * R ≤ b₁) (l₂ : (b₁ * (1 + b₁)) ^ b₁ ≤ b₂) (l₂' : 8 * b₁ ≤ b₂)
    (l₃ : (b₁ * (2 * b₂)) ^ b₁ ≤ b₃) (l₄ : ((b₁ * (1 + b₃)) ^ b₁) ^ (R + 1) ≤ b₄) (p₄ : 0 < b₄) (e : T = (2 * b₄) ^ 2 ^ b₂ ^ 3)
    (l₅ : (b₁ * (4 * b₂ ^ 3 * T)) ^ b₁ ≤ b) (l₆ : 2 * T + b₁ * (R + 2) ≤ b) (w779923 : w312623 D b₁) (ch : w151962 D b₁ c) (hn : w379866 D R b₁) :
    w387735 D R b := fun k hk f s hf x hx h => by
  obtain ⟨C, m, hC⟩ := hf.1.2
  have x1 := w580305 (by omega : R ≤ b₁) hx
  obtain ⟨σ, hσ⟩ := Real.exists_isLUB (s := (fun y => ‖f y‖) '' w865836 D b₁) ⟨_, x, x1, rfl⟩ ⟨|C| * (1 + b₁) ^ m, by
    rintro _ ⟨y, a, rfl⟩
    exact (hC y a.1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith [a.2]) m) (by positivity) (abs_nonneg C))⟩
  have g := w779923 k f σ hf fun y m => hσ.1 ⟨y, m, rfl⟩
  have w118748 := (norm_nonneg _).trans (hσ.1 ⟨x, x1, rfl⟩)
  obtain ⟨a, a1, a0, hn⟩ := hn
  have w744651 : 0 < T := by rw [e]; positivity
  have p₂ : 0 < b₂ := by omega
  have w575353 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 w669257
  have r1 : (2 * R : ℝ) ≤ b₁ := by exact_mod_cast l₁
  have r2 : (8 * b₁ : ℝ) ≤ b₂ := by exact_mod_cast l₂'
  have w773159 : (1 : ℝ) ≤ b₄ := Nat.one_le_cast.2 p₄
  have w294984 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 w744651
  have w704652 : (16 : ℝ) ≤ b₂ := by linarith
  have w564077 : (0 : ℝ) < b₂ := by linarith
  have pb : ∀ y ∈ w865836 D b₁, v132842 b₁ y ≤ b₂ := fun y m => w931963 m.2 l₂
  have w246440 : ∀ y ∈ w865836 D b₁, ∀ v ∈ closedBall (c.cd y) (b₂ : ℝ)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ b₂ * ‖v - c.cd y‖ := fun y m v n =>
    ((ch.2.2 y m.1).2.1 v (closedBall_subset_closedBall (inv_anti₀ w338283 (pb y m)) n)).imp_right
      (·.trans (mul_le_mul_of_nonneg_right (pb y m) (norm_nonneg _)))
  have w962180 : ∀ v ∈ closedBall (c.cd x) (b₂ ^ 2 : ℝ)⁻¹, ∃ v' ∈ closedBall v ((b₂ ^ 2 : ℝ)⁻¹ * (T : ℝ)⁻¹ / 4), ‖f (c.pt v')‖ ≤ s := fun v n => by
    obtain ⟨o, u⟩ := w246440 x x1 v (closedBall_subset_closedBall (inv_anti₀ w564077 (by nlinarith)) n)
    have u' : ‖c.pt v - x‖ ≤ 1 / b₂ := u.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 n) w564077.le).trans_eq (by field_simp))
    obtain ⟨w802905, w538570⟩ := c.bij.1 v o
    obtain ⟨α, q, w⟩ := hn x hx (4 * b₂ ^ 3 * T) (by positivity) _ w802905
      (u'.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 a0) (Nat.cast_le.2 (by omega))))
    have z : H.v481252 D α x ∈ D.X := q.1.2.2.2 x hx.1
    rw [norm_sub_rev] at w
    push_cast at w
    have i : 1 / (b₂ : ℝ) ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have i' : 1 / (2 * R : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    refine ⟨c.cd (H.v481252 D α x), mem_closedBall_iff_norm.2 ?_, ?_⟩
    · have := (ch.2.2 _ w802905).2.2 _ z
      rw [w538570] at this
      exact this.trans ((mul_le_mul (pb _ ⟨w802905, by linarith [norm_sub_norm_le (c.pt v) x, hx.2]⟩) w (norm_nonneg _) w564077.le).trans_eq (by field_simp))
    rw [(c.bij.2 _ z).2.1]
    refine h α (w356506 q l₅) ((norm_sub_le_norm_sub_add_norm_sub _ (c.pt v) _).trans ((add_le_add ((w.trans
      (one_div_le_one_div_of_le w564077 ?_)).trans i) (u'.trans i)).trans_eq (by field_simp; ring)))
    have : (b₂ : ℝ) ≤ b₂ ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
    nlinarith
  have s0 : 0 ≤ s := (w962180 _ (mem_closedBall_self (by positivity))).elim fun _ h => (norm_nonneg _).trans h.2
  have key : σ ≤ 2 * T * s := not_lt.1 fun n => by
    have w283160 : ∀ y ∈ w865836 D b₁, ball (c.cd y) (2 * (2 * b₂ : ℝ)⁻¹) ⊆ c.Ω := fun y m v n =>
      (w246440 y m v (closedBall_subset_closedBall (le_of_eq (by field_simp)) (ball_subset_closedBall n))).1
    have eT : (2 * b₄ : ℝ)⁻¹ ^ 2 ^ b₂ ^ 3 = (T : ℝ)⁻¹ := by rw [inv_pow, e]; push_cast; rfl
    have : σ ≤ σ * b₄ * (2 * b₄ : ℝ)⁻¹ := hσ.2 (by
      rintro _ ⟨y, m, rfl⟩
      rw [← (c.bij.2 y m.1).2.1]
      refine v537254 (G := fun v => f (c.pt v)) (w := c.cd y) (n := b₂ ^ 3) (r := (b₂ ^ 2 : ℝ)⁻¹) c.op.2.1 (w499379 hf.1.1) (fun v o => (g _ (c.bij.1 v (o (mem_ball_self (by positivity)))).1).trans
        (mul_le_mul_of_nonneg_left ?_ w118748)) (w283160 x x1) (w283160 y m) (by positivity) ((norm_sub_le_of_le (ch.2.2 y m.1).1 (ch.2.2 x hx.1).1).trans ?_)
        (by positivity) ?_ (by positivity) (inv_le_one_of_one_le₀ (by linarith)) fun v o => ?_
      · refine (pow_le_pow_right₀ w159653 (Nat.succ_le_succ hk)).trans ((pow_le_pow_left₀ w338283.le (w931963 (a := b₃)
          ((ch.2.1 v _ (by linarith) o).trans ?_) le_rfl) _).trans ?_)
        exacts [by exact_mod_cast l₃, by exact_mod_cast l₄]
      · rw [show ((b₂ ^ 3 : ℕ) : ℝ) * (b₂ ^ 2 : ℝ)⁻¹ = b₂ by push_cast; field_simp]
        linarith
      · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [eT]
      refine (w962180 v o).imp fun v' w => ⟨w.1, w.2.trans ?_⟩
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      nlinarith)
    rw [show σ * b₄ * (2 * b₄ : ℝ)⁻¹ = σ / 2 by field_simp] at this
    nlinarith
  intro y m
  refine (g y m).trans ((mul_le_mul_of_nonneg_right key (pow_pos w338283 _).le).trans ?_)
  rw [mul_comm _ s, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul ?_ (w047202 (Nat.mul_le_mul_left _ (by omega))) (pow_pos w338283 _).le w338283.le) (w018514 l₆)) s0
  exact_mod_cast w542220 (y := y) (b := 2 * T) (by omega)
open w693945 in
theorem w345994 {F : ℕ → ℕ} (g : w265480 F) (w779923 : w153551 F) (ch : w832119 F) (hn : w904492 F) : w176990 (w733626 F) := fun D R b s l => by
  obtain ⟨c, hc⟩ := (ch D R _ s le_rfl).1
  have w669257 : 65536 ≤ R := s.1
  have l₁ : 2 * R ≤ F R := (up (v665522 s.1 (j := 0) (w220534 s.1 (by omega)) le_rfl)).trans (g.le R)
  have B : w524132 (F R) := w669257.trans (by omega)
  have n : ∀ {j}, F R ≤ A j (F R) := v381367 le_rfl
  have k : ∀ {j a}, a ≤ 8 → a ≤ A j (F R) := fun h => w220534 B (by omega)
  have u : A 3 (F R) ^ 3 ≤ A 4 (F R) := w857491 B le_rfl (k (by omega))
  have t : (2 * A 10 (F R)) ^ 2 ^ A 3 (F R) ^ 3 ≤ A 12 (F R) := w857491 B (v665522 B (k (by omega)) le_rfl) (up (w857491 B (k (by omega)) u))
  exact w895508 (b₃ := A 6 (F R)) (by omega) l₁ (w857491 B (v665522 B n (ad B (k (by omega)) n)) n) (v665522 B (k le_rfl) n) (w857491 B (v665522 B n (v665522 B (k (by omega)) le_rfl)) n)
    (w857491 B (w857491 B (v665522 B n (ad B (k (by omega)) le_rfl)) n) (v381367 (by omega))) (k (a := 1) (by omega)) rfl
    ((w857491 B (v665522 B n (v665522 B (v665522 B (k (by omega)) (up u)) t)) n).trans ((w620359 g (by omega)).trans l))
    ((ad B (v665522 B (k (by omega)) t) (v665522 B n (v381367 (by omega)))).trans ((w620359 g (by omega)).trans l)) (w779923 D R _ s le_rfl) hc (hn D R _ s le_rfl)
end w399838.w276988.w241030

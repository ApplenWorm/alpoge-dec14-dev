import P.M98066
import P.M77903
import P.M45529

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w387038
open w581521 w581521.L Matrix Complex Filter Topology Metric
open w581521.v783488 (v511422)
open w581521.v783488.w505966 (w887782)
variable {D : w063846} (K : w240050.w151962 D) {M b r : ℕ} (k : ℕ) (θ : w295602 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r)

def w696482 : w295602 D.n ℝ → ℂ := w234091.v778588 K.tow122178 fun i x => θ x (J i)
def w603763 (y : w295602 D.n ℝ) : V (r + 1) := Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / w696482 K θ J y ^ k) fun i => θ y i / θ y (J 0)
def v229546 (y : w295602 D.n ℝ) : ℂ := θ y (J 0) * w696482 K θ J y ^ k
def v594492 (i : Fin K.N) (v : Fin K.N → ℂ) : ℂ := θ (K.pt v) (J i.succ) / θ (K.pt v) (J 0)
def w351761 (b : ℕ) (y : w295602 D.n ℝ) : ℝ := b * (1 + (‖y‖ + ‖w603763 K k θ J y‖))
theorem w056596.pow {N m e : ℕ} {s : v568754 N} {F : (Fin N → ℂ) → ℂ} (a : w056596 s m e F) (j : ℕ) : w056596 s m (e + j) fun v => F v ^ j := by
  simpa using w056596.v227210 (Finset.range j) a.1 fun _ => a
theorem w770535 {k N b : ℕ} (h : 1 ≤ b) (w091031 : k ≤ b) (n : N ≤ b) : k * (N + 1) + 3 ≤ 2 ^ (3 * b) ∧ N + N + N * N + b ≤ 2 ^ (3 * b) ∧
    (b + 2) * b ≤ 2 ^ (3 * b) := by
  have a : (b + 1) ^ 3 ≤ 2 ^ (3 * b) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 3
  have c := Nat.mul_le_mul w091031 (Nat.add_le_add_right n 1)
  have d := Nat.mul_le_mul n n
  have e : (b + 1) ^ 3 = b * b * b + 3 * (b * b) + 3 * b + 1 := by ring
  rw [mul_add b] at c
  rw [add_mul]
  omega
theorem w880545 : K.N ≤ D.n := by
  have := rank_mul_le_left K.A K.B
  rw [K.w085426.1, rank_one, Fintype.card_fin] at this
  exact this.trans (rank_le_width _)
variable {k θ}
theorem w370779 (w457948 : v783488.v824674) (hb : 16 ≤ b) (n : D.n ≤ b) (w320304 : w239167 D K b) (w091031 : k + 1 ≤ b) (w357546 : ∀ i, (θ · i) ∈ D.w414667)
    (w965897 : w696482 K θ J ∈ D.w414667) (nu : ∀ y ∈ D.X, ‖θ y‖ ≤ w857491 b ‖y‖ ∧ 1 ≤ w857491 b ‖y‖ * ‖θ y‖) : ∃ s : v568754 K.N, s.b = b + 1 ∧
      (∀ F, F ∈ s.𝓗 ↔ (fun y => F (K.cd y)) ∈ D.w414667) ∧ s.U = {v ∈ K.Ω | v229546 K (k + 1) θ J (K.pt v) ≠ 0} ∧ s.Z = s.U ∧
      (∀ v, s.h v = v229546 K (k + 1) θ J (K.pt v) ∧ s.X v = (w351761 K (k + 1) θ J b (K.pt v) ^ (b + 1)) ^ 2 ^ (3 * b + 3)) ∧
      (∀ p, w056596 s 3 0 (· p)) ∧ (∀ i, w056596 s 3 2 (v594492 K θ J i)) ∧ (∀ v ∈ s.U, (v511422 (v594492 K θ J) v).det ≠ 0) ∧
        w056596 s 3 (4 * s.b) fun v => (v511422 (v594492 K θ J) v).det⁻¹ := by
  obtain ⟨𝓗, h1, h2, h3, h4⟩ := w457948 D K.tow122178
  have N := (w880545 K).trans n
  have mem : ∀ f ∈ D.w414667, (fun v => f (K.pt v)) ∈ 𝓗 := fun f m => (h1 _).2 (w887782 m fun y hy => by rw [(K.bij.2 y hy).2.1])
  have w464246 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F K.Ω := fun F m => ((h4 _).1 ((h1 F).1 m).1).congr K.op.1 fun v w573381 => by
    show F _ = F _; rw [(K.bij.1 v w573381).2]
  have w388893 : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have x1 : ∀ y, (b : ℝ) ≤ w351761 K (k + 1) θ J b y ∧ b * (1 + ‖y‖) ≤ w351761 K (k + 1) θ J b y ∧ ‖w603763 K (k + 1) θ J y‖ ≤ w351761 K (k + 1) θ J b y :=
    fun y => by
      have := norm_nonneg y; have := norm_nonneg (w603763 K (k + 1) θ J y)
      exact ⟨by rw [w351761]; nlinarith, by rw [w351761]; nlinarith, by rw [w351761]; nlinarith⟩
  have w838305 : ∀ y, w857491 b ‖y‖ * w351761 K (k + 1) θ J b y ≤ w351761 K (k + 1) θ J b y ^ (b + 1) ∧ (b : ℝ) ≤ w857491 b ‖y‖ := fun y => by
    have := norm_nonneg y
    exact ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (x1 y).2.1 _) (by linarith [(x1 y).1]),
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))⟩
  have w862646 : ∀ y, 3 * w857491 b ‖y‖ ≤ w351761 K (k + 1) θ J b y ^ (b + 1) := fun y => by nlinarith [(x1 y).1, (w838305 y).1, (w838305 y).2]
  have w283160 : ∀ p ∈ K.Ω, ∀ v ∈ closedBall p (3 / w351761 K (k + 1) θ J b (K.pt p) ^ (b + 1)),
      v ∈ K.Ω ∧ ‖K.pt v - K.pt p‖ ≤ 1 ∧ ‖v‖ ≤ b + 1 := fun p z v w573381 => by
    obtain ⟨g1, g2⟩ := w320304.w283160 _ (K.bij.1 p z).1
    rw [(K.bij.1 p z).2] at g1 g2
    have := (w838305 (K.pt p)).2
    have d : dist v p ≤ (w857491 b ‖K.pt p‖)⁻¹ := le_trans w573381 (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [w862646 (K.pt p)]) (by linarith), one_mul]; exact w862646 _)
    exact ⟨(g2 v d).1, (g2 v d).2, norm_le_of_mem_closedBall (d.trans (inv_le_one_of_one_le₀ (by linarith))) |>.trans (by linarith)⟩
  let s : v568754 K.N := ⟨𝓗, K.Ω, {v ∈ K.Ω | v229546 K (k + 1) θ J (K.pt v) ≠ 0}, 1, fun v => w351761 K (k + 1) θ J b (K.pt v) ^ (b + 1), b + 1,
    K.op.1, w464246, h2, ⟨one_mem _, fun _ _ => one_ne_zero⟩, by omega, fun p z => ⟨by
      push_cast; linarith [w862646 (K.pt p), (w838305 (K.pt p)).2], fun v w573381 => (w283160 p z.1 v w573381).1⟩⟩
  have T : ∀ i, w056596 s 3 1 fun v => θ (K.pt v) i := fun i => .v376620 (mem _ (w357546 i)) fun p z v w573381 => by
    obtain ⟨a1, a2, -⟩ := w283160 p z.1 v w573381
    obtain ⟨c1, c2, -⟩ := x1 (K.pt p)
    have := norm_le_insert' (K.pt v) (K.pt p)
    refine (norm_le_pi_norm _ i).trans ((nu _ (K.bij.1 v a1).1).1.trans ((pow_le_pow_left₀ (by positivity)
      (show _ ≤ w351761 K (k + 1) θ J b (K.pt p) ^ 2 by nlinarith) b).trans ?_))
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul _ (b + 1) 2)
  have co : ∀ q, w056596 s 3 0 (· q) := fun q => .v376620 (h3 q) fun p z v w573381 => by
    rw [pow_zero, pow_one]
    exact (norm_le_pi_norm _ q).trans ((w283160 p z.1 v w573381).2.2.trans (by exact_mod_cast (s.w283160 p z).1))
  have w574703 : ∀ v ∈ K.Ω, w696482 K θ J (K.pt v) = (of fun i => Fin.cons (θ (K.pt v) (J i)) fun p =>
      fderiv ℂ (fun w => θ (K.pt w) (J i)) v (Pi.single p 1) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) ℂ).det := fun v w573381 => by
    rw [w696482, w234091.v778588, (K.bij.1 v w573381).2]
  have W : w056596 s 1 (b + 5) fun v => w696482 K θ J (K.pt v) := ((w296332.det (m := 2) (e := 2) (fun i => Fin.cases ((T (J i)).mono (by omega)
    one_le_two) fun p => (T (J i)).w107538 p) (by omega) ((Fintype.card_fin _).trans_le (Nat.succ_le_succ N))).congr w574703).mono one_le_two
      (by show 2 + (b + 1) + 2 ≤ _; omega)
  have T1 := fun i => (T i).mono (m' := 1) (e' := 3 * b) (by omega) (by omega)
  have a : w056596 s 1 (3 * b) fun v => v229546 K (k + 1) θ J (K.pt v) :=
    (((T (J 0)).mono (by omega) le_rfl).mul (W.pow (k + 1))).mono le_rfl (by omega)
  have hF : (fun v => v229546 K (k + 1) θ J (K.pt v)) ∈ 𝓗 := mul_mem (mem _ (w357546 (J 0))) (pow_mem (mem _ w965897) (k + 1))
  have lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ (3 * b) * ‖v229546 K (k + 1) θ J (K.pt p)‖ := fun p z => by
    have X := w468464 z
    have n0 := left_ne_zero_of_mul z.2
    have n1 := right_ne_zero_of_mul z.2
    obtain ⟨c1, -, w915672⟩ := x1 (K.pt p)
    obtain ⟨d1, d2⟩ := w838305 (K.pt p)
    have t : ‖θ (K.pt p)‖ ≤ w351761 K (k + 1) θ J b (K.pt p) * ‖θ (K.pt p) (J 0)‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith)
      (norm_nonneg _))).2 fun i => by
        rw [← div_le_iff₀ (norm_pos_iff.2 n0), ← norm_div]; exact (norm_le_pi_norm (w603763 K (k + 1) θ J (K.pt p)) i.succ).trans w915672
    have t1 : 1 ≤ s.X p * ‖θ (K.pt p) (J 0)‖ := (nu _ (K.bij.1 p z.1).1).2.trans ((mul_le_mul_of_nonneg_left t (by linarith)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have w : ‖w603763 K (k + 1) θ J (K.pt p) 0‖ ≤ s.X p := (norm_le_pi_norm _ 0).trans (w915672.trans (le_trans (by nlinarith) d1))
    have e : θ (K.pt p) (J 0) ^ ((k + 1) * (K.N + 1) + 1 + 1) = w603763 K (k + 1) θ J (K.pt p) 0 * v229546 K (k + 1) θ J (K.pt p) := by
      rw [w603763, Fin.cons_zero, v229546, mul_left_comm, div_mul_cancel₀ _ n1, pow_succ']
    have u := one_le_pow₀ (n := (k + 1) * (K.N + 1) + 1 + 1) t1
    rw [mul_pow, ← norm_pow, e, norm_mul, ← mul_assoc] at u
    refine u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_) (norm_nonneg _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (w770535 (by omega) w091031 N).1
  have w074002 := fun i => w769970 hF a lo (mem _ (w357546 i)) (T1 i)
  have w926680 := w769970 hF a lo (mem _ w965897) (W.mono le_rfl (by omega))
  have w569026 := w769970 hF a lo (pow_mem (mem _ w965897) (k + 1)) ((W.pow (k + 1)).mono le_rfl (by omega))
  have hi := w825748 hF a lo
  have w732350 : ∀ v ∈ (v807956 hF a lo).U, w696482 K θ J (K.pt v) = θ (K.pt v) (J 0) ^ (K.N + 1) * (v511422 (v594492 K θ J) v).det := fun v w573381 =>
    (w574703 v w573381.1).trans (v783488.w584359 (w464246 _ (mem _ (w357546 (J 0))) v w573381.1) (fun i => w464246 _ (mem _ (w357546 (J i.succ))) v w573381.1)
      (left_ne_zero_of_mul w573381.2) rfl fun _ => rfl)
  have nz : ∀ v ∈ (v807956 hF a lo).U, θ (K.pt v) (J 0) ≠ 0 ∧ w696482 K θ J (K.pt v) ≠ 0 := fun v w573381 =>
    ⟨left_ne_zero_of_mul w573381.2, ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul w573381.2)⟩
  refine ⟨v807956 hF a lo, rfl, h1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => w769970 hF a lo (h3 q) ((co q).mono (by omega) (by omega)),
    fun i => (((w074002 (J i.succ)).mul w569026).mul hi).congr fun v w573381 => ?_, fun v w573381 => right_ne_zero_of_mul (w732350 v w573381 ▸ (nz v w573381).2),
    (((((w074002 (J 0)).pow (K.N + 2)).mul (w926680.pow k)).mul hi).mono le_rfl (by show _ ≤ 4 * (b + 1); omega)).congr fun v w573381 => ?_⟩
  · obtain ⟨n0, n1⟩ := nz v w573381
    simp only [v594492, v229546, Pi.pow_apply]; field_simp
  · obtain ⟨n0, n1⟩ := nz v w573381
    have := w732350 v w573381
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [v229546]; field_simp
    rw [pow_succ (w696482 K θ J _), this]; ring

end w399838.v999912.w387038

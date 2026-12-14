import P.M77963
import P.M03552
import P.M06464

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace w399838.w276988.w241185
open w581521 w581521.Z Matrix Filter Topology Metric
open w964983 (w379299)
open w810138.F (v343061)

theorem v952775 {a u : ℕ} {E μ b : ℝ} (a1 : 1 ≤ a) (w465394 : 0 ≤ E) (w310890 : 0 ≤ μ) (h : E ≤ a * Real.exp (-(μ / a))) (l : (u * (a * a) : ℕ) ≤ b) :
    E / b * (u * (1 + μ)) ≤ 1 := by
  have a2 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 a1
  have k : 1 + μ ≤ a * Real.exp (μ / a) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have := mul_le_mul h k (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [div_mul_eq_mul_div, mul_left_comm]
  push_cast at l
  exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left this u.cast_nonneg).trans l) (le_trans (by positivity) l)
theorem w134420 (w457948 : v783488.v824674) {D : w063846} {C : D.v410370} {R a u b : ℕ} (n : D.n ≤ a) (w833697 : R ≤ a) (a1 : 1 ≤ a) (w109143 : a ≤ u)
    (u1 : a * (a * (1 + a) * (1 + a)) ≤ u) (w780697 : (a * (1 + a)) ^ a ≤ u) (l : (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ b)
    (jac : w547436 R a C) (nu : w923070 a C) (up : w670138 a C) (ch : w443625 D R a) (sz : w152828 D a) : w664600 R b C := fun c w010438 x m t r w425014 w485201 => by
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  obtain ⟨-, c1, -⟩ := (ch.2 c w010438).2.2 x m.1
  obtain ⟨x0, x1, -⟩ := c.bij.2 x m.1
  have xa : ‖x‖ ≤ a := m.2.trans (Nat.cast_le.2 w833697)
  have y := w425014.2 _ m.1
  obtain ⟨γ, g, -, -, -, e⟩ := up _ y
  have g' := v783488.w851393.w206181 g
  obtain ⟨s, w398963, mv⟩ : ∃ s, w379299 D s ∧ ∀ y, s *ᵥ y = v089970 γ (t *ᵥ y) := ⟨_, w384949.w562004 (w384949.w818455 g') w425014, fun y => (mulVec_mulVec _ _ _).symm⟩
  have par : ∀ z ∈ D.X, ∀ i, v343061 (C.θ 3) i (t *ᵥ z) = v343061 (C.θ 3) i (s *ᵥ z) ∧ (C.θ 3 (s *ᵥ z) i ≠ 0 → C.θ 3 (t *ᵥ z) i ≠ 0) := fun z w i => by
    obtain ⟨q, q0, e⟩ := (B.sep _ (w425014.2 _ w) _ (w964983.P.w893910 g' (w425014.2 _ w))).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact ⟨funext fun j => by simp only [v343061, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ q0],
      fun z o => z (by rw [e, Pi.smul_apply, o, smul_zero])⟩
  have w464246 : ∀ t, w379299 D t → ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => C.θ 3 (t *ᵥ c.pt v) i) v := fun t w425014 i v w573381 =>
    (((w499379 _).1 (B.w499379 i).1 _ (c.bij.2 _ (w425014.2 _ (c.bij.1 v w573381).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (w384949.w628987 D c t w425014 v w573381).1).congr
      ((c.op.1.eventually_mem w573381).mono fun v w573381 => congrArg (C.θ 3 · i) (c.bij.2 _ (w425014.2 _ (c.bij.1 v w573381).1)).2.1)
  rw [← mv] at e
  have y' := w398963.2 _ m.1
  have ne := B.model.ne _ y'
  obtain ⟨i₀, -, w382937⟩ := Finset.univ.exists_max_image (fun i => ‖C.θ 3 (s *ᵥ x) i‖) ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have w404413 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => w382937 i (Finset.mem_univ _)
  have one : ∀ i, ‖v343061 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1 := fun i => by
    rw [(par x m.1 i₀).1]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (w382937 i (Finset.mem_univ _)) (norm_nonneg _))
  obtain ⟨I, hI⟩ := jac c w010438 x m t i₀ w425014 one ((par x m.1 i₀).2 (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le w404413)))
  have w465394 : 0 ≤ w644468 C (t *ᵥ x) := w856118.w973630
  have w := v952775 a1 w465394 (norm_nonneg _) e (Nat.cast_le.2 l)
  have l' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos a1 a1)).trans l
  have w579066 : 0 ≤ w644468 C (t *ᵥ x) / b := by positivity
  have w247127 := (le_mul_of_one_le_right w579066 (w984496 (a1.trans (Nat.le_add_right _ _)))).trans w
  have p1 : 0 < v132842 a x := w338283
  have p2 : 0 < v132842 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x) := w338283
  have r1 : r ≤ ‖C.θ 3 (s *ᵥ x)‖ * (v132842 a x)⁻¹ / (4 * v132842 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) := by
    have k := pow_le_one₀ (n := a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) (by positivity) w
    have w456038 : 4 * v132842 a x ≤ v132842 (4 * u) (s *ᵥ x) := le_trans (by push_cast; linarith [w931963 xa w780697]) (w542220 (by omega))
    have w475049 := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left w456038 p2.le).trans (w018514 le_rfl)) (w338283 (b := a) (y := s *ᵥ x)).le).trans
      (w018514 le_rfl)
    rw [mul_pow] at k
    have w303567 := ((mul_le_mul (w485201.trans_le (pow_le_pow_of_le_one w579066 w247127 l')) w475049 (mul_pos w338283 (by positivity)).le (by positivity)).trans k).trans
      (nu _ y').2
    rw [mul_left_comm] at w303567
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact le_of_eq_of_le (by ring) (le_of_mul_le_mul_left w303567 w338283)
  have w456038 := fun v (w573381 : v ∈ ball (c.cd x) r) => w856118.w513605 (F := fun v => C.θ 3 (s *ᵥ c.pt v)) (i₀ := i₀) (δ := (v132842 a x)⁻¹)
    (P := v132842 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) (v₁ := c.cd x) (differentiableOn_pi.2 fun i v w573381 =>
    (w464246 s w398963 i v (c1 v (ball_subset_closedBall w573381)).1).differentiableAt.differentiableWithinAt) (fun v w573381 => by
      obtain ⟨v1, v2⟩ := c1 v (ball_subset_closedBall w573381)
      have v3 : ‖c.pt v‖ ≤ 1 + a := (norm_le_insert' _ x).trans ((add_comm _ _).trans_le (add_le_add (v2.trans
        ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 w573381).le p1.le).trans_eq (mul_inv_cancel₀ p1.ne'))) xa))
      refine (nu _ (w398963.2 _ (c.bij.1 v v1).1)).1.trans (w567631 (a := u) ((pi_norm_le_iff_of_nonneg w338283.le).2 fun i =>
        (w384949.w949409 ((sz.1 x m.1).2.2 s w398963.1) _ i).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 u1) (by positivity)).trans
          (w726036 (y := s *ᵥ x) (a1.trans w109143))))) le_rfl)
      refine (mul_le_mul (Nat.cast_le.2 n) (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl xa)
        (by positivity)) a.cast_nonneg) v3 (norm_nonneg _) (by positivity)) (by positivity) a.cast_nonneg).trans_eq ?_
      push_cast; ring) (inv_pos.2 p1) (by rwa [x1]) (by rwa [x1]) ((mem_ball.1 w573381).trans_le (by rw [x1]; exact r1))
  have w475049 : ∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖v343061 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3 := fun v w573381 =>
    have o := (c1 v (ball_subset_closedBall (w456038 v w573381).1)).1
    ⟨o, (par _ (c.bij.1 v o).1 i₀).2 (w456038 v w573381).2.1, (congrArg norm (par _ (c.bij.1 v o).1 i₀).1).trans_le (w456038 v w573381).2.2⟩
  have w085426 : a ≤ b := (Nat.le_add_right _ _).trans l'
  exact ⟨i₀, I, w485201.trans_le (pow_le_one₀ w579066 w247127), one, fun v w573381 => analyticAt_pi_iff.2 fun p =>
    (w464246 t w425014 _ v (w475049 v w573381).1).div (w464246 t w425014 _ v (w475049 v w573381).1) (w475049 v w573381).2.1, w475049, w485201.trans_le ((pow_le_pow_of_le_one w579066 w247127 w085426).trans
      ((pow_le_pow_left₀ w579066 (div_le_div_of_nonneg_left w465394 (Nat.cast_pos.2 a1) (Nat.cast_le.2 w085426)) a).trans hI))⟩
theorem w923779 {a : ℕ} (h : 3 ≤ a) : ∃ u, a ≤ u ∧ a * (a * (1 + a) * (1 + a)) ≤ u ∧ (a * (1 + a)) ^ a ≤ u ∧
    (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ w060607.w857491^[3] a := by
  have l := w060607.w962675 a
  have l1 := w060607.w962675 (w060607.w857491 a)
  have w079641 := w060607.v032406 a
  have w166225 := w060607.v049081 (x := a) (a := a + 2) (b := 4) le_rfl (by omega)
  have w285968 := w060607.v049081 (x := w060607.w857491 a) (a := a * (1 + a)) (b := a) (le_trans (Nat.mul_le_mul (by omega) (by omega))
    (w079641.trans (Nat.le_add_right _ _))) (l.trans (Nat.le_add_right _ _))
  have w924829 : _ ≤ w060607.w857491^[3] a := w060607.v049081 (x := w060607.w857491 (w060607.w857491 a)) (b := 5) le_rfl (Nat.add_le_add_right (h.trans (l.trans l1)) 2)
  refine ⟨_, l.trans l1, le_trans (le_trans ?_ w166225) l1, w285968, le_trans ?_ w924829⟩
  · rw [show (a + 2) ^ 4 = (a + 2) * ((a + 2) * (a + 2) * (a + 2)) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  · have := l.trans l1
    generalize w060607.w857491 (w060607.w857491 a) = u at this
    exact (Nat.mul_le_mul (Nat.add_le_add this (Nat.add_le_add_right (Nat.mul_le_mul (show _ ≤ 3 * u + 1 by omega) (Nat.add_le_add_right this 1)) _))
      (Nat.mul_le_mul this this)).trans (Nat.le.intro (k := u ^ 5 + 7 * u ^ 4 + 31 * u ^ 3 + 79 * u ^ 2 + 80 * u + 32) (by ring))
theorem w172795 (w457948 : v783488.v824674) {F : ℕ → ℕ} {S : w911996} (g : w265480 F) (jac : w412175 F S) (nu : w245590 F S) (up : w335341 F S) (ch : w832119 F) (sz : w226213 F) :
    w633148 (w733626 F) S := fun D R b s l => by
  have w833697 : R ≤ F R := J.w844177 g zero_le_one R
  have B : w524132 (F R) := s.1.trans w833697
  obtain ⟨u, u0, u1, w780697, w991243⟩ := w923779 (a := F R) (le_trans (by omega) B)
  exact w134420 w457948 (s.2.1.1.trans w833697) w833697 (le_trans (by omega) B) u0 u1 w780697 (w991243.trans ((w060607.w461592 B).trans
    ((w283641 (i := 1) (k := 2) g R).trans (w298627 g l)))) (jac D R _ s le_rfl) (nu D R _ s le_rfl) (up D R _ s le_rfl) (ch D R _ s le_rfl)
      (sz D R _ s le_rfl)
end w399838.w276988.w241185

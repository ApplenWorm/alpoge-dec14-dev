import P.M73985
import P.M90858
import P.M76503
import P.M92289

set_option autoImplicit false
noncomputable section
namespace w399838.w059462
open Matrix w581521 w581521.w926680 w060607

theorem w628094 : w394847 := fun e _ Ψ b h d => w945029.w628094 e d Ψ b h
theorem w220802 : w680175 := fun _ _ _ _ _ _ _ _ hQ hA r w744651 hT hu _ h => w555924.w220802 hQ hA r w744651 hT hu h
theorem w102136 : w108477 := fun n Q K ρ ε v hQ hK b w575353 r1 h p hp q hq => by
  obtain ⟨T, U, o, c, s, l⟩ := w555924.v738330 hQ w575353 r1
  obtain ⟨i, -, m⟩ := c p (b p hp)
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h p hp p hp (s i p m p m))
  exact (w945029.v113546 hK T U o (fun x u => c x (b x u)) e0 (fun i _ x u y w => h y w.1 x u.1 (s i y w.2 x u.2)) q hq p hp).trans
    (mul_le_mul_of_nonneg_right l e0)

theorem w325292 {k R : ℕ} (h : 4 * k ≤ R) : w857491^[k] R ≤ A 1 R := (w844177 h).trans (ack_mono_left R (by norm_num : 4 ≤ 6))
theorem w056814.mono {n R R' : ℕ} {K : Type} [CommRing K] {T : w427199 n K} (h : w056814 R T) (l : R ≤ R') : w056814 R' T :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem w394383 {n R S : ℕ} (T : w427199 n ℚ) (b : w399838.w524132 R) (l : n ≤ S) (s : S ≤ w857491 (w857491 R)) (w624511 : 3 ≤ S)
    (h : ∀ i j, (T i j).den ≤ S ∧ |(T i j).num| ≤ S) : w056814 (A 1 R) T := by
  have a : 3 * S ≤ w857491 (w857491 S) := (v904578 w624511 le_rfl).trans (w962675 _)
  obtain ⟨P, p0, d, c, e⟩ := w555924.w982158 (M := w857491 (w857491 S)) T l (by omega) h (v904578 (v904578 le_rfl le_rfl) (w414567 S)) (by omega)
  have w760360 := w325292 (k := 5) (R := R) (le_trans (by norm_num) b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at w760360
  refine w056814.mono ⟨P, p0, d.trans (le_trans (by omega) (w962675 _)), fun i => (c i).trans (Nat.cast_le.2 (v049081 (by omega) (by omega))), ?_⟩
    ((w369498 (w369498 (w369498 s))).trans w760360)
  exact (Polynomial.aeval_def _ _).trans ((congrArg (fun f => P.eval₂ f T) (RingHom.eq_intCast' _)).trans e)
theorem w982158 : w753264 := fun _ _ T b l h => w394383 T b l ((w962675 _).trans (w962675 _)) (le_trans (by norm_num) b) h

theorem ht {R : ℕ} {a x y : ℚ} (a1 : a.den = 1) (a2 : |a| ≤ 1) (r : 1 ≤ R) (hx : x.den ≤ R ∧ |x.num| ≤ R) (hy : y.den ≤ R ∧ |y.num| ≤ R) :
    (a + x + (a + y)).den ≤ 4 * R * (R * R) ∧ |(a + x + (a + y)).num| ≤ (4 * R * (R * R) : ℕ) := by
  have e : ∀ q : ℚ, ((|q.num| : ℤ) : ℚ) = |q| * q.den := fun q => by
    rw [Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have f : ∀ q : ℚ, |q.num| ≤ R → |q| ≤ R := fun q h => (le_mul_of_one_le_right (abs_nonneg q) (Nat.one_le_cast.2 q.den_pos)).trans
    ((e q).ge.trans (by exact_mod_cast h))
  have d := (Rat.add_den_dvd _ _).trans (mul_dvd_mul (Rat.add_den_dvd a x) (Rat.add_den_dvd a y))
  rw [a1, one_mul, one_mul] at d
  replace d := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) d).trans (Nat.mul_le_mul hx.1 hy.1)
  refine ⟨d.trans (Nat.le_mul_of_pos_left _ (by omega)), Int.cast_le (R := ℚ).1 ?_⟩
  have r' : (1 : ℚ) ≤ R := Nat.one_le_cast.2 r
  rw [e]
  push_cast
  refine mul_le_mul ?_ (by exact_mod_cast d) (Nat.cast_nonneg _) (by positivity)
  linarith [abs_add_le (a + x) (a + y), abs_add_le a x, abs_add_le a y, f x hx.2, f y hy.2]
theorem w936246 {n R : ℕ} (t : Fin 2 → w427199 n ℚ) (b : w399838.w524132 R) (l : n ≤ R) (h : ∀ k i j, (t k i j).den ≤ R ∧ |(t k i j).num| ≤ R) :
    w056814 (A 1 R) (1 + t 0 + (1 + t 1)) := by
  have r : 4 ≤ R := le_trans (by norm_num) b
  have u : 4 * R ≤ 4 * R * (R * R) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine w394383 (S := 4 * R * (R * R)) _ b (by omega) (v904578 (v904578 r le_rfl) (v904578 le_rfl le_rfl)) (by omega) fun i j =>
    ht (a := (1 : w427199 n ℚ) i j) ?_ ?_ (by omega) (h 0 i j) (h 1 i j) <;> rw [one_apply] <;> split_ifs <;> simp

theorem w764916 (k : ℕ) : Monotone (X k) := Real.exp_monotone.iterate k
theorem w222045 (k R : ℕ) : X k R ≤ (w857491^[k] R : ℕ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Real.exp_le_exp.2 ih).trans ?_
    generalize w857491^[k] R = m
    have : 3 ^ m ≤ w857491 m := by
      cases m with
      | zero => simp [w857491]
      | succ m => exact v049081 (by omega) (by omega)
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m).trans (by exact_mod_cast this)
theorem w975589 {k R : ℕ} (h : 4 * k ≤ R) : X k R ≤ (A 1 R : ℕ) := (w222045 k R).trans (Nat.cast_le.2 (w325292 h))
theorem w641319.mono {b b' : ℝ} {D : w063846} {y t P} (h : w641319 b D y t P) (w277002 : 0 ≤ b) (l : b ≤ b') : w641319 b' D y t P := fun W w k => by
  obtain ⟨v, a, c, d, x, e, f, g⟩ := h W w k
  exact ⟨v, a, c, d, x, e, f, fun z m => (g z m).trans (mul_le_mul_of_nonneg_right l
    (not_lt.1 fun o => by nlinarith [g z m]))⟩

end w399838.w059462

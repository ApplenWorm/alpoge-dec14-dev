import P.M72525

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w678882
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : w682062 e) {d j : ℕ} {y : r.O}

def N (a b : ℕ) (y : r.O) : Prop := ∃ s z, r.τ.1 ^ a * y = r.ι s + p ^ b * z
theorem w697783 (b : ℕ) (h : y ∈ r.A d) : N r (d * b) b y := by
  induction b generalizing y with
  | zero => exact ⟨0, y, by simp⟩
  | succ b ih =>
    obtain ⟨s, y', m, rfl⟩ := v651521 r h
    obtain ⟨s', z, q⟩ := ih m
    refine ⟨X 0 ^ (d * (b + 1)) * s + (p : w413510 1 e.W) * s', z, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_natCast, ← r.w857491.2.2]
    linear_combination p * q + r.τ.1 ^ (d * b) * y' * up r d
theorem w408104 {a b : ℕ} (h : N r a (b + 1) (p * y)) : N r a b y := by
  obtain ⟨s, z, q⟩ := h
  obtain ⟨s', t⟩ := v609327 r (s := s) (z := r.τ.1 ^ a * y - p ^ b * z) (by linear_combination -q)
  exact ⟨s', z, sub_eq_iff_eq_add.1 t⟩
theorem w396109 (wt : w460388) {a : ℕ} {s} (h : (p : r.O) ∣ r.τ.1 ^ a * y ^ p - r.ι s) : ∃ s', (p : r.O) ∣ r.τ.1 ^ (a / p) * y - r.ι s' := by
  obtain ⟨j, s₀, q⟩ := v798554 r y
  by_cases c : C (p : e.W) ∣ s₀
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact ((r.τ.isUnit.pow j).dvd_mul_left.1 ((dvd_sub_left (by simpa only [map_natCast] using map_dvd r.ι c)).1 q)).mul_left _
  obtain ⟨i, v, s', u, rfl⟩ := w008650 (w413722 wt) c
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.w857491.2.2, ← sub_sub, dvd_sub_left (dvd_mul_right _ _)] at q
  have l : p * j ≤ a + p * i := le_of_not_gt fun l => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt l
    have t := dvd_sub (h.mul_left (r.τ.1 ^ (p * j))) ((q.trans (sub_dvd_pow_sub_pow _ _ p)).mul_left (r.τ.1 ^ a))
    rw [show r.τ.1 ^ (p * j) * (r.τ.1 ^ a * y ^ p - r.ι s) - r.τ.1 ^ a * ((r.τ.1 ^ j * y) ^ p - (r.τ.1 ^ i * r.ι v) ^ p) =
      r.τ.1 ^ (a + p * i) * r.ι (v ^ p - X 0 ^ (k + 1) * s) by
        rw [map_sub, map_mul, map_pow, map_pow, ← r.w857491.2.2, mul_pow _ y, ← pow_mul', hk]; ring, (r.τ.isUnit.pow _).dvd_mul_left] at t
    have := map_dvd constantCoeff (r.w318654.2.2.2 _ t)
    rw [map_natCast, map_sub, map_mul, map_pow, map_pow, constantCoeff_X, zero_pow k.succ_ne_zero, zero_mul, sub_zero] at this
    exact (w180904 wt _).2 this ((u.map _).pow p)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j ≤ a / p + i by
    rw [← Nat.add_mul_div_left a i e.v.hp.1.pos, Nat.le_div_iff_mul_le e.v.hp.1.pos, mul_comm]; exact l)
  refine ⟨X 0 ^ k * v, (r.τ.isUnit.pow i).dvd_mul_left.1 ?_⟩
  rw [map_mul, map_pow, ← r.w857491.2.2, mul_sub, ← mul_assoc, ← pow_add, add_comm, hk, add_comm, pow_add, mul_assoc,
    mul_left_comm (r.τ.1 ^ i), ← mul_sub]
  exact q.mul_left _
theorem w826977 (wt : w460388) {a b : ℕ} (h : N r a b (r.φ y)) : N r (a / p) b y := by
  induction b generalizing y with
  | zero => exact ⟨0, r.τ.1 ^ (a / p) * y, by simp⟩
  | succ b ih =>
    obtain ⟨s, z, q⟩ := h
    obtain ⟨c, f⟩ := Ideal.mem_span_singleton.1 (r.w318654.2.1 y)
    obtain ⟨s', w, t⟩ := w396109 r wt (y := y) (a := a) (s := s) ⟨p ^ b * z - r.τ.1 ^ a * c, by linear_combination q - r.τ.1 ^ a * f⟩
    obtain ⟨w, rfl⟩ := (r.τ.isUnit.pow (a / p)).dvd (a := w)
    have fι : ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) := RingHom.congr_fun r.w857491.2.1
    have t' := congrArg r.φ t
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_natCast, fι, r.w857491.2.2, fι, r.w857491.1.2.2.1, map_pow, ← r.w857491.2.2, ← pow_mul] at t'
    obtain ⟨s₁, z₁, k⟩ := ih (w408104 r (y := r.φ w) ⟨s - X 0 ^ (a % p) * r.φ₁ s', z, by
      have := congrArg (r.τ.1 ^ ·) (Nat.div_add_mod a p)
      simp only [pow_add] at this
      rw [map_sub, map_mul, map_pow, ← r.w857491.2.2]
      linear_combination q - r.τ.1 ^ (a % p) * t' + (r.φ y - p * r.φ w) * this⟩)
    exact ⟨s' + (p : w413510 1 e.W) * s₁, z₁, by rw [map_add, map_mul, map_natCast]; linear_combination t + p * k⟩
theorem ext (w603763 : w300258) (wt : w460388) : w745613 := fun _ => ⟨1, one_pos, fun p e _ p1 r n c B B' d j m h => by
  have st : ∀ a b, (∀ i k, N r a (b + 2) (c i k)) → ∀ i k, N r (a / p) b (c i k) := fun a b x i k => by
    choose s z q using x
    have t : r.τ.1 ^ a • c = (of s).map r.ι + (p : r.O) ^ (b + 2) • of z := Matrix.ext q
    have := congrFun₂ (show r.τ.1 ^ a • (p : r.O) ^ 2 • c.map r.φ = (B * of s * B').map r.ι + (p : r.O) ^ (b + 2) •
      (B.map r.ι * of z * B'.map r.ι) by
        rw [h, ← smul_mul_assoc, ← mul_smul_comm, t, mul_add, add_mul, Matrix.map_mul, Matrix.map_mul, mul_smul_comm, smul_mul_assoc]) i k
    exact w826977 r wt (w408104 r (w408104 r ⟨_, _, by rw [← mul_assoc (p : r.O), ← sq]; exact this⟩))
  have it : ∀ t a b, (∀ i k, N r a (b + 2 * t) (c i k)) → ∀ i k, N r (a / p ^ t) b (c i k) := fun t => by
    induction t with
    | zero => exact fun a b x => by simpa using x
    | succ t ih => exact fun a b x => by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact ih _ _ (st a (b + 2 * t) x)
  have z : ∀ i k b, N r 0 b (c i k) := fun i k b => by
    generalize hm : j + d * b + 4 * d = t
    have := it (2 * t) (d * (b + 2 * (2 * t)) + j) b (fun i k => (w697783 r _ (m i k)).imp fun _ x => x.imp fun _ q => by
      rw [pow_add, mul_assoc, q]) i k
    have l : (t + 1) ^ 2 ≤ p ^ (2 * t) := by rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_pow_self p1) 2
    rwa [Nat.div_eq_of_lt (by nlinarith [Nat.mul_le_mul_right t (show 4 * d ≤ t by omega)])] at this
  choose s q using fun i k => w160042 r w603763 (w501368 r {y | ∀ b, N r 0 b y} (fun y x => by
    obtain ⟨s, w, q⟩ := x 1
    refine ⟨s, w, fun b => ?_, by linear_combination (norm := (rw [w916375]; ring1)) q⟩
    obtain ⟨s', w', q'⟩ := x (b + 1)
    exact w408104 r ⟨s' - s, w', by rw [map_sub]; linear_combination q' - q⟩) (z i k))
  exact ⟨of s, Matrix.ext q⟩⟩

end w581521.w380013.w678882

import Mathlib
set_option autoImplicit false

namespace w249175.P.w838839

theorem w641148 {c κ G N d t ω Z U : ℝ} (c1 : 1 ≤ c) (hκ : 10 * c ^ 3 ≤ κ) (w172155 : 4 ≤ G) (w966260 : 1 ≤ N) (d1 : 1 ≤ d) (t0 : 0 ≤ t) (w512847 : Z = 16 * c ^ 2 * G ^ 2 * N ^ 2 * d ^ 3)
    (hU : U = 2 * c ^ 2 * (G * ω + 1)) (h : Z * (t + 1) ≤ G * ω) : d + 2 * d ^ 3 * (U / Z) ≤ ω ∧ G * (N ^ 2 * t) ≤ ω ∧ 4 * (N ^ 2 * t) ≤ ω ∧ ω + U + c * (t + U) ≤ κ * (G * ω) ∧
      c * (c * (G * ω / κ + 1) + 1) < G * ω := by
  have w400965 : 0 < G := by linarith
  have c2 : 1 ≤ c ^ 2 := one_le_pow₀ c1
  have w915672 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ c1 (by norm_num)
  have cc : c ≤ c ^ 2 := le_self_pow₀ c1 two_ne_zero
  have N2 : 1 ≤ N ^ 2 := one_le_pow₀ w966260
  have d3 : d ≤ d ^ 3 := le_self_pow₀ d1 three_ne_zero
  have w : 16 * c ^ 2 * G * N ^ 2 * d ^ 3 * (t + 1) ≤ ω := le_of_mul_le_mul_left (by rw [w512847] at h; linarith) w400965
  have w247127 : 16 * 1 * G * N ^ 2 * 1 * (t + 0) ≤ ω := le_trans (by gcongr <;> linarith) w
  have w187560 : 16 * 1 * 1 * 1 * d * (0 + 1) ≤ ω := le_trans (by gcongr; linarith) w
  have w850106 : 16 * c ^ 2 * 1 * 1 * 1 * (0 + 1) ≤ ω := le_trans (by gcongr <;> linarith) w
  have w392929 : 16 * 1 * 1 * 1 * 1 * (t + 0) ≤ ω := le_trans (by gcongr <;> linarith) w
  have p : 0 ≤ N ^ 2 * t := by positivity
  have p' := mul_le_mul_of_nonneg_right w172155 p
  obtain ⟨V, hV⟩ : ∃ V, G * ω = V := ⟨_, rfl⟩
  have v : ω ≤ V := hV ▸ le_mul_of_one_le_left (by linarith) (by linarith)
  have w105420 : 0 ≤ V := by linarith
  have u : U ≤ 4 * (c ^ 2 * V) := by rw [hU, hV]; nlinarith
  have a : 2 * d ^ 3 * (U / Z) ≤ ω / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by rw [w512847]; positivity)]
    calc _ ≤ 2 * d ^ 3 * (4 * (c ^ 2 * V)) * 1 * 1 := by rw [mul_one, mul_one]; gcongr
      _ ≤ 2 * d ^ 3 * (4 * (c ^ 2 * V)) * G * N ^ 2 := by gcongr; linarith
      _ = _ := by rw [w512847, ← hV]; ring
  have w747348 := mul_le_mul_of_nonneg_right c2 w105420
  have w583709 := mul_le_mul_of_nonneg_right w915672 w105420
  have w462446 := mul_le_mul_of_nonneg_right cc w105420
  have w810668 := mul_le_mul_of_nonneg_right hκ w105420
  have w623347 : c * (t + U) ≤ c * (V + 4 * (c ^ 2 * V)) := by gcongr; linarith
  have w355749 : c ^ 2 * (V / κ) ≤ V / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  rw [hV]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem small {Z c d t V : ℝ} {E e : ℕ} (c1 : 1 ≤ c) (hc : 7 * c ^ 2 ≤ Z) (hd : d ≤ Z) (w465394 : E ≠ 0) (he : e ≤ E) (t0 : 0 ≤ t) (h : V ≤ Z ^ E * (t + 1))
    (l : d + 2 * c ^ 2 * (V + 1) ≤ Z ^ (E + 1) → 1 ≤ (Z ^ (E + 1)) ^ e * t) : 1 ≤ Z ^ (E + 1) ^ 2 * t ∧ V ≤ Z ^ (E + 1) ^ 2 * t := by
  have c2 : 1 ≤ c ^ 2 := one_le_pow₀ c1
  have w970999 : 1 ≤ Z := by linarith
  have a := le_self_pow₀ w970999 w465394
  have p : 1 ≤ (Z ^ (E + 1)) ^ E := one_le_pow₀ (one_le_pow₀ w970999)
  have q : 1 ≤ (Z ^ (E + 1)) ^ E * t := (le_total 1 t).elim (one_le_mul_of_one_le_of_one_le p) fun t1 => (l (by
    have b : V + 1 ≤ 3 * Z ^ E := by nlinarith
    rw [pow_succ Z]
    nlinarith [mul_le_mul_of_nonneg_left b (zero_le_one.trans c2), mul_le_mul_of_nonneg_left hc (show 0 ≤ Z ^ E by positivity)])).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ w970999) he) t0)
  have r : t + 1 ≤ Z * ((Z ^ (E + 1)) ^ E * t) := by nlinarith [le_mul_of_one_le_left t0 p]
  have s : Z ^ E * (t + 1) ≤ Z ^ (E + 1) ^ 2 * t := (mul_le_mul_of_nonneg_left r (by positivity)).trans_eq (by ring)
  exact ⟨(one_le_mul_of_one_le_of_one_le (w970999.trans a) (by linarith)).trans s, h.trans s⟩

theorem w719260 {x n : ℕ} (h : 2 ≤ x) (hn : n ≤ x ^ 2) : x ^ n ≤ (x ^ x ^ x ^ x ^ x).factorial :=
  have p : 0 < x := by omega
  (Nat.pow_le_pow_right p (hn.trans (Nat.pow_le_pow_right p (h.trans (Nat.le_self_pow (pow_pos p _).ne' x))))).trans (Nat.self_le_factorial _)

theorem w986759 {c G R E d W : ℕ} (c1 : 1 ≤ c) (w588463 : 1 ≤ R) (d1 : 1 ≤ d) (w149378 : 16 ≤ G) (hc : c ≤ G) (hR : R ≤ G) (hE : E + 1 ≤ G) (hW : (G ^ G ^ G ^ G ^ G).factorial ≤ W) :
    let Z := 16 * c ^ 2 * G ^ 2 * (R ^ (2 * G)) ^ 2 * d ^ 3; d + 1 ≤ Z ∧ 7 * c ^ 2 ≤ Z ∧ Z ^ (E + 1) ^ 2 ≤ (2 * d) ^ W := by
  have w966260 : 1 ≤ R ^ (2 * G) := Nat.one_le_pow _ _ w588463
  have d3 : d ≤ d ^ 3 := Nat.le_self_pow three_ne_zero d
  obtain ⟨A, hA⟩ : ∃ A, 16 * c ^ 2 * G ^ 2 * (R ^ (2 * G)) ^ 2 = A := ⟨_, rfl⟩
  have a : 16 * c ^ 2 * 1 ^ 2 * 1 ^ 2 ≤ A := hA ▸ by gcongr; omega
  have c2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ c1
  have b : A * (E + 1) ^ 2 ≤ W := calc
    _ ≤ G * G ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * G ^ 2 := hA ▸ by gcongr
    _ = G ^ (4 * G + 7) := by ring
    _ ≤ _ := (w719260 (by omega) (by nlinarith)).trans hW
  rw [hA]
  refine ⟨by nlinarith, by nlinarith, le_trans (Nat.pow_le_pow_left ?_ _) ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) b))⟩
  rw [mul_pow]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right d1 (by omega))

theorem w401430 {c : ℕ} (h : 10 ≤ c) : 10 * c ^ 3 ≤ (c ^ c ^ c ^ c ^ c).factorial :=
  ((Nat.mul_le_mul_right _ h).trans_eq (pow_succ' c 3).symm).trans (w719260 (by omega) (by nlinarith))

theorem v945348 {e n G : ℕ} (h : 3 ≤ G) (he : e ≤ G) (hn : n ≤ G) : (((2 * e + 1) ^ n * (2 * 0 + 1) ^ n : ℕ) : ℝ) ^ 2 ≤ ((G : ℝ) ^ (2 * G)) ^ 2 := by
  have a : (2 * e + 1) ^ n * (2 * 0 + 1) ^ n ≤ G ^ (2 * G) := by
    rw [mul_zero, zero_add, one_pow, mul_one, pow_mul]
    exact (Nat.pow_le_pow_left (by nlinarith) n).trans (Nat.pow_le_pow_right (by positivity) hn)
  exact_mod_cast Nat.pow_le_pow_left a 2

theorem v184954 {c w H V : ℝ} (c1 : 1 ≤ c) (hw : w ≤ c) (w105420 : 0 ≤ V) (h : H ≤ w * (V + 1)) : c * (H + 1) ≤ 2 * c ^ 2 * (V + 1) ∧ 1 ≤ 2 * c ^ 2 * (V + 1) ∧ V ≤ 2 * c ^ 2 * (V + 1) := by
  have a : H ≤ c * (V + 1) := h.trans (by gcongr)
  have b : V + 1 ≤ c * (V + 1) := le_mul_of_one_le_left (by linarith) c1
  have e : c * (V + 1) ≤ c * (c * (V + 1)) := le_mul_of_one_le_left (by linarith) c1
  have f : c * (H + 1) ≤ c * (c * (V + 1) + c * (V + 1)) := by gcongr; linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem v224196 {q τ : ℝ} {m : ℕ} (hm : m ∈ ({1, 2} : Set ℕ)) (w416359 : 0 ≤ τ) (h : q ≤ τ) : ((m : ℤ) : ℝ) ^ 2 * q ≤ 4 * τ := by
  rcases hm with rfl | rfl <;> push_cast <;> linarith

theorem v957260 {f f₁ d : ℕ} {l Ω ω : ℝ} (h₁ : f₁ ≤ f) (h : f ≤ d) (w122350 : 0 ≤ Ω) (hl : l ≤ 2 * f ^ 3 * Ω) (e : d + 2 * d ^ 3 * Ω ≤ ω) : f₁ + l ≤ ω :=
  le_trans (add_le_add (Nat.cast_le.2 (h₁.trans h)) (hl.trans (by gcongr))) e
end w249175.P.w838839

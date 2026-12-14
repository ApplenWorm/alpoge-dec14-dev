import P.M37232
set_option autoImplicit false
namespace w299695
open w810138

def w086616 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace w086616
variable {f f' : ℕ → ℕ} {c c' : ℕ}
theorem const (a : ℕ) : w086616 a fun _ => a := fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)
theorem v011996 : w086616 1 fun X => X := fun X _ => by simp
theorem mul (h : w086616 c f) (h' : w086616 c' f') : w086616 (c + c') fun X => f X * f' X := fun X hX => by
  rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)
theorem add (h : w086616 c f) (h' : w086616 c' f') : w086616 (max c c' + 1) fun X => f X + f' X := fun X hX => by
  have a : f X ≤ X ^ max c c' := (h X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have b : f' X ≤ X ^ max c c' := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have := Nat.mul_le_mul_left (X ^ max c c') hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
theorem pow (h : w086616 c f) (n : ℕ) : w086616 (c * n) fun X => f X ^ n := fun X hX => by
  rw [pow_mul]; exact Nat.pow_le_pow_left (h X hX) n
theorem ex (h : w086616 c f) : ∃ c', c' = c ∧ ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c' := ⟨c, rfl, h⟩
end w086616

theorem w172116 {σ : Type} {f : MvPolynomial σ ℤ} {b b' : ℕ} (h : w250134.w418758 f b (2 ^ b)) (hb : b ≤ b') : w250134.w418758 f b' (2 ^ b') :=
  fun t ρ h1 h2 => (h t ρ h1 h2).trans (mul_le_mul (pow_le_pow_right₀ one_le_two hb) (pow_le_pow_right₀ h1 hb)
    (by positivity) (by positivity))
theorem w280880 {σ : Type} (i : σ) {n Y : ℕ} (h : n + 1 ≤ Y) : w250134.w418758 (MvPolynomial.X i ^ n - 1) Y (2 ^ Y) := fun t ρ h1 h2 => by
  rw [map_sub, map_pow, MvPolynomial.aeval_X, map_one]
  have a : ‖t i ^ n‖ ≤ ρ ^ Y := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (h2 i) n).trans (pow_le_pow_right₀ h1 (by omega))
  have b : 1 ≤ ρ ^ Y := one_le_pow₀ h1
  have c : (2 : ℝ) ≤ 2 ^ Y := le_self_pow₀ one_le_two (by omega)
  have d := norm_sub_le (t i ^ n) 1
  rw [norm_one] at d
  nlinarith
theorem w911182 (M : ℕ) : ∃ C : ℕ, C = (M + 1) * M ∧ ∑ p ∈ Finset.range (M + 1), Real.log p ≤ C := ⟨_, rfl, by
  have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun p : ℕ => Real.log p) (M : ℝ) fun p hp =>
    (Real.log_le_self (Nat.cast_nonneg p)).trans (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)))
  simpa using this⟩

variable {g M b b' c c' : ℕ}
theorem w767388.mono (h : w767388 g M b) (hb : b ≤ b') : w767388 g M b' := by
  have w277002 : (0 : ℝ) < b := Nat.cast_pos.2 (h.v585129.trans_le h.le.1)
  have w128421 : (b : ℝ) ≤ b' := Nat.cast_le.2 hb
  have bi : 1 / (b' : ℝ) ≤ 1 / b := one_div_le_one_div_of_le w277002 w128421
  refine ⟨h.low, ⟨h.le.1.trans hb, h.le.2.trans hb⟩, h.dvd, h.w441847, h.w670872, h.as, ⟨h.red.1, h.red.2.1, h.red.2.2.trans
    (by exact_mod_cast hb)⟩, h.base, fun τ hτ => ?_, fun τ k _ c₀ y h1 h2 h3 => (h.sz τ k c₀ y h1 h2 h3).trans ?_,
    fun c => ?_, fun e c => ?_⟩
  · obtain ⟨⟨i, h1⟩, h2, h3⟩ := h.decay τ hτ
    have s0 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => (hτ.1.2.diag_pos (i := i)).le
    exact ⟨⟨i, bi.trans h1⟩, fun i => (h2 i).trans w128421, fun T hT => (h3 T hT).trans (by gcongr)⟩
  · have w702372 : 0 ≤ Real.log |(NumberField.discr k : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast    Module.finrank_pos
    gcongr
  · obtain ⟨P, p0, p1, p2⟩ := h.w152799 c
    exact ⟨P, p0, w172116 p1 hb, p2⟩
  · obtain ⟨P, p0, p1, p2⟩ := h.w839619 e c
    exact ⟨P, p0, p1.trans hb, p2⟩
theorem w988602.mono (h : w988602 g M b) (hb : b ≤ b') : w988602 g M b' := fun τ k η h1 h2 =>
  let ⟨N, n1, w570428⟩ := h τ k η h1 h2
  ⟨N, n1, w570428.trans (pow_le_pow_right₀ (by have := h2.1; have : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _; linarith) hb)⟩
theorem w373406.mono (h : w373406 g M b) (hb : b ≤ b') : w373406 g M b' := fun c₀ =>
  let ⟨𝓔, e0, e1⟩ := h c₀
  ⟨𝓔, fun f hf => w172116 (e0 f hf) hb, e1⟩
theorem w534818.mono (h : w534818 g M b) (hb : b ≤ b') : w534818 g M b' := ⟨h.1.mono hb, h.2.1.mono hb, h.2.2.mono hb⟩
theorem w587303.mono (h : w587303 g M c) (hc : c ≤ c') : w587303 g M c' := fun τ k N h1 h2 => by
  have w702372 : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have w : (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c' :=
    pow_le_pow_right₀ (by have : 0 ≤ Module.finrank ℚ k * Real.log (3 * N) := by positivity
                          linarith) hc
  rcases h τ k N h1 h2 with ⟨a, s, s0, hs⟩ | ⟨𝔫, X, a1, a2, a3, w560602, w531508, w142267⟩
  · exact Or.inl ⟨a.trans w, s, s0, fun i => ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 w)⟩⟩
  · exact Or.inr ⟨𝔫, X, a1, a2, a3, w560602, w531508, w142267.trans w⟩
end w299695

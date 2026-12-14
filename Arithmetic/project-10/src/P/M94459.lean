module
public import P.M58766

@[expose] public section

namespace w387988.w007212

private lemma w195830 {p : ℕ} [Fact p.Prime] (y : ℤ_[p]) :
    (p : ℤ_[p]) ∣ y ↔ PadicInt.toZMod y = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma w814811 {p : ℕ} [Fact p.Prime] (a b c : ZMod p) (ha : a ≠ 0)
    (hd : b ^ 2 - 4 * a * c = 0) :
    ∃ x : ZMod p, 2 * a * x + b = 0 ∧ a * x ^ 2 + b * x + c = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨c, ?_⟩
    decide +revert
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have w536068 : 2 * a ≠ 0 := mul_ne_zero h2 ha
  refine ⟨-b / (2 * a), by field_simp; ring, ?_⟩
  have w432456 : 2 * a * (-b / (2 * a)) + b = 0 := by field_simp; ring
  have key : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) =
      (2 * a * (-b / (2 * a)) + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  rw [w432456, hd] at key
  have w799314 : 4 * a ≠ 0 := by
    rw [show (4 : ZMod p) * a = 2 * (2 * a) by ring]
    exact mul_ne_zero h2 w536068
  simpa [w799314] using key

theorem w232651 : w552312 := by
  intro p _ a b c ha hd
  simp only [w195830, map_sub, map_mul, map_pow, map_add,
    map_ofNat] at ha hd ⊢
  obtain ⟨x, h1, h2⟩ := w814811 _ _ _ ha hd
  obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod x
  exact ⟨y, h1, h2⟩

end w387988.w007212

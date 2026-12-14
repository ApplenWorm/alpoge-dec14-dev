import P.M50399

namespace w123946.w938414

open Matrix MvPolynomial w242173.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ → k} {θ : w811617 n → k}
  {a b c l : w811617 n}

omit [Fintype n] [DecidableEq n] in
theorem v509008 : a ∈ w829584 n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧ ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [w829584, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

omit [DecidableEq n] in
theorem w361309 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (w573381 : ∀ i, ∃ z : ℤ, v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using w573381
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem w622947 (ha : a ∈ w829584 n) (hb : b ∈ w829584 n) : ∃ z : ℤ, w419095 a b = z := by
  obtain ⟨s, hs⟩ := w361309 (v509008.1 ha).1 (v509008.1 hb).2
  obtain ⟨t, ht⟩ := w361309 (v509008.1 ha).2 (v509008.1 hb).1
  exact ⟨s - t, by rw [w419095, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem up {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ w829584 n) : N • a ∈ w829584 n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem w454351 (hm : m ≠ 0) (b : w529675 n m) : m • w837989 b ∈ w829584 n := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  exact v509008.2 ⟨fun i => ⟨b.1 i, by simp [w837989]; field_simp⟩, fun i => ⟨b.2 i, by simp [w837989]; field_simp⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem w831976 (hm : m ≠ 0) (h : m • c ∈ w829584 n) : ∃ b : w529675 n m, c - w837989 b ∈ w829584 n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((v509008.1 h).1 i)
  choose t ht using fun i => this _ ((v509008.1 h).2 i)
  exact ⟨(s, t), v509008.2 ⟨hs, ht⟩⟩

theorem w662204 (h : w702885 r e θ) (z : ℤ) (s : ℚ) : e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end w123946.w938414

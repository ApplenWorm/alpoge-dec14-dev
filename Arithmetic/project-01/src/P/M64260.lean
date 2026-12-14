import P.M86570

namespace w595962.v240081.w064460

open w242173.K w123946

theorem v361597 {g : ℕ} (Λ : AddSubgroup (w811617 (Fin g))) {n : ℕ} (n₀ : n ≠ 0) (P : w811617 (Fin g) ⧸ Λ) :
    ∃ Q, n • Q = P := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective P
  refine ⟨QuotientAddGroup.mk ((n : ℚ)⁻¹ • a), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

theorem w581231 {G : Type*} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (u : AddMonoid.End G) {p l : ℕ} (hp : p.Prime) (l₀ : l ≠ 0)
    (h : ∀ (n : ℕ) (P : G), ¬ p ∣ n → n • P = 0 → l • (u P - P) = 0) (n : ℕ) (P : G) (hn : ¬ p ∣ n)
    (hP : n • P = 0) : u P = P := by
  obtain ⟨v, l', hl', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p hp.ne_one
  obtain ⟨Q, rfl⟩ := div l' (fun h0 => hl' (h0 ▸ dvd_zero p)) P
  have hQ : (n * l') • Q = 0 := by rw [mul_smul, hP]
  have h1 := h _ Q (fun h' => (hp.dvd_mul.1 h').elim hn hl') hQ
  have ha : p ^ v • (u (l' • Q) - l' • Q) = 0 := by
    rw [map_nsmul, ← smul_sub, ← mul_smul, h1]
  have hb : n • (u (l' • Q) - l' • Q) = 0 := by
    rw [smul_sub, ← map_nsmul, hP, map_zero, sub_zero]
  have hc : (p ^ v).Coprime n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  exact sub_eq_zero.1 (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc
    (addOrderOf_dvd_of_nsmul_eq_zero ha) (addOrderOf_dvd_of_nsmul_eq_zero hb)))

end w595962.v240081.w064460

module
public import P.M54810

@[expose] public section

namespace w862880

theorem w367722 (p : ℕ) (c₀ : ZMod p) (l : ℕ) : p ≤ w810337 p c₀ l :=
  Nat.le_add_right _ _

theorem w577856 {p : ℕ} [NeZero p] (c₀ : ZMod p) (l : ℕ) : w810337 p c₀ l < 2 * p := by
  have := ZMod.val_lt (c₀ * (l : ZMod p)⁻¹)
  unfold w810337
  omega

theorem w694344 {p : ℕ} [Fact p.Prime] (c₀ : ZMod p) {l : ℕ} (hl : (l : ZMod p) ≠ 0) :
    ((w810337 p c₀ l * l : ℕ) : ZMod p) = c₀ := by
  have hcop : l.Coprime p := by
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_))
    rwa [← ZMod.natCast_eq_zero_iff]
  unfold w810337
  push_cast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (l : ZMod p),
    ZMod.coe_mul_inv_eq_one l hcop, mul_one]

theorem w144093 {p : ℕ} (hp : p.Prime) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) {l : ℕ}
    (hl : l.Prime) (w618899 : p < l) : p.Coprime (w810337 p c₀ l * l) := by
  have := Fact.mk hp
  have w308160 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact w618899.ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, w694344 c₀ w308160]
  exact hc₀

theorem w382969 {p : ℕ} [NeZero p] (c₀ : ZMod p) :
    Set.InjOn (fun l => w810337 p c₀ l * l) {l | l.Prime ∧ 2 * p ≤ l} := by
  intro l hl l' hl' h
  simp only at h
  have hdvd : l ∣ w810337 p c₀ l' * l' := h ▸ dvd_mul_left l _
  rcases hl.1.dvd_mul.1 hdvd with hc | hc
  · have hpos : 0 < w810337 p c₀ l' :=
      lt_of_lt_of_le (NeZero.pos p) (w367722 p c₀ l')
    have := Nat.le_of_dvd hpos hc
    have := w577856 c₀ l'
    have := hl.2
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hl.1 hl'.1).1 hc

end w862880

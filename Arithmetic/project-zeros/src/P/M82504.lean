module

public import P.M09698

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.Filter.w578975

open w883580 w357961

def v769418 (n j : ℕ) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) : ZMod (2 ^ j) :=
  ((p.1.val + 2 ^ n * p.2.val : ℕ) : ZMod (2 ^ j))

theorem w349668 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (v769418 n j p).val = p.1.val + 2 ^ n * p.2.val := by
  have h1 : p.1.val < 2 ^ n := ZMod.val_lt _
  have h2 : p.2.val + 1 ≤ 2 ^ (j - n) := ZMod.val_lt _
  have h3 : 2 ^ n * 2 ^ (j - n) = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hnj]
  have hlt : p.1.val + 2 ^ n * p.2.val < 2 ^ j := by
    calc p.1.val + 2 ^ n * p.2.val < 2 ^ n + 2 ^ n * p.2.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ n * (p.2.val + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ (j - n) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j := h3
  unfold v769418
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem w069175 {n j : ℕ} (hnj : n ≤ j) : Function.Injective (v769418 n j) := by
  intro p q h
  have w573381 := congrArg ZMod.val h
  rw [w349668 hnj, w349668 hnj] at w573381
  have hP : 0 < 2 ^ n := by positivity
  have h1 : p.1.val = q.1.val := by
    have := congrArg (· % 2 ^ n) w573381
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
      Nat.mod_eq_of_lt (ZMod.val_lt q.1)] using this
  have h2 : p.2.val = q.2.val := by
    have := congrArg (· / 2 ^ n) w573381
    simpa [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1),
      Nat.div_eq_of_lt (ZMod.val_lt q.1)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

theorem w823022 {n j : ℕ} (hnj : n ≤ j) : Function.Bijective (v769418 n j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨w069175 hnj, ?_⟩
  simp only [Fintype.card_prod, ZMod.card]
  rw [← pow_add, Nat.add_sub_cancel' hnj]

abbrev w135607 (κ m n : ℕ) : Type := w536022 κ m → ZMod (2 ^ n)

abbrev Top (κ m : ℕ) (k : Fin (m + 1) → ℕ) (n : ℕ) : Type := ∀ α : w536022 κ m, ZMod (2 ^ (k α.2 - n))

def w771594 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i) :
    w135607 κ m n × Top κ m k n ≃ w231710 (κ := κ) (fun i => 2 ^ k i) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun α : w536022 κ m => Equiv.ofBijective _ (w823022 (hk α.2)))

theorem w476884 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i)
    (p : w135607 κ m n × Top κ m k n) (α : w536022 κ m) : w771594 hk p α = v769418 n (k α.2) (p.1 α, p.2 α) := rfl

def w893619 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ)
    (p : w135607 κ m n × Top κ m k n) (x : w799124 𝓔 N) : w135607 κ m n × Top κ m k n :=
  (fun α => p.1 α + ((w877402 𝓔 N x α : ℤ) : ZMod (2 ^ n)), p.2)

theorem w888814 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ)
    (x : w799124 𝓔 N) : Function.Bijective fun p : w135607 κ m n × Top κ m k n => w893619 𝓔 N p x :=
  (Equiv.prodCongr (Equiv.addRight fun α => ((w877402 𝓔 N x α : ℤ) : ZMod (2 ^ n)))
    (Equiv.refl (Top κ m k n))).bijective

end w920300.Filter.w578975

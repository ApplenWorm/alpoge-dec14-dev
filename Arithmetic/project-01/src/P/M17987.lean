import Mathlib
set_option autoImplicit false

namespace w249175.P.w056137
theorem v089970 {Γ D G : Type} [Group Γ] [AddCommGroup D] [AddCommGroup G] (ρ : Γ →* AddMonoid.End G) (p : D →+ G)
    (L : AddSubgroup D) (low : ∀ a, p a = 0 → a ∈ L) (h : ∀ γ a, ∃ a', ρ γ (p a) = p a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ w : Γ →* AddMonoid.End (D ⧸ L), ∀ γ (a a' : D), ρ γ (p a) = p a' → w γ a = a' := by
  choose σ h₁ h₂ using h
  have u : ∀ a a' : D, p a = p a' → (a : D ⧸ L) = a' := fun a a' e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (low _ (by rw [map_sub, e, sub_self]))
  let v (γ : Γ) : D →+ D ⧸ L := AddMonoidHom.mk' (fun a => (σ γ a : D ⧸ L)) fun a b => by
    rw [← QuotientAddGroup.mk_add]
    exact u _ _ (by rw [← h₁, map_add, map_add, map_add, h₁, h₁])
  let w (γ : Γ) : AddMonoid.End (D ⧸ L) :=
    QuotientAddGroup.lift L (v γ) fun a m => (QuotientAddGroup.eq_zero_iff _).2 (h₂ γ a m)
  have e : ∀ γ (a : D), w γ a = σ γ a := fun _ _ => rfl
  have k : ∀ γ (a a' : D), ρ γ (p a) = p a' → w γ a = a' := fun γ a a' q =>
    (e γ a).trans (u _ _ ((h₁ γ a).symm.trans q))
  refine ⟨⟨⟨w, AddMonoidHom.ext fun y => ?_⟩, fun γ γ' => AddMonoidHom.ext fun y => ?_⟩, k⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact k 1 a a (by rw [map_one]; rfl)
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact k _ a (σ γ (σ γ' a)) (by rw [map_mul, ← h₁, ← h₁]; rfl)
theorem size (g x : ℕ) (h : g + 65536 ≤ x) :
    (32 ^ (2 * (8 * g))).factorial * ((8 ^ (2 * g)).factorial * 16) ≤ (x ^ x ^ x ^ x ^ x).factorial := by
  have a : 32 ^ (2 * (8 * g)) ≤ x ^ (16 * g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have b : 8 ^ (2 * g) ≤ x ^ (16 * g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have c : 4 ≤ x ^ (16 * g + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) x)
  have d : 2 ≤ x ^ x ^ x := le_trans (by omega) (Nat.le_self_pow (Nat.pow_pos (by omega)).ne' x)
  have e : 16 * g + 1 + 1 ≤ x ^ x ^ x ^ x := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) d)
  have f : x ^ (16 * g + 1) * 3 ≤ x ^ x ^ x ^ x ^ x :=
    le_trans (by rw [pow_succ x (16 * g + 1)]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_right (by omega) e)
  have m : ∀ s t : ℕ, s.factorial * t.factorial ≤ (s + t).factorial := fun s t =>
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add s t)
  generalize x ^ x ^ x ^ x ^ x = y at f ⊢
  generalize 32 ^ (2 * (8 * g)) = s at a ⊢
  generalize 8 ^ (2 * g) = t at b ⊢
  refine le_trans ?_ (Nat.factorial_le (show s + (t + 4) ≤ y by omega))
  exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by decide)).trans (m t 4))).trans (m _ _)
end w249175.P.w056137

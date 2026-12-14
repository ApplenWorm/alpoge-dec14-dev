module
public import P.M25699

@[expose] public section

namespace w439130.w966260.w930355

theorem w834565 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h := pow_card_eq_one (G := Equiv.Perm (Fin d)) (x := π)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

theorem w017558 {L : Type} [Field L] [NumberField L] (γ : L ≃ₐ[ℚ] L) (c : Fin 3) (z : L) :
    γ (w228258 c z) = w228258 c (γ z) := by
  fin_cases c <;> simp [w228258, map_sub, map_one, map_inv₀]

theorem w046957 {L : Type} [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (c : Fin 3) (i₀ : Fin d) (k : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : w140551 ζ x γ π) :
    ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * w228258 c (x ((π ^ j) i₀))) =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * w228258 c (x ((π ^ j) i₀)) := by
  set f : ℕ → L := fun j => ζ ^ (j * k) * w228258 c (x ((π ^ j) i₀)) with hf
  have hp : ∀ j : ℕ, (π ^ (j + 1)) i₀ = π ((π ^ j) i₀) := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have w187471 : ∀ j, ζ ^ k * γ (f j) = f (j + 1) := by
    intro j
    simp only [hf, map_mul, map_pow, hγ.1, w017558, hγ.2, hp]
    ring
  have hfN : f d.factorial = f 0 := by
    simp only [hf, w834565, pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero,
      Equiv.Perm.one_apply]
  have h1 := Finset.sum_range_succ' f d.factorial
  have h2 := Finset.sum_range_succ f d.factorial
  calc ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, f j)
      = ∑ j ∈ Finset.range d.factorial, ζ ^ k * γ (f j) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range d.factorial, f (j + 1) := Finset.sum_congr rfl fun j _ => w187471 j
    _ = ∑ j ∈ Finset.range d.factorial, f j := by linear_combination -h1 + h2 + hfN

theorem w561311 : w331583 := by
  intro L _ _ d ζ x γ b hζ w068746 hγ
  have hsum := w046957 ζ x γ b.perm b.coord b.start (b.w236555 : ℕ) hζ hγ
  have hb : b.v929462 ζ x = (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.w236555 : ℕ)) * w228258 b.coord (x ((b.perm ^ j) b.start))) +
      (if b.shift then 1 else 0) := rfl
  cases hs : b.shift
  · simp only [v719381.val, hb, hs, Bool.false_eq_true, if_false, add_zero, map_pow]
    conv_rhs => rw [← hsum, mul_pow, ← pow_mul, mul_comm (b.w236555 : ℕ), pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · have hk : (b.w236555 : ℕ) = 0 := w068746 hs
    rw [hk, pow_zero, one_mul] at hsum
    simp only [v719381.val, hb, hs, if_true, map_pow, map_add, map_one, hk, hsum]
end w439130.w966260.w930355

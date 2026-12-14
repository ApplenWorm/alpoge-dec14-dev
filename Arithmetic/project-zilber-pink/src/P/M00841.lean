module
public import P.M48473

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

namespace w169977
variable (L : w169977)

theorem w526256 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : 0 ≤ w136914 X ω ∧ w136914 X ω < q := by
  simp only [w136914]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (X ω)⟩

private theorem w660966 {k : ℕ} (hk : k < L.n) : (L.M k : ℤ) = (L.s : ℤ) * (L.M (k + 1) : ℤ) := by
  simp only [M, s]
  push_cast
  rw [← pow_add]
  congr 1
  have : L.n - k = (L.n - (k + 1)) + 1 := by omega
  rw [this]
  ring

theorem w851456 (j : ℕ) (hj : j ≤ L.n) (ω : w131897) :
    L.w705506 j ω = (∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * w136914 (L.X (L.n - j + i)) ω +
      (L.s : ℤ) ^ j * w136914 L.Z ω) % (L.M (L.n - j) : ℤ) := by
  induction j with
  | zero =>
    simp only [w705506, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, Nat.sub_zero]
    have h1 : (L.M L.n : ℤ) = (((L.q₀ : ℕ) ^ L.b₀ : ℕ) : ℤ) := by simp [M]
    rw [h1]
    have h2 := w526256 L.Z ω
    exact (Int.emod_eq_of_lt h2.1 h2.2).symm
  | succ j ih =>
    have hj' : j ≤ L.n := by omega
    have hlt : L.n - (j + 1) < L.n := by omega
    simp only [w705506]
    rw [ZMod.val_intCast, ih hj']
    have hM : (L.M (L.n - (j + 1)) : ℤ) = (L.s : ℤ) * (L.M (L.n - j) : ℤ) := by
      rw [L.w660966 hlt]
      congr 3
      omega
    rw [hM]
    set S := ∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * w136914 (L.X (L.n - j + i)) ω + (L.s : ℤ) ^ j * w136914 L.Z ω
    have w795422 : w136914 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * (S % (L.M (L.n - j) : ℤ)) =
        (w136914 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * S) +
          ((L.s : ℤ) * (L.M (L.n - j) : ℤ)) * (-(S / (L.M (L.n - j) : ℤ))) := by
      rw [Int.emod_def]
      ring
    rw [w795422, Int.add_mul_emod_self_left]
    congr 1
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero]
    have hidx : ∀ i ∈ Finset.range j, (L.s : ℤ) ^ (i + 1) * w136914 (L.X (L.n - (j + 1) + (i + 1))) ω =
        (L.s : ℤ) * ((L.s : ℤ) ^ i * w136914 (L.X (L.n - j + i)) ω) := by
      intro i _
      rw [show L.n - (j + 1) + (i + 1) = L.n - j + i by omega]
      ring
    rw [Finset.sum_congr rfl hidx, ← Finset.mul_sum]
    simp only [S, Nat.add_zero]
    ring

theorem w811907 {a a' : ℕ} (h : a = a') (ω : w131897) : w136914 (L.X a) ω = w136914 (L.X a') ω := by
  subst h
  rfl

theorem w733892 (ω : w131897) :
    L.w641148 0 ω = (∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * w136914 (L.X k) ω + (L.s : ℤ) ^ L.n * w136914 L.Z ω) %
      (L.M 0 : ℤ) := by
  unfold w641148
  rw [Nat.sub_zero, L.w851456 L.n le_rfl ω]
  have hM : L.M (L.n - L.n) = L.M 0 := by rw [Nat.sub_self]
  rw [hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.w811907 (show L.n - L.n + i = i by omega) ω]

end w169977
end w883580

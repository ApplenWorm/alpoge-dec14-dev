module
public import P.M12131
public import P.M10417

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial
open scoped WithZero
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [w523590 k K] [CharP K p]

open Classical in
def w422662 (x n g : K) : v921748 k K → K := fun P => if P.1 x ≤ 1 ∧ P.1 n = 1 then 0 else g

theorem w242976 {x : K} (hx : w903725 k x) {a b n m : k[X]} (hab : a * n + b * m = 1) {g : K}
    {N : ℕ} (hN : N ≤ 3 * p) (hg : ∀ P : v921748 k K, P.1 x ≤ 1 → P.1 (g * aeval x n ^ N * aeval x m ^ p) ≤ 1) :
    w081683 k x (w422662 x (aeval x n) g) = w081683 k x (w636813 x (aeval x (a * n) ^ (3 * p) * g)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ = aeval x (a * n) ^ (3 * p) := ⟨_, rfl⟩
  rw [← hψ]
  obtain ⟨α, hα⟩ : ∃ α : v921748 k K → K, ∀ P, α P = w422662 x (aeval x n) g P - w636813 (k := k) x (ψ * g) P + ψ * g - g :=
    ⟨_, fun _ => rfl⟩
  have hab' : aeval x a * aeval x n + aeval x b * aeval x m = 1 := by simpa using congrArg (aeval x) hab
  have hfin : ∀ P : v921748 k K, P.1 x ≤ 1 → P.1 (α P) ≤ 1 := by
    intro P hP
    have w220496 := hg P hP
    have hn1 := w814209 P hP n
    by_cases hn : P.1 (aeval x n) = 1
    · have h1 : aeval x (a * n) = 1 - aeval x b * aeval x m := by
        rw [map_mul]; exact eq_sub_of_add_eq hab'
      have h3 : ψ = (1 - (aeval x b * aeval x m) ^ p) ^ 3 := by
        rw [hψ, mul_comm 3 p, pow_mul, h1, sub_pow_char, one_pow]
      have e : α P = aeval x (-(b ^ p * (3 - 3 * (b * m) ^ p + (b * m) ^ p * (b * m) ^ p))) *
          (g * aeval x m ^ p) := by
        rw [hα]
        simp only [w422662, w636813, hP, hn, and_self, ↓reduceIte, map_neg, map_mul, map_sub, map_add, map_pow,
          map_ofNat]
        linear_combination g * h3
      have w998494 : P.1 (g * aeval x m ^ p) ≤ 1 := by
        simpa only [map_mul, map_pow, hn, one_pow, mul_one] using w220496
      rw [e, map_mul]
      exact mul_le_one' (w814209 P hP _) w998494
    · have hlt : P.1 (aeval x n) < 1 := lt_of_le_of_ne hn1 hn
      have hAN : P.1 (aeval x (a * n)) < 1 := by
        rw [map_mul, map_mul]
        calc P.1 (aeval x a) * P.1 (aeval x n) ≤ 1 * P.1 (aeval x n) :=
              mul_le_mul_left (w814209 P hP a) _
          _ < 1 := by rwa [one_mul]
      have w332441 : P.1 (aeval x b * aeval x m) = 1 := by
        have : aeval x b * aeval x m = 1 - aeval x (a * n) := by rw [map_mul]; linear_combination hab'
        rw [this]
        exact Valuation.map_one_sub_of_lt _ hAN
      have w462571 : aeval x n ^ (3 * p) = aeval x n ^ (3 * p - N) * aeval x n ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have key : ψ * g * (aeval x b * aeval x m) ^ p =
          aeval x (a ^ (3 * p) * n ^ (3 * p - N) * b ^ p) * (g * aeval x n ^ N * aeval x m ^ p) := by
        simp only [hψ, map_mul, map_pow, mul_pow, w462571]
        ring
      have e : α P = ψ * g := by
        rw [hα]
        simp only [w422662, w636813, hP, hn, and_false, ↓reduceIte]
        ring
      have w573381 : P.1 (ψ * g) = P.1 (ψ * g * (aeval x b * aeval x m) ^ p) := by
        rw [map_mul P.1 (ψ * g), map_pow, w332441, one_pow, mul_one]
      rw [e, w573381, key, map_mul]
      exact mul_le_one' (w814209 P hP _) w220496
  have w097204 : α ∈ w691908 (w963748 k x) := by
    intro P
    by_cases hP : P.1 x ≤ 1
    · refine (hfin P hP).trans ?_
      have h := w905198 hx P hP
      rwa [w853243 hx, map_one] at h
    · have h0 : α P = 0 := by
        rw [hα]
        simp [w422662, w636813, hP]
      simp [h0]
  have w999269 : α ∈ w365380 k K := ⟨_, w097204⟩
  have hi := w630172 (k := k) x (ψ * g)
  have hsplit : w422662 x (aeval x n) g = (α + w636813 (k := k) x (ψ * g) + fun _ => g) - fun _ => ψ * g := by
    funext P
    simp only [Pi.add_apply, Pi.sub_apply, hα]
    ring
  rw [hsplit, w020672 hx (add_mem (add_mem w999269 hi) (w726293 _)) (w726293 _),
    w028457 hx (add_mem w999269 hi) (w726293 _), w028457 hx w999269 hi, w333774 hx w097204,
    w196726 hx, w196726 hx]
  ring

end w439130.w250134

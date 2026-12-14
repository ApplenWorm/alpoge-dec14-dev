import P.M23956

namespace w403962

def w503354 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → w729094 Q x w → w ≤ w' →
  w729094 Q x w'

def w742546 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [w729094 Q x w]
  [w729094 Q y w'], w729094 Q (x * y) (w + w')

def w047927 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [w729094 Q x w]
  [w729094 Q y w'], w729094 Q (x + y) (max w w' + 1)

def w129788 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [w729094 Q x w],
  w729094 Q (x ^ k) (k * w)

def w577456 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [w729094 Q x w],
  w729094 Q (√x) ((w + 1) / 2)

def w961371 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], w729094 Q (k : ℝ) k

def w385626 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, w729094 Q (f i) w) → w729094 Q (∑ i ∈ s, f i) (k + w)

theorem w055432 : w503354 := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem w654555 : w742546 := by
  intro Q x y w w' hQ hx hy
  have w307765 : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ w307765.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg w307765.le _)

theorem w461787 : w047927 := by
  intro Q x y w w' hQ hx hy
  have w376242 : (2 : ℝ) ≤ Q := hQ.out
  have w146387 : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ w146387 (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ w146387 (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem w375615 : w129788 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem w282999 : w577456 := by
  intro Q x w hQ hx
  have w146387 : (1 : ℝ) ≤ Q := hQ.out
  have w307765 : 0 < Q := zero_lt_one.trans_le w146387
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ w307765.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ w146387 (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg w307765.le m))

theorem w785327 : w961371 := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem w106066 : w385626 := by
  intro ι Q s f w k hQ hcard hf
  have w307765 : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ w307765.ne', zpow_natCast]

end w403962

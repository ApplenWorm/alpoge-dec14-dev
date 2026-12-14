module
public import P.M36452

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509.v686540

open MvPolynomial

namespace w593870

theorem w835086 {σ : Type} : w661807 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w661807]

theorem w198592 {σ : Type} (c : ℤ) : w661807 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [w661807]
  · unfold w661807
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem w396325 (hA : w750528) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w835086]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem w370471 (hM : w656885) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    w661807 (P ^ n) ≤ w661807 P ^ n := by
  induction n with
  | zero => simpa using (w198592 (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w705428 (hM : w656885) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : w661807 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w198592 (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w761368 (hM : w656885) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, w661807 (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    w661807 (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [w198592]
  refine Nat.mul_le_mul_left _ ?_
  refine (w705428 hM _ _).trans ?_
  calc ∏ v ∈ m.support, w661807 (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (w370471 hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end w593870

open w593870 in
theorem w606829 : w750528 → w656885 → w020457 := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (w396325 hA _ _).trans ?_
  unfold w661807
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    w761368 hM f L hL hf m _ _ (le_totalDegree hm)

end w439130.w290523.w451509.v686540

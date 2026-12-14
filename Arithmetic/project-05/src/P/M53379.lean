module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734

theorem w074905 {E : Type} [Field E] (τ : E ≃+* E) (R : Polynomial E) (hR : R ≠ 0)
    (hfix : ∀ k, τ (R.coeff k) = R.coeff k) {z : E} (hz : R.IsRoot z) : (τ ^ R.natDegree.factorial) z = z := by
  classical
  have w428092 : R.map (τ : E →+* E) = R := Polynomial.ext fun k => by rw [Polynomial.coeff_map]; exact hfix k
  have w432456 : ∀ y, R.IsRoot y → R.IsRoot (τ y) := fun y hy => by
    change R.eval (τ y) = 0
    rw [← w428092, Polynomial.eval_map]
    change Polynomial.eval₂ (τ : E →+* E) ((τ : E →+* E) y) R = 0
    rw [Polynomial.eval₂_at_apply, hy.eq_zero, map_zero]
  let S := R.roots.toFinset
  have hS : ∀ y, y ∈ S ↔ R.IsRoot y := fun y => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR]
  let f : S → S := fun y => ⟨τ y, (hS _).2 (w432456 y ((hS y).1 y.2))⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 fun a b h =>
    Subtype.ext (τ.injective (congrArg Subtype.val h))
  let π : Equiv.Perm S := Equiv.ofBijective f hf
  have hcard : Fintype.card S ≤ R.natDegree := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R)
  have hπ : π ^ R.natDegree.factorial = 1 := by
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hcard
    rw [hc, pow_mul, ← Fintype.card_perm, pow_card_eq_one, one_pow]
  have w453135 : ∀ j (y : S), ((π ^ j) y : E) = (τ ^ j) y := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply]
      change τ _ = _
      rw [ih, pow_succ']
      rfl
  have := w453135 R.natDegree.factorial ⟨z, (hS z).2 hz⟩
  rw [hπ] at this
  exact this.symm

end w387988.w430892.w642734

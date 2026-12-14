import P.M58570
import P.M04871

set_option autoImplicit false
namespace w399838.w476069
open Matrix w581521 w581521.w476069
open w692049 (w555103)
open v011509 (w112899)
variable {n l R : ℕ} {H : w555103 n l} (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem w815227 : ∃ c ≤ w534253 R 3, 0 < c ∧ (∀ {i j m ν}, w129986 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → w753623 H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), w206267 s h, fun _ e A _ u => (w723330 σ s h e A u).1⟩
theorem w790953 : ∃ c ≤ w534253 R 3, 0 < c ∧ ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → w753623 H A ∧ w112899 H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), fun _ e A _ u => (w723330 σ s h e A u).imp_right And.left⟩
theorem w737895 : ∃ c ≤ w534253 R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → w112899 H A :=
  ⟨_, le_rfl, fun _ e A _ u => (w723330 σ s h e A u).2.1⟩
theorem w841065 : ∃ c ≤ w534253 R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → w141995 H A :=
  ⟨_, le_rfl, fun _ e A _ u => (w723330 σ s h e A u).2.2⟩
omit s in
theorem w004624 {i j m ν} (c : w129986 H i j m ν) (k) : w654880 R 1 (ν k) := by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := c.w236842 a
  rw [e, single_one_dotProduct] at this
  rw [w654880, pow_one]; omega
theorem w563938 {c} {V : Matrix (Fin l) (Fin l) ℤ} (a : c ≤ w534253 R 3) (b : ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ w129986 H i j m (V k)) :
    c * V.det.natAbs ≤ w534253 R 4 := (Nat.mul_le_mul a ((w770866 h ((v289906 σ).trans s.1) fun k j => let ⟨_, _, _, _, d⟩ := b k; w004624 σ h d j).w731930 h
      (by nlinarith [Nat.mul_le_mul h h]))).trans ((sq _).symm.trans_le (w619003 (e := 1) h (by rw [pow_one]; omega)))

end w399838.w476069

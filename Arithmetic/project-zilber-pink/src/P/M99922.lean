import P.M55320

set_option autoImplicit false
namespace w399838.v683949
open w693945
theorem w912593 {f : ℕ → ℕ} (a : w581521.w209888.w543396.v505362 f) {b : ℕ} (l : f 2 ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c :=
  a.elim fun p a => ⟨_, l, fun W h => by
    have := (w580833 p (x := W) (by exact_mod_cast h)).1
    rw [a, a]
    exact_mod_cast (w783725 p (le_refl (W : ℝ))).trans ((le_add_of_nonneg_right zero_le_one).trans this)⟩
theorem w708321 {n x : ℕ} {f : Fin n → ℤ} (p : ∀ i, |f i| ≤ x) : ∑ i, |f i| ≤ (n * x : ℕ) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp)
theorem w050323 {D : w581521.w063846} {R : ℕ} (h : w693945.w117227 D R) (i k) : |w581521.w825663 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (w708321 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (w708321 fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))
def w739753 (D : w581521.w063846) (P : w581521.w473129 D.n) (c : ℝ) := w236842 fun h : w581521.w112019 ∧ 0 < c => h.1 D P c h.2
end w399838.v683949

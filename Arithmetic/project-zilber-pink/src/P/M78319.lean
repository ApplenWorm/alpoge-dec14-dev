import P.M54790
import P.M86607
import P.M87017
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w851932.w057085
open Matrix Polynomial
open Top (w559729)
theorem w351653 (n r : ℕ) [hr : Fact r.Prime] : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 (w399838.Y.w943200 r)) (w399838.Y.v836415 1) w399838.Y.w943200 fun c => 0 < c ∧ ∀ d ≤ n, ∀ (ζ : w427199 d ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 := by
  refine ⟨_, Nat.factorial_pos ((r ^ 2) ^ (n * n)), fun d l ζ e e0 h => ?_⟩
  have w097175 := minpoly.monic (Matrix.isIntegral ζ)
  have w269440 : ∀ k, minpoly ℚ_[r] ζ ∣ (X ^ k - C 1 : ℤ_[r][X]).map (algebraMap _ _) ↔ ζ ^ k = 1 := fun k => by
    rw [minpoly.dvd_iff]; simp [sub_eq_zero]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] (monic_X_pow_sub_C (1 : ℤ_[r]) e0.ne') ((w269440 e).2 h)
  rw [w097175.leadingCoeff, C_1, mul_one] at hm
  have inj := IsFractionRing.injective ℤ_[r] ℚ_[r]
  have w524794 : m.Monic := monic_of_injective inj (hm ▸ w097175)
  let b := (AdjoinRoot.powerBasis' w524794).basis
  have k : ∀ k, ζ ^ k = 1 ↔ Algebra.leftMulMatrix b (AdjoinRoot.root m) ^ k = 1 := fun k => by
    rw [← w269440, ← hm, map_dvd_map _ inj w524794, ← AdjoinRoot.mk_eq_zero, ← map_pow, ← map_one (Algebra.leftMulMatrix b),
      (Algebra.leftMulMatrix_injective b).eq_iff, map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one, sub_eq_zero]
  have dg : m.natDegree ≤ n := by
    rcases subsingleton_or_nontrivial ℚ_[r] with _ | _
    · exact (not_subsingleton ℚ_[r] ‹_›).elim
    rw [← natDegree_map_eq_of_injective inj, hm]
    exact ((natDegree_le_of_dvd (minpoly_dvd_charpoly ζ) ζ.charpoly_monic.ne_zero).trans_eq (by simp)).trans l
  exact (k _).2 (w410811 e0.ne' ((k e).1 h) (Nat.pow_le_pow_right (pow_pos hr.out.pos 2) (Nat.mul_le_mul dg dg)))
theorem w011820 : w076208 := fun n r _ => let (.intro (b := _) c ⟨a, b⟩) := w351653 n r; ⟨c, a, b n le_rfl⟩
theorem w797401 (D : ℕ) : w399838.Y.w213904 (w399838.Y.w943200 D) (w399838.Y.v836415 2) w399838.Y.w943200 fun w => 0 < w ∧ ∀ (L : w559729) [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ D → ∀ x ∈ L, ∀ y ∈ L, ∀ e, 0 < e →
    y ≠ 0 → x ^ e = y ^ e → x ^ w = y ^ w := by
  obtain ⟨w, a, b⟩ := w351653 D 2
  refine ⟨w, a, fun L _ l x hx y hy e e0 w253539 h => ?_⟩
  let f := (Rat.castHom ℚ_[2]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ L)).toRingHom
  have inj : Function.Injective f := (Matrix.map_injective (Rat.castHom ℚ_[2]).injective).comp (Algebra.leftMulMatrix_injective _)
  have k : ∀ k, f ⟨x / y, div_mem hx hy⟩ ^ k = 1 ↔ x ^ k = y ^ k := fun k => by
    rw [← map_pow, ← map_one f, inj.eq_iff, Subtype.ext_iff, ← div_eq_one_iff_eq (pow_ne_zero k w253539), ← div_pow]
    rfl
  exact (k w).1 (b _ l _ e e0 ((k e).2 h))
variable {n : ℕ} {δ : w427199 n ℚ}
end w581521.w851932.w057085

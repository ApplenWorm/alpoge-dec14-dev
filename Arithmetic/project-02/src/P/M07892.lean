import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w455887

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [IsAlgClosed K]

theorem w632026 (a : ℤ) (D : v445937 K) (V : ValuationSubring K) :
    v115716 ((a : ℚ) • D) V = v115716 D V ^ a := by
  cases a with
  | ofNat m => simpa using w369150 m D V
  | negSucc m =>
    have h := w369150 (m + 1) D V
    rw [Int.cast_negSucc, neg_smul, w176966, zpow_negSucc, h]

theorem w439432 {N : v445937 K} (h : v282432 L Ω K N) (a : ℤ) : v282432 L Ω K ((a : ℚ) • N) := by
  cases a with
  | ofNat m => simpa using h.v246168 m
  | negSucc m =>
    have h' := (h.v246168 (m + 1)).v480196
    rw [← neg_smul] at h'
    rwa [Int.cast_negSucc]

theorem v852754 (S : w911996 K) {n : ℕ} (hn : n ≠ 0) : ∃ R : Finset K, w534867 R ∧
    ∀ V : ValuationSubring K, v115716 (v510590 K R) V ^ n = S.1.sup V.valuation := by
  choose r hr using fun s : K => IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, hs0, h0⟩ := S.2
  have hR : w534867 (S.1.image r) :=
    ⟨r s0, Finset.mem_image_of_mem r hs0, fun e => h0 (by rw [← hr s0, e, zero_pow hn])⟩
  refine ⟨S.1.image r, hR, fun V => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, hρ, e⟩ := w859990 (K := K) hR V
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    rw [← e, Algebra.algebraMap_self_apply, ← map_pow, hr]
    exact Finset.le_sup (f := V.valuation) hs
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S.1 ⟨s0, hs0⟩ V.valuation
    have h := w356637 (K := K) hR V (Finset.mem_image_of_mem r hs)
    rw [Algebra.algebraMap_self_apply] at h
    rw [e, ← hr s, map_pow]
    exact pow_le_pow_left' h n

theorem w839960 (S : w911996 K) (q : ℚ) : v282432 L Ω K (Finsupp.single S q) := by
  obtain ⟨R, hR, e⟩ := v852754 S q.den_nz
  refine (w439432 (w673287 (L := L) (Ω := Ω) (K := K) hR) q.num).congr fun V _ => ?_
  apply v336223 q.den_nz
  have h1 : (q.den : ℚ) • Finsupp.single S q =
      (q.num : ℚ) • Finsupp.single S (1 : ℚ) := by
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  rw [← w369150, h1, w632026, w016847, w632026, ← e, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end w455887

theorem w455887 : w881934 := by
  intro L Ω K _ _ _ _ _ t x _ hx D
  have := hx.closed
  exact Finsupp.induction D w167631 fun S q D _ _ ih => (w455887.w839960 S q).add ih

end w439130.w893729.w657597

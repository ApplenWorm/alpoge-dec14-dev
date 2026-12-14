module
public import P.M77728

@[expose] public section

namespace w387988.v622112

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem w903213.w218872 (w513829 : w903213 J) (hp : p ≠ 2) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (Finset.univ.filter fun t : ZMod p => w503992 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)).card ≤ k - 1 := by
  obtain ⟨P, Q, w795580, hcoeff, w462571⟩ := w903213.v560693 w513829 k
  have w532320 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact w532320 (by simpa using hcoeff.symm)
  have hsub : (Finset.univ.filter fun t : ZMod p =>
      w503992 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)) ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
    rw [w462571] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    by_contra w713276
    have w686241 := eq_sub_of_add_eq' hc
    refine w903213.w839059 w513829 hp ⟨(Q.eval t)⁻¹ * (c - P.eval t), ?_⟩
    rw [mul_smul, sub_smul, ← w686241, smul_smul, inv_mul_cancel₀ w713276, one_smul]
  calc _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ k - 1 := w795580

end w387988.v622112

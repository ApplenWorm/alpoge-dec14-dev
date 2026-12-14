module
public import P.M98314
import P.M05836

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem w358031 (hp : p ≠ 2) {J J' g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w513829 : w903213 J) (hJ' : w903213 J') (w557112 : J'.det = J.det) (w564648 : g * J = J * g)
    (w030194 : g * J' = J' * g) (hg : ¬ w503992 g) : J' = J ∨ J' = -J := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)
  have w492696 : J.det ≠ 0 := by simpa using w513829.2 0
  have hJs : ∀ c : ZMod p, J ≠ c • 1 := by
    rintro c rfl
    have w592256 : c * 2 = 0 := by simpa [Matrix.trace_smul] using w513829.1
    have hc : c = 0 := (mul_eq_zero.mp w592256).resolve_right two
    apply w492696
    simp [hc]
  have hgs : ∀ c : ZMod p, g ≠ c • 1 := fun c hc => hg ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ := w293135 hJs w564648
  obtain ⟨u, v, huv⟩ := w293135 hgs w030194.symm
  have w651123 : J' = (u + v * x) • 1 + (v * y) • J := by
    rw [huv, hxy]
    module
  have w592256 : (u + v * x) * 2 = 0 := by
    have := hJ'.1
    rw [w651123] at this
    simpa [Matrix.trace_add, Matrix.trace_smul, w513829.1] using this
  have hc : u + v * x = 0 := (mul_eq_zero.mp w592256).resolve_right two
  rw [hc, zero_smul, zero_add] at w651123
  have hw : (v * y) * (v * y) = 1 := by
    have := w557112
    rw [w651123, Matrix.det_smul, Fintype.card_fin] at this
    have h1 : ((v * y) ^ 2 - 1) * J.det = 0 := by rw [sub_mul, this]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right w492696
    rw [sub_eq_zero, sq] at h2
    exact h2
  rcases mul_self_eq_one_iff.mp hw with h | h
  · left
    rw [w651123, h, one_smul]
  · right
    rw [w651123, h, neg_one_smul]

end w387988.v622112

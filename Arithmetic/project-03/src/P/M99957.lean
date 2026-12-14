module
public import P.M06728
public import P.M76905

@[expose] public section

noncomputable section
namespace w439130.w250134.w794575
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p] (M : w794575 p k K A) (d : Derivation k K K)

theorem w535329 (φ : M.Lift) :
    w712053 p k M.red fun u => M.red u ^ (p - 1) * d (M.red u) + d (φ.v645221 u) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have w350140 : ∀ a : K, d (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have w462571 : ∀ a : K, a ^ (p - 1) * a = a ^ p := fun a => by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨fun u v => ?_, fun u v => ?_, fun l => ?_⟩
  · simp only [φ.w421057, map_add, w924375]
    ring
  · rw [φ.w287647, map_mul, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      w350140, w350140, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, ← w462571 (M.red u), ← w462571 (M.red v)]
    ring
  · rw [φ.w335219, M.w539188, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp

theorem w849625 (hd : d M.v929462 = 1) (φ : M.Lift) (u : A) :
    M.red u ^ (p - 1) * d (M.red u) + d (φ.v645221 u) =
      d (M.red u) ^ p * (M.v929462 ^ (p - 1) + d (φ.v645221 M.coord)) := by
  have h := M.w320729 hd (M.w535329 d φ) u
  simp only [w794575.v929462] at hd ⊢
  rw [h, hd, mul_one]

end w439130.w250134.w794575

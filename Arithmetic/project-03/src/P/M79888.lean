module
public import P.M55670

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w278991 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

theorem w164163 : w857580 := by
  intro w577065 G hG ι _ _ V s hV K _ f hf
  obtain ⟨hcard, w572590, hΔ, -⟩ := hV
  obtain ⟨a₀, ha₀⟩ := w577065 ι V K f hf
  have w578199 : Fintype.card V.dependent ≤ s :=
    (Fintype.card_coe V.dependent).trans_le ((Finset.card_le_univ _).trans hcard)
  have w703701 : (map (Int.castRingHom K) V.Δ).totalDegree ≤ s :=
    (w278991 _ _).trans hΔ
  obtain ⟨a, ha, c, hc, w744135⟩ := hG (2 * s) K ι V.dependent
    (fun i => map (Int.castRingHom K) (V.eqn i)) (map (Int.castRingHom K) V.Δ) f
    (by omega) (fun j => (w278991 _ _).trans ((w572590 j).1.trans (by omega)))
    (w703701.trans (by omega)) ⟨a₀, ha₀⟩
  set d := f.totalDegree
  set g := G (2 * s)
  have hab : a ≤ (g + 1) * (d + 1) := by nlinarith
  set b := (g + 1) * (d + 1) - a
  refine ⟨fun i => map (Int.castRingHom K) V.Δ ^ b * c i, fun i => ?_, ?_⟩
  · have hb : b ≤ (g + 1) * (d + 1) := Nat.sub_le _ _
    calc (map (Int.castRingHom K) V.Δ ^ b * c i).totalDegree
        ≤ b * s + g * (d + 1) :=
          (totalDegree_mul _ _).trans (add_le_add
            ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ w703701)) (w744135 i))
      _ ≤ (g + 1) * (d + 1) * s + g * (d + 1) := by gcongr
      _ = (g + (g + 1) * s) * (d + 1) := by ring
  · have w354342 : (g + 1) * (d + 1) = b + a := by omega
    rw [w354342, pow_add, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end w439130.w611278

module
public import P.M05358

@[expose] public section

noncomputable section
namespace w439130.w979832.w952568

namespace w380343

theorem w668960 {U : ℕ → ℕ} (hU : w891356 U) {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {P : Polynomial (Polynomial ℚ)} {t y : K} (hK : w387988.w897473.w030724 ℚ K)
    (hg : 2 ≤ w387988.w897473.w236986 ℚ K) (hM : w387988.w897473.w887255 P t y) (hD : w387988.w897473.w027929 P n)
    (hP : P.IsPrimitive) (Z : Finset (ℚ × ℚ)) (w512847 : ∀ p ∈ Z, P.evalEval p.1 p.2 = 0) : Z.card ≤ U n := by
  have hsub : (↑Z : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun p hp => w512847 p hp
  have h := (Set.encard_le_encard hsub).trans (hU n K P t y hK hg hM hD hP)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end w380343

theorem w255017 : w380343 := by
  intro U m N S hU hS
  obtain ⟨K, _, _, P, t, y, φ, hK, hg, hM, hD, hP, w579418, w423081⟩ := hS
  have himage : (S.image φ).card ≤ U N :=
    w380343.w668960 hU hK hg hM hD hP (S.image φ) (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact w579418 x hx)
  calc S.card ≤ N * (S.image φ).card := Finset.card_le_mul_card_image (f := φ) S N (fun w _ => w423081 w)
    _ ≤ N * U N := Nat.mul_le_mul_left N himage

end w439130.w979832.w952568

import P.M54111
import P.M47711

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580
open w439130.w733592.w726078

namespace w439130.w633140

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : v827334 L K} {F : Type} [Field F] [Algebra F L]

theorem w477216 (X : v827334 L K) (F : Type) [Field F] [Algebra F L] (i : Fin (X.M + 1)) :
    X.x i ∈ w700020 X F :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem w300278 (X : v827334 L K) (F : Type) [Field F] [Algebra F L] (c : F) :
    algebraMap L K (algebraMap F L c) ∈ w700020 X F :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem w793652.v994837 {s : v294081 K F} {y : Fin (X.M + 1) → F} (hc : w793652 X s.A s.φ y)
    {G H : MvPolynomial (Fin (X.M + 1)) L} {e : ℕ} (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (w471291 : aeval (algebraMap F L ∘ y) H ≠ 0) (hm : aeval X.x G / aeval X.x H ∈ w700020 X F) {c : F}
    (w144612 : algebraMap F L c = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H) :
    aeval X.x G / aeval X.x H ∈ s.A ∧ s.val (aeval X.x G / aeval X.x H) = c := by
  obtain ⟨h, w573381⟩ := hc.2 G H e hG hH w471291 hm
  exact ⟨h, by rw [w557432 s h]; exact (algebraMap F L).injective (w573381.trans w144612.symm)⟩

theorem w793652.w893250 {s : v294081 K F} {y : Fin (X.M + 1) → F} (hc : w793652 X s.A s.φ y)
    (i b : Fin (X.M + 1)) (hb : y b ≠ 0) : X.x i / X.x b ∈ s.A ∧ s.val (X.x i / X.x b) = y i / y b := by
  obtain ⟨h1, h2⟩ := hc.v994837 (G := MvPolynomial.X i) (H := MvPolynomial.X b) (isHomogeneous_X (R := L) i)
    (isHomogeneous_X (R := L) b) (by rw [aeval_X]; exact (map_ne_zero _).2 hb)
    (by rw [aeval_X, aeval_X]; exact div_mem (w477216 X F i) (w477216 X F b))
    (c := y i / y b) (by rw [aeval_X, aeval_X, map_div₀]; rfl)
  rw [aeval_X, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem w793652.w403925 {s : v294081 K F} {y : Fin (X.M + 1) → F} (hc : w793652 X s.A s.φ y)
    {G : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ} (hG : G.IsHomogeneous d) (b : Fin (X.M + 1)) (hb : y b ≠ 0)
    (hm : aeval X.x G ∈ w700020 X F) {a : F} (ha : algebraMap F L a = aeval (algebraMap F L ∘ y) G) :
    aeval X.x G / X.x b ^ d ∈ s.A ∧ s.val (aeval X.x G / X.x b ^ d) = a / y b ^ d := by
  obtain ⟨h1, h2⟩ := hc.v994837 (H := MvPolynomial.X b ^ d) hG (isHomogeneous_X_pow (R := L) b d)
    (by rw [map_pow, aeval_X]; exact pow_ne_zero _ ((map_ne_zero _).2 hb))
    (by rw [map_pow, aeval_X]; exact div_mem hm (pow_mem (w477216 X F b) d))
    (c := a / y b ^ d) (by rw [map_div₀, map_pow, ha, map_pow, aeval_X]; rfl)
  rw [map_pow, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem w793652.v915263 {s : v294081 K F} {y : Fin (X.M + 1) → F} (hc : w793652 X s.A s.φ y)
    (hy : algebraMap F L ∘ y ≠ 0) (b : Fin (X.M + 1)) (hx : ∀ i, X.x i / X.x b ∈ s.A) : y b ≠ 0 := by
  obtain ⟨c, hc0⟩ := Function.ne_iff.1 hy
  have hyc : y c ≠ 0 := fun h => hc0 (by simp [h])
  obtain ⟨h1, h2⟩ := hc.w893250 b c hyc
  have w728137 : X.x b / X.x c * (X.x c / X.x b) = 1 := by
    have := X.x_ne b
    have := X.x_ne c
    field_simp
  have w573381 : s.val (X.x b / X.x c) * s.val (X.x c / X.x b) = 1 := by
    rw [← v939105 s h1 (hx c), w728137, v511997 s]
  intro hb
  rw [h2, hb, zero_div, zero_mul] at w573381
  exact zero_ne_one w573381

theorem w554026 [Algebra F K] [IsScalarTower F L K] {a : K}
    (h : a ∈ IntermediateField.adjoin F (Set.range X.x)) : a ∈ w700020 X F := by
  change a ∈ (IntermediateField.adjoin F (Set.range X.x)).toSubfield at h
  rw [IntermediateField.adjoin_toSubfield, IsScalarTower.algebraMap_eq F L K, RingHom.coe_comp] at h
  exact h

theorem w793652.w154774 {s : v294081 K F} {y : Fin (X.M + 1) → F} (hc : w793652 X s.A s.φ y) (c : F) :
    algebraMap L K (algebraMap F L c) ∈ s.A ∧ s.val (algebraMap L K (algebraMap F L c)) = c := by
  obtain ⟨h1, h2⟩ := hc.v994837 (G := MvPolynomial.C (algebraMap F L c)) (H := 1) (e := 0)
    (by apply isHomogeneous_C) (by apply isHomogeneous_one) (by rw [map_one]; exact one_ne_zero)
    (by rw [aeval_C, map_one, div_one]; exact w300278 X F c)
    (c := c) (by rw [aeval_C, map_one, div_one]; rfl)
  rw [aeval_C, map_one, div_one] at h1 h2
  exact ⟨h1, h2⟩

def w630346 (F : Type) [Field F] : v294081 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem w839334 {F : Type} [Field F] (a : F) : (w630346 F).val a = a := by
  rw [w557432 (w630346 F) (Subring.mem_top a)]
  rfl

theorem w358943 (F : Type) [Field F] : w733592.w399005 (w630346 F) := fun a => Or.inl (Subring.mem_top a)

end w439130.w633140

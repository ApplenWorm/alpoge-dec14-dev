import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w274938
open CategoryTheory AlgebraicGeometry Module KaehlerDifferential

theorem w088793 {K : Type} [Field K] (W : ValuationSubring K) [IsDiscreteValuationRing W]
    {z a : K} (hz : z ∉ W) (ha : a ∈ W) (ha0 : a ≠ 0) :
    ∃ e p : ℕ, 0 < p ∧ z ^ e * a ^ p ≠ 0 ∧ z ^ e * a ^ p ∈ W ∧ (z ^ e * a ^ p)⁻¹ ∈ W := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hzi : z⁻¹ ∈ W := (W.mem_or_inv_mem z).resolve_left hz
  have w333658 : z ≠ 0 := fun h => hz (h ▸ W.zero_mem)
  have w167897 : (⟨z⁻¹, hzi⟩ : W) ≠ 0 := fun h => w333658 (inv_eq_zero.mp (congrArg Subtype.val h))
  have w485610 : (⟨a, ha⟩ : W) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨p, u₁, h₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w167897 hϖ
  obtain ⟨e, w188269, h₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w485610 hϖ
  have hinv : ∀ u : Wˣ, (W.subtype (u : W))⁻¹ = W.subtype ((u⁻¹ : Wˣ) : W) :=
    fun u => (map_units_inv W.subtype u).symm
  have w713276 : ∀ u : Wˣ, W.subtype (u : W) ≠ 0 := fun u => (u.isUnit.map W.subtype).ne_zero
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exfalso
      apply hz
      have h1 : z⁻¹ = W.subtype (u₁ : W) := by
        have := congrArg W.subtype h₁
        simpa using this
      have h2 : z = W.subtype ((u₁⁻¹ : Wˣ) : W) := by rw [← hinv, ← h1, inv_inv]
      rw [h2]
      exact SetLike.coe_mem _
    · exact hp
  have w759487 : (⟨a, ha⟩ : W) ^ p * (u₁ : W) ^ e = (⟨z⁻¹, hzi⟩ : W) ^ e * (w188269 : W) ^ p := by
    rw [h₁, h₂]
    ring
  have w303391 := congrArg W.subtype w759487
  simp only [map_mul, map_pow] at w303391
  change a ^ p * W.subtype (u₁ : W) ^ e = z⁻¹ ^ e * W.subtype (w188269 : W) ^ p at w303391
  set v₁ := W.subtype (u₁ : W)
  set v₂ := W.subtype (w188269 : W)
  have hv1 : v₁ ≠ 0 := w713276 u₁
  have w291978 : v₂ ≠ 0 := w713276 w188269
  have key : z ^ e * a ^ p = v₂ ^ p * v₁⁻¹ ^ e := by
    calc z ^ e * a ^ p = z ^ e * a ^ p * (v₁ ^ e * (v₁ ^ e)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hv1), mul_one]
      _ = z ^ e * (a ^ p * v₁ ^ e) * (v₁ ^ e)⁻¹ := by ring
      _ = z ^ e * ((z ^ e)⁻¹ * v₂ ^ p) * (v₁ ^ e)⁻¹ := by rw [w303391, inv_pow]
      _ = v₂ ^ p * v₁⁻¹ ^ e := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ w333658), one_mul, inv_pow]
  have m1 : v₁⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have w066881 : v₂⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have n1 : v₁ ∈ W := SetLike.coe_mem _
  have w570428 : v₂ ∈ W := SetLike.coe_mem _
  refine ⟨e, p, hp, ?_, ?_, ?_⟩
  · rw [key]
    exact mul_ne_zero (pow_ne_zero _ w291978) (pow_ne_zero _ (inv_ne_zero hv1))
  · rw [key]
    exact mul_mem (pow_mem w570428 _) (pow_mem m1 _)
  · rw [key, mul_inv, inv_pow, inv_inv, ← inv_pow]
    exact mul_mem (pow_mem w066881 _) (pow_mem n1 _)

end w274938

theorem w274938 : w169723 := by
  intro g F _ _ C t c hc hgen y
  obtain ⟨w330382, e, he⟩ := g.w878208 F C
  obtain ⟨hff, -⟩ := g.words' F C
  have mem : ∀ z x, x ∈ w461946 z ↔ x ∈ (e z).1 := fun z x => by
    rw [← (he z).1]
    rfl
  obtain ⟨hfin, -, hbij⟩ := g.w572472 F C.field w330382
  have hsep : w903725 F t := by
    have : FiniteDimensional (IntermediateField.adjoin F {t}) C.field := hfin t hc.1
    exact ⟨hc.1, inferInstance⟩
  have hbot : C.w382262 ≠ ⊥ := by
    intro h
    have h' : C.w236986 = 0 := by
      unfold w285463.w236986
      rw [h]
      exact finrank_bot _ _
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨f, rfl⟩ := (hbij t hsep).2 w
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hw0 (zero_smul _ _)
  have hreg : ∀ z, f / c z ∈ (e z).1 := fun z => by
    rw [← mem]
    exact ((hc.2 z).2 f).mp (Submodule.mem_iInf _ |>.mp hw z)
  by_cases hW : (e y).1 = ⊤
  · refine ⟨1, one_pos, f, fun z => by rw [pow_one, mem]; exact hreg z, ?_⟩
    refine ⟨div_ne_zero w029106 (pow_ne_zero _ (hc.2 y).1), ?_, ?_⟩
    all_goals rw [mem, hW]; exact ValuationSubring.mem_top _
  · have : IsDiscreteValuationRing (e y).1 :=
      ((g.w885677 F C.field w330382).2.2.2 (e y).1 (e y).2).1 hW |>.1
    obtain ⟨w476996, w808970, w583515⟩ := g.w255417 F C.field w330382 hff (e y).1 (e y).2 hW
    have hc0 := (hc.2 y).1
    obtain ⟨e₀, p, hp, w713276, hmem, hinv⟩ := w274938.w088793 (e y).1 w808970 (hreg y)
      (div_ne_zero w029106 hc0)
    have hs : ∀ z, w476996 ^ e₀ * f ^ p / c z ^ p = w476996 ^ e₀ * (f / c z) ^ p := fun z => by
      rw [div_pow, mul_div_assoc]
    refine ⟨p, hp, w476996 ^ e₀ * f ^ p, fun z => ?_, ?_⟩
    · rw [hs, mem]
      by_cases hzy : z = y
      · subst hzy
        exact hmem
      · have hne' : (e z).1 ≠ (e y).1 := fun h => hzy (e.injective (Subtype.ext h))
        exact mul_mem (pow_mem (w583515 _ hne' (e z).2) _) (pow_mem (hreg z) _)
    · rw [hs]
      exact ⟨w713276, (mem y _).mpr hmem, (mem y _).mpr hinv⟩

end w439130.w285463.v861911

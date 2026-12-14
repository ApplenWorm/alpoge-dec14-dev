module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open Module

namespace w153366

variable {E H : Type} [Field E] [Algebra w687479 E] [AddCommGroup H] (Θ : w510663 E H)

private theorem w635194 : Θ.t 0 = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := (Θ.t 0).surjective x
  have h := Θ.w476676 0 0 y
  rw [add_zero] at h
  rw [AlgEquiv.one_apply]
  exact h.symm

private theorem w920313 (a b : H) : Θ.t (a + b) = Θ.t a * Θ.t b := AlgEquiv.ext (Θ.w476676 a b)

private theorem w898487 (a : H) : Θ.t (-a) = (Θ.t a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← w920313, neg_add_cancel, w635194])

private theorem w002507 : Function.Injective Θ.t := by
  intro a b h
  have h1 : ∀ x, Θ.t (a - b) x = x := fun x => by
    rw [sub_eq_add_neg, w920313, w898487, h, mul_inv_cancel, AlgEquiv.one_apply]
  exact sub_eq_zero.mp (Θ.faithful _ h1)

private def w655655 (G : AddSubgroup H) : Subgroup (E ≃ₐ[w687479] E) where
  carrier := Set.range fun a : G => Θ.t a
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [w920313]⟩
  one_mem' := ⟨0, by simp [w635194]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp [w898487]⟩

private theorem w847743 {G : AddSubgroup H} {σ : E ≃ₐ[w687479] E} :
    σ ∈ w655655 Θ G ↔ ∃ a ∈ G, Θ.t a = σ := by
  show (∃ a : G, Θ.t a = σ) ↔ _
  exact ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

private def w316308 (G : AddSubgroup H) : G ≃ w655655 Θ G :=
  Equiv.ofBijective (fun a => ⟨Θ.t a, (w847743 Θ).mpr ⟨a, a.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (w002507 Θ (congrArg Subtype.val h)), fun ⟨σ, hσ⟩ => by
      obtain ⟨a, ha, rfl⟩ := (w847743 Θ).mp hσ
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private theorem w179006 {G : AddSubgroup H} {x : E} :
    x ∈ FixedPoints.subfield (w655655 Θ G) E ↔ ∀ a ∈ G, Θ.t a x = x := by
  change x ∈ MulAction.fixedPoints (w655655 Θ G) E ↔ _
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.mk_smul, AlgEquiv.smul_def]
  constructor
  · intro h a ha
    exact h _ ((w847743 Θ).mpr ⟨a, ha, rfl⟩)
  · intro h σ hσ
    obtain ⟨a, ha, rfl⟩ := (w847743 Θ).mp hσ
    exact h a ha

private theorem w088850 [Finite H] (G : AddSubgroup H) :
    finrank (FixedPoints.subfield (w655655 Θ G) E) E = Nat.card G := by
  have : Finite (w655655 Θ G) := Finite.of_equiv G (w316308 Θ G)
  have := Fintype.ofFinite (w655655 Θ G)
  rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (w316308 Θ G).symm]

private theorem w797797 [Finite H] {G : AddSubgroup H} {F : Type} [Field F] [Algebra F E]
    (j : F →+* E) (w618255 : algebraMap F E = j) (hj : ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x) :
    finrank F E = Nat.card G := by
  have hmem : ∀ x, j x ∈ FixedPoints.subfield (w655655 Θ G) E := fun x =>
    (w179006 Θ).mpr ((hj (j x)).mp ⟨x, rfl⟩)
  let i : F ≃+* FixedPoints.subfield (w655655 Θ G) E :=
    RingEquiv.ofBijective (j.codRestrict _ hmem) ⟨fun x y h => j.injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hj y).mpr ((w179006 Θ).mp hy)
        exact ⟨x, rfl⟩⟩
  rw [Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, w618255]; rfl),
    w088850]

end w153366

open w153366 in
public theorem w759497 : w835738 := by
  unfold w835738 w153366 w965285
  intro E H _ _ _ _ Θ
  refine ⟨fun G => ⟨IntermediateField.fixedField (w655655 Θ G), fun x => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩ a ha
      have hy := y.2
      rw [IntermediateField.mem_fixedField_iff] at hy
      exact hy _ ((w847743 Θ).mpr ⟨a, ha, rfl⟩)
    · intro h
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨a, ha, rfl⟩ := (w847743 Θ).mp hσ
      exact h a ha
  · intro F' F _ _ _ _ _ _ G G' j j' hGG' hj hj' hcomp
    letI : Algebra F E := j.toRingHom.toAlgebra
    letI : Algebra F' E := j'.toRingHom.toAlgebra
    haveI : IsScalarTower F' F E := IsScalarTower.of_algebraMap_eq fun x => (hcomp x).symm
    have hF : finrank F E = Nat.card G := w797797 Θ j.toRingHom rfl hj
    have hF' : finrank F' E = Nat.card G' := w797797 Θ j'.toRingHom rfl hj'
    have w125541 := Module.finrank_mul_finrank F' F E
    have hidx : Nat.card G * G.relIndex G' = Nat.card G' := by
      simpa [AddSubgroup.relIndex_bot_left] using
        AddSubgroup.relIndex_mul_relIndex ⊥ G G' bot_le hGG'
    have hpos : 0 < Nat.card G := Nat.card_pos
    have w842435 : 0 < Nat.card G' := Nat.card_pos
    have hrank : finrank F' F = G.relIndex G' := by
      rw [hF, hF', ← hidx, mul_comm (Nat.card G)] at w125541
      exact Nat.eq_of_mul_eq_mul_right hpos w125541
    have w975733 : 0 < G.relIndex G' :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hidx; omega
    refine ⟨Module.finite_of_finrank_pos (hrank ▸ w975733), hrank, fun a ha => ?_⟩
    have hinj : Function.Injective j := j.toRingHom.injective
    have hpres : ∀ (c : H) (x : F), ∃ z, j z = Θ.t c (j x) := fun c x => (hj _).mpr fun b hb => by
      rw [← Θ.w476676, add_comm, Θ.w476676, (hj (j x)).mp ⟨x, rfl⟩ b hb]
    choose s hs using hpres a
    let φ : F →ₐ[F'] F :=
      { toFun := s
        map_one' := hinj (show j (s 1) = j 1 by simp [hs])
        map_mul' := fun x y => hinj (show j (s (x * y)) = j (s x * s y) by simp [hs])
        map_zero' := hinj (show j (s 0) = j 0 by simp [hs])
        map_add' := fun x y => hinj (show j (s (x + y)) = j (s x + s y) by simp [hs])
        commutes' := fun c => hinj (show j (s (algebraMap F' F c)) = j (algebraMap F' F c) by
          rw [hs, hcomp, (hj' (j' c)).mp ⟨c, rfl⟩ a ha]) }
    have hbij : Function.Bijective φ := ⟨φ.toRingHom.injective, fun y => by
      obtain ⟨z, hz⟩ := hpres (-a) y
      refine ⟨z, hinj ?_⟩
      show j (s z) = j y
      rw [hs, hz, ← Θ.w476676, add_neg_cancel, w635194, AlgEquiv.one_apply]⟩
    exact ⟨AlgEquiv.ofBijective φ hbij, fun x => hs x⟩

end w439130.w611278.Dual

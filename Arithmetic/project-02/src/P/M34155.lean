import P.M03498
import P.M92955

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w355447

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (hC : w325526)

def w879518 (E : v211053 Ω F) (Z : Finset (w877358 Ω F)) : w169090 Ω E →ₗ[Ω] Z → Ω where
  toFun a P := P.1.val ((a : F) * P.1.v901826 ^ E P.1)
  map_add' a b := funext fun P => by
    simp only [Submodule.coe_add, add_mul, Pi.add_apply]
    exact P.1.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (w194022 hC a.2 P.1)
      (w194022 hC b.2 P.1)
  map_smul' c a := funext fun P => by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [P.1.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.1.w133803 hC.w041664 c)
      (w194022 hC a.2 P.1), P.1.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
    simp

include hC in
theorem w785098 (P : w877358 Ω F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    P.v121985 (a * P.v901826 ^ n) = P.v121985 a + n := by
  rw [hC.w633397 Ω F P a _ ha (zpow_ne_zero n (P.w211839 hC.w477299)),
    P.w674486 hC.w633397 (P.w211839 hC.w477299), P.w768506 hC.w477299, mul_one]

include hC in
theorem w263539 (P : w877358 Ω F) (a : F) (n : ℤ) :
    P.v494659 1 (a * P.v901826 ^ n) ↔ P.v494659 (-(n - 1)) a := by
  by_cases ha : a = 0
  · simp [ha, w877358.v494659]
  have h0 : a * P.v901826 ^ n ≠ 0 :=
    mul_ne_zero ha (zpow_ne_zero n (P.w211839 hC.w477299))
  rw [P.w428718 h0, P.w428718 ha, w785098 hC P ha]
  omega

omit [w030724 Ω F] in
theorem w381007 (Z : Finset (w877358 Ω F)) (Q : w877358 Ω F) :
    (∑ P ∈ Z, Finsupp.single P 1 : v211053 Ω F) Q = if Q ∈ Z then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end w355447

theorem w355447 : w212788 := by
  intro hB Ω F _ _ _ _ E Z
  have hC := hB.1
  have := hC.w581873 Ω F E
  obtain ⟨ev, w000881⟩ := LinearMap.exists_extend (w355447.w879518 hC E Z)
  have w107972 : ∀ a ∈ w169090 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.v901826 ^ E P) :=
    fun a ha P => by
    have := congrArg (fun g => g ⟨a, ha⟩ P) w000881
    simpa [w355447.w879518] using this
  set D : v211053 Ω F := ∑ P ∈ Z, Finsupp.single P 1 with hD
  have w795580 : (E - D).v957260 = E.v957260 - Z.card := by rw [v211053.w670036, hD, w363373]
  have w441061 : w169090 Ω E ⊓ LinearMap.ker ev = w169090 Ω (E - D) := by
    ext a
    constructor
    · rintro ⟨w931121, hk⟩
      have hk : ev a = 0 := hk
      have w931121 : a ∈ w169090 Ω E := w931121
      rw [hC.w335429 Ω F] at w931121 ⊢
      intro Q
      rw [Finsupp.sub_apply, hD, w355447.w381007]
      by_cases hQ : Q ∈ Z
      · rw [if_pos hQ, ← w355447.w263539 hC]
        have h0 : Q.val (a * Q.v901826 ^ E Q) = 0 := by
          have := congrFun hk ⟨Q, hQ⟩
          rwa [w107972 a ((hC.w335429 Ω F E a).mpr w931121)] at this
        have := Q.w086193 hC.w701526 (w194022 hC ((hC.w335429 Ω F E a).mpr w931121) Q)
        rwa [h0, map_zero, sub_zero] at this
      · rw [if_neg hQ, sub_zero]
        exact w931121 Q
    · intro ha
      have w931121 : a ∈ w169090 Ω E := by
        rw [hC.w335429 Ω F] at ha ⊢
        intro Q
        refine Q.w826404 ?_ (ha Q)
        rw [Finsupp.sub_apply, hD, w355447.w381007]
        split_ifs <;> omega
      refine ⟨w931121, ?_⟩
      show ev a = 0
      funext P
      rw [w107972 a w931121 P, Pi.zero_apply]
      apply P.1.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
      rw [map_zero, sub_zero, w355447.w263539 hC]
      have := (hC.w335429 Ω F _ a).mp ha P.1
      rwa [Finsupp.sub_apply, hD, w355447.w381007, if_pos P.2] at this
  refine ⟨ev, w107972, w441061, fun h => ?_, w795580⟩
  have := hC.w581873 Ω F (E - D)
  have hE := hC.w556807 Ω F E (by omega)
  have w745764 := hC.w556807 Ω F (E - D) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (w169090 Ω E))
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank Ω (LinearMap.ker (ev.domRestrict (w169090 Ω E))) =
      Module.finrank Ω (w169090 Ω (E - D)) := by
    rw [← Submodule.finrank_map_subtype_eq, ← w441061, ← Submodule.map_comap_subtype]
    rfl
  rw [hk] at hrn
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

end w439130.w893729.w657597

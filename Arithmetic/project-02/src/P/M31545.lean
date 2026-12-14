import P.M03498
import P.M92955

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w031962

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem v767216 (hL : w325526) (P : w877358 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (0 : Ω)

theorem w598280 (hL : w325526) (P : w877358 Ω F) (b : Valuation Ω ℝ≥0) {a : F}
    (ha : a ≠ 0) (h : ¬P.v494659 0 a⁻¹) : P.v494659 0 a ∧ b (P.val a) ≤ 1 := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [P.w428718 hi, P.w926864 hL.w633397 ha] at h
  have h1 : P.v494659 1 a := (P.w428718 ha).2 (by omega)
  have w573381 : P.val a = 0 :=
    P.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (c := 0) (by simpa using h1)
  exact ⟨P.w826404 (by norm_num) h1, by simp [w573381]⟩

def ring (hL : w325526) (P : w877358 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F where
  carrier := {a | P.v494659 0 a ∧ b (P.val a) ≤ 1}
  zero_mem' := ⟨P.w919951 0, by simp [v767216 hL P]⟩
  one_mem' := by
    refine ⟨by simpa using P.w133803 hL.w041664 (1 : Ω), ?_⟩
    have := P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (1 : Ω)
    rw [map_one] at this
    simp [this]
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨hL.w252861 Ω F P 0 a c ha hc, ?_⟩
    rw [P.v854966 hL.w633397 hL.w252861 hL.w041664 hL.w701526 ha hc]
    exact (b.map_add _ _).trans (max_le ha' hc')
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨by simpa using P.w058150 hL.w633397 ha hc, ?_⟩
    rw [P.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526 ha hc, map_mul]
    exact mul_le_one' ha' hc'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨P.w621548 hL.w633397 ha, ?_⟩
    have w573381 : P.val (-a) = -P.val a := by
      apply P.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526
      have h := P.w621548 hL.w633397 (P.w086193 hL.w701526 ha)
      convert h using 1
      rw [map_neg]; ring
    rw [w573381, Valuation.map_neg]
    exact ha'
  mem_or_inv_mem' := by
    intro a
    by_cases h0 : a = 0
    · left
      subst h0
      exact ⟨P.w919951 0, by simp [v767216 hL P]⟩
    by_cases h1 : P.v494659 0 a⁻¹
    · by_cases h2 : P.v494659 0 a
      · have w573381 : P.val a * P.val a⁻¹ = 1 := by
          rw [← P.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526 h2 h1, mul_inv_cancel₀ h0]
          simpa using P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (1 : Ω)
        have hb : b (P.val a) * b (P.val a⁻¹) = 1 := by rw [← map_mul, w573381, map_one]
        rcases le_total (b (P.val a)) 1 with h | h
        · exact Or.inl ⟨h2, h⟩
        · refine Or.inr ⟨h1, ?_⟩
          calc b (P.val a⁻¹) = 1 * b (P.val a⁻¹) := (one_mul _).symm
            _ ≤ b (P.val a) * b (P.val a⁻¹) := mul_le_mul_of_nonneg_right h zero_le
            _ = 1 := hb
      · right
        refine w598280 hL P b (inv_ne_zero h0) ?_
        rwa [inv_inv]
    · exact Or.inl (w598280 hL P b h0 h1)

end w031962

theorem w031962 : w306221 := by
  unfold w306221 w342707 w310750 w429653
  intro hB L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ P b
  obtain ⟨hL, -⟩ := hB
  let A := w031962.ring hL P b.1
  let f := algebraMap F K
  obtain ⟨V, hV⟩ := (LocalSubring.map f A.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have w428092 : ∀ a ∈ A, f a ∈ V := fun a ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨V, ?_, ?_⟩
  · intro c hc
    have w970366 : algebraMap Ω F c ∈ A := by
      refine ⟨P.w133803 hL.w041664 c, ?_⟩
      rw [P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526]
      exact hc
    rw [IsScalarTower.algebraMap_apply Ω F K]
    exact w428092 _ w970366
  · intro a
    constructor
    · intro ha
      by_contra hna
      change a ∉ A at hna
      have a0 : a ≠ 0 := fun h => hna (h ▸ A.zero_mem)
      have hi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hna
      let y : (LocalSubring.map f A.toLocalSubring).toSubring :=
        ⟨f a⁻¹, Subring.mem_map.2 ⟨_, hi, rfl⟩⟩
      have w741467 : f a ≠ 0 := (map_ne_zero f).2 a0
      have hu : IsUnit (Subring.inclusion hle y) := by
        refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
        change f a⁻¹ * f a = 1
        rw [map_inv₀, inv_mul_cancel₀ w741467]
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit y hu)
      obtain ⟨c, hc, w351557⟩ := Subring.mem_map.1 w.2
      have h1 : f (a⁻¹ * c) = f 1 := by
        rw [map_mul, w351557, map_one]
        exact congrArg Subtype.val hw
      have h2 : a⁻¹ * c = 1 := f.injective h1
      have h3 : c = a := by
        rw [← mul_right_inj' (inv_ne_zero a0), h2, inv_mul_cancel₀ a0]
      exact hna (h3 ▸ hc)
    · intro ha
      exact w428092 a ha

end w439130.w893729.w657597

import P.M86570
import P.M60607

namespace w595962.v240081

namespace w221754

open NumberField Height

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

noncomputable abbrev v513559 (i : L →+* ℂ) : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange

theorem v622157 (i : L →+* ℂ) (x : L) : i x ∈ v513559 i := AlgHom.mem_fieldRange.2 ⟨x, rfl⟩

instance (i : L →+* ℂ) : FiniteDimensional ℚ (v513559 i) :=
  Module.Finite.of_surjective
    ({ toFun := fun x => ⟨i x, v622157 i x⟩
       map_add' := fun x y => Subtype.ext (map_add i x y)
       map_smul' := fun c x => Subtype.ext (map_rat_smul i c x) } : L →ₗ[ℚ] v513559 i)
    fun z => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨x, Subtype.ext hx⟩

noncomputable abbrev w974589 (i : L →+* ℂ) (i' : L' →+* ℂ) : IntermediateField ℚ ℂ := v513559 i ⊔ v513559 i'

instance (i : L →+* ℂ) (i' : L' →+* ℂ) : NumberField (w974589 i i') := {}

noncomputable def left (i : L →+* ℂ) (i' : L' →+* ℂ) : L →+* w974589 i i' :=
  i.codRestrict (w974589 i i') fun x => le_sup_left (a := v513559 i) (b := v513559 i') (v622157 i x)

noncomputable def right (i : L →+* ℂ) (i' : L' →+* ℂ) : L' →+* w974589 i i' :=
  i'.codRestrict (w974589 i i') fun x => le_sup_right (a := v513559 i) (b := v513559 i') (v622157 i' x)

theorem w317189 {ι : Type} (i : L →+* ℂ) (i' : L' →+* ℂ) {v : ι → ℂ} {y : ι → L} {y' : ι → L'}
    (h : v760179 i y v) (h' : v760179 i' y' v) :
    ∃ μ : w974589 i i', μ ≠ 0 ∧ (fun j => right i i' (y' j)) = μ • fun j => left i i' (y j) := by
  obtain ⟨κ, hκ, rfl⟩ := h
  obtain ⟨κ', hκ', e⟩ := h'
  have key : ∀ j, κ * i (y j) = κ' * i' (y' j) := fun j => congrFun e j
  by_cases hy : ∀ j, y j = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    funext j
    have d : i' (y' j) = 0 := by
      have := key j
      rw [hy j, map_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ'
    rw [(map_eq_zero i').1 d, hy j, map_zero, map_zero]
  · simp only [not_forall] at hy
    obtain ⟨j₀, w095346⟩ := hy
    have h₀ : i (y j₀) ≠ 0 := (map_ne_zero i).2 w095346
    have h₀' : y' j₀ ≠ 0 := by
      intro d
      have := key j₀
      rw [d, map_zero, mul_zero] at this
      exact mul_ne_zero hκ h₀ this
    refine ⟨right i i' (y' j₀) / left i i' (y j₀), div_ne_zero ((map_ne_zero _).2 h₀') ((map_ne_zero _).2 w095346),
      funext fun j => Subtype.ext ?_⟩
    show i' (y' j) = i' (y' j₀) / i (y j₀) * i (y j)
    rw [div_mul_eq_mul_div, eq_div_iff h₀]
    refine mul_left_cancel₀ hκ' ?_
    linear_combination (-(i (y j₀))) * key j + i (y j) * key j₀

end w221754

theorem w415105 : w221754 := by
  intro ι L L' _ _ _ _ _ i i' v y y' h h'
  obtain ⟨μ, hμ, e⟩ := w221754.w317189 i i' h h'
  rw [← w823596.w384056.w276655 (w221754.left i i') y, ← w823596.w384056.w276655 (w221754.right i i') y', e,
    Height.logHeight_smul_eq_logHeight _ hμ]

end w595962.v240081

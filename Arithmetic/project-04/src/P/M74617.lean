import Mathlib

set_option autoImplicit false
namespace w803620.w602138
open Matrix
variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] (D : κ → Derivation Ω R R)

theorem w307282 (f : Option κ → R) (h : f none ≠ 0) : (of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det =
    f none ^ (Fintype.card κ + 1) * (of fun a b => D a (f (some b) / f none)).det := by
  have e : (of fun a b : Option κ => a.elim (f b / f none) fun a => D a (f b / f none)).det =
      (of fun a b => D a (f (some b) / f none)).det := by
    rw [← det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
    refine Eq.trans (congrArg det ?_) ((det_fromBlocks_zero₁₂ (of fun a b => D a (f (some b) / f none)) (of fun (_ : PUnit) b => f (some b) / f none) 1).trans
      (by rw [det_one, mul_one]))
    ext (a | a) (b | b) <;> simp [h]
  rw [← e, ← Fintype.card_option, ← det_smul]
  refine det_eq_of_forall_row_eq_smul_add_const (fun a => a.elim 0 fun a => D a (f none) / f none) none rfl ?_
  rintro (_ | a) b
  · simp [mul_div_cancel₀ _ h]
  · have := (D a).leibniz (f none) (f b / f none)
    rw [mul_div_cancel₀ _ h] at this
    simp only [of_apply, Option.elim, Matrix.smul_apply, smul_eq_mul, this]
    field_simp

theorem w209993 (O : ValuationSubring R) (f : Option κ → R) {μ : O.ValueGroup} (h : ∀ b, O.valuation (f b) ≤ μ) :
    ∃ u : κ → R, (∀ i, u i ∈ O) ∧ O.valuation (of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det ≤
      μ ^ (Fintype.card κ + 1) * O.valuation (of fun a b => D a (u b)).det ^ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (f b)
  by_cases z : f b = 0
  · refine ⟨0, fun _ => O.zero_mem, le_of_eq_of_le ?_ zero_le⟩
    rw [det_eq_zero_of_row_eq_zero none fun j => ?_, map_zero]
    simpa [z] using hb j
  have e : (f ∘ Equiv.swap none b) none = f b := by simp
  have w := w307282 D (f ∘ Equiv.swap none b) (e ▸ z)
  have p := det_permute' (Equiv.swap none b) (of fun a b : Option κ => a.elim (f b) fun a => D a (f b))
  rw [e] at w
  refine ⟨fun i => (f ∘ Equiv.swap none b) (some i) / f b, fun i => (O.valuation_le_one_iff _).1 ?_, ?_⟩
  · rw [map_div₀]
    exact div_le_one_of_le₀ (hb _) zero_le
  · have q := congrArg O.valuation (p.symm.trans w)
    have s : O.valuation (((Equiv.Perm.sign (Equiv.swap none b) : ℤˣ) : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap none b)) with s | s <;> simp [s]
    rw [map_mul, map_mul, map_pow, s, one_mul] at q
    rw [q, pow_one]
    exact mul_le_mul' (pow_le_pow_left' (h b) _) le_rfl

end w803620.w602138

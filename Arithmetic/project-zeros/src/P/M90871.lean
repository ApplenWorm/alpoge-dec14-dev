module

public import P.M40157
public import P.M48539

@[expose] public section

namespace w883580.w129986

open NumberField

namespace w398677

theorem w108218 (N : ℕ) [NeZero N] {p : ℕ} (w237598 : ¬ p ∣ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) {P : Ideal (𝓞 (CyclotomicField N ℚ))}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)))
    (hc : IsArithFrobAt ℤ c P) :
    ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N) =
      p := by
  obtain ⟨hPp, w430147⟩ := hP
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).toInteger_isPrimitiveRoot
  have w563765 : P.under ℤ = Ideal.span {(p : ℤ)} := w430147.over.symm
  have hN : ((N : ℕ) : 𝓞 (CyclotomicField N ℚ)) ∉ P := by
    intro h
    have h' : ((N : ℕ) : ℤ) ∈ P.under ℤ := by
      show _ ∈ Ideal.comap _ P
      rw [Ideal.mem_comap]
      simpa using h
    rw [w563765, Ideal.mem_span_singleton] at h'
    exact w237598 (Int.natCast_dvd_natCast.mp h')
  have h1 := hc.apply_of_pow_eq_one hζ.pow_eq_one hN
  rw [w563765, Int.card_ideal_quot, MulSemiringAction.toAlgHom_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq N _ c hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h1
  exact h1

end w398677

theorem w808760 (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (w237598 : ¬ p ∣ N) (hd : ¬ (p : ℤ) ∣ discr (CyclotomicField N ℚ)) :
    ∑ c, w682963 N χ c * (w761053 (CyclotomicField N ℚ) c p : ℂ) = χ p := by
  classical
  have key : ∀ c, w682963 N χ c * (w761053 (CyclotomicField N ℚ) c p : ℂ) =
      χ p * (w761053 (CyclotomicField N ℚ) c p : ℂ) := by
    intro c
    by_cases h : w761053 (CyclotomicField N ℚ) c p = 0
    · simp [h]
    · have h0 : Nat.card {P : Ideal (𝓞 (CyclotomicField N ℚ)) //
          P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)) ∧
          IsArithFrobAt ℤ c P} ≠ 0 := by
        intro h0
        apply h
        simp only [w761053, hp, hd, not_false_eq_true, and_self, ↓reduceIte, h0,
          Nat.cast_zero, zero_div]
      obtain ⟨⟨P, hP, hc⟩⟩ := (Nat.card_ne_zero.mp h0).1
      rw [w682963, w398677.w108218 N w237598 c hP hc]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, ← Complex.ofReal_sum,
    w307752 (CyclotomicField N ℚ) hp hd, Complex.ofReal_one, mul_one]

end w883580.w129986

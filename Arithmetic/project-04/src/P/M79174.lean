module
public import P.M46447

@[expose] public section
namespace w387988

open UpperHalfPlane

private theorem w519273 {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (w159769 : l ≠ p) :
    Function.Injective fun j : Fin l => (⟨p * j % l, Nat.mod_lt _ hl.pos⟩ : Fin l) := by
  intro i j h
  have h' : p * (i : ℕ) ≡ p * j [MOD l] := congrArg Fin.val h
  have hc : Nat.gcd l p = 1 := (Nat.coprime_primes hl hp).2 w159769
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'')

theorem w348430 (hW : w341627) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (w159769 : l ≠ p) :
    ∃ e : Fin l ≃ Fin l, ∀ (b : Fin l) (a : Fin 2 → ZMod p) (τ : ℍ),
      w709496 k p (((w893473 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a)
          (w932128 l (some b) τ) =
        w709496 k p ![a 0, (l : ZMod p) * a 1] (ofComplex (((τ : ℂ) + p * (e b : ℕ)) / l)) := by
  have hp : p.Prime := Fact.out
  let f : Fin l → Fin l := fun j => ⟨p * j % l, Nat.mod_lt _ hl.pos⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 (w519273 hp hl w159769)
  refine ⟨(Equiv.ofBijective f hf).symm, fun b a τ => ?_⟩
  set j := (Equiv.ofBijective f hf).symm b
  have w316654 : p * (j : ℕ) % l = b := congrArg Fin.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  set m : ℕ := p * (j : ℕ) / l
  have w157548 : p * (j : ℕ) = l * m + b := by rw [← w316654]; exact (Nat.div_add_mod _ _).symm
  have w036682 : ((-(m : ℤ) : ℤ) : ZMod p) * (l : ZMod p) = ((b : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) w157548
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    push_cast
    linear_combination h
  have w308160 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have w588651 : 0 < (((τ : ℂ) + p * (j : ℕ)) / l).im := by
    have h : (((τ : ℂ) + p * (j : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
    rw [h]
    exact div_pos τ.im_pos w308160
  rw [← hW k p (ModularGroup.T ^ (-(m : ℤ))) ![a 0, (l : ZMod p) * a 1]
    (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l))]
  congr 1
  · ext i
    simp only [ModularGroup.coe_T_zpow]
    fin_cases i
    · simp [w893473, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at w036682
      linear_combination (-a 1) * w036682
    · simp [w893473, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply UpperHalfPlane.ext
    have w863614 : 0 < (((τ : ℂ) + (b : ℕ)) / l).im := by
      have h : (((τ : ℂ) + (b : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
      rw [h]
      exact div_pos τ.im_pos w308160
    have w590866 : (p : ℂ) * (j : ℕ) = l * m + (b : ℕ) := by exact_mod_cast w157548
    have w448414 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [ModularGroup.coe_T_zpow_smul_eq, w932128]
    simp only [ofComplex_apply_of_im_pos w588651, ofComplex_apply_of_im_pos w863614, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination -w590866

end w387988

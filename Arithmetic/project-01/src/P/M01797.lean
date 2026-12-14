module
public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial

variable {K : Type} [Field K] [CharZero K] {γ : Type} (c : γ → K)

def w512545 : IntermediateField ℚ K where
  carrier := {y | ∃ q a : MvPolynomial γ ℤ, eval₂ (Int.castRingHom K) c q ≠ 0 ∧
    eval₂ (Int.castRingHom K) c q * y = eval₂ (Int.castRingHom K) c a}
  mul_mem' := by
    rintro y z ⟨q, a, hq, ha⟩ ⟨r, b, hr, hb⟩
    refine ⟨q * r, a * b, by simpa using mul_ne_zero hq hr, ?_⟩
    simp only [eval₂_mul, ← ha, ← hb]
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro y z ⟨q, a, hq, ha⟩ ⟨r, b, hr, hb⟩
    refine ⟨q * r, a * r + q * b, by simpa using mul_ne_zero hq hr, ?_⟩
    simp only [eval₂_mul, eval₂_add, ← ha, ← hb]
    ring
  zero_mem' := ⟨1, 0, by simp, by simp⟩
  algebraMap_mem' := by
    intro t
    refine ⟨C (t.den : ℤ), C t.num, by simp, ?_⟩
    rw [eval₂_C, eval₂_C, eq_intCast, eq_intCast, Int.cast_natCast]
    have h : ((t.den : ℚ) * t : ℚ) = t.num := by rw [mul_comm]; exact Rat.mul_den_eq_num t
    rw [show (algebraMap ℚ K) t = (t : K) from eq_ratCast _ t]
    have h' := congrArg (Rat.cast : ℚ → K) h
    push_cast at h'
    exact h'
  inv_mem' := by
    rintro y ⟨q, a, hq, ha⟩
    by_cases hy : y = 0
    · exact ⟨1, 0, by simp, by simp [hy]⟩
    · refine ⟨a, q, ?_, ?_⟩
      · rw [← ha]; exact mul_ne_zero hq hy
      · rw [← ha]; field_simp

theorem w137020 (y : IntermediateField.adjoin ℚ (Set.range c)) :
    ∃ q a : MvPolynomial γ ℤ, eval₂ (Int.castRingHom K) c q ≠ 0 ∧
      eval₂ (Int.castRingHom K) c q * (y : K) = eval₂ (Int.castRingHom K) c a := by
  have hle : IntermediateField.adjoin ℚ (Set.range c) ≤ w512545 c := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    exact ⟨1, X g, by simp, by simp⟩
  exact hle y.2

variable {τ : Type}

omit [CharZero K] in
theorem w996008 (x : τ → K) (f : MvPolynomial γ ℤ) :
    w021680 c x (rename Sum.inl f) = eval₂ (Int.castRingHom K) c f := by
  simp [w021680, eval₂_rename]

theorem w110377 (i : τ) (f : MvPolynomial γ ℤ) :
    pderiv (Sum.inr i : γ ⊕ τ) (rename Sum.inl f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p g hp => simp [Derivation.leibniz, hp, Pi.single_apply]

theorem w583202 : w132100 := by
  intro K _ _ γ τ c P
  suffices h : ∃ (q : MvPolynomial γ ℤ) (P' : MvPolynomial (γ ⊕ τ) ℤ), eval₂ (Int.castRingHom K) c q ≠ 0 ∧
      ∀ x : τ → K, w021680 c x P' = eval₂ (Int.castRingHom K) c q * aeval x P ∧
        ∀ i, w021680 c x (pderiv (.inr i) P') = eval₂ (Int.castRingHom K) c q * aeval x (pderiv i P) by
    obtain ⟨q, P', hq, h⟩ := h
    exact ⟨_, P', hq, h⟩
  induction P using MvPolynomial.induction_on with
  | C y =>
    obtain ⟨q, a, hq, ha⟩ := w137020 c y
    refine ⟨q, rename Sum.inl a, hq, fun x => ⟨?_, fun i => ?_⟩⟩
    · rw [w996008, aeval_C, ← ha]; rfl
    · simp [w110377]
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨q₁, P₁', hq₁, e₁⟩ := h₁
    obtain ⟨q₂, P₂', hq₂, e₂⟩ := h₂
    refine ⟨q₁ * q₂, rename Sum.inl q₂ * P₁' + rename Sum.inl q₁ * P₂', by simpa using mul_ne_zero hq₁ hq₂,
      fun x => ⟨?_, fun i => ?_⟩⟩
    · simp only [map_add, map_mul, w996008, (e₁ x).1, (e₂ x).1, eval₂_mul]
      ring
    · simp only [map_add, Derivation.leibniz, w110377, smul_eq_mul, mul_zero, add_zero, map_mul,
        w996008, ((e₁ x).2 i), ((e₂ x).2 i), eval₂_mul]
      ring
  | mul_X P j h =>
    obtain ⟨q, P', hq, e⟩ := h
    refine ⟨q, P' * X (.inr j), hq, fun x => ⟨?_, fun i => ?_⟩⟩
    · have hx : w021680 c x (X (.inr j) : MvPolynomial (γ ⊕ τ) ℤ) = x j := by simp [w021680]
      rw [map_mul, hx, (e x).1, map_mul, aeval_X]
      ring
    · have hx : w021680 c x (X (.inr j) : MvPolynomial (γ ⊕ τ) ℤ) = x j := by simp [w021680]
      by_cases hij : i = j
      · subst hij
        simp only [Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, map_add, map_mul, hx, (e x).1,
          (e x).2 i, aeval_X]
        ring
      · have h0 : pderiv (Sum.inr i : γ ⊕ τ) (X (.inr j) : MvPolynomial (γ ⊕ τ) ℤ) = 0 := by
          simp [pderiv_X, Pi.single_apply, Ne.symm hij]
        have w918091 : pderiv i (X j : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))) = 0 := by
          simp [pderiv_X, Pi.single_apply, Ne.symm hij]
        simp only [Derivation.leibniz, h0, w918091, smul_eq_mul, mul_zero, zero_add, map_mul, hx, (e x).2 i, aeval_X]
        ring

end w439130.V.w972680

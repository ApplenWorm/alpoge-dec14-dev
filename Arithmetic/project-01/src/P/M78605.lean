import Mathlib
set_option autoImplicit false

namespace w675311.w802443
open MvPolynomial
variable {E R σ : Type} [Field E] [Field R] [Algebra E R] {x : σ → R} {b : σ} {z : R}

theorem up {d d' : ℕ} (h : ∃ P : MvPolynomial σ E, P.IsHomogeneous d ∧ aeval x P = x b ^ d * z) (l : d ≤ d') :
    ∃ P : MvPolynomial σ E, P.IsHomogeneous d' ∧ aeval x P = x b ^ d' * z := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨P, p, e⟩ := h
  refine ⟨P * X b ^ t, p.mul (isHomogeneous_X_pow b t), ?_⟩
  rw [map_mul, map_pow, aeval_X, e]
  ring

theorem hom (n0 : x b ≠ 0) (hz : z ∈ Algebra.adjoin E (Set.range fun i => x i / x b)) :
    ∃ (d : ℕ) (P : MvPolynomial σ E), P.IsHomogeneous d ∧ aeval x P = x b ^ d * z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    exact ⟨1, X i, isHomogeneous_X E i, by rw [aeval_X, pow_one, mul_div_cancel₀ _ n0]⟩
  | algebraMap c => exact ⟨0, C c, isHomogeneous_C σ c, by rw [aeval_C, pow_zero, one_mul]⟩
  | add u v _ _ hu w573381 =>
    obtain ⟨d, hu⟩ := hu
    obtain ⟨d', w573381⟩ := w573381
    obtain ⟨P, p, e⟩ := up hu (Nat.le_add_right d d')
    obtain ⟨Q, q, e'⟩ := up w573381 (Nat.le_add_left d' d)
    exact ⟨d + d', P + Q, p.add q, by rw [map_add, e, e', mul_add]⟩
  | mul u v _ _ hu w573381 =>
    obtain ⟨d, P, p, e⟩ := hu
    obtain ⟨d', Q, q, e'⟩ := w573381
    exact ⟨d + d', P * Q, p.mul q, by rw [map_mul, e, e']; ring⟩

theorem w348245 {l : σ} (o : x l = 1) (top : IntermediateField.adjoin E (Set.range x) = ⊤) (n0 : x b ≠ 0) :
    IsFractionRing (Algebra.adjoin E (Set.range fun i => x i / x b)) R := by
  have m : ∀ i, x i / x b ∈ IntermediateField.adjoin E (Set.range fun i => x i / x b) := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have le : IntermediateField.adjoin E (Set.range x) ≤ IntermediateField.adjoin E (Set.range fun i => x i / x b) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      have := div_mem (m i) (m l)
      rwa [o, div_div_div_cancel_right₀ n0, div_one] at this)
  refine IsFractionRing.of_field _ _ fun w => ?_
  obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 (le (top.ge (IntermediateField.mem_top (x := w))))
  exact ⟨⟨r, hr⟩, ⟨s, hs⟩, e⟩

theorem v509008 (B : Subalgebra E R) [IsFractionRing B R] [IsIntegrallyClosed B] (h : ∀ O : ValuationSubring R, (∀ w ∈ B, w ∈ O) → z ∈ O) : z ∈ B := by
  by_contra n
  have i : IsIntegrallyClosedIn B R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 inferInstance
  have : IsIntegrallyClosedIn B.toSubring R := i
  obtain ⟨V, a, c⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := B.toSubring) (x := z) n
  exact c (h V a)

theorem v485831 (O : ValuationSubring R) {a : ℕ} (a0 : 0 < a) (h : z ^ a ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff_of_nonneg zero_le a0.ne').1 h

theorem w992543 [Finite σ] {k : ℕ} (h : ∀ b, x b ≠ 0 → z / x b ^ k ∈ Algebra.adjoin E (Set.range fun i => x i / x b)) :
    ∃ (e : ℕ) (g : σ → MvPolynomial σ E), ∀ b, (g b).IsHomogeneous (e + k) ∧ aeval x (g b) = x b ^ e * z := by
  have q : ∀ b, ∀ᶠ e in Filter.atTop, ∃ P : MvPolynomial σ E, P.IsHomogeneous (e + k) ∧ aeval x P = x b ^ e * z := fun b => by
    by_cases n0 : x b = 0
    · exact (Filter.eventually_gt_atTop 0).mono fun e p => ⟨0, isHomogeneous_zero _ _ _, by rw [map_zero, n0, zero_pow p.ne', zero_mul]⟩
    obtain ⟨d, hd⟩ := hom n0 (h b n0)
    refine (Filter.eventually_ge_atTop d).mono fun e p => (up hd (p.trans (Nat.le_add_right e k))).imp fun P s => ⟨s.1, s.2.trans ?_⟩
    rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k n0)]
  obtain ⟨e, he⟩ := (Filter.eventually_all.2 q).exists
  choose g hg using he
  exact ⟨e, g, hg⟩

def v874003 (n : ℕ) : Empty ⊕ Unit × Fin n ≃ Fin n :=
  ⟨Sum.elim Empty.elim Prod.snd, fun i => .inr ((), i), by rintro (⟨⟨⟩⟩ | ⟨_, _⟩); rfl, fun _ => rfl⟩

end w675311.w802443

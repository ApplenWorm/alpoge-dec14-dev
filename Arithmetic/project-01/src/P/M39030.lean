import Mathlib
set_option autoImplicit false

namespace w858682.w025898
open MvPolynomial Set
variable {Ω σ ι : Type} [Field Ω] [CharZero Ω]
theorem v113546 [Fintype σ] (D : Derivation ℚ Ω Ω) (w : σ → Ω) (P : MvPolynomial σ ℤ) :
    D (aeval w P) = ∑ o, aeval w (pderiv o P) * D (w o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, a, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply,
      apply_ite (aeval w), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.mul_sum, mul_assoc]
theorem v509008 {A : Subalgebra ℚ Ω} {w : σ → Ω} (h : ∀ o, w o ∈ A) (P : MvPolynomial σ ℤ) : aeval w P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact intCast_mem A c
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (h i)
theorem w220534 (D : Derivation ℚ Ω Ω) {a : Ω} (h : IsAlgebraic ℚ a) : D a = 0 := by
  have e := D.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at e
  exact (mul_eq_zero.1 e.symm).resolve_left ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a))
theorem v467982 {J : MvPolynomial σ ℤ → Prop} (h : ∀ P s, J P → J (pderiv s P)) (n : ℕ) : ∀ P, P ≠ 0 → (∀ m, P.coeff m ≠ 0 → m.degree < n) → J P →
    ∃ c ≠ 0, J (C c) := by
  classical
  induction n with
  | zero => exact fun P o d _ => let ⟨m, e⟩ := ne_zero_iff.1 o; (Nat.not_lt_zero _ (d m e)).elim
  | succ n ih =>
    intro P o d j
    by_cases e : ∃ m s, P.coeff (m + Finsupp.single s 1) ≠ 0
    · obtain ⟨m, s, e⟩ := e
      refine ih (pderiv s P) (ne_zero_iff.2 ⟨m, ?_⟩) (fun k c => ?_) (h P s j)
      · rw [coeff_pderiv]
        exact mul_ne_zero e (by positivity)
      · rw [coeff_pderiv] at c
        simpa using d _ (left_ne_zero_of_mul c)
    push Not at e
    have : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun m => by
      rw [coeff_C]
      split_ifs with z
      · rw [z]
      · obtain ⟨s, z⟩ := Finsupp.ne_iff.1 z
        rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero z.symm) : Finsupp.single s 1 ≤ m), e]
    exact ⟨_, fun z => o (by rw [this, z, C_0]), this ▸ j⟩
theorem v537254 [DecidableEq ι] {S : Finset ι} {β : ι → Ω} (ρ : ι → MvPolynomial (Option S) ℤ) (top : Subfield.closure (range β) = ⊤)
    (al : ∀ a : Ω, IsAlgebraic (Algebra.adjoin ℤ (range fun t : S => β t)) a)
    (D : S → Derivation ℚ Ω Ω) (hD : ∀ s t : S, D s (β t) = (Pi.single s 1 : S → Ω) t)
    (r : ∀ i ∉ S, aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (pderiv none (ρ i)) ≠ 0) {B : Subalgebra ℚ Ω} (b : ∀ i, β i ∈ B)
    (b' : ∀ i, (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (pderiv none (ρ i)))⁻¹ ∈ B) {a : Ω} (h : IsAlgebraic ℚ a) : a ∈ B := by
  set A := Algebra.adjoin ℚ (range β ∪ range fun i => (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (pderiv none (ρ i)))⁻¹)
  refine (show A ≤ B from Algebra.adjoin_le (union_subset (range_subset_iff.2 b) (range_subset_iff.2 b'))) ?_
  have m : ∀ i, β i ∈ A := fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have w383109 : ∀ i (o : Option S), o.elim (β i) (fun t : S => β t) ∈ A := by rintro i (_ | t) <;> exact m _
  have h0 : ∀ s t : S, D s (β t) ∈ A := fun s t => by
    rw [hD, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h1 : ∀ s i, D s (β i) ∈ A := fun s i => if c : i ∈ S then h0 s ⟨i, c⟩ else by
    have e := v113546 (D s) (fun o : Option S => o.elim (β i) fun t : S => β t) (ρ i)
    rw [r i c, map_zero, Fintype.sum_option, eq_comm, add_eq_zero_iff_eq_neg, ← eq_inv_mul_iff_mul_eq₀ (d i)] at e
    exact e.symm ▸ mul_mem (Algebra.subset_adjoin (.inr ⟨i, rfl⟩)) (neg_mem (sum_mem fun t _ => mul_mem (v509008 (w383109 i) _) (h0 s t)))
  have st : ∀ s, ∀ y ∈ A, D s y ∈ A := fun s y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem y c =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := c
      · exact h1 s i
      · rw [Derivation.leibniz_inv, v113546, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (Algebra.subset_adjoin (.inr ⟨i, rfl⟩)) _)) (sum_mem fun o _ => mul_mem (v509008 (w383109 i) _) (by
          rcases o with _ | t <;> exact h1 s _))
    | algebraMap q => rw [Derivation.map_algebraMap]; exact zero_mem _
    | add x y _ _ p q => rw [map_add]; exact add_mem p q
    | mul x y u v p q => rw [Derivation.leibniz]; exact add_mem (mul_mem u q) (mul_mem v p)
  obtain ⟨u, mu, w, w383109, rfl⟩ := Subfield.mem_closure_iff.1 (top.ge (Subfield.mem_top a))
  have cl : Subring.closure (range β) ≤ A.toSubring := Subring.closure_le.2 (range_subset_iff.2 m)
  by_cases w579066 : w = 0
  · rw [w579066, div_zero]; exact zero_mem _
  have w425014 : ∀ x : Algebra.adjoin ℤ (range fun t : S => β t), ∃ P : MvPolynomial S ℤ, aeval (fun t : S => β t) P = x := fun x =>
    (Algebra.adjoin_range_eq_range_aeval ℤ _).le x.2
  obtain ⟨t, mt, x, x0, e⟩ := (al w).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero w579066)
  replace mt : t ∈ A := Subring.closure_le (t := A.toSubring).2 (union_subset (range_subset_iff.2 fun x => let ⟨P, e⟩ := w425014 x
    show x.1 ∈ A from e ▸ v509008 (fun t => m _) P) (singleton_subset_iff.2 (cl w383109))) (Algebra.mem_adjoin_iff.1 mt)
  obtain ⟨P, hP⟩ := w425014 x
  obtain ⟨c, c0, j⟩ := v467982 (J := fun P => u / w * aeval (fun t : S => β t) P ∈ A) (fun P s j => by
    have := st s _ j
    rw [Derivation.leibniz, w220534 _ h, smul_zero, add_zero, v113546] at this
    simpa [hD, Pi.single_apply] using this) (P.totalDegree + 1) P (fun z => x0 (Subtype.ext (by rw [← hP, z, map_zero]; rfl)))
    (fun k c => Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.2 c))) (by
      show _ * _ ∈ A
      rw [hP, show x.1 = w * t from e.symm, ← mul_assoc, div_mul_cancel₀ _ w579066]
      exact mul_mem (cl mu) mt)
  have := mul_mem j (A.algebraMap_mem (c : ℚ)⁻¹)
  rwa [aeval_C, map_inv₀, map_intCast, eq_intCast, mul_inv_cancel_right₀ (Int.cast_ne_zero.2 c0)] at this

end w858682.w025898

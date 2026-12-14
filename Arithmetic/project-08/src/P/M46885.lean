module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

open w351061 Real Module MvPolynomial

namespace w912761

noncomputable def w418377 (p : ℕ) [NeZero p] : MvPolynomial (Option (ZMod p)) ℤ :=
  ∑ t : ZMod p, C 6 * X (some t) ^ 2 - C (p : ℤ) * X none

variable {p : ℕ} [NeZero p]

theorem w361928 (v : Option (ZMod p) → ℂ) :
    aeval v (w418377 p) = ∑ t : ZMod p, 6 * v (some t) ^ 2 - p * v none := by
  simp [w418377]

theorem w249297 (m : Option (ZMod p) →₀ ℕ) :
    (w418377 p).coeff m = (∑ t : ZMod p, if Finsupp.single (some t) 2 = m then 6 else 0) -
      if Finsupp.single none 1 = m then (p : ℤ) else 0 := by
  classical
  rw [w418377, coeff_sub, coeff_sum, coeff_C_mul, coeff_X]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

theorem w207645 : (w418377 p).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    norm_num

theorem w916924 :
    ∑ m ∈ (w418377 p).support, |((w418377 p).coeff m : ℝ)| = 7 * p := by
  classical
  set T : Finset (Option (ZMod p) →₀ ℕ) :=
    insert (Finsupp.single none 1) (Finset.univ.image fun t : ZMod p => Finsupp.single (some t) 2)
  have hsq : ∀ t s : ZMod p, Finsupp.single (some t) 2 = Finsupp.single (some s) 2 ↔ t = s := by
    intro t s
    constructor
    · intro h
      exact Option.some_injective _ (Finsupp.single_left_injective two_ne_zero h)
    · rintro rfl
      rfl
  have w713276 : ∀ t : ZMod p, Finsupp.single (some t) 2 ≠ Finsupp.single (none : Option (ZMod p)) 1 := by
    intro t h
    have := congrArg (fun f : Option (ZMod p) →₀ ℕ => f none) h
    simp at this
  have hsub : (w418377 p).support ⊆ T := by
    intro m hm
    by_contra hT
    apply (mem_support_iff.1 hm)
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hT
    rw [w249297, ite_eq_right (Ne.symm hT.1), Finset.sum_eq_zero fun t _ => ite_eq_right (hT.2 t)]
    simp
  rw [Finset.sum_subset hsub fun m _ hm => by rw [notMem_support_iff.1 hm]; simp]
  rw [Finset.sum_insert (by simpa using fun t => w713276 t),
    Finset.sum_image fun t _ s _ h => (hsq t s).1 h]
  have h1 : (w418377 p).coeff (Finsupp.single none 1) = -p := by
    rw [w249297, ite_eq_left rfl, Finset.sum_eq_zero fun t _ => ite_eq_right (w713276 t)]
    simp
  have h2 : ∀ s : ZMod p, (w418377 p).coeff (Finsupp.single (some s) 2) = 6 := by
    intro s
    rw [w249297, ite_eq_right (w713276 s).symm]
    simp [hsq]
  simp only [h1, h2]
  simp
  ring

end w912761

open w912761 in
theorem w467239 : w912761 := by
  intro hL p _ L _ j Λ ν h γ hp w418967 w779677 hγ w528902
  obtain ⟨-, -, hlv⟩ := hL p L j Λ (w859511 ν) _ hp w418967 w779677 rfl
  set v : Option (ZMod p) → ℂ := fun i =>
    i.elim (Λ.g₂ / 2) fun t => Λ.weierstrassP (w734033 Λ h (t • ν)) with w573381
  have w107972 : ∀ i, v i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      v i = Λ.weierstrassP (w734033 Λ h a) ∨ v i = Λ.derivWeierstrassP (w734033 Λ h a) := by
    rintro (_ | t)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, t • ν, Or.inl rfl⟩
  have heval : ((γ : v864631) : ℂ) = aeval v (w418377 p) := by
    rw [hγ, w361928, Finset.sum_sub_distrib]
    simp [w573381, Finset.card_univ, ZMod.card]
  have key := hlv _ (w418377 p) v γ w107972 heval w528902
  rw [w916924] at key
  refine le_trans ?_ key
  have w795580 : ((w418377 p).totalDegree : ℝ) ≤ 2 := by exact_mod_cast w207645
  have w774704 : 0 ≤ ht j := by
    unfold ht
    positivity
  have hl : 0 ≤ v563462 (finrank ℚ L) (ht j) p := by
    unfold v563462
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  nlinarith

end w387988.w875162.w287950

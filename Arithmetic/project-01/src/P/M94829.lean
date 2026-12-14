module
public import P.M37897
public import P.M55436
public import P.M92482

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w568392 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (w452761 τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [w452761, hj, hτ.apply 0 j]
  · simp [w452761, hi, hτ.apply 0 i]
  · simp only [w452761, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem w485696 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem w711506 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) :
    w137641 (w452761 τ) := by
  rw [← w991188 (w485696 hτ)]
  exact w707137 w245621 hτ

private theorem w888794 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) :
    w313589 τ ≠ 0 := by
  rw [w313589, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (w485696 hτ))

private theorem w638560 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    w452761 (w452761 τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [w452761]
  · simp [w452761, hj]
    field_simp
  · simp [w452761, hi]
    field_simp
  · simp [w452761, hi, hj]
    field_simp
    ring

private theorem w558853 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    w452761 (w452761 (w452761 (w452761 τ))) = τ := by
  rw [w638560 h, w638560 (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem w077194 {M : ℕ} (hM : M ≠ 0) : w794249 M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [w794249, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem w875875 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    w313589 τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [w313589, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem w503070 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * w313589 τ ^ 2 := by
  rw [w875875, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem w003779 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => w990612 τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [w990612, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [w990612, Pi.single_apply, hji, Ne.symm hi]

theorem w872834 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : w398124 (g + 1) M, ∀ τ, Γ.act τ = w452761 τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := w869505 (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (w452761 τ).IsSymm :=
    fun τ hτ => w568392 hτ
  refine ⟨{
    map := w717405 w452761 w313589
    contDiffOn := w518078
    mapsTo := fun x hx => by
      show w137641 (w144437 (w717405 w452761 w313589 x))
      rw [w705547 hsymm]
      exact w711506 hx
    surjOn := fun y hy => by
      have hy' : w137641 (w144437 y) := hy
      have hσ : w137641 (w452761 (w452761 (w452761 (w144437 y)))) :=
        w711506 (w711506 (w711506 hy'))
      obtain ⟨x, w689345, hxn⟩ := w959643 hσ
        (y none / w313589 (w452761 (w452761 (w452761 (w144437 y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [w520976, w689345, hxn, div_mul_cancel₀ _ (w888794 hσ)]
      | some p =>
        have hm : w144437 (w717405 w452761 w313589 x.1) = w144437 y := by
          rw [w705547 hsymm, w689345, w558853 (w485696 hy')]
        exact congrFun (w935305 hm) p
    act := w452761
    factor := w313589
    w987717 := fun x => w705547 hsymm _ x.1
    map_none := fun x => w520976 _ _ x.1
    w340695 := fun _ hτ => w888794 hτ
    perm := w059665 M
    w132652 := w059665 2
    exponent := e
    w118836 := 6 * M ^ 2 * (g + 2)
    w270132 := 6 * M ^ 2
    w261735 := fun _ _ h => w814283 h4 h
    w610866 := fun _ _ h => w014998 h2 h
    w334906 := fun τ hτ a => by
      rw [w667951, w667951, w639509, w639509]
      exact (he τ hτ a).1
    w944563 := fun τ hτ E => ?_
    w775861 := fun x => by
      rw [w913762, pow_mul, w077194 hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => w970752 {k} M (w452761 τ) 0 (w059665 M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => w990612 τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => w970752 {j} M τ 0 (E i)) =
      Matrix.of fun i j => (w794249 M ^ e (E i) * w313589 τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have w728137 : ∏ i, (w794249 M ^ e (E i) * w313589 τ) =
      w794249 M ^ (∑ i, e (E i)) * w313589 τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = w652013 M (w452761 τ) (w059665 M ∘ E) := rfl
  rw [w652013, hrows, det_mul_column, w728137, det_mul, det_transpose, ← hG,
    w003779, w503070, ← w077194 hM.ne']
  ring

end w439130.w611278

module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

private theorem w050981 (M k : ℕ) :
    w281611 M k = w281611 M 1 ^ k := by
  unfold w281611
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem w710435 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (w281611 M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold w281611
  convert h using 2
  push_cast
  ring

private theorem w223269 (M : ℕ) :
    w281611 M 1 ∈ w101956 M :=
  Subfield.subset_closure rfl

private theorem w632035 {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (w281611 M 1) ∈ w101956 M := by
  have hω := w710435 hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have w462571 : ψ (w281611 M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one w462571
  rw [← hi]
  exact Subfield.pow_mem _ (w223269 M) i

private theorem w253697 {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ w101956 M) : ψ x ∈ w101956 M := by
  have hle : w101956 M ≤ (w101956 M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact w632035 hM ψ
  exact hle hx

private theorem w772645 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : w935068 g M) :
    w566588 M k c = w281611 M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold w566588 w281611
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem w996330 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : w935068 g M) :
    w566588 M k c ∈ w101956 M := by
  rw [w772645 hM]
  exact Subfield.pow_mem _ (w223269 M) _

theorem w855702 : w987201 := fun _ _ hM =>
  ⟨fun ψ _ hx => w253697 hM ψ hx, fun k c => w996330 hM k c⟩

end w439130.w611278

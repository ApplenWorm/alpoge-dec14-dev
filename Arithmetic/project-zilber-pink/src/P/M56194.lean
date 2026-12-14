import Mathlib

set_option autoImplicit false
set_option linter.all false
namespace w399838.M
open Matrix
theorem v034729 {n r : ℕ} {ι : Type} (E : Matrix ι (Fin n) ℤ) (f : Fin r → ι) (k : Fin r → Fin n) (e : ∀ z, E.submatrix f id *ᵥ z = 0 → z = 0) (i) :
    ((E.submatrix f k).det.natAbs : ℤ) • (Pi.single i 1 : Fin n → ℤ) ∈ Submodule.span ℤ (Set.range E.row) := by
  obtain ⟨ε, q⟩ := Int.dvd_natAbs.2 (dvd_refl (E.submatrix f k).det)
  generalize (E.submatrix f k).det.natAbs = d at q
  obtain ⟨B, q⟩ : ∃ B : Matrix (Fin n) (Fin r) ℤ, E.submatrix f id * B = (d : ℤ) • 1 :=
    ⟨ε • ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id k * (E.submatrix f k).adjugate), by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one, mul_adjugate, smul_smul, q, mul_comm]⟩
  rw [show (d : ℤ) • (Pi.single i 1 : Fin n → ℤ) = ∑ l, B i l • E.row (f l) from funext fun j => by
    have := congrFun (sub_eq_zero.1 (e ((d : ℤ) • Pi.single j 1 - (B * E.submatrix f id) *ᵥ Pi.single j 1) (by
      rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, q, Matrix.smul_mul, Matrix.one_mul, mulVec_smul, smul_mulVec, sub_self]))) i
    rw [mulVec_single_one] at this
    simpa [mul_apply, Pi.single_apply, eq_comm] using this]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
theorem w006465 {n : ℕ} (V : ℕ → Submodule ℚ (Fin n → ℚ)) (m : Monotone V) : ∃ k ≤ n, V (k + 1) ≤ V k := by
  by_contra! h
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℚ (V k) := fun k => Nat.rec (fun _ => Nat.zero_le _) (fun k i l => Nat.succ_le_of_lt
    ((i (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (m k.le_succ) (h k (by omega)))))) k
  simpa using (this _ le_rfl).trans (V _).finrank_le
theorem w949409 {n b : ℕ} (l : n ≤ b) (f : Fin n → ℤ) {x : ℤ} (o : 0 ≤ x) (h : ∀ a, |f a| ≤ x) : |∑ a, f a| ≤ b * x :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ x fun a _ => h a).trans ((nsmul_eq_mul _ x).trans_le
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 ((Finset.card_fin n).trans_le l)) o)))
theorem w311264 {n b : ℕ} (l : n ≤ b) {c : Fin n → Matrix (Fin n) (Fin n) ℤ} (h : ∀ i j k, |c i j k| ≤ b) {x y : Fin n → ℤ} (p : ∀ i, |x i| ≤ b)
    (q : ∀ i, |y i| ≤ b) (i) : |((∑ k, x k • c k) *ᵥ y) i| ≤ (b ^ 5 : ℕ) := by
  refine (w949409 l _ (x := b * (b * b) * b) (by positivity) fun j => (abs_mul _ _).trans_le (mul_le_mul ?_ (q j) (abs_nonneg _)
    (by positivity))).trans_eq (by push_cast; ring)
  rw [Matrix.sum_apply]
  exact w949409 l _ (by positivity) fun k => (abs_mul _ _).trans_le (mul_le_mul (p k) (h k i j) (abs_nonneg _) (by positivity))
theorem w803039 {n : ℕ} (e : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℚ) :
    (∀ l ∈ Set.range fun i j => (e i j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ e *ᵥ (fun i => (x i : ℝ)) = 0 := by
  rw [Set.forall_mem_range, funext_iff]
  exact forall_congr' fun i => by rw [Pi.zero_apply, ← Complex.ofReal_eq_zero]; simp [mulVec, dotProduct]
theorem w667246 {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) (x : Fin m → ℤ) :
    (fun i => ((φ *ᵥ x) i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => ((φ *ᵥ Pi.single j 1) i : ℚ)) := by
  rw [show (fun i => ((φ *ᵥ x) i : ℚ)) = ∑ j, (x j : ℚ) • fun i => ((φ *ᵥ Pi.single j 1) i : ℚ) from funext fun i => by
    simp only [mulVec_single_one]; simp [mulVec, dotProduct, mul_comm]]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
theorem w065835 {n d : ℕ} (z : 0 < d) {s : Set (Fin n → ℤ)} {y : Fin n → ℤ} (h : ∀ a ∈ s, a ⬝ᵥ y = 0) {j}
    (t : (fun i => ((((d : ℤ) • (Pi.single j 1 : Fin n → ℤ)) i : ℤ) : ℚ)) ∈ Submodule.span ℚ ((fun a i => (a i : ℚ)) '' s)) : y j = 0 := by
  have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℚ ℚ fun i => (y i : ℚ)))).2 (by
    rintro _ ⟨a, p, rfl⟩
    simpa [dotProduct, mul_comm] using congrArg (Int.cast : ℤ → ℚ) (h a p)) t
  simpa [dotProduct, Pi.single_apply, z.ne'] using this

end w399838.M

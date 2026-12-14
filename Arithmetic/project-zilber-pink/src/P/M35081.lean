import P.M33622

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w678882
open MvPowerSeries
variable {B : Type} [CommRing B] {z π : B}

theorem w057660 (n : ℕ) (x y : B) : x ≡ y [SMOD (Ideal.span {z} ^ n • ⊤ : Submodule B B)] ↔ z ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
theorem v750018 (h : IsAdicComplete (Ideal.span {z}) B) {x : B} (d : ∀ n, z ^ n ∣ x) : x = 0 :=
  h.toIsHausdorff.haus x fun n => (w057660 n x 0).2 (by simpa using d n)
theorem w598952 (h : IsAdicComplete (Ideal.span {z}) B) {α : Type} (δ : α → B) (s : ∀ a, ∃ c a', δ a = z * c * δ a') (a : α) : δ a = 0 :=
  v750018 h fun n => by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      obtain ⟨c, a', e⟩ := s a
      rw [e, pow_succ', mul_assoc]
      exact mul_dvd_mul_left z ((ih a').mul_left c)
theorem w329248 (h : IsAdicComplete (Ideal.span {z}) B) {u x : B} (i : IsUnit u) (d : z ∣ x - u) : IsUnit x := by
  obtain ⟨u, rfl⟩ := i
  refine (Units.isUnit_units_mul u⁻¹ x).1 (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (Ideal.span {z})
    (Ideal.mem_span_singleton.2 ?_)))
  rw [← u.inv_mul, ← mul_sub]
  exact d.mul_left _
theorem swap (h : IsAdicComplete (Ideal.span {π}) B) {N M : ℕ} (a : π ∣ z ^ (N + 1)) (b : z ∣ π ^ (M + 1)) :
    IsAdicComplete (Ideal.span {z}) B where
  haus' x d := v750018 h fun n => (pow_dvd_pow_of_dvd a n).trans (by simpa [pow_mul] using (w057660 _ x 0).1 (d ((N + 1) * n)))
  prec' f c := by
    obtain ⟨L, l⟩ := h.toIsPrecomplete.prec (f := fun n => f ((N + 1) * n)) fun {m n} e => (w057660 _ _ _).2
      ((pow_dvd_pow_of_dvd a m).trans (by rw [← pow_mul]; exact (w057660 _ _ _).1 (c (Nat.mul_le_mul_left _ e))))
    refine ⟨L, fun n => (c (n := (N + 1) * ((M + 1) * n)) ((Nat.le_mul_of_pos_left n M.succ_pos).trans
      (Nat.le_mul_of_pos_left _ N.succ_pos))).trans ((w057660 _ _ _).2 ((pow_dvd_pow_of_dvd b n).trans ?_))⟩
    rw [← pow_mul]
    exact (w057660 _ _ _).1 (l _)
theorem w686778 (F : w413510 1 B) : ∃ F', F = C (constantCoeff F) + X 0 * F' := by
  obtain ⟨F', e⟩ := (X_dvd_iff (s := 0) (φ := F - C (constantCoeff F))).2 fun m h => by
    obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
    simp
  exact ⟨F', sub_eq_iff_eq_add'.1 e⟩
theorem shift (c : B) (F : w413510 1 B) (j : ℕ) : coeff (Finsupp.single 0 (j + 1)) (C c + X 0 * F) = coeff (Finsupp.single 0 j) F := by
  classical
  rw [map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 j.succ_ne_zero), zero_add, add_comm, Finsupp.single_add]
  exact (coeff_add_monomial_mul _ _ _ 1).trans (one_mul _)
theorem v752736 (h : ∀ c, ¬ π ∣ c → IsUnit c) (j : ℕ) (s : w413510 1 B) (n : ¬ π ∣ coeff (Finsupp.single 0 j) s) :
    ∃ i ≤ j, ∃ v s', IsUnit v ∧ s = X 0 ^ i * v + C π * s' := by
  induction j generalizing s with
  | zero => exact ⟨0, le_rfl, s, 0, isUnit_iff_constantCoeff.2 (h _ (by simpa using n)), by simp⟩
  | succ j ih =>
    by_cases d : π ∣ constantCoeff s
    · obtain ⟨c, d⟩ := d
      obtain ⟨F, e⟩ := w686778 s
      obtain ⟨i, l, v, s', u, q⟩ := ih F (by rwa [e, shift] at n)
      exact ⟨i + 1, Nat.succ_le_succ l, v, C c + X 0 * s', u, by rw [e, d, q, map_mul]; ring⟩
    · exact ⟨0, Nat.zero_le _, s, 0, isUnit_iff_constantCoeff.2 (h _ d), by simp⟩
theorem w315291 {σ : Type} {s : MvPowerSeries σ B} (h : ∀ m, π ∣ coeff m s) : C π ∣ s := by
  choose c e using h
  exact ⟨c, MvPowerSeries.ext fun m => (e m).trans (coeff_C_mul m c π).symm⟩
theorem w008650 (h : ∀ c, ¬ π ∣ c → IsUnit c) {s : w413510 1 B} (n : ¬ C π ∣ s) : ∃ i v s', IsUnit v ∧ s = X 0 ^ i * v + C π * s' := by
  obtain ⟨m, e⟩ := not_forall.1 (mt w315291 n)
  obtain ⟨i, -, q⟩ := v752736 h (m 0) s (by rwa [show Finsupp.single 0 (m 0) = m from (Finsupp.unique_single m).symm])
  exact ⟨i, q⟩

end w581521.w380013.w678882

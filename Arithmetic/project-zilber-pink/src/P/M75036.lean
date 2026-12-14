import P.M02475

set_option autoImplicit false
noncomputable section
namespace w399838.w682172
open w581521 w581521.w209888 Matrix

theorem w717619 (p : Polynomial ℕ) (x : ℕ) : p.eval x < (x + 2) ^ p.eval 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, pow_add]
    exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (p.eval x * q.eval x)]) (Nat.mul_le_mul hp hq)
  | monomial k a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, mul_comm a (2 ^ k), pow_mul]
    refine lt_of_lt_of_le (Nat.lt_one_add_iff.2 le_rfl) ((one_add_mul_le_pow_of_sq_nonneg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) a).trans
      (Nat.pow_le_pow_left (Nat.one_add_le_iff.2 ((Nat.pow_le_pow_left (Nat.le_add_right x 2) k).trans_lt
        (Nat.pow_lt_pow_right (by omega) Nat.lt_two_pow_self))) a))

open MvPolynomial in
theorem w501091 {ι σ R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {A : Matrix ι ι (MvPolynomial σ R)} {d : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ d) : A.det.totalDegree ≤ Fintype.card ι * d := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : R →+* MvPolynomial σ R), totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ d fun i _ => h _ i)
open MvPolynomial in
theorem w623512 {σ τ R : Type} [CommRing R] {g : σ → MvPolynomial τ R} (h : ∀ i, (g i).totalDegree ≤ 1) (Q : MvPolynomial σ ℤ) :
    (aeval g Q).totalDegree ≤ Q.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun s m => (totalDegree_mul _ _).trans ?_
  rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (mul_le_of_le_one_right' (h i))).trans (le_totalDegree m))

section
open Polynomial hiding funext
theorem v616128 {K : Type} [Field K] {p : K[X]} (p0 : p ≠ 0) (m : ℕ) :
    (∃ c : Fin (m + 1) → K, c ≠ 0 ∧ p ∣ ∑ i, c i • (X ^ (i : ℕ) * derivative p)) ↔ ∃ c : Fin (m + 1) ⊕ Fin (m + 1) → K, c ≠ 0 ∧
      ∑ i, c i • (fun k => (i.elim (fun i : Fin (m + 1) => X ^ (i : ℕ) * derivative p) fun i : Fin (m + 1) => X ^ (i : ℕ) * p).coeff k) = 0 := by
  have e : ∀ c : Fin (m + 1) ⊕ Fin (m + 1) → K, ∑ i, c i • (fun k => (i.elim (fun i : Fin (m + 1) => X ^ (i : ℕ) * derivative p)
      fun i : Fin (m + 1) => X ^ (i : ℕ) * p).coeff k) = 0 ↔
        ∑ i, c (.inl i) • (X ^ (i : ℕ) * derivative p) + (∑ i, C (c (.inr i)) * X ^ (i : ℕ)) * p = 0 := fun c => by
    simp only [Polynomial.ext_iff, funext_iff, Fintype.sum_sum_type, Finset.sum_mul, mul_assoc, ← smul_eq_C_mul, smul_mul_assoc, coeff_add,
      finsetSum_coeff, coeff_smul, coeff_zero, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr]
  simp only [e]
  refine ⟨fun ⟨c, c0, w, h⟩ => ⟨Sum.elim c fun i => (-w).coeff i, fun z => c0 (funext fun i => congrFun z (.inl i)), ?_⟩,
    fun ⟨c, c0, h⟩ => ⟨c ∘ .inl, fun z => c0 ?_, (dvd_mul_left p _).neg_right.trans (eq_neg_of_add_eq_zero_left h).symm.dvd⟩⟩
  · have d : (-w).natDegree < m + 1 := by
      rcases eq_or_ne w 0 with rfl | w579066
      · simp
      have : (p * w).natDegree ≤ m + p.natDegree := h ▸ natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans
        (natDegree_mul_le.trans (add_le_add ((natDegree_X_pow_le _).trans i.is_le) ((natDegree_derivative_le p).trans (Nat.sub_le _ _))))
      rw [natDegree_mul p0 w579066] at this
      rw [natDegree_neg]; omega
    have := as_sum_range_C_mul_X_pow' _ d
    rw [Finset.sum_range] at this
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← this, h]; ring
  have z' : ∀ i, c (.inl i) = 0 := congrFun z
  simp only [z', zero_smul, Finset.sum_const_zero, zero_add, mul_eq_zero, p0, or_false] at h
  exact funext fun i => i.casesOn z' fun i => by simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · i) h

theorem w529421 (n m : ℕ) : ∃ 𝒬 : Set (MvPolynomial (Fin n × Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ 2 * (m + 1) * n) ∧
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : Matrix (Fin n) (Fin n) K),
      (spectrum K g).ncard ≤ m ↔ ∀ Q ∈ 𝒬, MvPolynomial.aeval (fun i => g i.1 i.2) Q = 0 := by
  have d : ∀ k, ((charpoly.univ ℤ (Fin n)).coeff k).totalDegree ≤ n := fun k => by
    rcases le_or_gt k n with l | l
    · exact (charpoly.univ_coeff_isHomogeneous ℤ _ k (n - k) (by simp [l])).totalDegree_le.trans (Nat.sub_le _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using l)]; exact Nat.zero_le _
  have c := fun (K : Type) [Field K] (g : Matrix (Fin n) (Fin n) K) => charpoly.univ_map_eval₂Hom (Fin n) (algebraMap ℤ K) fun i => g i.1 i.2
  generalize charpoly.univ ℤ (Fin n) = χ at d c
  refine ⟨Set.range fun f : Fin (m + 1) ⊕ Fin (m + 1) → ℕ => (of fun j (i : Fin (m + 1) ⊕ Fin (m + 1)) =>
    (i.elim (fun i : Fin (m + 1) => X ^ (i : ℕ) * derivative χ) fun i : Fin (m + 1) => X ^ (i : ℕ) * χ).coeff (f j)).det, Set.forall_mem_range.2 fun f =>
      (w501091 (d := n) ?_).trans_eq (by simp [two_mul]), fun K _ _ _ g => ?_⟩
  · rintro j (i | i) <;> simp only [of_apply, Sum.elim_inl, Sum.elim_inr, coeff_X_pow_mul'] <;> split_ifs
    · rw [coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul]; exact (MvPolynomial.totalDegree_smul_le _ _).trans (d _)
    exacts [Nat.zero_le _, d _, Nat.zero_le _]
  rw [Set.forall_mem_range, show spectrum K g = {t | g.charpoly.IsRoot t} from Set.ext fun _ => mem_spectrum_iff_isRoot_charpoly,
    w119390.w867348 g.charpoly_monic.ne_zero, v616128 g.charpoly_monic.ne_zero, ← w119390.w368697]
  refine forall_congr' fun f => Eq.congr_left ?_
  rw [MvPolynomial.aeval_eq_eval₂Hom, RingHom.map_det]
  refine congrArg det (Matrix.ext fun j i => ?_)
  rw [RingHom.mapMatrix_apply, map_apply, of_apply, of_apply, ← coeff_map, show g.charpoly = _ from (c K g).symm]
  rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, Polynomial.map_mul, Polynomial.map_pow, map_X, derivative_map]
theorem w277590 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : w214344 g ≤ n := by
  classical
  rw [w214344, show spectrum ℂ g = g.charpoly.roots.toFinset from Set.ext fun _ => mem_spectrum_iff_isRoot_charpoly.trans
    (Multiset.mem_toFinset.trans (mem_roots g.charpoly_monic.ne_zero)).symm, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (by simp))
end

open MvPolynomial in
theorem w367289 {n : ℕ} (ε g : Matrix (Fin n) (Fin n) ℂ) : ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ 2 * n ^ 2 ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : Matrix (Fin n) (Fin n) ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → w214344 (ε * g + (1 - ε)) ≤ w214344 (ε * g' + (1 - ε)) := by
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : Matrix (Fin n) (Fin n) ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  obtain o | ⟨m, o⟩ := (w214344 (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨𝒬, s, q⟩ := w529421 n m
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ 𝒬, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q ℂ _).2 c) (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  refine ⟨f Q, (w623512 (fun a => (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans
    (by rw [totalDegree_C, totalDegree_X])) (by rw [totalDegree_C]; exact Nat.zero_le _))) Q).trans ((s Q a).trans ?_), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q ℂ _).1 d Q a)))⟩
  rw [sq, ← mul_assoc]
  exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (o.ge.trans (w277590 _)))

end w399838.w682172

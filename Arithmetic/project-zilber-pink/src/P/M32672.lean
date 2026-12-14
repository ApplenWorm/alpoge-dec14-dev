import P.M88494
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w023594
open Matrix Finset Polynomial

variable {n n' n'' : Type} {T T' : ℕ}
def R (M : Matrix n n' ℚ) : Matrix n n' ℝ := M.map Rat.cast
def w806956 (N : ℕ) (A : Matrix n n' ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
section
variable {A B : Matrix n n' ℚ}
theorem w069859 (h : R A = R B) : A = B := Matrix.map_injective Rat.cast_injective h
@[simp] theorem w665101 : R (A + B) = R A + R B := Matrix.ext fun _ _ => Rat.cast_add _ _
@[simp] theorem w687684 : R (A - B) = R A - R B := Matrix.ext fun _ _ => Rat.cast_sub _ _
@[simp] theorem w063463 : R (-A) = -R A := Matrix.ext fun _ _ => Rat.cast_neg _
@[simp] theorem w779143 : R (0 : Matrix n n' ℚ) = 0 := Matrix.ext fun _ _ => Rat.cast_zero
@[simp] theorem w667923 : R Aᵀ = (R A)ᵀ := rfl
@[simp] theorem w736930 (s : ℚ) : R (s • A) = (s : ℝ) • R A := Matrix.ext fun _ _ => Rat.cast_mul _ _
@[simp] theorem v808235 [Fintype n'] {B : Matrix n' n'' ℚ} : R (A * B) = R A * R B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w204939 : w806956 T A ↔ ∃ q : ℕ, 0 < q ∧ q ≤ T ∧ ∀ i j, q * A i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, e⟩ => ⟨(A i j).num * k, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, e⟩ => ?_⟩
    rw [show A i j = Rat.divInt z q by rw [Rat.divInt_eq_div, e]; field_simp; rfl]
    exact Int.natCast_dvd_natCast.1 (Rat.den_dvd z q)
theorem w863434 : w806956 1 A ↔ ∀ i j, A i j ∈ (⊥ : Subring ℚ) :=
  w204939.trans ⟨fun ⟨q, a, b, h⟩ => by simpa [le_antisymm b a] using h, fun h => ⟨1, one_pos, le_rfl, by simpa using h⟩⟩
theorem w806956.int (h : w806956 1 A) : ∃ Z : Matrix n n' ℤ, Z.map (algebraMap ℤ ℚ) = A := by
  choose z hz using fun i j => Subring.mem_bot.1 (w863434.1 h i j)
  exact ⟨of z, Matrix.ext hz⟩
theorem w394197 (Z : Matrix n n' ℤ) : w806956 1 (Z.map (algebraMap ℤ ℚ)) := w863434.2 fun _ _ => intCast_mem _ _
theorem w806956.mono (h : w806956 T A) (l : T ≤ T') : w806956 T' A := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem w806956.w504903 (h : w806956 T A) : w806956 T Aᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem w806956.v480196 (h : w806956 T A) : w806956 T (-A) := h
theorem w806956.w443571 (h : w806956 T A) : ∃ q : ℕ, 0 < q ∧ q ≤ T ∧ w806956 1 ((q : ℚ) • A) := (w204939.1 h).imp fun _ k => ⟨k.1, k.2.1, w863434.2 k.2.2⟩
theorem w806956.add (h : w806956 T A) (k : w806956 T' B) : w806956 (T * T') (A + B) := by
  obtain ⟨q, a, b, h⟩ := h
  obtain ⟨q', a', b', k⟩ := k
  exact ⟨q * q', mul_pos a a', Nat.mul_le_mul b b', fun i j => (Rat.add_den_dvd _ _).trans (mul_dvd_mul (h i j) (k i j))⟩
theorem w806956.mul [Fintype n'] {B : Matrix n' n'' ℚ} (h : w806956 T A) (k : w806956 T' B) : w806956 (T * T') (A * B) := by
  obtain ⟨q, a, b, h⟩ := w204939.1 h
  obtain ⟨q', a', b', k⟩ := w204939.1 k
  refine w204939.2 ⟨q * q', mul_pos a a', Nat.mul_le_mul b b', fun i j => ?_⟩
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (q : ℚ) _ _ _ ▸ mul_mem (h i l) (k l j)
theorem w973423 {r : ℤ} (w575353 : r ≠ 0) (l : |r| ≤ T) (h : w806956 1 ((r : ℚ) • A)) : w806956 T A :=
  w204939.2 ⟨r.natAbs, Int.natAbs_pos.2 w575353, by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l, fun i j => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (r : ℚ) with e | e <;> rw [e]
    exacts [w863434.1 h i j, by rw [neg_mul]; exact neg_mem (w863434.1 h i j)]⟩
end
variable [Fintype n] [DecidableEq n] {a π ψ H : Matrix n n ℚ} {Q j : Matrix n n ℝ}
omit [Fintype n] in
@[simp] theorem w218859 : R (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
@[simp] theorem w791815 (k : ℕ) : R (a ^ k) = R a ^ k := map_pow (Rat.castHom ℝ).mapMatrix a k
omit [DecidableEq n] in
theorem w036623 : (R a).trace = a.trace := by simp [R, trace]
theorem w685235 (p : ℚ[X]) : R (aeval a p) = aeval (R a) (p.map (algebraMap ℚ ℝ)) :=
  (aeval_algHom_apply (Algebra.ofId ℚ ℝ).mapMatrix a p).symm.trans (aeval_map_algebraMap ℝ _ p).symm
omit [DecidableEq n] in
theorem w325014.R {M M' : Matrix n n ℚ} (h : w325014 ψ M M') : w325014 (R ψ) (R M) (R M') := by simpa [w325014] using congrArg w023594.R h
omit [Fintype n] in
theorem w918407 : w806956 1 (1 : Matrix n n ℚ) := w863434.2 fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem w806956.pow (h : w806956 1 a) (k : ℕ) : w806956 1 (a ^ k) := by
  induction k with
  | zero => exact w918407
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem w806956.v308409 {Γ Γ' : Matrix n n ℚ} (h : w806956 T Γ) (e : Γ * Γ' = 1) (b : ∀ i j, |Γ i j| ≤ T) (f : (Fintype.card n).factorial ≤ T) :
    w806956 (T ^ (2 * Fintype.card n + 2)) Γ' ∧ ∀ i j, |Γ' i j| ≤ (T ^ (2 * Fintype.card n + 2) : ℕ) := by
  obtain ⟨q, q0, w147868, h⟩ := h.w443571
  obtain ⟨Z, w512847⟩ := h.int
  have T1 : (1 : ℤ) ≤ T := by exact_mod_cast q0.trans_le w147868
  have z : ∀ i j, |Z i j| ≤ T ^ 2 := fun i j => by
    have : |(Z i j : ℚ)| ≤ T * T := by
      rw [show (Z i j : ℚ) = q * Γ i j from congrFun₂ w512847 i j, abs_mul, Nat.abs_cast]; gcongr; exact b i j
    rw [sq]; exact_mod_cast this
  have dl : ∀ W : Matrix n n ℤ, (∀ i j, |W i j| ≤ T ^ 2) → |W.det| ≤ T ^ (2 * Fintype.card n + 1) := fun W w =>
    (det_le (abv := AbsoluteValue.abs) w).trans (by rw [nsmul_eq_mul, pow_succ' _ (2 * _), pow_mul]; gcongr)
  have k : (Z.det : ℚ) • Γ' = (q : ℚ) • Z.adjugate.map (algebraMap ℤ ℚ) := by
    have := congrArg (fun W => W.map (algebraMap ℤ ℚ) * Γ') Z.adjugate_mul
    simp only [Matrix.map_mul, w512847, mul_smul_comm, smul_mul_assoc, mul_assoc, e, mul_one] at this
    rw [this, show (Z.det • (1 : Matrix n n ℤ)).map (algebraMap ℤ ℚ) = (Z.det : ℚ) • 1 from Matrix.ext fun i j => by
      rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]; split_ifs <;> simp, smul_mul_assoc, one_mul]
  have d0 : Z.det ≠ 0 := fun d => (isUnit_det_of_right_inverse e).ne_zero (by
    have := (algebraMap ℤ ℚ).map_det Z
    rw [d, map_zero, RingHom.mapMatrix_apply, w512847, det_smul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by positivity))
  refine ⟨w973423 d0 ((dl Z z).trans (by push_cast; exact pow_le_pow_right₀ T1 (by omega))) (k ▸ w863434.2 fun i j =>
    mul_mem (natCast_mem _ q) (intCast_mem _ _)), fun i j => ?_⟩
  have a1 : |(Z.adjugate i j : ℚ)| ≤ T ^ (2 * Fintype.card n + 1) := by
    rw [adjugate_apply]
    exact_mod_cast dl _ fun r s => by
      rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [one_le_pow₀ T1, by positivity, z r s]
  have a2 : (1 : ℚ) ≤ |(Z.det : ℚ)| := by exact_mod_cast Int.one_le_abs d0
  refine (le_mul_of_one_le_left (abs_nonneg _) a2).trans ?_
  rw [← abs_mul, show (Z.det : ℚ) * Γ' i j = q * Z.adjugate i j from congrFun₂ k i j, abs_mul, Nat.abs_cast, Nat.cast_pow, pow_succ' _ (_ + 1)]
  gcongr
theorem v857391 (h : π * π = π) : π.trace = π.rank :=
  (trace_toLin'_eq π).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul π π).symm.trans (congrArg _ h))).trace

theorem w439201 (h : π.rank = 0) : π = 0 := w430569 fun x => (Submodule.finrank_eq_zero.1 h).le ⟨x, rfl⟩

abbrev v201174 (a : Matrix n n ℚ) : ℕ := (minpoly ℚ a).natDegree
def w463370 (a : Matrix n n ℚ) (v : n → ℚ) : Matrix n (Fin (v201174 a)) ℚ := of fun i k => (a ^ k.1 *ᵥ v) i
theorem w376841 (v : n → ℚ) {p : ℚ[X]} (h : p.natDegree < v201174 a) : w463370 a v *ᵥ (fun k => p.coeff k) = aeval a p *ᵥ v := by
  rw [aeval_eq_sum_range' h, sum_range, sum_mulVec]
  ext i
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  exact sum_congr (s₁ := univ) rfl fun (k : Fin (v201174 a)) _ => mul_comm ((a ^ k.1 *ᵥ v) i) (p.coeff k)
variable (ir : Irreducible (minpoly ℚ a))
include ir
theorem comp (h : w806956 1 a) : ∃ C : Matrix (Fin (v201174 a)) (Fin (v201174 a)) ℚ, w806956 1 C ∧ ∀ v, a * w463370 a v = w463370 a v * C := by
  obtain ⟨Z, rfl⟩ := h.int
  have m := minpoly.monic (Matrix.isIntegral (Z.map (algebraMap ℤ ℚ)))
  obtain ⟨g, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ Z.charpoly_monic ((minpoly_dvd_charpoly _).trans (charpoly_map Z _).dvd)
  rw [m.leadingCoeff, map_one, mul_one] at e
  refine ⟨of fun k l => (X ^ (l.1 + 1) %ₘ minpoly ℚ (Z.map (algebraMap ℤ ℚ))).coeff k, w863434.2 fun k l => ?_, fun v => Matrix.ext fun i l => ?_⟩
  · have := map_modByMonic (p := X ^ (l.1 + 1)) (algebraMap ℤ ℚ) (monic_of_injective Int.cast_injective (e ▸ m))
    rw [e, Polynomial.map_pow, map_X] at this
    rw [of_apply, ← this, coeff_map]
    exact intCast_mem _ _
  · refine .trans ?_ (congrFun (w376841 v (natDegree_modByMonic_lt _ m ir.ne_one)) i).symm
    rw [minpoly.aeval_modByMonic_minpoly, map_pow, aeval_X, pow_succ', ← mulVec_mulVec]; rfl
theorem w263977 (i : π * π = π) (c : a * π = π * a) {v : n → ℚ} (v0 : v ≠ 0) (e : π *ᵥ v = v) :
    ∃ Y : Matrix (Fin (v201174 a)) n ℚ, Y * w463370 a v = 1 ∧ v201174 a ≤ π.rank ∧ (π.rank ≤ v201174 a → w463370 a v * Y = π) := by
  obtain ⟨g, hg⟩ := (toLin' (w463370 a v)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x z => by_contra fun x0 => by
    have l := ofFn_natDegree_lt ir.natDegree_pos x
    obtain ⟨r, s, b⟩ := ir.coprime_iff_not_dvd.2 (not_dvd_of_natDegree_lt (mt (fun k => injective_ofFn _ (k.trans (map_zero _).symm)) x0) l)
    have k := w376841 v l
    rw [show (fun k : Fin _ => _) = x from funext fun k => ofFn_coeff_eq_val_of_lt x k.2, show _ *ᵥ x = 0 from z] at k
    refine v0 ?_
    rw [← one_mulVec v, ← map_one (aeval (R := ℚ) a), ← b, map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, ← mulVec_mulVec, ← k,
      mulVec_zero])
  have y : LinearMap.toMatrix' g * w463370 a v = 1 := by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hg
  have k : π * w463370 a v = w463370 a v := Matrix.ext fun i l => congrFun (show π *ᵥ a ^ l.1 *ᵥ v = a ^ l.1 *ᵥ v by
    rw [mulVec_mulVec, ← (Commute.pow_left c l).eq, ← mulVec_mulVec, e]) i
  generalize w463370 a v = K, LinearMap.toMatrix' g = Y at *
  have t := v857391 (π := π - K * (Y * π)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc π K, ← Matrix.mul_assoc Y K, i, k, y, Matrix.one_mul]; simp)
  rw [trace_sub, trace_mul_comm, Matrix.mul_assoc, k, y, trace_one, Fintype.card_fin, v857391 i, sub_eq_iff_eq_add] at t
  norm_cast at t
  exact ⟨Y * π, by rw [Matrix.mul_assoc, k, y], by omega, fun l => (sub_eq_zero.1 (w439201 (by omega))).symm⟩
omit ir
theorem w962033 (h : w544874 Q) (s : w325014 Q (R H) (R H)) (d : w806956 1 H) (T1 : 1 ≤ T) (t : (R H * R H).trace ≤ T ^ 2) :
    ∃ p : ℚ[X], H * (1 - aeval H p * H) = 0 ∧ w806956 ((T * 2) ^ Fintype.card n) (1 - aeval H p * H) := by
  obtain ⟨Z, rfl⟩ := d.int
  obtain ⟨r, e, w575353⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ Z.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at e w575353
  rw [X_dvd_iff] at w575353
  have b := h.w127399 s (Nat.one_le_cast.2 T1) t (0 + rootMultiplicity 0 Z.charpoly)
  generalize rootMultiplicity 0 Z.charpoly = k at e b
  rw [show R (Z.map (algebraMap ℤ ℚ)) = Z.map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _, charpoly_map, coeff_map, e, coeff_X_pow_mul] at b
  have z := congrArg (fun W => R (W.map (algebraMap ℤ ℚ))) Z.aeval_self_charpoly
  simp only [e, map_mul, map_pow, aeval_X, Matrix.map_mul, Matrix.map_pow, v808235, w791815, Matrix.map_zero _ (map_zero _), w779143] at z
  have q0 : (r.coeff 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 w575353
  have f : (r.coeff 0 : ℚ) • (1 - aeval (Z.map (algebraMap ℤ ℚ)) (-(r.coeff 0 : ℚ)⁻¹ • r.divX.map (algebraMap ℤ ℚ)) * Z.map (algebraMap ℤ ℚ)) =
      (aeval Z r).map (algebraMap ℤ ℚ) := by
    refine .trans ?_ (aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix Z r)
    conv_rhs => rw [← r.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul ℚ]
    rw [map_smul, aeval_map_algebraMap, smul_sub, smul_mul_assoc, smul_smul, mul_neg, mul_inv_cancel₀ q0, neg_one_smul, sub_neg_eq_add, add_comm]
    rfl
  refine ⟨_, smul_right_injective _ q0 ?_, w973423 w575353 (by exact_mod_cast (show |((r.coeff 0 : ℤ) : ℝ)| ≤ _ from b)) (f ▸ w394197 _)⟩
  show _ • _ = _ • _
  rw [← mul_smul_comm, f, smul_zero]
  exact w069859 (by simpa using h.v407508 s k z)
end w581521.w569026.w023594

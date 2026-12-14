import P.M05871
import P.M50376
import P.M95799

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)

section
open Polynomial
theorem w541076 {P : ℂ[X]} {c : ℝ} (h : ∀ z, ‖z‖ = 1 → ‖P.eval z‖ ≤ c) (m : ℕ) : ‖P.coeff m‖ ≤ c := by
  obtain ⟨N, n1, w570428⟩ : ∃ N, P.natDegree < N ∧ m < N := ⟨P.natDegree + m + 1, by omega, by omega⟩
  have w := Complex.isPrimitiveRoot_exp N (by omega)
  generalize Complex.exp _ = ω at w
  have w247127 := w.norm'_eq_one (by omega)
  have e : ∑ k : Fin N, P.eval (ω ^ (k : ℕ)) * (ω ^ m)⁻¹ ^ (k : ℕ) = P.coeff m * N := by
    simp only [eval_eq_sum_range' n1, Finset.sum_mul, mul_assoc, pow_right_comm ω (_ : Fin N), ← mul_pow]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i u => by rw [← Finset.mul_sum, w810138.w250134.w172155.w775305 w (Finset.mem_range.1 u) w570428]]
    simp [w570428]
  have := (congrArg norm e).ge.trans ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ c fun k _ => by
    simpa [w247127] using h (ω ^ (k : ℕ)) (by simp [w247127])))
  rw [norm_mul, Complex.norm_natCast, Finset.card_fin, nsmul_eq_mul'] at this
  exact le_of_mul_le_mul_right this (Nat.cast_pos.2 (by omega))
variable {T : ℂ[X]} (h0 : T.coeff 0 ≠ 0) {f : ℂ} {Q : ℕ}
include h0
theorem w535050 (h : T.eval f = 0) : f ≠ 0 := fun e => h0 ((coeff_zero_eq_eval_zero T).trans (e ▸ h))
theorem v952861 (hQ : T.natDegree ≤ Q) (h : T.eval f = 0) (s : ℂ) :
    (s / f) ^ Q + ∑ i : Fin Q, T.coeff (Q - i) * s ^ (Q - i) / T.coeff 0 * (s / f) ^ (i : ℕ) = 0 := by
  have w085608 := w535050 h0 h
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), ← Finset.sum_flip, Finset.sum_range_succ, Finset.sum_range, Nat.sub_self] at h
  rw [← mul_zero ((s / f) ^ Q / T.coeff 0), ← h, mul_add, Finset.mul_sum, add_comm]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (by field_simp)
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
  generalize (i : ℕ) = n at e
  subst e
  rw [Nat.add_sub_cancel_left, pow_add, div_pow s f k]
  field_simp
theorem w305471 (f : ℂ) (m : ℕ) : T.coeff m * f ^ m / T.coeff 0 = (T.roots.map fun r => 1 - Polynomial.C (f / r) * Polynomial.X).prod.coeff m := by
  rw [div_eq_iff h0, ← comp_C_mul_X_coeff, ← coeff_mul_C]
  refine congrArg (Polynomial.coeff · m) (Polynomial.funext fun z => ?_)
  have e := (IsAlgClosed.splits T).eval_eq_prod_roots
  rw [eval_comp, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
    coeff_zero_eq_eval_zero, e, e, eval_multiset_prod, Multiset.map_map, mul_left_comm, ← Multiset.prod_map_mul]
  refine congrArg (_ * Multiset.prod ·) (Multiset.map_congr rfl fun r u => ?_)
  have := w535050 h0 (isRoot_of_mem_roots u)
  simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_one]
  field_simp
  ring
theorem w338520 {O : Subring ℂ} (h : ∀ r ∈ T.roots, f / r ∈ O) (m : ℕ) : T.coeff m * f ^ m / T.coeff 0 ∈ O := by
  obtain ⟨c, e⟩ := (lifts_iff_coeff_lifts (f := O.subtype) _).1 (multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun r u =>
    (mem_lifts (1 - Polynomial.C (f / r) * Polynomial.X)).2 ⟨1 - Polynomial.C ⟨_, h r u⟩ * Polynomial.X, by simp⟩)) m
  rw [w305471 h0, ← e]
  exact c.2
theorem w280611 (hQ : T.natDegree ≤ Q) (φ : ℂ ≃+* ℂ) (h : ∀ r ∈ T.roots, ‖φ (f / r)‖ ≤ 1) (m : ℕ) :
    ‖φ (T.coeff m * f ^ m / T.coeff 0)‖ ≤ 2 ^ Q := by
  rw [w305471 h0]
  refine (congrArg norm (Polynomial.coeff_map φ.toRingHom m)).ge.trans (w541076 (fun z u => ?_) m)
  refine le_trans ?_ (pow_le_pow_right₀ one_le_two ((card_roots' T).trans hQ))
  generalize T.roots = s at h
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.eval_mul, norm_mul, Multiset.card_cons, pow_succ']
    refine mul_le_mul ?_ (ih fun r u => h r (Multiset.mem_cons_of_mem u)) (norm_nonneg _) zero_le_two
    have := norm_sub_le 1 (φ (f / r) * z)
    rw [norm_mul, u, norm_one] at this
    simpa using this.trans (show _ ≤ (2 : ℝ) by linarith [h r (Multiset.mem_cons_self r s)])
end

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ} {Q Q' n n' e : ℕ} {f g : MvPolynomial κ w048350} {x : κ → ℂ} {a : ℂ}
theorem w118237 (h : B ≤ B') (h' : Q ≤ Q') (v : κ → ℂ) : Real.exp B * (1 + ‖v‖) ^ Q ≤ Real.exp B' * (1 + ‖v‖) ^ Q' := by
  gcongr
  exact le_add_of_nonneg_right (norm_nonneg v)
theorem w117227.le (h : w117227 B Q f) (l : B ≤ B') (l' : Q ≤ Q') : w117227 B' Q' f := ⟨h.1.trans l', fun σ v => (h.2 σ v).trans (w118237 l l' v)⟩
theorem w811387.le (h : w811387 B Q a x) (l : B ≤ B') (l' : Q ≤ Q') : w811387 B' Q' a x :=
  h.imp fun _ u => ⟨u.1, u.2.1, fun σ v t k => (u.2.2 σ v t k).trans (w118237 l l' v)⟩
omit [Fintype κ] in
theorem w395087 (h : w816339 Q x a) (l : Q ≤ Q') : w816339 Q' x a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun m => ⟨(u.2.2.1 m).1.trans l, (u.2.2.1 m).2⟩, u.2.2.2⟩
theorem w432230 (c : w048350) : (c : ℂ) ∈ w340002 := mem_algebraicClosure_iff'.2 (IsIntegral.tower_top c.2)
omit [Fintype κ] in
theorem w272860 {P : Polynomial (MvPolynomial κ w048350)} (h0 : P.map (w337609 x) ≠ 0) (h1 : P.natDegree ≤ Q) (h2 : ∀ m, (P.coeff m).totalDegree ≤ Q)
    (h3 : (P.map (w337609 x)).eval a = 0) : w816339 Q x a :=
  (w650980.w041353 _ _ _).2 ⟨_, h0, Polynomial.natDegree_map_le.trans h1, fun m => by
    have := w650980.v049065 x Q (map w048350.subtype (P.coeff m)) ((Finset.sup_mono (support_map_subset _ _)).trans (h2 m)) fun μ =>
      coeff_map w048350.subtype _ μ ▸ w432230 _
    rwa [eval_map, ← coe_eval₂Hom, ← Polynomial.coeff_map] at this, h3⟩
theorem w117227.mul (h : w117227 B Q f) (h' : w117227 B' Q' g) : w117227 (B + B') (Q + Q') (f * g) :=
  ⟨(totalDegree_mul f g).trans (add_le_add h.1 h'.1), fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem w554536 (i : κ) (c : Fin 2) : w117227 0 1 (X i - ((c : ℕ) : MvPolynomial κ w048350)) :=
  ⟨(totalDegree_sub_C_le _ ((c : ℕ) : w048350)).trans (totalDegree_X i).le, fun σ v => by
    have : ((c : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ c.2
    simpa using (norm_sub_le (v i) (c : ℕ)).trans (by rw [Complex.norm_natCast]; linarith [norm_le_pi_norm v i] : _ ≤ 1 + ‖v‖)⟩
theorem w117227.w876644 (h : w117227 B Q f) (j : κ → κ') : w117227 B Q (rename j f) := ⟨(totalDegree_rename_le j f).trans h.1, fun σ v => by
  rw [eval₂Hom_rename]
  refine (h.2 σ _).trans ?_
  have : ‖v ∘ j‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => norm_le_pi_norm v (j i)
  gcongr⟩
variable (B Q n f) in
def w116281 : Prop := w117227 (n * B) (n * Q) f
theorem w116281.mul (h : w116281 B Q n f) (h' : w116281 B Q n' g) : w116281 B Q (n + n') (f * g) := by
  rw [w116281, Nat.cast_add, add_mul, add_mul]; exact w117227.mul h h'
theorem w798524 {ι : Type} (s : Finset ι) {F : ι → MvPolynomial κ w048350} (h : ∀ i, w116281 B Q n (F i)) : w116281 B Q (n * s.card) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s u ih => rw [Finset.prod_insert u, Finset.card_insert_of_notMem u, mul_comm (F i)]; exact ih.mul (h i)
theorem w116281.pow (h : w116281 B Q n f) (m : ℕ) : w116281 B Q (n * m) (f ^ m) := by simpa using w798524 (Finset.range m) fun _ => h
theorem w116281.le (h : w116281 B Q n f) (b : 0 ≤ B) (l : n ≤ n') : w116281 B Q n' f := w117227.le h (by gcongr) (by gcongr)
omit [Fintype κ] [Fintype κ'] in
theorem w623512 {R : Type} [CommRing R] {g : κ → MvPolynomial κ' R} (h : ∀ i, (g i).totalDegree ≤ 1) (q : MvPolynomial κ R) :
    (aeval g q).totalDegree ≤ q.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun μ u => (totalDegree_mul _ _).trans (((congrArg (· + _) (totalDegree_C _)).trans
    (zero_add _)).trans_le ((totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (le_totalDegree u))))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (h i)).trans_eq (mul_one _))
def v156606 (j : Fin e) (q : MvPolynomial (Fin e) w048350) : Polynomial (MvPolynomial (Fin e) w048350) :=
  optionEquivLeft w048350 _ (aeval (fun i => X (some i) + (Pi.single j (X none) : Fin e → _) i) q)
variable {j : Fin e} {q : MvPolynomial (Fin e) w048350}
theorem w702481 (χ : w048350 →+* ℂ) (v : Fin e → ℂ) (z : ℂ) : ((v156606 j q).map (eval₂Hom χ v)).eval z = eval₂Hom χ (v + Pi.single j z) q := by
  rw [v156606, w004738.opt, eval_map, ← coe_eval₂Hom, map_aeval]
  exact eval₂Hom_congr (RingHom.ext fun c => by simp) (funext fun i => by by_cases h : i = j <;> simp [h]) rfl
theorem w923951 (χ : w048350 →+* ℂ) (v : Fin e → ℂ) : ((v156606 j q).map (eval₂Hom χ v)).coeff 0 = eval₂Hom χ v q := by
  rw [Polynomial.coeff_zero_eq_eval_zero, w702481, Pi.single_zero, add_zero]
theorem w938581 : (v156606 j q).natDegree ≤ q.totalDegree ∧ ∀ m, ((v156606 j q).coeff m).totalDegree ≤ q.totalDegree :=
  have := w623512 (g := fun i => X (some i) + (Pi.single j (X none) : Fin e → _) i) (fun i => (totalDegree_add _ _).trans
    (by by_cases h : i = j <;> simp [h])) q
  ⟨(natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans this),
    fun m => (totalDegree_coeff_optionEquivLeft_le _ _ _ m).trans this⟩
theorem w117227.v156606 (h : w117227 B Q q) (m : ℕ) : w117227 (B + Q) Q ((v156606 j q).coeff m) := ⟨(w938581.2 m).trans h.1, fun σ v => by
  rw [← Polynomial.coeff_map]
  refine w541076 (fun z u => (congrArg norm (w702481 _ v z)).trans_le ((h.2 σ _).trans ?_)) m
  have := norm_add_le v (Pi.single j z)
  rw [Pi.norm_single, u] at this
  rw [Real.exp_add, mul_assoc, ← Real.exp_one_pow, ← mul_pow]
  gcongr
  nlinarith [Real.add_one_le_exp 1, norm_nonneg v]⟩

end w581521.w632733.H

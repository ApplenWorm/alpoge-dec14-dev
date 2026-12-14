import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex

theorem w978808 {X : Type} {r : ℕ} (f : Fin r → X → ℂ) (h : ∀ k, Summable fun x => ‖f k x‖) :
    (Summable fun n : Fin r → X => ‖∏ k, f k (n k)‖) ∧ ∑' n : Fin r → X, ∏ k, f k (n k) = ∏ k, ∑' x, f k x := by
  induction r with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ r ih =>
    obtain ⟨w674330, w399631⟩ := ih (fun k => f k.succ) fun k => h _
    refine ⟨(Fin.consEquiv fun _ => X).summable_iff.1 ?_, ?_⟩
    · simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using (h 0).mul_norm w674330
    · rw [← (Fin.consEquiv fun _ => X).tsum_eq, Fin.prod_univ_succ, ← w399631, tsum_mul_tsum_of_summable_norm (h 0) w674330]
      simp [Fin.prod_univ_succ, Fin.consEquiv]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem w648953 {A : Matrix ι ι ℂ} {x : ℂ} : x ∈ spectrum ℂ A ↔ ∃ v ≠ 0, A *ᵥ v = x • v := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff]
  simp only [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
omit [DecidableEq ι] in
theorem v958648 {Q : Matrix ι ι ℝ} (h : Q.PosDef) {v : ι → ℂ} (w573381 : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ Q.map ofReal *ᵥ v = t := by
  refine ⟨(re ∘ v) ⬝ᵥ Q *ᵥ (re ∘ v) + (im ∘ v) ⬝ᵥ Q *ᵥ (im ∘ v), ?_, Complex.ext ?_ ?_⟩
  · by_cases a : re ∘ v = 0
    · have b : im ∘ v ≠ 0 := fun b => w573381 (funext fun i => Complex.ext (congrFun a i) (congrFun b i))
      simpa [a] using h.dotProduct_mulVec_pos b
    · exact add_pos_of_pos_of_nonneg (h.dotProduct_mulVec_pos a) (h.posSemidef.dotProduct_mulVec_nonneg _)
  · simp [dotProduct, mulVec, Finset.sum_add_distrib]
  · have : (im ∘ v) ⬝ᵥ Q *ᵥ (re ∘ v) = (re ∘ v) ⬝ᵥ Q *ᵥ (im ∘ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
    rw [ofReal_im, ← sub_eq_zero.2 this.symm]
    simp [dotProduct, mulVec, Finset.sum_add_distrib, sub_eq_add_neg]
theorem spec {Q β : Matrix ι ι ℝ} (h : Q.PosDef) (h' : (Q * β).PosDef) :
    ∀ x ∈ spectrum ℂ (β.map ofReal), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ β.trace := by
  have k : ∀ x ∈ spectrum ℂ (β.map ofReal), x.im = 0 ∧ 0 < x.re := fun x hx => by
    obtain ⟨v, v0, w573381⟩ := w648953.1 hx
    obtain ⟨t, t0, ht⟩ := v958648 h v0
    obtain ⟨t', w579078, ht'⟩ := v958648 h' v0
    rw [show (Q * β).map ofReal = Q.map ofReal * β.map ofReal from Matrix.map_mul (f := ofRealHom), ← mulVec_mulVec, w573381,
      mulVec_smul, dotProduct_smul, ht, smul_eq_mul, ← eq_div_iff (by exact_mod_cast t0.ne'), ← ofReal_div] at ht'
    rw [ht']
    exact ⟨ofReal_im _, by rw [ofReal_re]; positivity⟩
  refine fun x hx => ⟨(k x hx).1, (k x hx).2, ?_⟩
  have m : ∀ x, x ∈ (β.map ofReal).charpoly.roots ↔ x ∈ spectrum ℂ (β.map ofReal) := fun x => by
    rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, mem_spectrum_iff_isRoot_charpoly]
  have := congrArg reAddGroupHom (trace_eq_sum_roots_charpoly (β.map ofReal))
  rw [map_multiset_sum] at this
  refine (Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem _ ((m x).2 hx))).trans
    (this.symm.trans (by simp [trace])).le
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
  exact (k z ((m z).1 hz)).2.le
theorem w966280 {κ : Type} [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ IsIntegral ℤ b.det ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ b.det‖ ≤ X ^ Fintype.card κ := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using isIntegral_one
  | cons a s ih =>
    obtain ⟨w674330, w399631, w514551⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have w488808 := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons]
    refine ⟨mul_ne_zero (h a w488808).1 w674330, IsIntegral.mul ⟨_, β.charpoly_monic, (m a).1 w488808⟩ w399631, fun σ => ?_⟩
    have := (h (σ a) ((m _).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by
      rw [(m a).1 w488808, map_zero])))).2
    rw [map_mul, norm_mul, pow_succ']
    exact mul_le_mul this (w514551 σ) (norm_nonneg _) ((norm_nonneg _).trans this)
theorem w144029 {A : Type} [Ring A] [Algebra ℤ A] {a b c : A} (h : a * c = c * b) (p : Polynomial ℤ) :
    Polynomial.aeval a p * c = c * Polynomial.aeval b p := by
  induction p using Polynomial.induction_on with
  | C n => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial n k ih => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, mul_assoc, h,
      ← mul_assoc, ih, mul_assoc]
theorem w541277 {A B : Type} [Ring A] [Algebra ℤ A] [Ring B] [Algebra ℤ B] (f : A →+* B) (a : A) (p : Polynomial ℤ) :
    f (Polynomial.aeval a p) = Polynomial.aeval (f a) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n k => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, eq_intCast, eq_intCast, map_intCast]
theorem w096741 (a : Matrix ι ι ℤ) (p : Polynomial ℤ) : (Polynomial.aeval a p)ᵀ = Polynomial.aeval aᵀ p := by
  simp only [Polynomial.aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow]
section
variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : μ ≃ ι × κ) (R : Type) [CommRing R]
def w283160 : Matrix κ κ (Matrix ι ι R) ≃+* Matrix μ μ R :=
  (compRingEquiv κ ι R).trans (reindexAlgEquiv R R (e.trans (Equiv.prodComm _ _)).symm).toRingEquiv
theorem w467949 (X : Matrix κ κ (Matrix ι ι R)) (i j : μ) : w283160 e R X i j = X (e i).2 (e j).2 (e i).1 (e j).1 := rfl
end

end w581521.w926680.T

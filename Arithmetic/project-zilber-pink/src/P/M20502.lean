import Mathlib

set_option autoImplicit false
namespace w399838.K.w669762
open Polynomial Module NumberField IntermediateField Matrix

def v080436 (R k x : ℕ) : Prop := 4 ≤ R ∧ x ≤ (fun y => 2 ^ 2 ^ y)^[k] R
namespace v080436
variable {R k l a b : ℕ}
theorem up (R : ℕ) : Monotone fun k => (fun y => 2 ^ 2 ^ y)^[k] R := fun _ _ h =>
  Function.monotone_iterate_of_id_le (fun y => (y.lt_two_pow_self.trans Nat.lt_two_pow_self).le) h R
theorem v847465 (x : v080436 R k a) (y : v080436 R l b) {c : ℕ} (h : ∀ t, 4 ≤ t → a ≤ t → b ≤ t → c ≤ t ^ t) : v080436 R (k + l + 1) c := by
  have w748634 := x.1.trans (up R (k + l).zero_le)
  refine ⟨x.1, (h _ w748634 (x.2.trans (up R (k.le_add_right l))) (y.2.trans (up R (l.le_add_left k)))).trans ?_⟩
  rw [Function.iterate_succ_apply']
  beta_reduce at w748634 ⊢
  generalize (fun y => 2 ^ 2 ^ y)^[k + l] R = t at w748634
  refine (Nat.pow_le_pow_left t.lt_two_pow_self.le t).trans ((pow_mul 2 t t).ge.trans (Nat.pow_le_pow_right two_pos ?_))
  induction t, w748634 using Nat.le_induction with
  | base => norm_num
  | succ t h ih => rw [pow_succ]; nlinarith
theorem v728589 {t : ℕ} (h : 4 ≤ t) : t * t ≤ t ^ t := (pow_two t).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem add (x : v080436 R k a) (y : v080436 R l b) : v080436 R (k + l + 1) (a + b) := x.v847465 y fun _ h _ _ => le_trans (by nlinarith) (v728589 h)
theorem mul (x : v080436 R k a) (y : v080436 R l b) : v080436 R (k + l + 1) (a * b) := x.v847465 y fun _ h p q => (Nat.mul_le_mul p q).trans (v728589 h)
theorem pow (x : v080436 R k a) (y : v080436 R l b) : v080436 R (k + l + 1) (a ^ b) := x.v847465 y fun _ h p q =>
  (Nat.pow_le_pow_left p b).trans (Nat.pow_le_pow_right (by omega) q)
theorem v376620 (x : v080436 R k a) (h : b ≤ a) : v080436 R k b := ⟨x.1, h.trans x.2⟩
theorem mono (x : v080436 R k a) (h : k ≤ l) : v080436 R l a := ⟨x.1, x.2.trans (up R h)⟩
theorem v236714 (x : v080436 R k a) : v080436 R (k + k + 1) a.factorial := (x.pow x).v376620 a.factorial_le_pow
theorem fin (x : v080436 R k a) (h : 2 * k ≤ R) : a ≤ ack 6 R := by
  have e : ∀ m n, m ≤ ack 4 n → 2 ^ m ≤ ack 4 (n + 1) := fun m n p => by
    have := Nat.pow_le_pow_right two_pos p
    have := Nat.one_le_two_pow (n := m)
    rw [show ack 4 (n + 1) = ack 3 (ack 4 n) from ack_succ_succ 3 n, ack_three, pow_add]; omega
  have f : ∀ j, (fun y => 2 ^ 2 ^ y)^[j] R ≤ ack 4 (R + 2 * j) := fun j => by
    induction j with
    | zero => exact (lt_ack_right 4 R).le
    | succ j ih => rw [Function.iterate_succ_apply']; exact e _ _ (e _ _ ih)
  refine x.2.trans ((f k).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R)))
  rw [ack_succ_succ]
  exact ack_mono_right 4 (le_trans (by rw [ack_two]; omega) (ack_le_ack (by omega : 2 ≤ 4 + 1) le_rfl))
end v080436

theorem w361913 (R : ℕ) : ∃ s : Finset ℂ, s.card ≤ (R + R + 1) ^ (R + 1) * R ∧
    ∀ (P : ℤ[X]) (z : ℂ), P ≠ 0 → P.natDegree ≤ R → (∀ i, |P.coeff i| ≤ R) → aeval z P = 0 → z ∈ s := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin (R + 1) => Finset.Icc (-R : ℤ) R).biUnion fun f => ((ofFn (R + 1) f).aroots ℂ).toFinset,
    (Finset.card_biUnion_le_card_mul _ _ R fun f _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans
      (Nat.lt_succ_iff.1 (ofFn_natDegree_lt (by omega) f))))).trans_eq ?_, fun P z a b c d => Finset.mem_biUnion.2
    ⟨toFn (R + 1) P, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (c i)), ?_⟩⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_fin]
    congr 2; omega
  · rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le b), Multiset.mem_toFinset, mem_aroots]
    exact ⟨a, d⟩

theorem v857391 (R : ℕ) (s : Finset ℂ) (h : ∀ z ∈ s, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ R) :
    finrank ℚ (adjoin ℚ (s : Set ℂ)) ≤ R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert z s n ih =>
    have k := h z (Finset.mem_insert_self z s)
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.card_insert_of_notMem n, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank k.1).trans_le k.2) (ih fun x m => h x (Finset.mem_insert_of_mem m)))

variable {K : Type} [Field K] [NumberField K]
theorem v418731 {N h : ℕ} (w : Fin N → K) (i : ∀ j, IsIntegral ℤ (w j)) (sep : ∀ φ ψ : K →ₐ[ℚ] ℂ, (∀ j, φ (w j) = ψ (w j)) → φ = ψ)
    (b : ∀ (φ : K →+* ℂ) j, ‖φ (w j)‖ ≤ h) : ∃ ζ : K, IsIntegral ℤ ζ ∧ ℚ⟮ζ⟯ = ⊤ ∧
      ∀ φ : K →+* ℂ, ‖φ ζ‖ ≤ (N * ((finrank ℚ K * finrank ℚ K * N + 1) ^ N * h) : ℕ) := by
  classical
  let p : (K →ₐ[ℚ] ℂ) × (K →ₐ[ℚ] ℂ) → ℂ[X] := fun a => ofFn N fun j => a.1 (w j) - a.2 (w j)
  have p0 : ∏ a ∈ Finset.univ.offDiag, p a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a m z => (Finset.mem_offDiag.1 m).2.2
    (sep _ _ fun j => sub_eq_zero.1 (congrFun (injective_ofFn N (z.trans (map_zero _).symm)) j))
  have dg : (∏ a ∈ Finset.univ.offDiag, p a).natDegree ≤ finrank ℚ K * finrank ℚ K * N :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun a _ => natDegree_le_iff_degree_le.2 (ofFn_degree_lt _).le).trans
      (Nat.mul_le_mul_right N ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, AlgHom.card]))))
  obtain ⟨t, ht⟩ : ∃ t : Fin (finrank ℚ K * finrank ℚ K * N + 1), (∏ a ∈ Finset.univ.offDiag, p a).eval ((t : ℕ) : ℂ) ≠ 0 :=
    not_forall.1 fun k => p0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Nat.cast_injective.comp Fin.val_injective) k
      (by rw [Fintype.card_fin]; omega))
  refine ⟨∑ j : Fin N, (t : ℕ) ^ (j : ℕ) • w j, .sum _ fun j _ => (i j).nsmul _,
    (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) _).2 fun φ ψ e => by_contra fun n => ?_, fun φ => ?_⟩
  · rw [eval_prod] at ht
    refine Finset.prod_ne_zero_iff.1 ht (φ, ψ) (by simpa using n) ?_
    simpa [p, ofFn_eq_sum_monomial, eval_finsetSum, mul_sub, mul_comm] using sub_eq_zero.2 e
  · rw [map_sum, Nat.cast_mul, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (by rw [Finset.card_fin]))
    rw [map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 ((Nat.pow_le_pow_left t.2.le _).trans (Nat.pow_le_pow_right (by omega) j.2.le))) (b φ j)
      (norm_nonneg _) (Nat.cast_nonneg _)

theorem w345936 (x : 𝓞 K) {h : ℕ} (b : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ h) : |Algebra.trace ℤ (𝓞 K) x| ≤ (finrank ℚ K * h : ℕ) := by
  have e : ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℂ) = ∑ φ : K →ₐ[ℚ] ℂ, φ x := by
    rw [← trace_eq_sum_embeddings, ← Algebra.coe_trace_int]; simp
  have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ (fun φ : K →ₐ[ℚ] ℂ => ‖φ x‖) _ fun φ _ => b φ)
  rw [← e, Complex.norm_intCast, Finset.card_univ, AlgHom.card, nsmul_eq_mul] at this
  exact_mod_cast this

theorem v724479 {d B : ℕ} (e : Basis (Fin d) ℚ K) (i : ∀ j, IsIntegral ℤ (e j)) (b : ∀ (φ : K →+* ℂ) j, ‖φ (e j)‖ ≤ B) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧ |Δ| ≤ (d.factorial * (d * (B * B)) ^ d : ℕ) ∧ |discr K| ≤ |Δ| ∧ ∀ w : K, IsIntegral ℤ w →
      (∀ φ : K →+* ℂ, ‖φ w‖ ≤ B) → ∀ j, ∃ n : ℤ, |n| ≤ (d.factorial * (d * (B * B)) ^ d : ℕ) ∧ Δ * e.repr w j = n := by
  classical
  have w396367 : finrank ℚ K = d := by rw [finrank_eq_card_basis e, Fintype.card_fin]
  let f : Fin d → 𝓞 K := fun j => ⟨e j, i j⟩
  have t : ∀ x : 𝓞 K, (∀ φ : K →+* ℂ, ‖φ x‖ ≤ B) → ∀ j, |Algebra.trace ℤ (𝓞 K) (x * f j)| ≤ (d * (B * B) : ℕ) := fun x h j =>
    w396367 ▸ w345936 _ fun φ => by
      rw [show ((x * f j : 𝓞 K) : K) = x * e j from rfl, map_mul, norm_mul, Nat.cast_mul]
      exact mul_le_mul (h φ) (b φ j) (norm_nonneg _) B.cast_nonneg
  have dt : ∀ M : Matrix (Fin d) (Fin d) ℤ, (∀ j k, |M j k| ≤ (d * (B * B) : ℕ)) → |M.det| ≤ (d.factorial * (d * (B * B)) ^ d : ℕ) :=
    fun M h => by simpa using det_le (abv := AbsoluteValue.abs) h
  have c : (Algebra.traceMatrix ℤ f).map (Int.cast : ℤ → ℚ) = Algebra.traceMatrix ℚ e := Matrix.ext fun j k => Algebra.coe_trace_int (f j * f k)
  have c' : ((Algebra.discr ℤ f : ℤ) : ℚ) = (Algebra.traceMatrix ℚ e).det := by rw [← c]; exact Int.cast_det _
  have w109557 : Algebra.discr ℤ f ≠ 0 := fun z => Algebra.discr_not_zero_of_basis ℚ e (c'.symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨_, w109557, dt _ fun j k => t _ (fun φ => b φ j) k, ?_, fun w wi w821038 j =>
    ⟨((Algebra.traceMatrix ℤ f).updateCol j fun k => Algebra.trace ℤ (𝓞 K) (⟨w, wi⟩ * f k)).det, dt _ fun k l => ?_, ?_⟩⟩
  · let g := finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans w396367)
    have := Algebra.discr_of_matrix_vecMul g (g.toMatrix f)
    rw [g.toMatrix_map_vecMul, discr_eq_discr] at this
    exact Int.le_of_dvd (abs_pos.2 w109557) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ this.symm))
  · rw [updateCol_apply]; split_ifs
    exacts [t ⟨w, wi⟩ w821038 k, t _ (fun φ => b φ k) l]
  · rw [c', Int.cast_det, map_updateCol, c, ← cramer_apply, show Int.cast ∘ (fun k => Algebra.trace ℤ (𝓞 K) (⟨w, wi⟩ * f k)) =
      Algebra.traceMatrix ℚ e *ᵥ e.equivFun w from (_root_.funext fun k => Algebra.coe_trace_int (⟨w, wi⟩ * f k)).trans (Algebra.traceMatrix_of_basis_mulVec e w).symm,
      cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rfl

theorem v182749 {ζ : K} (i : IsIntegral ℤ ζ) {B : ℕ} (w971503 : 1 ≤ B) (b : ∀ φ : K →+* ℂ, ‖φ ζ‖ ≤ B) :
    (minpoly ℤ ζ).natDegree ≤ finrank ℚ K ∧ ∀ j, |(minpoly ℤ ζ).coeff j| ≤ (B ^ finrank ℚ K * finrank ℚ K ^ finrank ℚ K : ℕ) := by
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  refine ⟨by rw [← (minpoly.monic i).natDegree_map (algebraMap ℤ ℚ), ← e]; exact minpoly.natDegree_le ζ, fun j => ?_⟩
  have := Embeddings.coeff_bdd_of_norm_le b j
  rw [e, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (Nat.one_le_cast.2 w971503)] at this
  refine le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (Nat.mul_le_mul_left (B ^ finrank ℚ K) ((Nat.choose_le_pow _ (finrank ℚ K / 2)).trans
    (Nat.pow_le_pow_right finrank_pos (Nat.div_le_self _ _)))))

theorem w397363 {N h : ℕ} (w : Fin N → K) (i : ∀ j, IsIntegral ℤ (w j)) (sep : ∀ φ ψ : K →ₐ[ℚ] ℂ, (∀ j, φ (w j) = ψ (w j)) → φ = ψ)
    (b : ∀ (φ : K →+* ℂ) j, ‖φ (w j)‖ ≤ h) {R k : ℕ} (n : v080436 R k N) (l : v080436 R k h) (r : v080436 R k (finrank ℚ K)) :
    ∃ (ζ : K) (M : ℕ) (Δ : ℤ), v080436 R (20 * k + 23) M ∧ IsIntegral ℤ ζ ∧ ℚ⟮ζ⟯ = ⊤ ∧ (minpoly ℤ ζ).natDegree ≤ finrank ℚ K ∧
      (∀ j, |(minpoly ℤ ζ).coeff j| ≤ M * M) ∧ Δ ≠ 0 ∧ |Δ| ≤ M ∧ |discr K| ≤ M ∧ ∀ j, ∃ q : ℚ[X], q.degree < finrank ℚ K ∧
        aeval ζ q = w j ∧ ∀ m, ∃ n : ℤ, |n| ≤ M ∧ Δ * q.coeff m = n := by
  classical
  obtain ⟨ζ, w174531, top, w965372⟩ := v418731 w i sep b
  have o : v080436 R 0 1 := ⟨n.1, le_trans (by omega) n.1⟩
  have w635617 := ((n.mul ((((r.mul r).mul n).add o).pow n |>.mul l)).add l).add o
  have b' : ∀ (φ : K →+* ℂ) j, ‖φ (w j)‖ ≤ (N * ((finrank ℚ K * finrank ℚ K * N + 1) ^ N * h) + h + 1 : ℕ) := fun φ j =>
    (b φ j).trans (Nat.cast_le.2 (by omega))
  have w557569 := fun φ => (w965372 φ).trans (Nat.cast_le.2 ((Nat.le_add_right _ h).trans (Nat.le_add_right _ 1)))
  have w971503 := Nat.le_add_left 1 (N * ((finrank ℚ K * finrank ℚ K * N + 1) ^ N * h) + h)
  generalize N * ((finrank ℚ K * finrank ℚ K * N + 1) ^ N * h) + h + 1 = B at w635617 b' w557569 w971503
  obtain ⟨m1, w066881⟩ := v182749 w174531 w971503 w557569
  obtain ⟨pb, rfl⟩ : ∃ pb : PowerBasis ℚ K, pb.gen = ζ :=
    ⟨(adjoin.powerBasis (w174531.tower_top (A := ℚ))).map ((equivOfEq top).trans topEquiv), rfl⟩
  have d0 : 0 < pb.dim := pb.dim_pos
  rw [pb.finrank] at r m1 w066881 ⊢
  obtain ⟨Δ, w109557, D1, D2, co⟩ := v724479 (B := B ^ pb.dim) pb.basis (fun j => by rw [pb.basis_eq_pow]; exact w174531.pow _) fun φ j => by
    rw [pb.basis_eq_pow, map_pow, norm_pow, Nat.cast_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (w557569 φ) _).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 w971503) j.2.le)
  have w234606 := r.v236714.mul ((r.mul ((w635617.pow r).mul (w635617.pow r))).pow r)
  have w643057 : 0 < B ^ pb.dim := pow_pos w971503 _
  refine ⟨_, _, Δ, w234606.mono (by omega), w174531, top, m1, fun j => (w066881 j).trans ?_, w109557, D1, D2.trans D1, fun j =>
    ⟨ofFn _ (pb.basis.repr (w j)), ofFn_degree_lt _, ?_, fun m => ?_⟩⟩
  · rw [← Nat.cast_mul, Int.ofNat_le]
    refine Nat.mul_le_mul (le_trans ?_ (Nat.le_mul_of_pos_left _ pb.dim.factorial_pos)) (le_trans ?_ (Nat.le_mul_of_pos_left _ pb.dim.factorial_pos))
    · exact ((Nat.le_mul_of_pos_left _ w643057).trans (Nat.le_mul_of_pos_left _ d0)).trans (Nat.le_self_pow d0.ne' _)
    · exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (mul_pos w643057 w643057)) _
  · conv_rhs => rw [← pb.basis.sum_repr (w j)]
    simp only [ofFn_eq_sum_monomial, map_sum, aeval_monomial, pb.basis_eq_pow, Algebra.smul_def]
  · obtain c | c := lt_or_ge m pb.dim
    · rw [ofFn_coeff_eq_val_of_lt _ c]
      exact co _ (i j) (fun φ => (b' φ j).trans (Nat.cast_le.2 (Nat.le_self_pow d0.ne' B))) _
    · exact ⟨0, Int.natCast_nonneg _, by rw [ofFn_coeff_eq_zero_of_ge _ c]; simp⟩

end w399838.K.w669762

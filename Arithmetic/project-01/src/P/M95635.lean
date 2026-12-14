import Mathlib
set_option autoImplicit false

namespace w858682.w622174
open MvPolynomial
variable {k L B σ τ : Type} [Field k] [Field L] [Algebra k L] [CommRing B] [Algebra k B] {m : ℕ} {P : MvPolynomial σ k}
theorem w905777 {R K : Type} [CommRing R] [CommRing K] [Algebra R (MvPolynomial τ K)]
    (c : ∀ r, (algebraMap R (MvPolynomial τ K) r).totalDegree = 0) {f : σ → MvPolynomial τ K} (h : ∀ s, (f s).totalDegree ≤ 1)
    (μ : MvPolynomial σ R) : (aeval f μ).totalDegree ≤ μ.totalDegree := by
  conv_lhs => rw [μ.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m a => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [c, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans
    (mul_le_of_le_one_right' (h s))).trans (le_totalDegree a))
theorem v563462 (h : P.IsHomogeneous m) (c : B) (z : σ → B) : aeval (c • z) P = c ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support a]
  ring
theorem w575453 (P : MvPolynomial σ k) (s : σ) : ∃ Q : MvPolynomial σ k, Q.IsHomogeneous P.totalDegree ∧
    ∀ (B : Type) [CommRing B] [Algebra k B] (z : σ → B), z s = 1 → aeval z Q = aeval z P :=
  ⟨∑ d ∈ Finset.range (P.totalDegree + 1), homogeneousComponent d P * X s ^ (P.totalDegree - d), .sum _ _ _ fun d a => by
    have := (homogeneousComponent_isHomogeneous d P).mul (isHomogeneous_X_pow s (P.totalDegree - d))
    rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 a)] at this, fun B _ _ z e => by
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp [e]⟩
theorem w351017 (P : MvPolynomial (Option σ) k) (z : Option σ → B) (e : z none = 1) :
    aeval (z ∘ some) (aeval (fun o : Option σ => o.elim 1 X) P : MvPolynomial σ k) = aeval z P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (aeval · P) (funext fun o => by cases o <;> simp [e])
theorem w503466 [Infinite k] {P : MvPolynomial (Option σ) k} (h : P.IsHomogeneous m) (n : P ≠ 0) :
    (aeval (fun o : Option σ => o.elim 1 X) P : MvPolynomial σ k) ≠ 0 := fun e =>
  mul_ne_zero (X_ne_zero none) n (MvPolynomial.funext fun z => by
    rw [map_mul, eval_X, map_zero]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun c => ?_)
    have := w351017 P ((z none)⁻¹ • z) (inv_mul_cancel₀ c)
    rw [e, map_zero, v563462 h] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero c)))
theorem w800202 [DecidableEq σ] (δ : Derivation k B B) {x : σ → B} (s s' : σ) (c c' : B)
    (h : ∀ t, δ (x t) = (if t = s then c else 0) + if t = s' then c' else 0) (Q : MvPolynomial σ k) :
    δ (aeval x Q) = c * aeval x (pderiv s Q) + c' * aeval x (pderiv s' Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q a b => simp only [map_add, a, b]; ring
  | mul_X p o a =>
    simp only [map_mul, δ.leibniz, a, pderiv_mul, map_add, aeval_X, h, pderiv_X, Pi.single_apply]
    split_ifs <;> simp <;> ring
theorem w338920 {v : σ → B} {f : τ → σ} (j : f.Injective) (i : AlgebraicIndependent k (v ∘ f)) {s : σ} (r : ∀ t, t ≠ s → t ∈ Set.range f)
    (n : P ≠ 0) (e : aeval v P = 0) : ∃ α ∈ P.support, α s ≠ 0 := by
  by_contra! h
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P f j fun t a => r t (by
    rintro rfl
    obtain ⟨α, b, c⟩ := (mem_vars_iff_mem_support t).1 a
    exact Finsupp.mem_support_iff.1 c (h α b))
  rw [aeval_rename] at e
  exact n (by rw [i.eq_zero_of_aeval_eq_zero _ e, map_zero])
theorem w933715 {s : σ} (n : pderiv s P ≠ 0) : (pderiv s P).totalDegree < P.totalDegree := by
  obtain ⟨α, a, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 n) fun α : σ →₀ ℕ => α.sum fun _ e => e
  rw [mem_support_iff, coeff_pderiv] at a
  have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul a))
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, ← e] at this
  exact this
theorem w242273 (s : σ) : (pderiv s P).totalDegree ≤ P.totalDegree := by
  by_cases n : pderiv s P = 0
  · simp [n]
  · exact (w933715 n).le
theorem v717013 [CharZero k] {v : Option σ → B} (i : AlgebraicIndependent k (v ∘ some)) (d : ℕ) : ∀ P : MvPolynomial (Option σ) k,
    P ≠ 0 → P.totalDegree ≤ d → aeval v P = 0 → ∃ R : MvPolynomial (Option σ) k, R.totalDegree ≤ d ∧ aeval v R = 0 ∧
      aeval v (pderiv none R) ≠ 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P n l e
    by_cases c : aeval v (pderiv none P) = 0
    · obtain ⟨α, a, b⟩ := w338920 (Option.some_injective σ) i (s := none) (fun t h => Option.ne_none_iff_exists.1 h) n e
      have z : pderiv none P ≠ 0 := fun z => by
        have := coeff_pderiv (i := none) P (α - Finsupp.single none 1)
        rw [z, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 b))] at this
        exact mul_ne_zero (mem_support_iff.1 a) (Nat.cast_add_one_ne_zero _) this.symm
      exact (ih _ ((w933715 z).trans_le l) _ z le_rfl c).imp fun R u => ⟨u.1.trans ((w242273 _).trans l), u.2⟩
    · exact ⟨P, l, e, c⟩
theorem w403806 [Finite σ] {w : σ → L} (n : P ≠ 0) (e : aeval w P = 0) : ∃ χ, Irreducible χ ∧ χ ∣ P ∧ aeval w χ = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (n rfl).elim
  | unit u h => exact ((h.map (aeval w)).ne_zero e).elim
  | mul a i a0 h ih =>
    rw [map_mul, mul_eq_zero] at e
    exact e.elim (fun e => ⟨i, h, dvd_mul_right _ _, e⟩) fun e => (ih a0 e).imp fun χ u => ⟨u.1, u.2.1.mul_left _, u.2.2⟩
theorem w623496 [Finite σ] [CharZero L] {G : MvPolynomial σ L} (n : G ≠ 0) (l : G.totalDegree ≤ m) :
    ∃ v : σ → ℕ, (∀ i, v i ≤ m) ∧ eval (fun i => (v i : L)) G ≠ 0 := by
  classical
  by_contra! h
  refine n (eq_zero_of_eval_zero_at_prod_finset G (fun _ => (Finset.range (m + 1)).image Nat.cast) (fun i => ?_) fun x a => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans l)
  · choose v b c using fun i => Finset.mem_image.1 (a i)
    obtain rfl := funext c
    exact h v fun i => Finset.mem_range_succ_iff.1 (b i)
theorem v418731 [CharZero k] [Fintype σ] {κ d : ℕ} (x : σ → L) {y : Fin κ → L} (i : AlgebraicIndependent k y)
    {P : MvPolynomial (Option (σ ⊕ Fin κ)) k} (n : P ≠ 0) (l : P.totalDegree ≤ d) {V : Option (σ ⊕ Fin κ) → MvPolynomial σ L}
    (v0 : V none = ∑ j, X j * C (x j)) (v1 : ∀ j, V (some (.inl j)) = X j) (v2 : ∀ j, V (some (.inr j)) = C (y j)) (e : aeval V P = 0) :
    ∃ (v : σ → ℕ) (χ : MvPolynomial (Fin (κ + 1)) k) (A : σ → MvPolynomial (Fin (κ + 1)) k) (c : L) (w : Fin (κ + 1) → L),
      (w 0 = ∑ j, v j * x j ∧ ∀ j : Fin κ, w j.succ = y j) ∧ (∀ j, v j ≤ d) ∧ Irreducible χ ∧
      χ.totalDegree ≤ d ∧ aeval w χ = 0 ∧ c ≠ 0 ∧ ∀ j, (A j).totalDegree ≤ d ∧ aeval w (A j) = x j * c := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have i' : AlgebraicIndependent k (V ∘ some) := by
    rw [show V ∘ some = Sum.elim X (algebraMap L _ ∘ y) from funext (Sum.forall.2 ⟨v1, v2⟩)]
    exact i.sumElim_comp (algebraicIndependent_X σ L)
  obtain ⟨R, r1, r2, w080042⟩ := v717013 i' d P n l e
  have w285140 : ∀ o, (V o).totalDegree ≤ 1 := fun o => by
    rcases o with _ | j | j
    · rw [v0]; exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by simp))
    · simp [v1]
    · simp [v2]
  obtain ⟨v, u1, w780697⟩ := w623496 w080042 ((w905777 (fun r => totalDegree_C (algebraMap k L r)) w285140 _).trans ((w242273 _).trans r1))
  obtain ⟨f, w586492, g1, g2⟩ : ∃ f : Option (σ ⊕ Fin κ) → MvPolynomial (Fin (κ + 1)) k, f none = X 0 ∧ (∀ j, f (some (.inl j)) = C (v j : k)) ∧
      ∀ j, f (some (.inr j)) = X j.succ := ⟨fun o => o.elim (X 0) (Sum.elim (fun j => C (v j : k)) fun j => X j.succ), rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨w, w579066, w247127⟩ : ∃ w : Fin (κ + 1) → L, w 0 = ∑ j, v j * x j ∧ ∀ j : Fin κ, w j.succ = y j := ⟨Fin.cons _ y, rfl, fun _ => rfl⟩
  have w309973 : ∀ o, (f o).totalDegree ≤ 1 := fun o => by
    rcases o with _ | j | j
    · rw [w586492, totalDegree_X]
    · rw [g1, totalDegree_C]; exact zero_le_one
    · rw [g2, totalDegree_X]
  have f1 := w905777 (R := k) (fun r => totalDegree_C r) w309973
  have f2 : ∀ Q : MvPolynomial (Option (σ ⊕ Fin κ)) k, aeval w (aeval f Q) = eval (fun i => (v i : L)) (aeval V Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, a, b]
    | mul_X p o a =>
      rw [map_mul, map_mul, a, map_mul, map_mul, aeval_X, aeval_X]
      rcases o with _ | j | j <;> simp [w586492, g1, g2, v0, v1, v2, w579066, w247127]
  have w207706 : aeval f R ≠ 0 := fun z => w780697 (by
    have := w800202 (pderiv 0) (x := f) none none 1 0 (fun o => by rcases o with _ | j | j <;> simp [w586492, g1, g2]) R
    rw [z, map_zero, one_mul, zero_mul, add_zero] at this
    rw [← f2, ← this, map_zero])
  obtain ⟨χ, c1, c2, w915672⟩ := w403806 w207706 ((f2 R).trans (by rw [r2, map_zero]))
  refine ⟨v, χ, fun j => -aeval f (pderiv (some (.inl j)) R), _, w, ⟨w579066, w247127⟩, u1, c1, (totalDegree_le_of_dvd_of_isDomain c2 w207706).trans
    ((f1 R).trans r1), w915672, w780697, fun j => ⟨(totalDegree_neg _).trans_le ((f1 _).trans ((w242273 _).trans r1)), ?_⟩⟩
  have := w800202 ((pderiv j : Derivation L (MvPolynomial σ L) _).restrictScalars k) (x := V) none (some (.inl j)) (C (x j)) 1 (fun o => by
    show pderiv j (V o) = _
    rcases o with _ | t | t <;> simp [v0, v1, v2, Pi.single_apply]) R
  rw [r2, map_zero, one_mul, eq_comm, add_eq_zero_iff_eq_neg] at this
  rw [map_neg, f2, ← map_neg, ← this, map_mul, eval_C]
theorem v469795 [Infinite k] {κ : ℕ} {I : Ideal (MvPolynomial σ k)} (p : I.IsPrime) (h : ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I)
    (t : Algebra.trdeg k (MvPolynomial σ k ⧸ I) = (κ + 1 : ℕ)) : (∃ e : Fin (κ + 1) ↪ σ, ∀ P, rename e P ∈ I → P = 0) ∧
    ∀ f : Option (Option (Fin κ)) → σ, ∀ z : σ → B, (∀ P ∈ I, aeval z P = 0) → z (f none) = 1 →
      ¬ AlgebraicIndependent k (z ∘ f ∘ some) := by
  have q : ∀ {ι : Type} (f : ι → σ), AlgebraicIndependent k (fun i => Ideal.Quotient.mk I (X (f i))) ↔ ∀ P, rename f P ∈ I → P = 0 :=
    fun f => algebraicIndependent_iff.trans (forall_congr' fun P => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, show aeval (fun i => Ideal.Quotient.mk I (X (f i))) = (Ideal.Quotient.mkₐ k I).comp (rename f) from
        algHom_ext fun i => by simp]
      rfl)
  constructor
  · have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => Ideal.Quotient.mk I (X i))) (MvPolynomial σ k ⧸ I) := ⟨fun a =>
      isAlgebraic_algebraMap (R := Algebra.adjoin k (Set.range fun i => Ideal.Quotient.mk I (X i))) ⟨a, by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Algebra.adjoin_range_eq_range_aeval, show aeval (fun i => Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mkₐ k I from
          algHom_ext fun i => by simp]
        exact ⟨a, rfl⟩⟩⟩
    have := (faithfulSMul_iff_algebraMap_injective k (MvPolynomial σ k ⧸ I)).2 (algebraMap k _).injective
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range fun i => Ideal.Quotient.mk I (X i))
    obtain ⟨u⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans t)
    choose e c using fun j => a (u.symm j).2
    have i : AlgebraicIndependent k fun j => Ideal.Quotient.mk I (X (e j)) := (funext c).symm ▸ b.1.comp _ u.symm.injective
    exact ⟨⟨e, fun _ _ w => i.injective (congrArg (fun s => Ideal.Quotient.mk I (X s)) w)⟩, (q e).1 i⟩
  · intro f z a o i
    have := (((q f).2 fun P c => by_contra fun n => by
      obtain ⟨d, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne n)
      refine w503466 (homogeneousComponent_isHomogeneous d P) b (i.eq_zero_of_aeval_eq_zero _ ((w351017 _ (z ∘ f) o).trans ?_))
      rw [← aeval_rename, rename_homogeneousComponent]
      exact a _ (h _ c d)).cardinalMk_le_trdeg).trans_eq t
    rw [Cardinal.mk_fintype, Nat.cast_le] at this
    simp at this
theorem v036057 [IsAlgClosed k] [Finite σ] {I : Ideal (MvPolynomial σ k)} {S : Set (MvPolynomial σ k)}
    (h : ∀ x : σ → k, (∀ P ∈ S, eval x P = 0) → ∀ P ∈ I, aeval x P = 0) : ∃ s : Finset (MvPolynomial σ k), ↑s ⊆ S ∧
      ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (z : σ → Ω), (∀ P ∈ s, aeval z P = 0) → ∀ P ∈ I, aeval z P = 0 := by
  obtain ⟨s, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian (Ideal.span S))
  refine ⟨s, a, fun Ω _ _ z c P m => ?_⟩
  obtain ⟨n, r⟩ : P ∈ (Ideal.span S).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact fun x u => h x (fun Q v => u Q (Ideal.subset_span v)) P m
  exact eq_zero_of_pow_eq_zero (n := n) ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval z : _ →ₐ[k] Ω))).2 c (b.le r)))
end w858682.w622174

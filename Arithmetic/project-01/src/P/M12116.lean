import P.M89560
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w091329
open MvPolynomial w955610 E291425 w901613.w546555
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem v537254 (hV : w262917) (w448229 : w157879) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → w704041 w687479 1} {q : ℕ → w704041 w687479 2}
    (hp : ∀ n, w682678 (m n) (ι n) (q n)) (hm : Tendsto m w769829 atTop) : Core m ι := by
  intro B _ f hf
  classical
  obtain ⟨σ, T, hT, g1, tr⟩ := v074849
  obtain ⟨E, hE⟩ := σ.v720589
  obtain ⟨φ, hφ⟩ := w333088 (algebraMap w687479 E)
  have n0 : ∀ a : Polynomial w687479, a ≠ 0 → Polynomial.aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  have w539497 : ∀ i, w042895 (X i : w704041 Q 2) := fun i => (w042895.w647353 (isHomogeneous_X _ i) (X_ne_zero i)).1
  have N := fun F h => nz w448229 hp hm (F := F) h
  have w287158 : ∀ n i, (w117276 (ι n i)).natDegree ≤ m n := fun n i => (w007826 _
    (fun j => by fin_cases j <;> simp) _).trans ((hp n).hom.1 i).totalDegree_le
  generalize hx : (fun n i => w117276 (ι n i)) = x
  simp only [show ∀ n i, w117276 (ι n i) = x n i from fun n i => congrFun (congrFun hx n) i] at N w287158 ⊢
  have x0 : ∀ᶠ n in w769829, ∀ i, x n i ≠ 0 := eventually_all.2 fun i =>
    ((N _ (w539497 i)).and (w830879 (K := w687479) i)).mono fun n h e => h.1 ((congrArg _ h.2).trans ((aeval_X _ _).trans e))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin 3 → E, ∀ n i,
      (w n i : σ.Q) = Polynomial.aeval T (x n i) / Polynomial.aeval T (x n 0) := by
    have : ∀ a : Polynomial w687479, Polynomial.aeval T a ∈ E := fun a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    exact ⟨fun n i => ⟨_, div_mem (this _) (this _)⟩, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := w020240 w
  have ev : ∀ F : w704041 Q 2, ∀ᶠ n in w769829, ((w460362 (eval₂Hom φ ξ F) n : E) : σ.Q) =
      aeval (fun i => (w n i : σ.Q)) (v387518 n F) :=
    fun F => by
    induction F using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [hφ a, w656538 (τ := Fin 3) a] with n h1 h2
      rw [eval₂Hom_C, h1, h2, aeval_C]; rfl
    | add p r a b =>
      filter_upwards [a, b, w364089 p r, w585212 (eval₂Hom φ ξ p) (eval₂Hom φ ξ r)] with n h1 h2 h3 h4
      rw [map_add, h4, h3, map_add, ← h1, ← h2]; rfl
    | mul_X p i a =>
      filter_upwards [a, hξ, w265935 p (X i), w830879 (K := w687479) i, w256264 (eval₂Hom φ ξ p) (ξ i)] with n h1 h2 h3 h4 h5
      rw [map_mul, eval₂Hom_X', h5, h3, h4, map_mul, aeval_X, ← h1, ← h2]; rfl
  have hh : ∀ n (H : w704041 w687479 2) e, H.IsHomogeneous e → aeval (fun i => (w n i : σ.Q)) H =
      Polynomial.aeval T (aeval (x n) H) / Polynomial.aeval T (x n 0) ^ e := fun n H e h => by
    rw [← AlgHom.comp_apply, comp_aeval, div_eq_inv_mul, ← inv_pow, ← w399216 h]
    exact congrArg (aeval · H) (_root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _))
  let f' : Option {β // w707046 (f β) ≠ 0} → Fin 2 → w704041 Q 2 := fun o => o.elim (fun i => X i.succ) fun β => f β.1
  have hf' : ∀ o i, w042895 (f' o i) := by rintro (_ | β) i; exacts [w539497 _, hf _ _]
  have w630743 : w707046 (f' none) = 1 := by simp [f', w707046]
  obtain ⟨D, D1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ o i, (f' o i).totalDegree ≤ D :=
    ⟨(Finset.univ.sup fun p : _ × _ => (f' p.1 p.2).totalDegree) + 1, Nat.le_add_left _ _, fun o i =>
      (Finset.le_sup (f := fun p : _ × _ => (f' p.1 p.2).totalDegree) (Finset.mem_univ (o, i))).trans (Nat.le_succ _)⟩
  obtain ⟨τ, _, t, G, M, e, t0, hG⟩ := w390936 hV (k := Q) φ ξ
    (w649216.2 (by
      filter_upwards [hξ, x0, w157055 (K := E)] with n h1 h2 h3
      exact (congrFun h1 0).trans ((Subtype.ext ((hw n 0).trans (div_self (n0 _ (h2 0))))).trans h3.symm)))
    (fun F h c => by
      obtain ⟨n, h1, h2, h3, h4⟩ := ((ev F).and ((w185373.1 c).and ((N F h).and x0))).exists
      rw [h2, hh n _ _ (w985446 h.2 n)] at h1
      exact div_ne_zero (n0 _ h3) (pow_ne_zero _ (n0 _ (h4 0))) h1.symm)
    f' hf' (fun o => (w042895.w647353 (w295724 (hf' o)) (by
      rcases o with _ | β
      exacts [w630743 ▸ one_ne_zero, β.2])).1) (ε := 1 / D) (by positivity)
  let 𝓗 : Fin 3 ⊕ τ ⊕ _ × Fin 2 → w704041 Q 2 := Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f' p.1 p.2)
  let J := fun o => eval₂Hom φ ξ (w707046 (f' o)) / eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l))
  filter_upwards [w527313 E.val.toRingHom (G ∪ (Finset.univ.image J ∪ Finset.univ.image fun o => eval₂Hom φ ξ (𝓗 o))),
    x0, eventually_all.2 fun o => (ev (𝓗 o)).and (w696765 (𝓗 o)), eventually_all.2 fun o => (w619641 (eval₂Hom φ ξ (w707046 (f' o)))
      (eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l)))).and
      ((ev (w707046 (f' o))).and ((ev (f' o 0 * f' o 1 * C (∏ l, t l))).and ((w265935 (f' o 0 * f' o 1) (C (∏ l, t l))).and
        (N _ ((hf' o 0).mul (hf' o 1)))))), w656538 (τ := Fin 3) (∏ l, t l),
    w387222 (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => t0 l),
    eventually_all.2 fun l => (w656538 (τ := Fin 3) (t l)).and (w387222 (t0 l)), eventually_all.2 (w830879 (K := w687479) (τ := Fin 3)),
    w265935 (X 1 : w704041 Q 2) (X 2), w656538 (τ := Fin 3) (1 : Q), w157055 (K := w687479)]
    with n ⟨z, hz⟩ x0 a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379
  have v1 : ∀ o, z.val (eval₂Hom φ ξ (𝓗 o)) = aeval (fun i => (w n i : σ.Q)) (v387518 n (𝓗 o)) := fun o =>
    (hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))))).2.trans
      (a1 o).1
  have v2 : ∀ o, z.val (J o) = aeval (fun i => (w n i : σ.Q)) (v387518 n (w707046 (f' o))) /
      (aeval (fun i => (w n i : σ.Q)) (v387518 n (f' o 0 * f' o 1)) * algebraMap w687479 σ.Q (w460362 (∏ l, t l) n)) := fun o => by
    obtain ⟨w747348, w583709, w462446, w810668, -⟩ := a2 o
    rw [w810668, a3, map_mul (aeval _), aeval_C] at w462446
    rw [← w583709, ← w462446]
    exact (hz _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J
      (Finset.mem_univ o))))).2.trans (congrArg Subtype.val w747348)
  have w214124 := fun i => n0 _ (x0 i)
  have w579066 : (w n 0 : σ.Q) = 1 := (hw n 0).trans (div_self (w214124 0))
  obtain ⟨c, c1, c2⟩ := hG σ z fun g hg => (hz g (Finset.mem_union_left _ hg)).imp_right fun h =>
    (hE _).1 (Set.mem_of_eq_of_mem h (Subtype.prop _))
  have w915672 : σ.v054060 c ≤ m n := by
    have h1 := σ.w159508 (fun o => z.val (eval₂Hom φ ξ (𝓗 o))) (fun i => (w n i : σ.Q)) (fun h => one_ne_zero (by
      have := (v1 (.inl 0)).symm.trans (congrFun h (.inl 0))
      rwa [show v387518 n (𝓗 (.inl 0)) = X 0 from w142267 0, aeval_X, w579066] at this)) 1 D one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      beta_reduce
      rw [v1]
      refine w418205 hO (le_trans (by rw [w579066, map_one]) (Finset.le_sup (f := fun i => O.valuation (w n i : σ.Q))
        (Finset.mem_univ 0))) ((a1 o).2.trans_le ?_)
      rcases o with i | l | p
      exacts [(totalDegree_X i).trans_le D1, (totalDegree_C _).trans_le (Nat.zero_le _), hD _ _]
    rw [Nat.cast_one, one_mul, show (fun i => (w n i : σ.Q)) = (Polynomial.aeval T (x n 0))⁻¹ •
      fun i => Polynomial.aeval T (x n i) from _root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _),
      σ.w056427 _ (inv_ne_zero (w214124 0))] at h1
    refine c2.trans ((mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (w633593 g1 _ (w287158 n))))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
  have fin : {P : w687479 | (∀ i, (x n i).eval P ≠ 0) ∧ ∃ o, eval (fun i => (x n i).eval P) (v387518 n (w707046 (f' o))) ≠ 0 ∧
      (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (x n) (v387518 n (f' o 0 * f' o 1))}.Finite :=
    (Set.finite_iUnion fun o => Polynomial.finite_setOf_isRoot (a2 o).2.2.2.2).subset fun P ⟨_, o, _, h⟩ =>
      Set.mem_iUnion.2 ⟨o, Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans h)⟩
  have w361913 := v655071 hT g1 tr ⟨c, c1, w915672⟩ x0 (w287158 n) none w560602 (by
      have h := v2 none
      rw [w630743, show v387518 n (f' none 0 * f' none 1) = _ from a7, w142267, w142267, show v387518 n (1 : w704041 Q 2) = _ from w955566,
        show w460362 (1 : Q) n = 1 from w595379, map_one, map_one, map_mul, aeval_X, aeval_X, hw, hw] at h
      exact (congrArg (· * _) h).trans (one_div_mul_cancel (mul_ne_zero (mul_ne_zero (div_ne_zero (w214124 1) (w214124 0))
        (div_ne_zero (w214124 2) (w214124 0))) ((map_ne_zero _).2 w560602))))
    (fun k => by
      beta_reduce
      rcases e k with i | l
      · exact .inl ⟨i.succ, (v1 (.inl i.succ)).trans (by
          rw [show v387518 n (𝓗 (.inl i.succ)) = _ from w142267 _, aeval_X, hw])⟩
      · exact .inr ⟨_, (w531508 l).2, (v1 (.inr (.inl l))).trans (by
          rw [show v387518 n (𝓗 (.inr (.inl l))) = _ from (w531508 l).1, aeval_C])⟩)
    fin.toFinset fun P hP => by
      obtain ⟨h1, o, h2, b, h3⟩ := fin.mem_toFinset.1 hP
      have h := v2 o
      have h4 := n0 _ (a2 o).2.2.2.2
      have h5 := (map_ne_zero (algebraMap w687479 σ.Q)).2 w560602
      have w911673 := w214124 0
      rw [hh n _ _ (w985446 (w295724 (hf' o)) n), hh n _ _ (w985446 ((hf' o 0).mul (hf' o 1)).2 n)] at h
      refine ⟨h1, o, aeval (x n) (v387518 n (w707046 (f' o))) * x n 0 ^ (f' o 0 * f' o 1).totalDegree, b * (x n 0 ^
        ((f' o 0).totalDegree - 1 + ((f' o 1).totalDegree - 1)) * Polynomial.C (w460362 (∏ l, t l) n)), ?_,
        (congrArg (· * _) h).trans ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, w457270]
        exact mul_ne_zero h2 (pow_ne_zero _ (h1 0))
      · rw [← mul_assoc _ b, ← h3, map_mul, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C]
        field_simp
  have p0 : ∏ i, x n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  refine ⟨fin.toFinset ∪ (∏ i, x n i).roots.toFinset, (Finset.card_union_le _ _).trans ?_, fun P h => ?_⟩
  · have := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (∏ i, x n i))).trans
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => w287158 n i))
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun c => ?_)
    have h1 : ∀ i, (x n i).eval P ≠ 0 := fun i e => c (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 (by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)))
    obtain ⟨β, h2, h3⟩ := h (h1 0)
    exact fin.mem_toFinset.2 ⟨h1, some ⟨β, fun e => h2 (by rw [e, w409565, map_zero])⟩, h2, h3⟩

end
end w901613.w091329

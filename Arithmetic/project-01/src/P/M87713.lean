import P.M28273
set_option autoImplicit false

namespace w901613.C
open E291425 Polynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [w030724 k Φ]
  [Field E] [Algebra k E] [w030724 k E] [Field L] [Algebra k L] [w030724 k L]

def w799124 (O : w877358 k Φ) (a : Φ) : Prop := ∀ v, v ≠ O → v.w961495 a 0
structure w014574 (O : w877358 k Φ) (x : Φ) : Prop where
  reg : w799124 O x
  neg : O.v121985 x < 0
  min : ∀ a, w799124 O a → O.v121985 a < 0 → O.v121985 a ≤ O.v121985 x
variable {O : w877358 k Φ} {a x : Φ}

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w016844 (v : w877358 k Φ) {n : ℤ} (hn : n ≤ 0) : v.w961495 a n ↔ n ≤ v.v121985 a :=
  v.w520643.trans ⟨fun h => h.elim (fun e => by simpa [e] using hn) id, .inr⟩
theorem w799124.w445574 (h : w799124 O a) : (v957260 k a : ℤ) = max (-O.v121985 a) 0 := by
  rw [← w710257, finsum_eq_single _ O fun v w573381 => max_eq_right (neg_nonpos.2 ((w016844 v le_rfl).1 (h v w573381)))]
theorem w799124.const (h : w799124 O a) (h0 : 0 ≤ O.v121985 a) : ∃ c : k, a = algebraMap k Φ c := by
  by_contra e
  have h1 := v625252 (v941678.2 (not_exists.1 e))
  have h2 := h.w445574
  omega
omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w799124.w255389 (h : w799124 O x) (α β : k) : w799124 O (α • x + algebraMap k Φ β) :=
  fun v w573381 => ((h v w573381).smul α).add (v.w133803 β)
theorem w014574.v957874 (h : w014574 O x) (ha : w799124 O a) (h1 : O.v121985 x ≤ O.v121985 a) : ∃ α β : k, a = α • x + algebraMap k Φ β := by
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  obtain ⟨α, hα⟩ := O.w280025 (u := a * x⁻¹) (by
    simpa using ((O.w271392 a).mono h1).mul (O.w271392 x⁻¹))
  have h2 := hα.mul (O.w271392 x)
  rw [sub_mul, inv_mul_cancel_right₀ x0, ← Algebra.smul_def, w016844 _ (by have := h.neg; omega)] at h2
  have h3 : w799124 O (a - α • x) := fun v w573381 => (ha v w573381).v121055 ((h.reg v w573381).smul α)
  obtain ⟨β, e⟩ := h3.const (by_contra fun n => by have := h.min _ h3 (not_le.1 n); omega)
  exact ⟨α, β, by rw [← e, add_sub_cancel]⟩
omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w014574.w255389 (h : w014574 O x) {α : k} (hα : α ≠ 0) (β : k) :
    w014574 O (α • x + algebraMap k Φ β) ∧ O.v121985 (α • x + algebraMap k Φ β) = O.v121985 x := by
  have h1 := (w016844 O h.neg.le).1 (((O.w271392 x).smul α).add ((O.w133803 β).mono h.neg.le))
  have h2 : O.v121985 (α • x + algebraMap k Φ β) < 0 := by_contra fun n => by
    have h3 := (((w016844 O le_rfl).2 (not_lt.1 n)).v121055 (O.w133803 β)).smul α⁻¹
    rw [add_sub_cancel_right, inv_smul_smul₀ hα, w016844 O le_rfl] at h3
    exact h3.not_gt h.neg
  exact ⟨⟨h.reg.w255389 α β, h2, fun a b c => (h.min a b c).trans h1⟩, (h.min _ (h.reg.w255389 α β) h2).antisymm h1⟩
omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w152175 (h : w799124 O a) (h0 : O.v121985 a < 0) : ∃ x, w014574 O x ∧ O.v121985 a ≤ O.v121985 x := by
  obtain ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ x, w799124 O x ∧ n < 0 ∧ O.v121985 x = n)
    ⟨0, fun _ ⟨_, _, e, _⟩ => e.le⟩ ⟨_, a, h, h0, rfl⟩
  exact ⟨x, ⟨h1, h2, fun b c d => h3 _ ⟨b, c, d, rfl⟩⟩, h3 _ ⟨a, h, h0, rfl⟩⟩

theorem w014574.v896483 (h : w014574 O x) {m n : ℕ} (hm : -(m : ℤ) ≤ O.v121985 x) (S : Finset (w877358 k Φ)) (hS : O ∉ S)
    (hn : m * n < S.card) : ∃ V : Finset k, n < V.card ∧ ∀ c ∈ V, ∃ v ∈ S, v.w961495 (x - algebraMap k Φ c) 1 := by
  classical
  choose! c hc using fun v (w573381 : v ∈ S) => v.w280025 (h.reg v fun e => hS (e ▸ w573381))
  refine ⟨S.image c, Nat.lt_of_mul_lt_mul_left (hn.trans_le (Finset.card_le_mul_card_image S m fun b _ => ?_)),
    fun b hb => (Finset.mem_image.1 hb).elim fun v e => ⟨v, e.1, by rw [← e.2]; exact hc v e.1⟩⟩
  obtain ⟨h1, h2⟩ := h.w255389 one_ne_zero (-b)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  have h0 : x - algebraMap k Φ b ≠ 0 := fun e => by simpa [e] using h1.neg
  obtain ⟨T, t1, t2⟩ := w881394 (k := k) (x - algebraMap k Φ b)
  have h3 := Finset.card_le_card (show S.filter (c · = b) ⊆ T from fun v w573381 => by
    obtain ⟨e1, rfl⟩ := Finset.mem_filter.1 w573381
    exact (t1 v).2 ((v.v364476 h0).1 (hc v e1)))
  have h4 := Finset.card_nsmul_le_sum T _ (1 : ℤ) fun v w573381 => (t1 v).1 w573381
  rw [t2, h1.reg.w445574, h2, nsmul_one] at h4
  omega

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w751057 (W : w877358 k Φ) {ι : Type} (s : Finset ι) (ρ : ι → Φ) (n : ι → ℤ) (h : ∀ i, n i ≤ 0 ∧ W.w961495 (ρ i) (n i)) :
    ∀ j, W.w961495 ((∏ i ∈ s, (X - C (ρ i))).coeff j) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [W.w520859, W.w874764 _]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine w877358.w961495.v121055 ?_ ((h i).2.mul (ih j))
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact W.w874764 _
    · rw [coeff_X_mul]; exact (ih j).mono (by have := (h i).1; omega)

theorem w790315 {M : Type} [Field M] [Algebra k M] [w030724 k M] (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) :
    v857391 (ψ.comp φ) = v857391 ψ * v857391 φ := by
  obtain ⟨t, h1, -⟩ := w030724.out (k := k) (Φ := E)
  have h2 := w586038 (k := k) ![t, 1] 0 1
  have h3 := v625252 h1
  have h4 := (w388556 (ψ.comp φ) ![t, 1]).symm.trans (w388556 ψ fun i => φ (![t, 1] i))
  rw [w388556 φ, ← mul_assoc] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at h2
  exact_mod_cast mul_right_cancel₀ (by omega) h4

theorem w452578 (φ : E →ₐ[k] L) {O : w877358 k L} {x : L} (h : w799124 O x) (h0 : O.v121985 x ≤ 0) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ v857391 φ ∧ p.eval₂ (φ : E →+* L) x = 0 ∧
      (∀ q : E[X], q.degree < p.degree → q.eval₂ (φ : E →+* L) x = 0 → q = 0) ∧
      ∀ j, w799124 (v163401 φ O) (p.coeff j) ∧ O.v121985 x ≤ (v163401 φ O).v121985 (p.coeff j) := by
  classical
  letI : Algebra E L := (φ : E →+* L).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have e0 : Module.finrank E L = v857391 φ :=
    Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ w470525 φ)
  have hx : IsIntegral E x := .of_finite E x
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  let j : E →ₐ[k] M := IsScalarTower.toAlgHom k E M
  haveI : w030724 k M := by
    obtain ⟨t, h1, -⟩ := w030724.out (k := k) (Φ := E)
    have := (w230711 (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, w091061 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact w230711.2
  have sp : ((minpoly E x).map (algebraMap E M)).Splits := by
    rw [← minpoly.algebraMap_eq (algebraMap L M).injective]
    exact Normal.splits inferInstance _
  have e1 := sp.eq_prod_roots_of_monic ((minpoly.monic hx).map _)
  have e2 := (card_roots' ((minpoly E x).map (algebraMap E M))).trans (natDegree_map_le.trans (minpoly.natDegree_le x))
  have w694113 : ∀ ρ ∈ ((minpoly E x).map (algebraMap E M)).roots, ∃ ψ : L →ₐ[k] M, ψ x = ρ ∧ ψ.comp φ = j := fun ρ hρ => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := ρ) (y := algebraMap L M x) (.of_finite E _) (by
      rw [minpoly.algebraMap_eq (algebraMap L M).injective, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hρ)
    exact ⟨((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k, hσ,
      AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes⟩
  obtain ⟨n, ρ, w033666⟩ : ∃ (n : ℕ) (ρ : Fin n → M), ((minpoly E x).map (algebraMap E M)).roots = Finset.univ.val.map ρ := by
    induction ((minpoly E x).map (algebraMap E M)).roots using Quotient.inductionOn with
    | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  rw [w033666] at e1 e2 w694113
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin, e0] at e2
  choose ψ p1 p2 using fun i => w694113 _ (Multiset.mem_map_of_mem ρ (Finset.mem_univ_val i))
  have key : ∀ (W : w877358 k M) i, W.w961495 (j ((minpoly E x).coeff i))
      (∑ l, if v163401 (ψ l) W = O then v498322 (ψ l) W * O.v121985 x else 0) := fun W i => by
    have h1 := w751057 W Finset.univ ρ (fun l => if v163401 (ψ l) W = O then v498322 (ψ l) W * O.v121985 x else 0) (fun l => by
      rw [← p1]
      split_ifs with e
      · exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, (w369757 _ _ _ _).2 (e ▸ O.w271392 x)⟩
      · exact ⟨le_rfl, (w514457 _ _ _).2 (h _ e)⟩) i
    rw [Multiset.map_map] at e1
    rwa [show ∏ l, (X - C (ρ l)) = _ from e1.symm, coeff_map] at h1
  have w398963 : ∀ l W, v163401 (ψ l) W = O → v163401 j W = v163401 φ O := fun l W e => by rw [← p2 l, w113080, e]
  refine ⟨_, minpoly.monic hx, minpoly.irreducible hx, e0 ▸ minpoly.natDegree_le x, minpoly.aeval E x,
    fun q a b => by_contra fun c => (minpoly.degree_le_of_ne_zero E x c b).not_gt a, fun i => ⟨fun v w573381 => ?_, ?_⟩⟩
  · obtain ⟨W, rfl⟩ := w318696 j v
    have h1 := key W i
    rwa [Finset.sum_eq_zero fun l _ => if_neg fun e => w573381 (w398963 l W e), w514457] at h1
  have h1 : ∑ W ∈ v288850 j (v163401 φ O), ∑ l, (if v163401 (ψ l) W = O then v498322 (ψ l) W * O.v121985 x else 0) ≤
      ∑ W ∈ v288850 j (v163401 φ O), v498322 j W * (v163401 φ O).v121985 ((minpoly E x).coeff i) :=
    Finset.sum_le_sum fun W hW => by
      rw [← w324934.1 hW, ← w732177]
      refine (w016844 W (Finset.sum_nonpos fun l _ => ?_)).1 (key W i)
      split_ifs
      exacts [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, le_rfl]
  have h2 : ∀ l, ∑ W ∈ v288850 j (v163401 φ O), (if v163401 (ψ l) W = O then v498322 (ψ l) W * O.v121985 x else 0) =
      v857391 (ψ l) * O.v121985 x := fun l => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← w104825 (ψ l) O]
    congr 3
    ext W
    simp only [Finset.mem_filter, w324934]
    exact ⟨fun e => e.2, fun e => ⟨w398963 l W e, e⟩⟩
  have h3 : ∑ l, v857391 (ψ l) ≤ v857391 j := Nat.le_of_mul_le_mul_right (by
    rw [Finset.sum_mul]
    simp only [← w790315, p2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ e2) (w470525 φ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.cast_sum, w104825] at h1
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right (Nat.cast_le.2 h3) h0).trans h1) (Nat.cast_pos.2 (w470525 j))

theorem v791119 (φ : E →ₐ[k] L) {O : w877358 k L} {x : L} {z : E} (h : w014574 O x) (h' : w014574 (v163401 φ O) z) :
    O.v121985 x ≤ (v163401 φ O).v121985 z ∧ ((v163401 φ O).v121985 z ≤ O.v121985 x → ∃ (m : ℕ) (α β : ℕ → k), 0 < m ∧ m ≤ v857391 φ ∧
      (m = 1 → v857391 φ = 1) ∧ x ^ m + ∑ i ∈ Finset.range m, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 ∧
      (∀ α' β' : ℕ → k, ∑ i ∈ Finset.range m, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
        ∀ i < m, α' i = 0 ∧ β' i = 0) ∧
      ∀ c : k, c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i = 0 → ∑ i ∈ Finset.range m, α i * c ^ i ≠ 0) := by
  obtain ⟨p, p1, p2, w042049, w182631, w682313, w734003⟩ := w452578 φ h.reg h.neg.le
  have w370229 := O.w865027 h.neg.ne
  have m0 := p2.natDegree_pos
  have le : O.v121985 x ≤ (v163401 φ O).v121985 z := by_contra fun n => by
    obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k E) p).1 ((lifts_iff_coeff_lifts p).2 fun i =>
      ((w734003 i).1.const (by_contra fun e => n ((w734003 i).2.trans (h'.min _ (w734003 i).1 (not_le.1 e))))).imp fun _ => Eq.symm)
    refine w370229 ⟨q, fun e => p1.ne_zero (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [eval₂_map, φ.comp_algebraMap] at w182631
  refine ⟨le, fun ge => ?_⟩
  choose α β e using fun i => h'.v957874 (w734003 i).1 (ge.trans (w734003 i).2)
  have w544947 : ∀ α' β' : ℕ → k, ∑ i ∈ Finset.range p.natDegree, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
      ∀ i < p.natDegree, α' i = 0 ∧ β' i = 0 := fun α' β' r i hi => by
    have h1 := congrArg (coeff · i) (w682313 (∑ i ∈ Finset.range p.natDegree, C (α' i • z + algebraMap k E (β' i)) * X ^ i)
      (by rw [Finset.sum_range, degree_eq_natDegree p1.ne_zero]; exact degree_sum_fin_lt _)
      (by simpa [eval₂_finset_sum] using r))
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hi, if_true, coeff_zero] at h1
    have h2 : α' i = 0 := by_contra fun n => by simpa [h1] using (h'.w255389 n (β' i)).1.neg
    exact ⟨h2, by simpa [h2] using h1⟩
  have rel : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 := by
    rw [p1.as_sum] at w182631
    simpa [eval₂_finset_sum, e] using w182631
  refine ⟨_, α, β, m0, w042049, fun e1 => ?_, rel, w544947, fun c r r' => ?_⟩
  · rw [e1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at rel
    have a0 : α 0 ≠ 0 := fun n => by simpa [n, h.neg.ne] using congrArg O.v121985 rel
    obtain ⟨-, a2⟩ := h'.w255389 a0 (β 0)
    have a3 : ∀ w, w.v121985 x = v498322 φ w * (v163401 φ w).v121985 (α 0 • z + algebraMap k E (β 0)) := fun w => by
      rw [← w732177, map_add, map_smul, φ.commutes, ← rel, w877358.v755959]
    have w560602 := a3 O
    rw [a2, ← le.antisymm ge, eq_comm, mul_eq_right₀ h.neg.ne] at w560602
    rw [← w104825 φ (v163401 φ O), Finset.sum_eq_single_of_mem O (w324934.2 rfl) fun w hw n => ?_]
    · exact_mod_cast w560602
    have w531508 := (w016844 w le_rfl).1 (h.reg w n)
    rw [a3, w324934.1 hw, a2] at w531508
    exact absurd (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (w744465 φ w)) h'.neg) w531508.not_gt
  · have h1 : p.IsRoot (algebraMap k E c) := by
      have h2 := congrArg (algebraMap k E) r
      have h3 := congrArg (fun t => z * algebraMap k E t) r'
      rw [IsRoot, p1.as_sum]
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, Finset.mul_sum, mul_zero] at h2 h3
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, e, add_mul, Finset.sum_add_distrib,
        Algebra.smul_def, mul_comm _ z, mul_assoc, h3, zero_add, h2]
    rw [← eq_of_monic_of_associated (monic_X_sub_C _) p1
      ((irreducible_X_sub_C _).associated_of_dvd p2 (dvd_iff_isRoot.2 h1))] at w182631
    exact v941678.1 w370229 c (by simpa [sub_eq_zero] using w182631)

end
end w901613.C

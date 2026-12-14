import P.M45289
set_option autoImplicit false

namespace w675311.E
open Filter w341306 w341306.w618655

theorem v575289.v908000 {K : Type} [Field K] {c p : ℕ} (q : Fin c → ℕ) (z : ∀ h, Fin (q h) → K) (t : ∀ h, Fin p → Fin (q h) → K) :
    ∃ (Q : ℕ) (Z : Fin Q → K) (T : Fin c → Fin Q → Fin p → K), (∀ l, ∃ h i, Z l = z h i) ∧ (∀ h l, T h l ≠ 0 → ∃ i, Z l = z h i ∧ T h l = fun a => t h a i) ∧
      ∀ h a (F : K → K), ∑ l, T h l a * F (Z l) = ∑ i, t h a i * F (z h i) := by
  obtain ⟨Q, ⟨ε⟩⟩ := Finite.exists_equiv_fin (Σ h, Fin (q h))
  refine ⟨Q, fun l => z (ε.symm l).1 (ε.symm l).2, fun h l a => if (ε.symm l).1 = h then t (ε.symm l).1 a (ε.symm l).2 else 0, fun l => ⟨_, _, rfl⟩, fun h l n => ?_, fun h a F => ?_⟩
  · by_cases e : (ε.symm l).1 = h
    · subst e
      exact ⟨_, rfl, funext fun a => if_pos rfl⟩
    · exact (n (funext fun a => if_neg e)).elim
  · refine (ε.symm.sum_comp fun x => (if x.1 = h then t x.1 a x.2 else 0) * F (z x.1 x.2)).trans ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single h (fun h' _ n => by simp [n]) (by simp)]
    simp

theorem w703494 : v119115 → w990209 → v651840 → w687482 := by
  intro o e ex ι K _ _ _ p m y τ π top w465623 w837908 h
  classical
  obtain ⟨q₀, ξ, δ, tb, e1, e2⟩ := ex K p τ (top ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range y)) w465623
  choose q z t h1 h2 h3 using fun O : {O : ValuationSubring K // Over ℚ O} => h O.1 O.2
  let g : ∀ O, Fin (p + 1) × (Fin m → Fin (q O)) → K := fun O w => v122109 τ w.1 * w668941 π fun s a => t O a (w.2 s)
  obtain ⟨s₁, w456038⟩ := o.w952221 K _ (Set.range (algebraMap ℚ K)) (fun O => Set.range (g O)) (fun O => Set.finite_range _) fun O u =>
    ⟨⟨O, fun a => u ⟨a, rfl⟩⟩, Set.range_subset_iff.2 fun w => h3 _ w.1 w.2⟩
  obtain ⟨s₂, w475049⟩ := o.w952221 K _ (Set.range (algebraMap ℚ K) ∪ Set.range y) (fun O => Set.range (g O) ∪ (Set.range (z O) ∪ Set.range fun i => (z O i)⁻¹))
    (fun O => (Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))) fun O u => by
      have v := fun i => (h1 ⟨O, fun a => u (.inl ⟨a, rfl⟩)⟩ i).2 fun i => u (.inr ⟨i, rfl⟩)
      exact ⟨⟨O, fun a => u (.inl ⟨a, rfl⟩)⟩, Set.union_subset (Set.range_subset_iff.2 fun w => h3 _ w.1 w.2) (Set.union_subset
        (Set.range_subset_iff.2 fun i => (O.valuation_le_one_iff _).1 (v i).le)
        (Set.range_subset_iff.2 fun i => (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans ((congrArg _ (v i)).trans inv_one)).le))⟩
  obtain ⟨c, ε, hε⟩ : ∃ (c : ℕ) (ε : Fin c → {O : ValuationSubring K // Over ℚ O}), ∀ O ∈ s₁ ∪ s₂, ∃ h, ε h = O :=
    ⟨_, fun h => (s₁ ∪ s₂).equivFin.symm h, fun O u => ⟨(s₁ ∪ s₂).equivFin ⟨O, u⟩, by simp⟩⟩
  obtain ⟨Q, Z, T, m1, w066881, w894543⟩ := v575289.v908000 (fun h => q (ε h)) (fun h => z (ε h)) fun h => t (ε h)
  have w136914 : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have w482155 : ∀ (O : ValuationSubring K) h, Set.range (g (ε h)) ⊆ O → ∀ u : Option (Fin p) × (Fin m → Fin Q), 1 ≤ O.valuation (w439204 (u.1.elim 1 τ * w668941 π (T h ∘ u.2))) := by
    intro O h r u
    unfold w439204
    split_ifs with n
    · exact (map_one _).ge
    refine w136914 O _ (inv_ne_zero n) ?_
    have nz : ∀ s, T h (u.2 s) ≠ 0 := fun s w => n (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun I _ => mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ s) (congrFun w _))))
    choose I _ hI using fun s => w066881 h _ (nz s)
    obtain ⟨i, w070244⟩ : ∃ i, v122109 τ i = u.1.elim 1 τ := by
      rcases u with ⟨_ | a, _⟩
      exacts [⟨0, rfl⟩, ⟨a.succ, rfl⟩]
    rw [inv_inv, ← w070244, show T h ∘ u.2 = fun s a => t (ε h) a (I s) from funext hI]
    exact r ⟨(i, I), rfl⟩
  have z0 : ∀ l, Z l ≠ 0 := fun l => let ⟨h, i, w⟩ := m1 l; w.trans_ne (h1 (ε h) i).1
  have c1 := e.w586143 Unit _ K c (fun _ => 0) (fun h (u : Option (Fin p) × (Fin m → Fin Q)) => w439204 (u.1.elim 1 τ * w668941 π (T h ∘ u.2))) (fun _ _ => 0) fun O v _ => by
    obtain ⟨j, u, r⟩ := w456038 O (Set.range_subset_iff.2 v)
    obtain ⟨h, rfl⟩ := hε j (Finset.mem_union_left _ u)
    exact ⟨h, fun k _ => w482155 O h r k⟩
  have c2 := e.w586143 ι _ K c y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin Q) => w439204 (u.1.elim 1 τ * w668941 π (T h ∘ u.2)))
      fun l : Fin Q ⊕ Fin Q => w407273 (T h (l.elim id id)) (l.elim Z fun l => (Z l)⁻¹)) (fun _ _ => 0) fun O v w => by
    obtain ⟨j, u, r⟩ := w475049 O (Set.union_subset (Set.range_subset_iff.2 v) (Set.range_subset_iff.2 w))
    obtain ⟨h, rfl⟩ := hε j (Finset.mem_union_right _ u)
    refine ⟨h, fun k _ => ?_⟩
    rcases k with k | l
    · exact w482155 O h (Set.subset_union_left.trans r) k
    show 1 ≤ O.valuation (w407273 _ _)
    unfold w407273
    split_ifs with n
    · exact (map_one _).ge
    obtain ⟨i, w070244, -⟩ := w066881 h _ n
    rcases l with l | l
    · exact w136914 O (Z l) (z0 l) (r (.inr (.inr ⟨i, congrArg _ w070244.symm⟩)))
    · exact w136914 O (Z l)⁻¹ (inv_ne_zero (z0 l)) (r (.inr (.inl ⟨i, w070244.symm.trans (inv_inv _).symm⟩)))
  have w705934 := fun t => (e.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have w995763 := tb.comp_equiv finSumFinEquiv.symm
  have w022064 := fun l => ((e.sized _ K _ (Z l)).2 (w995763.isAlgebraic_field.isAlgebraic _)).2 (fun a => δ (finSumFinEquiv.symm a)) fun a i =>
    (e2 _ _).trans (if_congr finSumFinEquiv.symm.injective.eq_iff rfl rfl)
  filter_upwards [c1, c2, eventually_ge_atTop (p + q₀), eventually_ge_atTop Q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => w705934 (π I),
    eventually_all.2 fun i => w705934 (ξ i), eventually_all.2 fun l => (w705934 (Z l)).and ((w022064 l).and (eventually_all.2 fun h => eventually_all.2 fun a => w705934 (T h l a)))]
    with b a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379 E
  refine ⟨_, a3, Q, w560602, c, w531508, m, w142267, fun a => finSumFinEquiv (.inl a), ξ ∘ finSumFinEquiv.symm, Z, fun l a => δ (finSumFinEquiv.symm a) (Z l), T, π,
    fun P _ w => (w995763.1.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w, finSumFinEquiv.injective.comp Sum.inl_injective,
    funext fun a => (e1 a).symm.trans (congrArg ξ (finSumFinEquiv.symm_apply_apply _).symm), w837908, a7, fun i => ⟨w995763.1.ne_zero i, w955566 _⟩, fun l => ⟨z0 l, w595379 l⟩, fun h a i => ?_, a1, a2⟩
  refine (w894543 h a fun x => δ (finSumFinEquiv.symm i) x / x).trans ((h2 (ε h) _ a).symm.trans ?_)
  rw [← e1, e2]
  exact if_congr finSumFinEquiv.symm_apply_eq rfl rfl

end w675311.E

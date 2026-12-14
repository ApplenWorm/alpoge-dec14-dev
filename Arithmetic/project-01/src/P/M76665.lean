import P.M19154

noncomputable section
open IntermediateField Set w803620 w740347.w196953.J MvPolynomial
namespace w675311.K.w585574

theorem w189907 {E W C A : Type} [Field E] [AddCommGroup W] [Module E W] [Fintype C] [Fintype A] [DecidableEq C] [DecidableEq A] {m : ℕ}
    (M : MultilinearMap E (fun _ : Fin m => W) E) (B : C ⊕ A → W) (sp : ∀ x, ∃ c : _ → E, x = ∑ o, c o • B o) (n : ∃ x, M x ≠ 0) :
    ∃ (m' : ℕ) (π : (Fin m' → A) → E) (ex : (Fin m' → A) → Fin m → C ⊕ A), π ≠ 0 ∧
      (∀ I i, (Finset.univ.filter fun s => ex I s = .inr i).card = (Finset.univ.filter fun s => I s = i).card) ∧
      ∀ (B' : C ⊕ A → W) (c : A → A → E), (∀ a, B' (.inr a) = ∑ a', c a a' • B (.inr a')) →
        (∀ x, ∃ c : A → E, ∑ a, c a • B (.inr a) = B' (.inl x) - B (.inl x)) → ∀ I, ∑ I', π I' * ∏ s, c (I s) (I' s) = M (B' ∘ ex I) := by
  classical
  let V := Submodule.span E (range fun a => B (.inr a))
  obtain ⟨S, hS, w382937⟩ := Finset.exists_max_image {S : Finset (Fin m) | ∃ x, (∀ s ∈ S, x s ∈ V) ∧ M x ≠ 0} Finset.card ⟨∅, by simpa using n⟩
  obtain ⟨x, x1, w838305⟩ := (Finset.mem_filter.1 hS).2
  have z : ∀ x, (∀ s ∈ S, x s ∈ V) → ∀ s ∉ S, x s ∈ V → M x = 0 := fun x a s b c => by_contra fun d => by
    have := w382937 (insert s S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Finset.forall_mem_insert _ _ _ |>.2 ⟨c, a⟩, d⟩)
    rw [Finset.card_insert_of_notMem b] at this
    omega
  have q : ∀ d x, (∀ s ∈ S, x s ∈ V ∧ d s = 0) → (∀ s, d s ∈ V) → M (d + x) = M x := fun d x a b => by
    rw [M.map_add_univ, Finset.sum_eq_single ∅ (fun T _ t => ?_) (by simp), Finset.piecewise_empty]
    obtain ⟨s, t⟩ := Finset.nonempty_iff_ne_empty.2 t
    by_cases w : s ∈ S
    · exact M.map_coord_zero s ((T.piecewise_eq_of_mem _ _ t).trans (a s w).2)
    · exact z _ (fun s' w' => by by_cases y : s' ∈ T <;> simp [y, b, (a s' w').1]) s w ((T.piecewise_eq_of_mem _ _ t).symm ▸ b s)
  have : ∀ s, ∃ c : _ → E, x s = ∑ o, c o • B o ∧ (s ∈ S → ∀ o, c (.inl o) = 0) := fun s => by
    by_cases w : s ∈ S
    · obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (x1 s w)
      exact ⟨Sum.elim 0 c, by simp [e], fun _ _ => rfl⟩
    · exact (sp (x s)).imp fun c e => ⟨e, fun y => (w y).elim⟩
  choose c c1 c2 using this
  rw [funext c1, M.map_sum] at w838305
  obtain ⟨J, -, j⟩ := Finset.exists_ne_zero_of_sum_ne_zero w838305
  rw [M.map_smul_univ, smul_eq_mul, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at j
  have w630743 : ∀ s : S, ∃ a, J s = .inr a := fun s => by
    cases h : J s with
    | inl o => exact (j.1 s (Finset.mem_univ _) (h ▸ c2 s s.2 o)).elim
    | inr a => exact ⟨a, rfl⟩
  choose I₀ hI using w630743
  have v : ∀ a, B (.inr a) ∈ V := fun a => Submodule.subset_span ⟨a, rfl⟩
  have w367541 : ∀ s ∉ S, ∀ a, J s ≠ .inr a := fun s w a h => j.2 (z _ (fun s' w' => hI ⟨s', w'⟩ ▸ v _) s w (h ▸ v a))
  let M' := (M.domDomRestrict (· ∈ S) fun s => B (J s)).domDomCongr S.equivFin
  refine ⟨_, fun I => M' fun s => B (.inr (I s)), fun I s => if h : s ∈ S then .inr (I (S.equivFin ⟨s, h⟩)) else J s,
    fun h => j.2 (Eq.trans (congrArg M (funext fun s => ?_)) (congrFun h (I₀ ∘ S.equivFin.symm))), fun I i => ?_, fun B' c a b I => ?_⟩
  · by_cases w : s ∈ S <;> simp [w, ← hI]
  · refine (Finset.card_bij (fun s _ => (S.equivFin.symm s).1) (fun s h => by simpa using h) (fun _ _ _ _ h => S.equivFin.symm.injective (Subtype.ext h))
      fun s h => ?_).symm
    by_cases w : s ∈ S
    · exact ⟨S.equivFin ⟨s, w⟩, by simpa [w] using h, by simp⟩
    · simp [w, w367541 s w] at h
  · have := M'.map_sum fun s a => c (I s) a • B (.inr a)
    simp only [M'.map_smul_univ, smul_eq_mul, mul_comm _ (M' _), ← a] at this
    rw [← this, ← sub_add_cancel (B' ∘ _) fun s => if h : s ∈ S then B' (.inr (I (S.equivFin ⟨s, h⟩))) else B (J s)]
    refine (q _ _ (fun s w => ⟨?_, by simp [w]⟩) fun s => ?_).symm
    · simpa only [w, dite_true, a] using V.sum_mem fun a _ => V.smul_mem _ (v a)
    · by_cases w : s ∈ S
      · simp [w]
      · obtain ⟨o, h⟩ : ∃ o, J s = .inl o := by
          cases h : J s with
          | inl o => exact ⟨o, rfl⟩
          | inr a => exact (w367541 s w a h).elim
        simpa only [Pi.sub_apply, Function.comp_apply, w, dite_false, h] using (Submodule.mem_span_range_iff_exists_fun E).2 (b o)

variable {k Ω E τ σ ι : Type} [Field k] [Field Ω] [Field E] [Algebra k Ω] [Algebra Ω E] [Algebra k E] [IsScalarTower k Ω E]

theorem w553883 [DecidableEq σ] [DecidableEq ι] {t : τ → Ω} (ht : IsTranscendenceBasis k t) {O : ValuationSubring E} {u : σ → E} {i : σ} (h : w220459 Ω O u i)
    (θ : τ ⊕ σ ≃ ι) : w220459 k O (Sum.elim (algebraMap Ω E ∘ t) u ∘ θ.symm) (θ (.inr i)) := by
  have tb := (w398686 ht h.1).comp_equiv θ.symm
  refine ⟨tb, by simpa using h.2.1, fun P n v => ?_⟩
  have e : aeval u (bind₁ (Sum.elim (C ∘ t) X ∘ θ.symm) (map (algebraMap k Ω) P)) = aeval (Sum.elim (algebraMap Ω E ∘ t) u ∘ θ.symm) P := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    congr 2
    refine funext (θ.surjective.forall.2 ?_)
    rintro (x | x) <;> simp
  rw [← e]
  refine h.2.2 _ (fun z => n (tb.1 (by rw [← e, z, map_zero, map_zero]))) fun m => ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  obtain ⟨x | x, rfl⟩ := θ.surjective j
  · simp at b
  · obtain rfl : i = x := by simpa using b
    exact v (vars_map _ _ a)

theorem v044035 [CharZero k] (w676138 : w846000) {n r m : ℕ} {z : Fin n → E} {D} {y : Fin r → E} (hz : w387038 (k := k) z D) (hy : IsTranscendenceBasis Ω y)
    {π : (Fin m → Fin n) → E} (w837908 : π ≠ 0) : ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ ∀ O (u : Fin r → E) i D', w220459 Ω O u i → w387038 (k := Ω) u D' →
      ∃ (u' : Fin n → E) (i' : _) (D'' : _), w220459 k O u' i' ∧ u' i' = u i ∧ w387038 (k := k) u' D'' ∧ ∀ I : Fin m' → Fin r, ∃ J : Fin m → Fin n,
        (Finset.univ.filter fun s => J s = i').card = (Finset.univ.filter fun s => I s = i).card ∧
        ∑ I', π' I' * ∏ s, D' (I s) (y (I' s)) = ∑ J', π J' * ∏ s, D'' (J s) (z (J' s)) := by
  classical
  obtain ⟨τ, t, ht⟩ := exists_isTranscendenceBasis' k Ω
  obtain ⟨θ⟩ := Cardinal.eq.1 ((w398686 ht hy).cardinalMk_eq hz.tb)
  have := Fintype.ofInjective _ (θ.injective.comp Sum.inl_injective)
  obtain ⟨D₁, h1, -⟩ := (w676138 k E hz.fg _ _ (w398686 ht hy)).1
  have := h1.tb.isAlgebraic_field
  have ch : ∀ δ : Derivation k E E, (fun a => δ (z a)) = ∑ o, δ (Sum.elim (algebraMap Ω E ∘ t) y o) • fun a => D₁ o (z a) := fun δ =>
    funext fun a => (v113546 h1.dual (.id k E) δ (z a)).trans (by simp)
  obtain ⟨m', π', ex, p, w, q⟩ := w189907 (∑ J, π J • (MultilinearMap.mkPiAlgebra E (Fin m) E).compLinearMap fun s => LinearMap.proj (J s))
    (fun o a => D₁ o (z a)) (fun x => ⟨_, Eq.trans (funext fun a => Eq.trans (by simp [hz.dual])
      (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun b => x b • D b) Finset.univ) (z a)).symm) (ch (∑ b, x b • D b))⟩) (by
      obtain ⟨J, j⟩ := Function.ne_iff.1 w837908
      refine ⟨fun s => Pi.single (J s) 1, ?_⟩
      simpa [MultilinearMap.sum_apply, Pi.single_apply, Finset.prod_ite_zero, ← _root_.funext_iff] using j)
  refine ⟨m', π', p, fun O u i D' d f => ?_⟩
  have d' := w553883 ht d θ
  obtain ⟨D₂, h2, -⟩ := (w676138 k E hz.fg _ _ d'.1).1
  have := h2.tb.isAlgebraic_field
  have du : ∀ o o', D₂ (θ o) (Sum.elim (algebraMap Ω E ∘ t) u o') = if o = o' then 1 else 0 := fun o o' => by simpa using h2.dual (θ o) (θ o')
  refine ⟨_, _, D₂, d', by simp, h2, fun I => ⟨θ ∘ ex I, by simpa using w I i, (q (fun o a => D₂ (θ o) (z a)) (fun a b => D' a (y b)) (fun a => ?_)
    (fun x => ⟨fun a => (D₂ (θ (.inl x)) - D₁ (.inl x)) (y a), Eq.trans ?_ (ch (D₂ (θ (.inl x)) - D₁ (.inl x))).symm⟩) I).trans (by simp [MultilinearMap.sum_apply])⟩⟩
  · rw [show D₂ (θ (.inr a)) = (D' a).restrictScalars k from sub_eq_zero.1 (Derivation.ext (w836126 _ (range (Sum.elim (algebraMap Ω E ∘ t) u ∘ θ.symm)) (forall_mem_range.2
      (θ.surjective.forall.2 fun o => by
        rw [Function.comp_apply, θ.symm_apply_apply, Derivation.sub_apply, du]
        cases o <;> simp [f.dual])))), ch]
    simp
  · rw [Fintype.sum_sum_type]
    exact (add_eq_right.2 (Finset.sum_eq_zero fun x' _ => smul_eq_zero_of_left
      (sub_eq_zero.2 ((du (.inl x) (.inl x')).trans (h1.dual _ (.inl x')).symm)) _)).symm

end w675311.K.w585574

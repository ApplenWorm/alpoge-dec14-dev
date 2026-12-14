import P.M35042
import P.M84790

noncomputable section

open MvPolynomial IntermediateField

namespace w675311.B.w649985

theorem drop (sp : Spec) : v717220 := by
  intro E Ω R R' _ _ _ _ _ _ _ _ _ j fg li n p
  have up : ∀ q (τ : Fin q → E), w995979 n R τ → w995979 n R' (algebraMap E Ω ∘ τ) := fun q τ ⟨m, w, η, a, b⟩ => by
    refine ⟨m, j ∘ w, j ∘ η, top_unique (li.2.1.ge.trans (adjoin_le_iff.2 (Set.range_subset_iff.2 fun r => ?_))), fun i =>
      mono j ?_ (b i)⟩
    · induction (a.ge trivial : r ∈ adjoin E (Set.range w)) using adjoin_induction with
      | mem x h => obtain ⟨i, rfl⟩ := h; exact subset_adjoin _ _ ⟨i, rfl⟩
      | algebraMap x => exact (li.1 x).symm ▸ IntermediateField.algebraMap_mem _ _
      | add x y _ _ s t => exact (map_add j x y).symm ▸ add_mem s t
      | inv x _ s => exact (map_inv₀ j x).symm ▸ inv_mem s
      | mul x y _ _ s t => exact (map_mul j x y).symm ▸ mul_mem s t
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [Subring.subset_closure (.inl ⟨i, (li.1 _).symm⟩), Subring.subset_closure (.inr ⟨i, rfl⟩)]
  have w807418 : ∀ q (τ : Fin q → Ω), w995979 n R' τ → ∃ (B : Subalgebra E Ω) (t : Fin q → B), Algebra.FiniteType E B ∧
      (∀ a, t a = τ a) ∧ ∀ σ : B →ₐ[E] E, w995979 n R (σ ∘ t) := fun q τ ⟨m, w, η, a, b⟩ => by
    choose d c c0 c1 using fun i => (w436465 _ _ _).1 (b i)
    let x : Fin m ⊕ Fin n ⊕ Fin m → R' := Sum.elim w (Sum.elim η fun i => (aeval (Sum.elim (algebraMap Ω R' ∘ τ) η) (c i (d i)))⁻¹)
    obtain ⟨T, fin, h⟩ := sp E Ω R R' j fg li _ Unit x (fun _ => Set.range .inl) fun _ => by rw [← Set.range_comp]; exact a
    let t : Fin q → Algebra.adjoin E (T ∪ Set.range τ) := fun a => ⟨τ a, Algebra.subset_adjoin (.inr ⟨a, rfl⟩)⟩
    refine ⟨_, t, Algebra.FiniteType.adjoin_of_finite (fin.union (Set.finite_range τ)), fun _ => rfl, fun σ => ?_⟩
    obtain ⟨x', g, r⟩ := h _ σ fun _ m => Algebra.subset_adjoin (.inl m)
    have e : ∀ (L : Type) [Field L] (φ : _ →+* L) (z : Fin m ⊕ Fin n ⊕ Fin m → L) (c : MvPolynomial _ ℤ),
        eval₂ φ z (aeval (Sum.elim (C ∘ t) (X ∘ .inr ∘ .inl)) c) = aeval (Sum.elim (φ ∘ t) (z ∘ .inr ∘ .inl)) c := fun L _ φ z c =>
      (w691979 (eval₂Hom φ z) _ c).trans (congrArg (aeval · c) (_root_.funext (Sum.rec (fun _ => eval₂_C _ _ _) fun _ => eval₂_X _ _ _)))
    refine ⟨m, x' ∘ .inl, x' ∘ .inr ∘ .inl, by rw [Set.range_comp]; exact g (), fun i => (w436465 _ _ _).2 ⟨d i, c i, ?_, ?_⟩⟩
    · have := r (aeval (Sum.elim (C ∘ t) (X ∘ .inr ∘ .inl)) (c i (d i)) * X (.inr (.inr i)) - 1)
      simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_one, e, sub_eq_zero] at this
      exact left_ne_zero_of_mul_eq_one (this (mul_inv_cancel₀ (c0 i)))
    · have := r (∑ k ∈ Finset.range (d i + 1), aeval (Sum.elim (C ∘ t) (X ∘ .inr ∘ .inl)) (c i k) * X (.inl i) ^ k)
      simp only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, e] at this
      exact this (c1 i)
  refine ⟨⟨fun l q τ h => ?_, fun l q τ h => l q _ (up q τ h)⟩, fun τ l h a => by_contra fun tr => ?_⟩
  · obtain ⟨B, t, _, -, k⟩ := w807418 q τ h
    obtain ⟨σ, -⟩ := v749107 (E := E) (B := B) bot_ne_top
    exact l q _ (k σ)
  · obtain ⟨B, t, _, e, k⟩ := w807418 p τ h
    obtain ⟨c, σ, hc⟩ := w788319 (E := E) (t := t a) fun z => tr (e a ▸ z.algHom B.val)
    obtain ⟨m, w, η, g, b⟩ := k σ
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
    refine Nat.not_succ_le_self p (l p (σ ∘ t ∘ a.succAbove) ⟨m, w, η, g, fun i => mono (RingHom.id R) ?_ (b i)⟩)
    rintro _ (⟨i, rfl⟩ | m)
    · rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨i, rfl⟩
      · exact ((congrArg (algebraMap E R) hc).trans (map_natCast _ c)).symm ▸ natCast_mem _ c
      · exact Subring.subset_closure (.inl ⟨i, rfl⟩)
    · exact Subring.subset_closure (.inr m)

theorem v478784 (w807418 : w803620.w825979) : w353198 := by
  rintro n p E Ω R' _ _ _ _ _ _ τ w627172 ⟨m, w, η, a, b⟩
  let _ := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  let W := Fin.append w η
  let R := adjoin E (Set.range W)
  let W' : Fin (m + n) → R := fun i => ⟨W i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : R.val ∘ W' ∘ Fin.natAdd m = η := _root_.funext fun i => Fin.append_right w η i
  have g : adjoin E (Set.range W') = ⊤ := IntermediateField.map_injective R.val (by
    rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; rfl)
  have d : ∀ i, IsAlgebraic (Subring.closure (Set.range (algebraMap E R ∘ τ) ∪ Set.range (W' ∘ Fin.natAdd m))) (W' i) :=
    Fin.addCases (fun i => by
      obtain ⟨d, c, c0, c1⟩ := (w436465 _ _ _).1 (b i)
      have q : ∀ c : MvPolynomial _ ℤ, R.val (aeval (Sum.elim (algebraMap E R ∘ τ) (W' ∘ Fin.natAdd m)) c) =
          aeval (Sum.elim (algebraMap Ω R' ∘ algebraMap E Ω ∘ τ) η) c := fun c =>
        (w691979 R.val.toRingHom _ c).trans (congrArg (aeval · c) (_root_.funext (Sum.rec (fun _ => rfl) (congrFun e))))
      refine (w436465 _ _ _).2 ⟨d, c, fun z => c0 (by rw [← q, z, map_zero]), (map_eq_zero R.val).1 ?_⟩
      simp only [map_sum, map_mul, map_pow, q, show R.val (W' (Fin.castAdd n i)) = w i from Fin.append_left w η i]
      exact c1) fun i => isAlgebraic_algebraMap (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : Subring.closure _)
  have a1 := w666100 a b
  have a2 := w666100 g d
  have w674330 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω η (by simp [w627172])).1.restrictScalars
    (R := E) (algebraMap E Ω).injective
  rw [← e] at w674330
  have t : Algebra.trdeg Ω R' = Algebra.trdeg E R := w627172.trans ((Cardinal.mk_fin n).symm.trans
    ((AlgebraicIndependent.of_comp R.val w674330).isTranscendenceBasis_iff_isAlgebraic.2 a2).cardinalMk_eq_trdeg)
  have fg : w803620.v021549 E R := (congrArg IntermediateField.FG g).mp (fg_adjoin_of_finite (Set.finite_range W'))
  have o : adjoin Ω (Set.range R.val) = ⊤ := top_unique (a.ge.trans (adjoin.mono _ _ _ (Set.range_subset_iff.2 fun i =>
    ⟨W' (Fin.castAdd n i), Fin.append_left w η i⟩)))
  exact ⟨R, inferInstance, inferInstance, R.val.toRingHom, fg, ⟨fun _ => rfl, o, t⟩, ⟨_, W', _, g, d⟩, w807418 E Ω R' R R.val fg ⟨o, t⟩⟩

end w675311.B.w649985

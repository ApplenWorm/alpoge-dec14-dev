import P.M34828

set_option autoImplicit false
noncomputable section
namespace w056723.w911246
open MvPolynomial Set w056723.w437932

theorem w493380 (k σ : Type) [Field k] [Finite σ] (D : ℕ) : ∃ (N : ℕ) (J : Ideal (MvPolynomial σ (MvPolynomial (Fin N × Fin N) k))),
    ∀ s : Set (MvPolynomial σ k), (∀ p ∈ s, p.totalDegree ≤ D) → ∃ c : Fin N × Fin N → k, J.map (map (eval c)) = Ideal.span s := by
  obtain ⟨N, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.iff_fg.1 (inferInstance : Module.Finite k (restrictTotalDegree σ k D)))
  refine ⟨N, Ideal.span (range fun n => ∑ l, C (X (n, l)) * map C (b l)), fun s hs => ?_⟩
  have h1 : Submodule.span k s ≤ Submodule.span k (range b) := hb ▸ Submodule.span_le.2 fun p hp => (mem_restrictTotalDegree _ _ _).2 (hs p hp)
  obtain ⟨ψ, hψ⟩ := (Submodule.span k s).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  choose c hc using fun n => (Submodule.mem_span_range_iff_exists_fun k).1 (h1 (ψ (b n)).2)
  refine ⟨fun z => c z.1 z.2, ?_⟩
  have h2 : ∀ n, map (eval fun z : Fin N × Fin N => c z.1 z.2) (∑ l, C (X (n, l)) * map C (b l)) = ψ (b n) := fun n => by
    have h3 : (eval fun z : Fin N × Fin N => c z.1 z.2).comp C = RingHom.id k := RingHom.ext fun a => eval_C a
    simp only [← hc, map_sum, map_mul, map_C, eval_X, map_map, h3, map_id, smul_eq_C_mul]
  rw [Ideal.map_span, ← range_comp, show _ ∘ _ = fun n => (ψ (b n) : MvPolynomial σ k) from funext h2]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun p hp => ?_)
  · rintro _ ⟨n, rfl⟩
    exact Submodule.span_subset_span k _ s (ψ (b n)).2
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h1 (Submodule.subset_span hp))
    have h3 : (ψ p : MvPolynomial σ k) = p := congrArg Subtype.val (LinearMap.congr_fun hψ ⟨p, Submodule.subset_span hp⟩)
    refine Submodule.span_subset_span k _ _ ((Submodule.mem_span_range_iff_exists_fun k).2 ⟨a, ?_⟩)
    rw [← h3, ← ha]
    simp

theorem elim (w245612 : w993087) (k : Type) {σ κ : Type} [Field k] [Finite σ] [LinearOrder σ] {e : κ → σ} (he : Function.Injective e)
    (up : ∀ i j, e j ≤ i → i ∈ range e) (D : ℕ) : ∃ C, ∀ s : Set (MvPolynomial σ k), (∀ p ∈ s, p.totalDegree ≤ D) → ∀ x : κ → k,
      (∀ A : MvPolynomial κ k, A.totalDegree ≤ C → rename e A ∈ Ideal.span s → eval x A = 0) →
        ∀ P : MvPolynomial κ k, rename e P ∈ Ideal.span s → eval x P = 0 := by
  classical
  obtain ⟨N, J, w513829⟩ := w493380 k σ D
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨G, hG⟩ := w245612 _ k σ m J
  refine ⟨G.sup totalDegree, fun s hs x hx => ?_⟩
  obtain ⟨c, hc⟩ := w513829 s hs
  have w807418 : ∀ a b : σ →₀ ℕ, m.toSyn a ≤ m.toSyn b → (∀ i ∉ range e, b i = 0) → ∀ i ∉ range e, a i = 0 := fun a b h hb i hi => by
    rcases h.eq_or_lt with h | h
    · exact m.toSyn.injective h ▸ hb i hi
    · obtain ⟨l, h1, h2⟩ := Finsupp.Lex.lt_iff.1 (MonomialOrder.lex_lt_iff.1 h)
      obtain ⟨j, rfl⟩ : l ∈ range e := not_not.1 fun h3 => Nat.not_lt_zero _ (h2.trans_eq (hb l h3))
      exact (h1 i (not_le.1 fun h3 => hi (up i j h3))).trans (hb i hi)
  have ev : ∀ A : MvPolynomial κ k, eval (Function.extend e x 0) (rename e A) = eval x A := fun A => by
    rw [eval_rename, Function.extend_comp he]
  have w942729 : ∀ p ∈ Ideal.span s, (∀ i ∉ range e, m.degree p i = 0) → p.totalDegree ≤ G.sup totalDegree → eval (Function.extend e x 0) p = 0 := by
    intro p hp h0 hd
    obtain ⟨A, rfl⟩ := exists_rename_eq_of_vars_subset_range p e he fun i hi => by
      obtain ⟨a, ha, hi⟩ := (mem_vars i).1 hi
      exact not_not.1 fun h => Finsupp.mem_support_iff.1 hi (w807418 _ _ (m.le_degree ha) h0 i h)
    rw [ev]
    refine hx A (le_trans (Finset.sup_le fun a ha => ?_) hd) hp
    have := le_totalDegree (p := rename e A) (s := a.mapDomain e) (by
      rw [mem_support_iff, coeff_rename_mapDomain e he]; exact mem_support_iff.1 ha)
    rwa [Finsupp.sum_mapDomain_index (by simp) (by simp)] at this
  have key : ∀ (t : m.syn) p, m.toSyn (m.degree p) = t → p ∈ Ideal.span s → (∀ i ∉ range e, m.degree p i = 0) →
      eval (Function.extend e x 0) p = 0 := fun t => by
    induction t using WellFoundedLT.induction with
    | _ t ih =>
      rintro p rfl hp h0
      by_cases hz : m.degree p = 0
      · exact w942729 p hp h0 ((m.degree_eq_zero_iff_totalDegree_eq_zero.1 hz).trans_le (Nat.zero_le _))
      obtain ⟨p', hp', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ fun a => ⟨C a, eval_C a⟩)).1 (hc.ge hp)
      obtain ⟨g, g1, g2, w731638, w969539⟩ := hG (eval c) p' hp' fun h => hz (by rw [h, m.degree_zero])
      have w120277 := hc.le (Ideal.mem_map_of_mem _ g2)
      have w393090 := w942729 _ w120277 (fun i hi => Nat.le_zero.1 ((w969539 i).trans_eq (h0 i hi)))
        (le_trans (Finset.sup_mono (support_map_subset _ g)) (Finset.le_sup (f := totalDegree) g1))
      have hu : IsUnit (m.leadingCoeff (map (eval c) g)) := (m.leadingCoeff_ne_zero_iff.2 w731638).isUnit
      have h1 := m.degree_reduce_lt hu w969539 hz
      have h2 := ih _ h1 _ rfl (sub_mem hp (Ideal.mul_mem_left _ _ w120277)) (w807418 _ _ h1.le h0)
      rwa [MonomialOrder.reduce, map_sub, map_mul, w393090, mul_zero, sub_zero] at h2
  refine fun P hP => (ev P).symm.trans (key _ _ rfl hP fun i hi => ?_)
  by_cases h : rename e P = 0
  · rw [h, m.degree_zero]; rfl
  · obtain ⟨u, hu, -⟩ := coeff_rename_ne_zero e P _ (mem_support_iff.1 (m.degree_mem_support h))
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hi]

theorem w375114 (w245612 : w993087) : w675701 := by
  intro k ι κ _ _ _ _ D
  let _ : LinearOrder (Option ι) := LinearOrder.lift' _ (Fintype.equivFin _).injective
  let _ : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin _).injective
  let _ : LinearOrder (Option ι ⊕ κ) := inferInstanceAs (LinearOrder (Option ι ⊕ₗ κ))
  obtain ⟨C, hC⟩ := elim w245612 k (σ := Option ι ⊕ κ) Sum.inr_injective (fun i j h => by
    cases i with
    | inl i => exact absurd h Sum.Lex.not_inr_le_inl
    | inr i => exact ⟨i, rfl⟩) (D + 1)
  refine ⟨C, fun α π q w hq hw x hx P hP => ?_⟩
  let s : Set (MvPolynomial (Option ι ⊕ κ) k) := insert (X (.inl none) * rename (.inl ∘ some) w - 1)
    ((range fun a => rename (.inl ∘ some) (q a)) ∪ range fun j => X (.inr j) - X (.inl (some (π j))))
  obtain ⟨n, hn⟩ : rename Sum.inr P ∈ (Ideal.span s).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
    intro v w573381
    have h1 : ∀ p ∈ s, eval v p = 0 := fun p hp => mem_zeroLocus_iff.1 w573381 p (Ideal.subset_span hp)
    refine (eval_rename _ v P).trans (hP _ ⟨v ∘ Sum.inl ∘ some, ⟨fun a => ?_, fun h => ?_⟩, funext fun j => ?_⟩)
    · exact (eval_rename _ v _).symm.trans (h1 _ (Or.inr (Or.inl ⟨a, rfl⟩)))
    · simpa [eval_rename, h] using h1 _ (Or.inl rfl)
    · have := h1 _ (Or.inr (Or.inr ⟨j, rfl⟩))
      simp only [map_sub, eval_X, sub_eq_zero] at this
      exact this.symm
  rw [← map_pow] at hn
  refine (pow_eq_zero_iff'.1 ((map_pow (eval x) P n).symm.trans (hC s ?_ x (fun A hA hA' => hx A hA ?_) (P ^ n) hn))).1
  · rintro _ (rfl | ⟨a, rfl⟩ | ⟨j, rfl⟩)
    · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (by simp))
      have := (totalDegree_rename_le (Sum.inl ∘ some : ι → Option ι ⊕ κ) w).trans hw
      rw [totalDegree_X]; omega
    · exact ((totalDegree_rename_le _ _).trans (hq a)).trans (Nat.le_succ D)
    · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by rw [totalDegree_X]; omega))
  · rintro _ ⟨z, hz, rfl⟩
    let v : Option ι ⊕ κ → k := Sum.elim (fun o => o.elim (eval z w)⁻¹ z) (z ∘ π)
    have h1 : ∀ p : MvPolynomial ι k, eval v (rename (.inl ∘ some) p) = eval z p := fun p => eval_rename _ v p
    have h2 : Ideal.span s ≤ RingHom.ker (eval v) := Ideal.span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩ | ⟨j, rfl⟩)
      · show eval v _ = 0
        rw [map_sub, map_mul, h1, eval_X, map_one]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hz.2)
      · exact (h1 _).trans (hz.1 a)
      · show eval v (X _ - X _) = 0
        rw [map_sub, eval_X, eval_X]
        exact sub_self _)
    exact (eval_rename Sum.inr v A).symm.trans (h2 hA')

end w056723.w911246

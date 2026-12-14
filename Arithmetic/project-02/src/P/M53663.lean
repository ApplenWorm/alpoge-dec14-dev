import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

private theorem v224228 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (γ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0}
    (hb : ∀ a, b' a = b (γ a)) {ν ν' : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (rat : ∀ a : Fin r → Ω, ν' (∑ i, a i • e i) = ν (∑ i, γ (a i) • e i)) (h : v885827 b ν (.span Ω (Set.range e)))
    (h' : v885827 b' ν' (.span Ω (Set.range e))) : ∃ (s : ℕ) (f f' : Fin s → V) (m : Fin r → Fin s → Ω),
      w430315 b' ν' f ∧ w430315 b ν f' ∧ Submodule.span Ω (Set.range f) = .span Ω (Set.range e) ∧
      Submodule.span Ω (Set.range f') = .span Ω (Set.range e) ∧ (∀ i, e i = ∑ l, m i l • f l) ∧
        ∀ i, e i = ∑ l, γ (m i l) • f' l := by
  obtain ⟨s, f, hf, on⟩ := h'
  choose g hg using fun l => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hf ▸ Submodule.subset_span ⟨l, rfl⟩ :
    f l ∈ Submodule.span Ω (Set.range e))
  choose m hm using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hf ▸ Submodule.subset_span ⟨i, rfl⟩ :
    e i ∈ Submodule.span Ω (Set.range f))
  have swap : ∀ (a : Fin s → Ω) (g : Fin s → Fin r → Ω), ∑ l, a l • ∑ i, g l i • e i = ∑ i, (∑ l, a l * g l i) • e i :=
    fun a g => by
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  have mem : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, rfl⟩
  have last : ∀ i, e i = ∑ l, γ (m i l) • ∑ j, γ (g l j) • e j := fun i => by
    have h0 := rat (Pi.single i 1 - fun j => ∑ l, m i l * g l j)
    have e1 : ∀ j, γ ((Pi.single i 1 : Fin r → Ω) j) = (Pi.single i 1 : Fin r → Ω) j := fun j => by
      simp only [Pi.single_apply]
      split_ifs <;> simp
    have e2 : ∑ j, (Pi.single i 1 : Fin r → Ω) j • e j = e i := by simp [Pi.single_apply]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, map_sub, map_sum, map_mul, e1, e2, ← swap, hg, hm,
      sub_self, w086365 on] at h0
    obtain ⟨t, u, hu, w937026⟩ := h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hu ▸ sub_mem (Submodule.subset_span ⟨i, rfl⟩)
      (sum_mem fun l _ => Submodule.smul_mem _ _ (mem _)) :
        e i - ∑ l, γ (m i l) • ∑ j, γ (g l j) • e j ∈ Submodule.span Ω (Set.range u))
    rw [← sub_eq_zero, ← hc]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := w927731 w937026 c l
    rw [hc, ← h0] at this
    rw [(by simpa using this : c l = 0), zero_smul]
  refine ⟨s, f, fun l => ∑ j, γ (g l j) • e j, m, on, fun a => ?_, hf, le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_le.2 ?_), fun i => (hm i).symm, last⟩
  · have h0 := rat fun j => ∑ l, γ.symm (a l) * g l j
    simp only [map_sum, map_mul, γ.apply_symm_apply, ← swap, hg] at h0
    rw [← h0, on]
    simp only [hb, γ.apply_symm_apply]
  · rintro _ ⟨l, rfl⟩
    exact mem _
  · rintro _ ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨_, (last i).symm⟩

private theorem v891008 {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    {I : Type} [Fintype I] {s s' : ℕ} (a : I → Ω) (m : I → Fin s → Ω) (m' : I → Fin s' → Ω) (f : Fin s → V)
    (f' : Fin s' → V') : ∑ p, a p • (∑ l, m p l • f l) ⊗ₜ[Ω] (∑ l, m' p l • f' l) = ∑ q : Fin (s * s'),
      (∑ p, a p * (m p (finProdFinEquiv.symm q).1 * m' p (finProdFinEquiv.symm q).2)) •
        f (finProdFinEquiv.symm q).1 ⊗ₜ[Ω] f' (finProdFinEquiv.symm q).2 := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [finProdFinEquiv.symm.sum_comp fun q => (a p * (m p q.1 * m' p q.2)) • f q.1 ⊗ₜ[Ω] f' q.2, Fintype.sum_prod_type]
  simp only [sum_tmul, tmul_sum, smul_tmul_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem w775625 : w584530 := by
  intro hA hO hL Ω V V' _ _ _ _ _ L _ _ t ht ν ν' W W' ⟨l, N, r, e, he, rat, al⟩ ⟨l', N', r', e', w681963, w617307, w741901⟩
  subst he w681963
  have := N.2
  have := N'.2
  refine ⟨fun b => (hL Ω V V' b.1 _ _ _ _ (l b) (l' b)).1, ⟨N.1 ⊔ N'.1, inferInstance⟩, r * r',
    fun p => e (finProdFinEquiv.symm p).1 ⊗ₜ e' (finProdFinEquiv.symm p).2, ?_, fun γ b b' hb a => ?_, ?_⟩
  · rw [box, Submodule.map₂_span_span]
    congr 1
    ext s
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv (i, j), by simp only [Equiv.symm_apply_apply]; rfl⟩
  · obtain ⟨s, f, g, m, w802905, w538570, s1, s2, h1, h2⟩ := v224228 γ.toRingEquiv hb
      (rat { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, le_sup_left (a := N.1) x.2⟩ } b b' hb) (l b) (l b')
    obtain ⟨s', f', g', m', w852695, w796814, s1', s2', w860464, h2'⟩ := v224228 γ.toRingEquiv hb
      (w617307 { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, le_sup_right (b := N'.1) x.2⟩ } b b' hb)
      (l' b) (l' b')
    have w456038 := (hO Ω V V' b'.1 _ _ _ _ _ _ w802905 w852695).1
    have w475049 := (hO Ω V V' b.1 _ _ _ _ _ _ w538570 w796814).1
    rw [s1, s1'] at w456038
    rw [s2, s2'] at w475049
    beta_reduce
    conv_lhs => arg 6; simp only [h1, w860464]
    conv_rhs => arg 6; simp only [h2, h2']
    rw [v891008, v891008, w456038, w475049]
    simp only [hb _, map_sum, map_mul γ]
    rfl
  · obtain ⟨a, ha, h⟩ := (hA.mean L Ω t ht).both _ _ al w741901
    exact ⟨a, ha, fun b hb => (hO Ω V V' b.1 _ _ _ _ _ _ (h b hb).1 (h b hb).2).1⟩

end w439130.w902588.v878938

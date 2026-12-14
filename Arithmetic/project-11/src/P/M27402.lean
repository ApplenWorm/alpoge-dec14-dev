import P.M91338

section

noncomputable section

namespace w403962.v608917

open Polynomial

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem w223989 [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω) (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have hmem := WittVector.mem_span_p_iff_coeff_zero_eq_zero (p := p) (k := Ω)
  obtain ⟨θ, hθ, w047094⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a)
    (by rw [hmem, w778340, WittVector.teichmuller_coeff_zero, ha])
    (by
      refine (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_).map _
      rwa [w778340, WittVector.teichmuller_coeff_zero, ← derivative_map])
  refine ⟨θ, hθ, ?_⟩
  have h : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (hmem _).1 w047094
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (WittVector.teichmuller_coeff_zero p a)

theorem w205556 [CharP Ω p] [IsAlgClosed Ω] (W : (WittVector p Ω)[X])
    (hW : W.Monic) (hs : (W.map WittVector.constantCoeff).Separable) :
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0 := by
  classical
  set w := W.map WittVector.constantCoeff
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree,
      hW.natDegree_map]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have w432456 (i : Fin W.natDegree) :
      ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    have ha : w.eval (e i : Ω) = 0 :=
      (mem_roots (hW.map _).ne_zero).1 (Multiset.mem_toFinset.1 (e i).2)
    refine w223989 W hW _ ha ?_
    simpa only [coe_aeval_eq_eval] using
      hs.aeval_derivative_ne_zero (x := (e i : Ω)) (by rwa [coe_aeval_eq_eval])
  choose Θ hΘ w423507 using w432456
  have hinj : Function.Injective fun i ↦ (Θ i).coeff 0 := fun i j hij ↦
    e.injective (Subtype.ext (by simpa only [w423507] using hij))
  refine ⟨Θ, ?_, hinj⟩
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Finset.univ.nodup.map (hinj.of_comp (f := (·.coeff 0))))).2
      fun t ht ↦ by
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
        exact (mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using card_roots' W)
  have w117508 : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW w117508, ← heq]
  rw [Multiset.map_map]
  rfl

end w403962.v608917

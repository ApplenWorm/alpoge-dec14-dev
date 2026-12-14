import P.M45289
import P.M51605

set_option autoImplicit false
noncomputable section

open MvPolynomial w341306

namespace w675311.E.w685821
variable {N n d a b : ℕ} {k J J' : Type} [Field k] [Fintype J] [Fintype J'] {G : J → v288669 N k} {G' : J' → v288669 N k}
omit [Fintype J] [Fintype J'] in
theorem w199476 (e : Submodule.span k (Set.range G') ≤ Submodule.span k (Set.range G)) : gen G' ≤ gen G :=
  Ideal.span_le.2 fun _ hf => Submodule.span_subset_span k (v288669 N k) _ (e (Submodule.subset_span hf))
theorem v002914 (o : v119115) (e : Submodule.span k (Set.range G') = Submodule.span k (Set.range G)) (hG : ∀ j, (G' j).IsHomogeneous d) (h : w022393 n d a b G) : w022393 n d a b G' := by
  have g : gen G' = gen G := le_antisymm (w199476 e.le) (w199476 e.ge)
  refine ⟨⟨hG, (o.smooth N _ k J J' G G' 1 (g.trans (o.move N k _ 1).1.symm)).2 h.1.2.1, ?_⟩, ?_⟩
  · rw [g]
    exact h.1.2.2
  · rw [g, e]
    exact h.2
end w675311.E.w685821

namespace w675311.E
open w685821
theorem w943347 : v119115 → w990209 → w508020 → v752461 → w838211 → w591315 → w763607 → w563437 := by
  intro o _ w403806 w499190 w729781 w772183 w731806 s N n d a b G hG
  obtain ⟨p1, p2, w042049, w182631, -⟩ := o.w258717 s N d ℂ G hG
  have le : Submodule.span ℂ (Set.range (w553143 d (w258717 G))) ≤ Submodule.span ℂ (Set.range G) := Submodule.span_le.2 (Set.range_subset_iff.2 w042049)
  have eq : w258717 G ≠ 0 → Submodule.span ℂ (Set.range (w553143 d (w258717 G))) = Submodule.span ℂ (Set.range G) := fun h => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h
    exact le_antisymm le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (w182631 α j)))
  have w871141 := (o.w547636 s N ℂ (w258717 G)).2.2.2.2.2.2.1
  constructor
  · intro w281695 e
    obtain ⟨⟨-, w942729, e₀, γ, cn⟩, nm⟩ := v002914 o (eq w281695.ne).symm hG w281695.nice
    have w457948 := w403806 s N n d a b ℂ _ w281695
    rw [w001567, le_antisymm (w199476 le) (w199476 (eq w281695.ne).ge)] at w457948
    obtain ⟨x, hx⟩ : ∃ x, w662836 (gen G) (RingHom.id ℂ) x := by
      by_contra hn
      obtain ⟨α, hα⟩ := support_nonempty.2 w281695.ne
      have := (Finset.mem_filter.1 (w281695.w248965 hα)).2 0
      obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne w281695.pos.ne')
      exact one_ne_zero (congrFun (nm.1 ℂ (RingHom.id ℂ) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
    obtain ⟨w, -, li, -⟩ := cn.2 ℂ _ x hx.1 hx.2
    have nN : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
    refine ⟨⟨w281695.pos, nN⟩, hG, fun Y z => ?_, (w729781 N d ℂ _ G hG _).1 w942729 e, (w772183 N d ℂ _ G hG _ w942729).2 nm e,
      fun h => (w731806 N d ℂ _ G hG n a b e nN w942729).2 (w499190 N n d a b ℂ _ G hG w457948 e fun l => ?_)⟩
    · obtain ⟨I, hI⟩ := w281695.trans
      have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => Y r.1 r.2) (funext fun q => (w871141 Y I q).symm.trans (by rw [z]; rfl))
      exact Matrix.ext fun i j => congrFun this (i, j)
    · obtain ⟨q, -, hq⟩ := h l
      rw [hq]
      exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    obtain ⟨⟨d0, nN⟩, -, inj, -⟩ := h 0
    have ne : w258717 G ≠ 0 := fun z => by
      have := congrFun (congrFun (inj 1 (by rw [z]; simp [w393319])) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    have w942729 := (w729781 N d ℂ _ G hG _).2 fun e => (h e).2.2.2.1
    have hs : ∀ j, (w939442 (N - (n + 1)) G j).IsHomogeneous (Sum.elim (fun _ => d) (fun _ => (N - (n + 1)) * (d - 1)) j) :=
      Sum.forall.2 ⟨hG, fun u => (o.gen N ℂ _ G).2.2.1 d _ hG u.1 u.2⟩
    obtain ⟨u, e, u0, hu⟩ := o.w721993 N ℂ _ ℂ (w939442 (N - (n + 1)) G) _ (RingHom.id ℂ) hs fun K _ ψ x hx => by
      have z := (((o.gen N ℂ _ (w939442 (N - (n + 1)) G)).1 K _ x).1.1 hx).2
      obtain ⟨ι, κ, g, -, g2⟩ := w942729 K _ x (((o.gen N ℂ _ G).1 K _ x).1.2 ⟨hx.1, fun j => z (.inl j)⟩)
      exact g2 ((eval₂_mul _ _).trans (mul_eq_zero_of_right _ (z (.inr (ι, κ)))))
    have cn := (w731806 N d ℂ _ G hG n a b e nN w942729).1 ((h e).2.2.2.2.2 fun l => by
      have m := Ideal.mul_mem_left _ (C u⁻¹) (hu l)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show u ≠ 0 from u0), map_one, one_mul] at m
      obtain ⟨q, w087246, w105579⟩ := ((o.gen N ℂ _ (w939442 (N - (n + 1)) G)).2.1 _ hs).2.2 _ m e (isHomogeneous_X_pow l e)
      exact ⟨q, fun j => ⟨(w087246 j).1.totalDegree_le.trans (Nat.sub_le _ _), fun _ => trivial⟩, w105579⟩)
    refine ⟨d0, ne, p1, p2, ?_, v002914 o (eq ne) (((o.w553143 s N d).2 ℂ _ p1).1) ⟨⟨hG, w942729, e, cn⟩, (w772183 N d ℂ _ G hG _ w942729).1 fun e => (h e).2.2.2.2.1⟩, ?_⟩
    · rw [eq ne]
      exact (finrank_range_le_card G).trans_eq (Fintype.card_fin _)
    · refine w581994 (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) (w258717 G)).coeff α) fun y hy => funext fun r => ?_
      exact congrFun (congrFun (inj (.of fun i j => y (i, j)) (MvPolynomial.ext _ _ fun α => (w871141 _ (fun _ => α) r).trans (hy α))) r.1) r.2
end w675311.E

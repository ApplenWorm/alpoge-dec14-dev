import P.M56785
noncomputable section
namespace w439130.w893729.w052580
open Module NumberField KaehlerDifferential w285463
open Scheme (w799124)
open scoped ENNReal NNReal
open w667383 w835530
theorem w835530 : w851984 := by
  intro hB w493687 w820612 w418712 hG w926984 hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' hA M n s hM
    hs w630804
  obtain ⟨⟨hK', ht'⟩, -, w974735⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  obtain ⟨hs', hint⟩ := w974735 n s
  replace hs' := hs' hs
  have w282388 : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨M', hM', hFG, -⟩ := w493687 E K hK d t m ht d1 hd hm hA
  obtain rfl : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
  obtain ⟨-, β, hβ, w409617, w761064⟩ := w418712 E K M' n s hFG hs.1 w630804 fun φ hφ => (hs.2 φ).1 (hM ▸ hφ : φ ∈ v922057 d m).1
  obtain ⟨f, hf, hsum⟩ := v746011 hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ w409617
  rw [w761064] at hsum
  have w269027 := fun σ => hG E K hK d t m ht d1 hd hm σ n s
  have w778375 := fun τ => hG L K' hK' d' _ m ht' w282388 hD' hm τ n fun j => algebraMap K K' (s j)
  have w680519 := fun σ => w926984 m n _ hm ((w269027 σ).2.2 hs)
  have hloc : ∀ (w : FinitePlace L) (c : Fin n → L), v795747 d' (v142819 w) m (∑ j, c j • algebraMap K K' (s j)) ↔
      ∑ j, c j • algebraMap K K' (s j) ∈ Submodule.span (v142819 w) (.range fun i =>
        ∑ j, (β (f w)).map (algebraMap E L) i j • algebraMap K K' (s j)) := fun w c => by
    rw [w820612 E K hK d t m ht d1 hd hm L K' d' ha hd' hD' hA _ (((hB L).2 _).2 ⟨w, rfl⟩) _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s j, hM ▸ w630804 j, rfl⟩)), ← hM]
    have h := (hβ (f w)).2
    rw [← hf w] at h
    simp only [Matrix.map_apply, w644737]
    refine SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) _
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := w063671 (K' := K') (v142819 w) (h ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
    · rintro _ ⟨i, rfl⟩
      exact w063671 (v142819 w) (h.le (Submodule.subset_span ⟨i, rfl⟩))
  set g : (E →+* ℂ) → ℝ := fun σ => Real.log (w181440 m (w903915 σ m s t)).toReal with hg
  have gc : ∀ σ, g (InfinitePlace.mk σ).embedding = g σ := fun σ => by
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · rw [h]
    · have e : w903915 (ComplexEmbedding.conjugate σ) m s t = fun c => w903915 σ m s t (star c) :=
        funext fun c => by rw [← (w269027 σ).2.1, star_star]
      simp only [hg, h, e, (w680519 σ).2.2.2.1]
  have hgs : ∑ w : InfinitePlace L, w.mult * g (w.embedding.comp (algebraMap E L)) = finrank E L * ∑ σ, g σ := by
    have e := v010040.w170630 E L fun v => g v.embedding
    rw [v010040.w170630.w658724 E] at e
    simp only [gc] at e
    rw [← e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← gc, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have w795580 : finrank E L * w924379 M' m s t =
      ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) +
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)).det)) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hgs, hsum, w924379]
    ring
  rw [w795580]
  refine ⟨w493942 hs' fun γ γ' h1 h2 h3 => add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum (v843634 h3) (v843634 hfin) fun w => ?_), fun hi h hV => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := (w680519 (w.embedding.comp (algebraMap E L))).2.2.2.2.1 ((γ w).map w.embedding)
      (by rw [w126723]; exact (_root_.map_ne_zero _).2 (h1 w).1) fun i => by
        rw [← hint]
        exact ((w778375 w.embedding).1 (γ w i)).trans_le ((h1 w).2 i _ w.mk_embedding)
    rwa [w126723, InfinitePlace.norm_embedding_eq] at h
  · obtain ⟨c, hc, e⟩ := w835024 (v142819 w) hs'.1 fun i => (hloc w _).1 ((h2 w).2 i)
    refine Real.log_le_log (FinitePlace.pos_iff.2 (h2 w).1) ?_
    rw [e, map_mul, w126723]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (((hB L).1 w c).1 hc)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    choose γ h0 h1 h2 using fun w : InfinitePlace L =>
      (w680519 (w.embedding.comp (algebraMap E L))).2.2.2.2.2 L w.embedding hi _ (div_pos hε hpos)
    have key := hV n _ γ (fun w => (β (f w)).map (algebraMap E L)) hs'
      (fun w => ⟨h0 w, fun i τ hτ => by
        have h := h1 w i
        rw [← hint] at h
        rw [← (w778375 τ).1]
        rcases InfinitePlace.mk_eq_iff.1 (w.mk_embedding.trans hτ.symm) with rfl | rfl
        · exact h
        · exact ((w778375 w.embedding).2.1 fun j => w.embedding (γ w i j)).trans_le h⟩)
      (fun w => ⟨by rw [w126723]; exact (_root_.map_ne_zero _).2 (hβ _).1, fun i =>
        (hloc w _).2 (Submodule.subset_span ⟨i, rfl⟩)⟩) (by simpa only [w126723] using hfin)
    simp only [w126723] at key
    have h3 : ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) ≤
        ∑ w : InfinitePlace L, w.mult * (Real.log (w (γ w).det) + ε / finrank ℚ L) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (by simpa only [InfinitePlace.norm_embedding_eq] using h2 w) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib] at h3
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
end w439130.w893729.w052580

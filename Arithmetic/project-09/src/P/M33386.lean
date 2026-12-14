module

public import P.M39432

@[expose] public section

noncomputable section

namespace w439130.v861911.w418408

open MvPolynomial

private theorem w099875 {K L : Type} [Field K] [Field L] [Algebra K L] {q m : ℕ}
    {F : MvPolynomial (Fin (q + 1)) K} (hF : F.IsHomogeneous m) (w203289 : F.coeff (Finsupp.single 0 m) = 1)
    (t : Fin q → L) : ∃ S : Finset L, S.card ≤ m ∧ ∀ T, aeval (Fin.cons T t : Fin (q + 1) → L) F = 0 → T ∈ S := by
  classical
  set G := MvPolynomial.map (algebraMap K L) F
  have w927910 : ∀ x : Fin (q + 1) → L, aeval x F = eval x G := fun x => by rw [eval_map, aeval_def]
  have w941003 : G.IsHomogeneous m := hF.map _
  set P := Polynomial.map (eval t) (finSuccEquiv L q G)
  have hcoeff : (finSuccEquiv L q G).coeff m = 1 := by
    ext d
    rw [finSuccEquiv_coeff_coeff, coeff_map, coeff_one]
    by_cases hd : d = 0
    · subst hd
      rw [Finsupp.cons_zero_eq_single_zero, w203289, map_one]
      simp
    · rw [hF.coeff_eq_zero, map_zero]
      · simp [Ne.symm hd]
      intro h
      apply hd
      simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ] at h
      have h0 : ∑ i, d i = 0 := by omega
      ext i
      exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
  have hP : P.coeff m = 1 := by rw [Polynomial.coeff_map, hcoeff, map_one]
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  refine ⟨P.roots.toFinset, ?_, fun T hT => ?_⟩
  · calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ (finSuccEquiv L q G).natDegree := Polynomial.natDegree_map_le
      _ = degreeOf 0 G := natDegree_finSuccEquiv G
      _ ≤ G.totalDegree := degreeOf_le_totalDegree G 0
      _ ≤ m := w941003.totalDegree_le
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, ← eval_eq_eval_mv_eval', ← w927910, hT]

theorem w893343 : w474991 := by
  intro w589554 w326255 w725063 hRoot w374813 hDiv q m N hm hN w025539 ι K _ _ _ f hf w579418 ⟨a₀, ha₀⟩ g hg
  classical
  set s : Fin (m + 1) ↪ K := Fin.valEmbedding.trans (Infinite.natEmbedding K)
  set G : (ι → Fin (m + 1)) → MvPolynomial (Fin (q + 1)) K := fun u => ∑ a, C (s (u a)) * f a
  set R : (ι → Fin (m + 1)) → MvPolynomial (Fin q) K := fun u => w852775 m (f a₀) (G u)
  set I := Ideal.span (Set.range f)
  have hG : ∀ u, (G u).IsHomogeneous m := fun u =>
    IsHomogeneous.sum _ _ _ fun a _ => (hf a).C_mul _
  have w669937 : ∀ u, G u ∈ I := fun u =>
    Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
  have hRI : ∀ u, rename Fin.succ (R u) ∈ I := by
    intro u
    refine (Ideal.span_le.2 ?_) (w326255 K q m (f a₀) (G u) hm (hf a₀) (hG u))
    rintro x (rfl | rfl)
    · exact Ideal.subset_span ⟨a₀, rfl⟩
    · exact w669937 u
  have w090005 : ∀ t : Fin q → AlgebraicClosure K, (∀ u, aeval t (R u) = 0) → t = 0 := by
    intro t ht
    by_contra htne
    obtain ⟨S, hS, w612204⟩ := w099875 (L := AlgebraicClosure K) (hf a₀) ha₀ t
    set c := S.image fun T => fun a => aeval (Fin.cons T t : Fin (q + 1) → AlgebraicClosure K) (f a)
    have hc0 : (0 : ι → AlgebraicClosure K) ∉ c := by
      simp only [c, Finset.mem_image, not_exists, not_and]
      intro T _ hT
      have h0 := w579418 (Fin.cons T t) fun a => congrFun hT a
      exact htne (funext fun i => by simpa using congrFun h0 i.succ)
    obtain ⟨u, hu⟩ := w374813 K (AlgebraicClosure K) ι m s c (Finset.card_image_le.trans hS) hc0
    obtain ⟨T, w857782, w944431⟩ := hRoot K (AlgebraicClosure K) q m (f a₀) (G u) hm (hf a₀) ha₀ (hG u) t (ht u)
    apply hu _ (Finset.mem_image_of_mem _ (w612204 T w857782))
    simpa [G, map_sum] using w944431
  have w513829 : ∀ r : MvPolynomial (Fin q) K, r.IsHomogeneous N → r ∈ Ideal.span (Set.range R) :=
    w025539 (ι → Fin (m + 1)) K R (fun u => by rw [sq]; exact w725063 K q m (f a₀) (G u) (hf a₀) (hG u)) w090005
  have hJI : ∀ r ∈ Ideal.span (Set.range R), rename Fin.succ r ∈ I := by
    intro r hr
    have hle : Ideal.span (Set.range R) ≤ I.comap (rename Fin.succ) :=
      Ideal.span_le.2 (by rintro _ ⟨u, rfl⟩; exact hRI u)
    exact hle hr
  obtain ⟨h, r, hr, rfl⟩ := hDiv K q m (N + m - 1) (f a₀) g hm (by omega) (hf a₀) ha₀ hg
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a₀, rfl⟩))
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hJI _ (w589554 K q N _ _ ?_ w513829 _ (hr j))))
  have := j.2
  omega

end w439130.v861911.w418408

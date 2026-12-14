import P.M98312

noncomputable section
namespace w439130.v240138
open w563048.V Polynomial
open scoped Classical Polynomial.Bivariate

namespace w691352
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {g m N : ℕ} (h : w460123) (hg : 2 < 2 * g + m)
include h hg

theorem v232593 (D : Type) [CommRing D] [IsDomain D] [CharZero D] (G : D[X][Y]) (a b : Fin m → D) :
    ∃ (σ : D) (T : Set (v214822 m)), σ ≠ 0 ∧ T.Finite ∧
      ∀ ψ : D →+* k, Function.Surjective ψ → ψ σ ≠ 0 → w310941 g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : G = 0
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ _ _ M _ _ _ P x y _ _ μ => (μ.monic.ne_zero (by simp [z])).elim⟩
  by_cases w097175 : ¬ G.Monic
  · refine ⟨G.leadingCoeff.leadingCoeff * (G.leadingCoeff - 1).leadingCoeff, ∅,
      mul_ne_zero (by simpa using z) (leadingCoeff_ne_zero.2 (sub_ne_zero.2 w097175)), Set.finite_empty,
      fun ψ _ n M _ _ _ P x y _ _ μ => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at n
    have c : ∀ p : D[X], ψ p.leadingCoeff ≠ 0 → mapRingHom ψ p ≠ 0 := fun p hp e =>
      hp (by rw [← coeff_natDegree, ← coeff_map, ← coe_mapRingHom, e, coeff_zero])
    refine (c _ n.2 ?_).elim
    rw [map_sub, ← leadingCoeff_map_of_leadingCoeff_ne_zero _ (c _ n.1), μ.monic, map_one, sub_self]
  rw [not_not] at w097175
  by_cases hab : ∃ j, G.evalEval (a j) (b j) ≠ 0
  · obtain ⟨j, hj⟩ := hab
    refine ⟨_, ∅, hj, Set.finite_empty, fun ψ _ n M _ _ _ P x y _ _ μ => (n ?_).elim⟩
    rw [← map_mapRingHom_evalEval]
    exact w577327 (P j) μ.root ((μ.point j _).1 rfl).1 ((μ.point j _).1 rfl).2
  simp only [not_exists, not_not] at hab
  let K := AlgebraicClosure (FractionRing D)
  have i : Function.Injective (algebraMap D K) :=
    (algebraMap (FractionRing D) K).injective.comp (IsFractionRing.injective D (FractionRing D))
  have : CharZero K := charZero_of_injective_algebraMap i
  let A := (algebraMap D K).range
  let ε : D ≃+* A := .ofBijective (algebraMap D K).rangeRestrict
    ⟨fun _ _ e => i (congrArg Subtype.val e), (algebraMap D K).rangeRestrict_surjective⟩
  have : Algebra.IsAlgebraic A K := ⟨fun t =>
    ((IsFractionRing.isAlgebraic_iff D (FractionRing D) K).2 (Algebra.IsAlgebraic.isAlgebraic t)).ringHom_of_comp_eq
      ε.toRingHom (RingHom.id K) ε.injective rfl⟩
  obtain ⟨σ, T, w118748, fin, H⟩ := w021884 (k := k) (N := N) h hg A (w097175.map (mapRingHom ε.toRingHom))
    (a := ε ∘ a) (b := ε ∘ b) fun j => (map_mapRingHom_evalEval ε.toRingHom G _ _).trans (by rw [hab j, map_zero])
  refine ⟨ε.symm σ, T, by simpa using w118748, fin, fun ψ s n => ?_⟩
  have := H (ψ.comp ε.symm.toRingHom) (s.comp ε.symm.surjective) n
  rw [Polynomial.map_map, mapRingHom_comp] at this
  convert this using 1
  · congr 2; ext; simp
  · ext; simp
  · ext; simp

theorem v392714 (S : Type) [CommRing S] [IsNoetherianRing S] [Algebra k S] (G : S[X][Y]) (a b : Fin m → S)
    (I : Ideal S) : ∃ T : Set (v214822 m), T.Finite ∧ ∀ ψ : S →+* k, Function.Surjective ψ → I ≤ RingHom.ker ψ →
      w310941 g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  have mono : ∀ {T T' : Set (v214822 m)} {G : k[X][Y]} {a b}, T ⊆ T' → w310941 g N T G a b → w310941 g N T' G a b :=
    fun e c M _ _ _ P x y p q μ => (c M P x y p q μ).imp fun _ r => ⟨e r.1, r.2⟩
  induction I using IsNoetherian.induction with | _ I ih
  change Ideal S at I
  have step := fun s (hs : s ∉ I) => ih (I ⊔ Ideal.span {s})
    (left_lt_sup.2 fun e => hs (e (Ideal.mem_span_singleton_self s)))
  have le : ∀ (ψ : S →+* k) s, I ≤ RingHom.ker ψ → ψ s = 0 → I ⊔ Ideal.span {s} ≤ RingHom.ker ψ := fun ψ s p q =>
    sup_le p ((Ideal.span_singleton_le_iff_mem _).2 q)
  by_cases pr : I.IsPrime
  · have : CharZero (S ⧸ I) := charZero_of_injective_algebraMap (algebraMap k _).injective
    obtain ⟨σ, T, w118748, fin, H⟩ := v232593 (k := k) (N := N) h hg (S ⧸ I) (G.map (mapRingHom (Ideal.Quotient.mk I)))
      (Ideal.Quotient.mk I ∘ a) (Ideal.Quotient.mk I ∘ b)
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective σ
    obtain ⟨T', w861866, H'⟩ := step s (mt Ideal.Quotient.eq_zero_iff_mem.2 w118748)
    refine ⟨T ∪ T', fin.union w861866, fun ψ p q => ?_⟩
    by_cases n : ψ s = 0
    · exact mono Set.subset_union_right (H' ψ p (le ψ s q n))
    have := H (Ideal.Quotient.lift I ψ q) (.of_comp (g := Ideal.Quotient.mk I) p) n
    rw [Polynomial.map_map, mapRingHom_comp] at this
    exact mono Set.subset_union_left this
  rcases Ideal.not_isPrime_iff.1 pr with rfl | ⟨s, hs, t, ht, st⟩
  · exact ⟨∅, Set.finite_empty, fun ψ _ q => (RingHom.ker_ne_top ψ (top_le_iff.1 q)).elim⟩
  obtain ⟨T, fin, H⟩ := step s hs
  obtain ⟨T', w861866, H'⟩ := step t ht
  refine ⟨T ∪ T', fin.union w861866, fun ψ p q => ?_⟩
  rcases mul_eq_zero.1 ((map_mul ψ s t).symm.trans (q st)) with n | n
  · exact mono Set.subset_union_left (H ψ p (le ψ s q n))
  · exact mono Set.subset_union_right (H' ψ p (le ψ t q n))

end w691352
open w691352

theorem w711634 (h : w460123) : w597018 := by
  intro g m hg
  obtain ⟨N, hN⟩ := h.w572015 g m
  let k := AlgebraicClosure ℚ
  let S := MvPolynomial ((Fin (N + 1) × Fin (N + 1)) ⊕ Fin m ⊕ Fin m) k
  obtain ⟨T, fin, H⟩ := v392714 (k := k) (N := N) h hg S
    (∑ i : Fin (N + 1), monomial i (∑ j : Fin (N + 1), monomial j (MvPolynomial.X (.inl (i, j)))))
    (fun j => MvPolynomial.X (.inr (.inl j))) (fun j => MvPolynomial.X (.inr (.inr j))) ⊥
  obtain ⟨n, σ, -, rfl⟩ := fin.fin_param
  refine ⟨n, σ, fun M _ _ _ P p q => ?_⟩
  obtain ⟨x, y, G, a, b, μ⟩ := hN k M P p q
  obtain ⟨_, ⟨i, rfl⟩, r⟩ := H (MvPolynomial.eval (Sum.elim (fun t => (G.coeff t.1).coeff t.2) (Sum.elim a b)))
    (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩) bot_le M P x y p q (by
      convert μ using 1
      · simp only [Polynomial.map_sum, map_monomial, map_sum, coe_mapRingHom]
        conv_rhs => rw [G.as_sum_range' (N + 1) (Nat.lt_succ_of_le μ.le.1), Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [(G.coeff i).as_sum_range' (N + 1) (Nat.lt_succ_of_le (μ.le.2 i)), Finset.sum_range, map_sum]
        exact Finset.sum_congr rfl fun j _ => congrArg _ (congrArg _ (MvPolynomial.eval_X _))
      · exact funext fun _ => MvPolynomial.eval_X _
      · exact funext fun _ => MvPolynomial.eval_X _)
  exact ⟨i, r⟩

end w439130.v240138

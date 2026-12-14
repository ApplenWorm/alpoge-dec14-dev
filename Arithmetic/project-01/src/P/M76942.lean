import Mathlib

noncomputable section

open MvPolynomial

namespace w341306.w784715

theorem w208809 {R : Type} [CommRing R] [IsNoetherianRing R] {Φ : Ideal R → R → Prop} (h : ∀ P : Ideal R, P.IsPrime → ∃ u ∉ P, Φ P u) (I : Ideal R) :
    ∃ S : Set (Ideal R × R), S.Finite ∧ (∀ q ∈ S, Φ q.1 q.2) ∧ ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → ∃ q ∈ S, q.1 ≤ Q ∧ q.2 ∉ Q := by
  induction I using IsNoetherian.induction with
  | hgt I ih =>
  choose u u1 w780697 using fun P : Ideal.minimalPrimes I => h P P.2.1.1
  choose S s1 s2 w624511 using fun P : Ideal.minimalPrimes I => ih (P.1 ⊔ Ideal.span {u P})
    (P.2.1.2.trans_lt (left_lt_sup.2 fun l => u1 P (l (Ideal.mem_span_singleton_self _))))
  have := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).to_subtype
  refine ⟨⋃ P, insert (P.1, u P) (S P), Set.finite_iUnion fun P => (s1 P).insert _, fun q m => ?_, fun Q _ l => ?_⟩
  · obtain ⟨P, rfl | m⟩ := Set.mem_iUnion.1 m
    exacts [w780697 P, s2 P q m]
  obtain ⟨P, m, l⟩ := Ideal.exists_minimalPrimes_le l
  by_cases z : u ⟨P, m⟩ ∈ Q
  · obtain ⟨q, a, b⟩ := w624511 ⟨P, m⟩ Q ‹_› (sup_le l ((Ideal.span_singleton_le_iff_mem Q).2 z))
    exact ⟨q, Set.mem_iUnion.2 ⟨_, .inr a⟩, b⟩
  · exact ⟨_, Set.mem_iUnion.2 ⟨⟨P, m⟩, .inl rfl⟩, l, z⟩

variable {ι : Type} {Φ : Ideal (MvPolynomial ι ℚ) → MvPolynomial ι ℚ → Prop} (h : ∀ (K : Type) [Field K] [CharZero K] (x : ι → K),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u, aeval x u ≠ 0 ∧ Φ (RingHom.ker (aeval x : _ →ₐ[ℚ] K)) u)
include h

theorem v779970 {K : Type} [Field K] (f : MvPolynomial ι ℚ →+* K) (s : ∀ z, ∃ a b, z = f a / f b) : ∃ u ∉ RingHom.ker f, Φ (RingHom.ker f) u := by
  have := charZero_of_injective_ringHom (f.comp C).injective
  have e := aeval_unique f.toRatAlgHom
  have := h K (f.toRatAlgHom ∘ X) (eq_top_iff.2 fun z _ => (IntermediateField.mem_adjoin_range_iff ℚ _ z).2 (by rw [← e]; exact s z))
  rw [← e] at this
  exact this

theorem v738330 [Finite ι] : ∃ S : Set (Ideal (MvPolynomial ι ℚ) × MvPolynomial ι ℚ), S.Finite ∧ (∀ q ∈ S, Φ q.1 q.2) ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : ι → F), ∃ q ∈ S, (∀ P ∈ q.1, aeval y P = 0) ∧ aeval y q.2 ≠ 0 := by
  obtain ⟨S, s1, s2, w624511⟩ := w208809 (Φ := Φ) (fun P _ => by
    have := v779970 h (algebraMap _ P.ResidueField) fun z => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (_ ⧸ P) z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨a, b, rfl⟩
    rwa [Ideal.ker_algebraMap_residueField] at this) ⊥
  exact ⟨S, s1, s2, fun F _ _ y => w624511 _ (RingHom.ker_isPrime (aeval y : _ →ₐ[ℚ] F)) bot_le⟩

omit h in
theorem v489398 {n d : ℕ} {A : Type} [CommRing A] {F : MvPolynomial (Fin n) A} (h : F.IsHomogeneous d) :
    ∑ α : Finset.finsuppAntidiag Finset.univ d, monomial α.1 (F.coeff α.1) = F := by
  rw [Finset.sum_coe_sort _ fun α => monomial α (F.coeff α)]
  refine (Finset.sum_subset (fun m hm => Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩) fun m _ z => ?_).symm.trans F.as_sum.symm
  · rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  · rw [notMem_support_iff.1 z, map_zero]

end w341306.w784715

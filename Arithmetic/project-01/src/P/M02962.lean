import P.M32477

set_option autoImplicit false

open MvPolynomial w341306

namespace w675311.D

theorem w556393.w961102 {E ι : Type} [Field E] [CharZero E] {t : ℕ} (x : ι → E) (ψ : Fin t → MvPolynomial ι ℚ) :
    ∃ 𝒯 : Set (Set E), 𝒯.Finite ∧ ∀ O : ValuationSubring E, Over ℚ O → ((∃ T ∈ 𝒯, T ⊆ O) ↔ w767388 ψ O x) := by
  refine ⟨(fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, (Set.toFinite _).image _,
    fun O w628036 => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩⟩
  · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
    have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact w628036 c
      | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
    have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
    exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
  · rw [z, map_zero] at e
    exact zero_ne_one e
  · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])

theorem w556393.v704056 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

attribute [local irreducible] w141595 w547636 w770926

theorem w139698 : w591775 → (∀ a, 0 < a → w023567 a 0) → w709329 → w675311.w101886 → w906971 → ∀ a, 0 < a → w011840 a 0 := by
  intro o hm cl fib w548667 a ha s N n d t E _ _ x ψ top w281695 w113447
  obtain ⟨𝒯, fin, hT⟩ := w556393.w961102 x ψ
  obtain ⟨c', θ, w470490, tor⟩ := hm a ha N n d (v167553 s N d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, w465623, w085608, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 w470490 ℚ E (w770926 x) 𝒯 ((hC E _).2 w281695) fin
    fun T q O w628036 l => ⟨_, 1, w113447 O ((hT O w628036).1 ⟨T, q, l⟩), (o.w547636 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, w548667 E _ t p m x ψ τ f top w465623 w085608 fun O w628036 => by simpa only [hT O w628036] using fr O w628036,
    fun α => w556393.v704056 _ _ _ _ (ga α)⟩

end w675311.D

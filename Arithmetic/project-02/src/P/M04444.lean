module
public import P.M61537

@[expose] public section

namespace w387988.w607049.w618655

open MvPolynomial w439130.V.w618655

private theorem w036027 {ι F : Type} [Fintype ι] [Field F]
    [CharZero F] {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (w : ℕ → ℕ)
    (n : ℕ) :
    ∀ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), T.card = n → j + T.card ≤ T₀.card →
      T ⊆ T₀ → w991101 T ρ x → (∀ i ∉ T, v992012 ((w762873 w)^[j] m₀) (ρ i)) →
      (∀ i ∉ T₀, ρ i = ρ₀ i) →
      ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
        w991101 T ρ x ∧ (∀ i ∉ T, v992012 ((w762873 w)^[j] m₀) (ρ i)) ∧
        (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ w536890 (w ((w762873 w)^[j] m₀)) fun t : T => x t := by
  classical
  induction n with
  | zero =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : w536890 (w ((w762873 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, -⟩ := w067887 hx hb hex
      rw [Finset.card_eq_zero] at hn
      simp [hn] at hs
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩
  | succ n ih =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : w536890 (w ((w762873 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, ρ', hx', hb', w694965⟩ := w067887 hx hb hex
      have hcard : (T.erase s).card = n := by rw [Finset.card_erase_of_mem hs]; omega
      refine ih (j + 1) (T.erase s) ρ' hcard (by omega) ((Finset.erase_subset s T).trans hT) hx'
        ?_ ?_
      · intro i hi
        rw [Function.iterate_succ_apply']
        exact hb' i hi
      · intro i hi
        rw [w694965 i fun h => hi (hT h), hρ i hi]
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩

theorem w192549 {ι F : Type} [Fintype ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}
    (hx : w991101 T₀ ρ₀ x) (hρ : ∀ i ∉ T₀, v992012 m₀ (ρ₀ i)) (w : ℕ → ℕ) :
    ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
      w991101 T ρ x ∧ (∀ i ∉ T, v992012 ((w762873 w)^[j] m₀) (ρ i)) ∧
      (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ w536890 (w ((w762873 w)^[j] m₀)) fun t : T => x t :=
  w036027 w T₀.card 0 T₀ ρ₀ rfl (by simp) subset_rfl hx
    (by simpa using hρ) fun _ _ => rfl

end w387988.w607049.w618655

import P.M90124

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma w992772 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma w279708 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : w635421 w u F y) (hF' : w635421 w u F' y) : w635421 w u (F + F') y := by
  classical
  intro β i m hm
  have w081924 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [w081924] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma w379485 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : w635421 w u F y) : w635421 w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma w580512 {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    w635421 w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def w623643 (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ w635421 w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma w749699 : w623643 w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma w623643.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : w623643 w u a G y F) (hF' : w623643 w u a G y F') : w623643 w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, w736285, w163894⟩ := hF
  obtain ⟨R', hR', w671410, w464011⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, w279708 w163894 w464011⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem w736285 w671410

private lemma w623643.v480196 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : w623643 w u a G y F) : w623643 w u a G y (-F) := by
  obtain ⟨R, hR, w736285, w163894⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, w379485 w163894⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem w736285

private lemma w623643.w904060 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : w623643 w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : w623643 w u a G y F := by
  obtain ⟨R, hR, w736285, w163894⟩ := hF'
  refine ⟨R, hR, ?_, w163894⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h w736285

private lemma w795518 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, w623643 w u a G y (F i)) : w623643 w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => w623643.add) w749699 hF

private lemma w044574 {g : ℕ} (hG : w755146 u a g G) (w048693 : ∀ v, w635421 w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → w623643 w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c w526626 hc
  by_cases w046396 : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, w580512 hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact w046396
  push Not at w046396
  obtain ⟨v, w573381⟩ := w046396
  obtain ⟨hav, w800715⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr w573381)).symm
  have w869157 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : w623643 w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine w795518 _ _ fun γ hγ => ?_
    have w167722 := w800715 γ hγ
    have w713276 : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at w167722
      exact lt_irrefl _ w167722
    have w487339 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, w713276]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← w526626, map_add, w869157]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := w992772 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := w048693 v γ k m₂ (w487339 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.v480196.w904060 ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem w934703 : w708594 := by
  intro σ φ K _ _ w u a g y G F hG w048693 hF
  classical
  rw [as_sum F]
  exact w795518 _ _ fun β _ => w044574 hG w048693 _ β _ rfl fun i m hm => hF β i m hm

end w439130.w846084

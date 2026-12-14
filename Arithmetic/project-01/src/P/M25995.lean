module
public import P.M20771
public import P.M69962

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 Fintype

variable {g M s : ℕ} (T : w651927 g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.v668546 d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (w572590 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (w346771 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (w477261 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

theorem w340466
    (w577065 : ∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f))
    (hn : ∀ α, ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • Δ α) {e b p₀ : ℕ} (hs : s ≤ p₀)
    (h : T.cone.w276765 g e b fun _ => p₀) :
    (w434246 T f Δ hf hq w572590 hΔ w346771 w477261).w276765 g e b fun _ => p₀ := by
  intro d p _ hp x hx
  have hps : ¬ p ∣ s.factorial := fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hdvd) (not_le.mpr (hs.trans_lt hp))
  have w290885 : ∀ (S : Type) [CommRing S] [Algebra (w357961.w080701.w702044 p) S]
      (y : w357961.w560388.w846893.w300491 p (T.cone.θ ⊕ T.cone.η) S),
      (w434246 T f Δ hf hq w572590 hΔ w346771 w477261).w884527 y → T.cone.w884527 y := by
    intro S _ _ y ⟨hy, α, hα⟩
    refine ⟨fun F hF => ?_, α, ?_⟩
    · obtain ⟨a, ha⟩ := w577065 F hF
      refine w451509.w312513 (N := s.factorial) (n := a) (w357961.w080701.w702044 p) hps hy ?_
      show (s.factorial : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) ^ a * F ∈ Ideal.span (Set.range f)
      rwa [← Nat.cast_pow, ← nsmul_eq_mul]
    · obtain ⟨n, a, hna, he⟩ := hn α
      have hpn : ¬ p ∣ n := fun hdvd =>
        hps ((Nat.Prime.prime (Fact.out : p.Prime)).dvd_of_dvd_pow (hdvd.trans hna))
      have hu := (w451509.w455346 (w357961.w080701.w702044 p) S hpn).map
        (WittVector.constantCoeff (p := p) (R := S))
      rw [he, nsmul_eq_mul, map_mul, map_natCast, ← WittVector.constantCoeff_apply, map_mul]
      rw [← WittVector.constantCoeff_apply] at hα
      exact hu.mul hα
  obtain ⟨P, w795580, w713276, w451795⟩ := h d p hp x fun j => w290885 _ _ (hx j)
  exact ⟨P, w795580, w713276, fun S _ _ y hy => w451795 S y (w290885 S y hy)⟩

theorem v092244 : v472481 := by
  intro g M s T e b p₀ hT hs h
  obtain ⟨f, hf, w577065, hqb, hch⟩ := hT.w961102
  have w374706 := fun α => (hch α).2
  choose n Δ hna w086869 w484094 w346771 w477261 using w374706
  have hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f) :=
    fun y => (hqb y).imp fun _ h => ⟨h.1, h.2.2⟩
  have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α :=
    fun α => ⟨n α, (hna α).elim fun a ha => ne_zero_of_dvd_ne_zero
      (pow_ne_zero a (Nat.factorial_ne_zero s)) ha, w086869 α⟩
  exact ⟨w434246 T f Δ (fun j => (hf j).2.2) hq (fun α => (hch α).1) hΔ w346771 w477261,
    w479825 T f Δ _ hq _ hΔ w346771 w477261 fun j => (hf j).1,
    w089438 T f Δ _ hq _ hΔ w346771 w477261 hT (fun j => (hf j).2.1) w484094 hqb,
    w340466 T f Δ _ hq _ hΔ w346771 w477261 w577065
      (fun α => (hna α).elim fun a ha => ⟨n α, a, ha, w086869 α⟩) hs h⟩

end w439130.w611278.w808686

module
public import P.M34537
public import P.M51587
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

open MvPolynomial

namespace w729997

variable {A V : Type*} [CommRing A] [Fintype V] [DecidableEq V]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

omit [Fintype V] [DecidableEq V] in
private lemma w929218 (wt : V → ℕ) (e : V →₀ ℕ) :
    Finsupp.weight (fun v ↦ (wt v : ℤ)) e = (Finsupp.weight wt e : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  push_cast
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma w290848 {wt : V → ℕ} {φ : MvPolynomial V A} {m : ℕ}
    (h : φ.IsWeightedHomogeneous wt m) :
    φ.IsWeightedHomogeneous (fun v ↦ (wt v : ℤ)) (m : ℤ) := by
  intro d hd
  rw [w929218, h hd]

omit [Fintype V] in
private lemma w932834 {wt : V → ℕ} {φ : MvPolynomial V A} {D : ℤ}
    (h : φ.IsWeightedHomogeneous (fun v ↦ (wt v : ℤ)) D) :
    ∃ m, φ.IsWeightedHomogeneous wt m := by
  by_cases hφ : φ = 0
  · exact ⟨0, hφ ▸ isWeightedHomogeneous_zero _ _ _⟩
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hφ
  refine ⟨Finsupp.weight wt d, fun d' hd' ↦ ?_⟩
  have := (h hd').trans (h hd).symm
  rw [w929218, w929218] at this
  exact_mod_cast this

omit [Fintype V] in
private lemma w890200 (wt : V → ℕ) {b : Finset V}
    (eqn : b → MvPolynomial V A) (w572590 : ∀ i, ∃ m, (eqn i).IsWeightedHomogeneous wt m) :
    ∃ m, (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det.IsWeightedHomogeneous wt m := by
  choose m hm using w572590
  refine w932834 (D := ∑ i, (m i : ℤ) - ∑ i : b, (wt i : ℤ)) ?_
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have w728137 : (∏ i : b, pderiv (i : V) (eqn (σ i))).IsWeightedHomogeneous (fun v ↦ (wt v : ℤ))
      (∑ i, ((m (σ i) : ℤ) - wt i)) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ ↦
      IsWeightedHomogeneous.pderiv (w290848 (hm (σ i))) (sub_add_cancel _ _)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i ↦ (m i : ℤ))] at w728137
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact w728137
  · rw [Units.neg_smul, one_smul]; exact w728137.neg

omit [Fintype V] [DecidableEq V] in
private lemma w561861 (wt : V → ℕ) {G : MvPolynomial V A} {k : ℕ}
    (hG : G.IsWeightedHomogeneous wt k) (u : MvPolynomial V A) (m : ℕ) :
    weightedHomogeneousComponent wt (m + k) (u * G) = weightedHomogeneousComponent wt m u * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := weightedHomogeneousSubmodule A wt)
    (a := u) (n := m + k) hG (Nat.le_add_left k m)
  have e : ∀ (x : MvPolynomial V A) (n : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule A wt) x n : MvPolynomial V A) =
        weightedHomogeneousComponent wt n x :=
    fun x n ↦ weightedDecomposition.decompose'_apply A wt x n
  rwa [e, e, Nat.add_sub_cancel] at this

theorem w151608 [IsNoetherianRing A] (wt : V → ℕ)
    (I : Ideal (MvPolynomial V A))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent wt m G ∈ I) (b : Finset V)
    (t : MvPolynomial V A) {d : ℕ} (ht : t.IsWeightedHomogeneous wt d)
    (h : (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom.Etale) :
    ∃ (n : ℕ) (eqn : Fin n → b → MvPolynomial V A) (Δ : Fin n → MvPolynomial V A),
      (∀ α i, eqn α i ∈ I) ∧ (∀ α, ∃ m, (Δ α).IsWeightedHomogeneous wt m) ∧
      (∀ α, (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, t ∣ Δ α) ∧ t ∈ (I ⊔ Ideal.span (Set.range Δ)).radical := by
  classical
  let s : Set (MvPolynomial V A) := {G | G ∈ I ∧ ∃ m, G.IsWeightedHomogeneous wt m}
  have hs : Ideal.span s = I := by
    refine le_antisymm (Ideal.span_le.2 fun G hG ↦ hG.1) fun G hG ↦ ?_
    have hsum := sum_weightedHomogeneousComponent wt G
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G)] at hsum
    rw [← hsum]
    exact Ideal.sum_mem _ fun m _ ↦ Ideal.subset_span
      ⟨hI G hG m, m, weightedHomogeneousComponent_isWeightedHomogeneous m G⟩
  let S : Set (MvPolynomial V A) := {Δ | ∃ eqn : b → MvPolynomial V A, (∀ i, eqn i ∈ I) ∧
      (∃ m, Δ.IsWeightedHomogeneous wt m) ∧
      (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∣ Δ ∧
      (∀ G ∈ I, Δ * G ∈ Ideal.span (Set.range eqn)) ∧ t ∣ Δ}
  have hlocal : ∀ q : Ideal (MvPolynomial V A), q.IsPrime → I ≤ q → t ∉ q → ∃ Δ ∈ S, Δ ∉ q := by
    intro q hq hIq w710418
    obtain ⟨eqn, heqs, w557112⟩ :=
      w764354 I s hs b t h.formallyUnramified q hIq w710418
    have w669612 : ∀ i, eqn i ∈ I := fun i ↦ (heqs i).1
    obtain ⟨u, w708448, hu⟩ :=
      w953060 I b t h q hIq w710418 eqn w669612 w557112
    have w513829 : (Ideal.span (Set.range eqn)).IsHomogeneous (weightedHomogeneousSubmodule A wt) :=
      Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact (heqs i).2)
    obtain ⟨m, w125084⟩ : ∃ m, weightedHomogeneousComponent wt m u ∉ q := by
      by_contra! w264725
      apply w708448
      have hsum := sum_weightedHomogeneousComponent wt u
      rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp u)] at hsum
      rw [← hsum]
      exact Ideal.sum_mem _ fun m _ ↦ w264725 m
    have hum : ∀ G ∈ I, weightedHomogeneousComponent wt m u * G ∈ Ideal.span (Set.range eqn) := by
      intro G hG
      rw [← hs] at hG
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
      · rintro G ⟨w669937, k, hk⟩
        rw [← w561861 wt hk]
        exact weightedHomogeneousComponent_mem_of_mem A wt w513829 (hu G w669937) _
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact add_mem hx hy
      · intro a x _ hx
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ hx
    obtain ⟨d0, w579870⟩ := w890200 wt eqn fun i ↦ (heqs i).2
    refine ⟨(Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det *
      weightedHomogeneousComponent wt m u * t, ⟨eqn, w669612,
        ⟨_, (w579870.mul (weightedHomogeneousComponent_isWeightedHomogeneous m u)).mul ht⟩,
        dvd_mul_of_dvd_left (dvd_mul_right _ _) _, fun G hG ↦ ?_, dvd_mul_left _ _⟩, ?_⟩
    · have := Ideal.mul_mem_left _ (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det
        (hum (t * G) (I.mul_mem_left t hG))
      convert this using 1
      ring
    · intro hmem
      rcases hq.mem_or_mem hmem with h1 | h1
      · rcases hq.mem_or_mem h1 with h2 | h2
        · exact w557112 h2
        · exact w125084 h2
      · exact w710418 h1
  have w062432 : t ∈ (I ⊔ Ideal.span S).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro q ⟨w841292, hq⟩
    by_contra w710418
    obtain ⟨Δ, hΔ, w424889⟩ := hlocal q hq (le_sup_left.trans w841292) w710418
    exact w424889 (w841292 (Ideal.mem_sup_right (Ideal.subset_span hΔ)))
  obtain ⟨k, hk⟩ := w062432
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hk
  obtain ⟨T, hTS, w251034⟩ := Submodule.mem_span_finite_of_mem_span hc
  have w926297 : ∀ α : Fin T.card, (T.equivFin.symm α : MvPolynomial V A) ∈ S :=
    fun α ↦ hTS (T.equivFin.symm α).2
  choose eqn w572590 hhom w557112 w477261 w990924 using w926297
  refine ⟨T.card, eqn, fun α ↦ T.equivFin.symm α, w572590, hhom, w557112, w477261, w990924, k, ?_⟩
  rw [← hac]
  refine Submodule.add_mem_sup ha (Submodule.span_mono ?_ w251034)
  intro x hx
  exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩

end w729997

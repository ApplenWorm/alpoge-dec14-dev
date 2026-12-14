module
public import P.M84769

public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial

variable {g : ℕ}

private def w140685 {S : Type*} [Add S] (v : Fin g × Fin g → S) : Matrix (Fin g) (Fin g) S :=
  Matrix.of fun j k => v (j, k) + v (k, j)

private def w625440 {S : Type*} [CommRing S] (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast * X + B.map Int.cast - X * C.map Int.cast * X - X * D.map Int.cast +
    C.map Int.cast

private def w019962 {S : Type*} [CommRing S] (A C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast - X * C.map Int.cast - C.map Int.cast * X - D.map Int.cast

private lemma w180592 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix (Fin g) (Fin g) ℤ) : f.mapMatrix (A.map Int.cast) = A.map Int.cast := by
  ext j k
  simp

private lemma w818624 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (w625440 A B C D X) = w625440 A B C D (f.mapMatrix X) := by
  simp only [w625440, map_add, map_sub, map_mul, w180592]

private lemma w435733 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (w019962 A C D X) = w019962 A C D (f.mapMatrix X) := by
  simp only [w019962, map_sub, map_mul, w180592]

private lemma w386997 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (v : Fin g × Fin g → S) : f.mapMatrix (w140685 v) = w140685 (f ∘ v) := by
  ext j k
  simp [w140685]

private lemma w923953 : Algebra.Transcendental ℤ ℝ := by
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  have hle := Algebra.IsAlgebraic.cardinalMk_le_max ℤ ℝ
  rw [Cardinal.mk_real, Cardinal.mk_int, max_self] at hle
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hle

private lemma w541597 (ι : Type) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℤ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ ℝ
  have : Algebra.Transcendental ℤ ℝ := w923953
  have w713276 : Nonempty s := hs.nonempty_iff_transcendental.2 this
  have hcard := hs.lift_cardinalMk_eq_max_lift
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_int] at hcard
    have hs0 : Cardinal.mk s ≤ Cardinal.aleph0 := (Cardinal.lt_aleph0_of_finite s).le
    have : Cardinal.continuum ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le le_rfl hs0) le_rfl
    exact (not_le.mpr Cardinal.aleph0_lt_continuum) this
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : ι → s := fun i => Infinite.natEmbedding s (e i)
  have hf : Function.Injective f :=
    (Infinite.natEmbedding s).injective.comp (Fin.val_injective.comp e.injective)
  exact ⟨Subtype.val ∘ f, hs.1.comp f hf⟩

private lemma w461921 {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℤ x)
    {P : Matrix (Fin g) (Fin g) (MvPolynomial ι ℤ)}
    (h : (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom.mapMatrix P = 0) : P = 0 := by
  ext j k : 1
  have hjk := congrArg (fun M => M j k) h
  simp only [RingHom.mapMatrix_apply, map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Matrix.zero_apply] at hjk
  simpa using hx.eq_zero_of_aeval_eq_zero _ hjk

private lemma w324447 {x : Fin g × Fin g → ℝ}
    (hx : AlgebraicIndependent ℤ x) (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (w795422 : w625440 A B C D (w140685 x) = 0) (w588651 : w019962 A C D (w140685 x) = 0)
    (v : Fin g × Fin g → ℤ) :
    w625440 A B C D (w140685 v) = 0 ∧ w019962 A C D (w140685 v) = 0 := by
  let φ := (aeval x : MvPolynomial (Fin g × Fin g) ℤ →ₐ[ℤ] ℝ).toRingHom
  let ψ := (MvPolynomial.eval v : MvPolynomial (Fin g × Fin g) ℤ →+* ℤ)
  have hφ : φ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = x := by
    funext p
    simp [φ]
  have hψ : ψ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = v := by
    funext p
    simp [ψ]
  have h1 : w625440 A B C D (w140685 (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    w461921 hx (by rw [w818624, w386997, hφ, w795422])
  have h2 : w019962 A C D (w140685 (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    w461921 hx (by rw [w435733, w386997, hφ, w588651])
  constructor
  · have := congrArg ψ.mapMatrix h1
    rwa [w818624, w386997, hψ, map_zero] at this
  · have := congrArg ψ.mapMatrix h2
    rwa [w435733, w386997, hψ, map_zero] at this

private lemma w247315 (A : Matrix (Fin g) (Fin g) ℤ) : A.map (Int.cast : ℤ → ℤ) = A := by
  ext j k
  simp

private lemma w662884 (A : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ, A * w140685 v = w140685 v * A) (i j k : Fin g) :
    A j k = if j = k then A i i else 0 := by
  have hoff : ∀ a b : Fin g, a ≠ b → A a b = 0 := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (b, b) 1))
    simp [Matrix.mul_apply, w140685, Pi.single_apply, hab, mul_add, Finset.sum_add_distrib] at this
    omega
  have hdiag : ∀ a b : Fin g, a ≠ b → A a a = A b b := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (a, b) 1))
    simp [Matrix.mul_apply, w140685, Pi.single_apply, hab, Ne.symm hab] at this
    omega
  split_ifs with hjk
  · subst hjk
    by_cases hij : j = i
    · rw [hij]
    · exact hdiag j i hij
  · exact hoff j k hjk

private lemma w629295 (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ,
      w625440 A B C D (w140685 v) = 0 ∧ w019962 A C D (w140685 v) = 0) :
    B = 0 ∧ C = 0 ∧ D = A ∧ ∀ v : Fin g × Fin g → ℤ, A * w140685 v = w140685 v * A := by
  have w579418 : w140685 (0 : Fin g × Fin g → ℤ) = 0 := by
    ext j k
    simp [w140685]
  obtain ⟨w070737, w030510⟩ := h 0
  simp only [w625440, w019962, w247315, w579418, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, sub_zero] at w070737 w030510
  have hD : D = A := (sub_eq_zero.mp w030510).symm
  have htwo : w140685 (fun p : Fin g × Fin g => if p.1 = p.2 then (1 : ℤ) else 0) =
      (2 : ℤ) • (1 : Matrix (Fin g) (Fin g) ℤ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [w140685]
    · simp [w140685, hjk, Ne.symm hjk]
  have hC : C = 0 := by
    have w588651 := (h fun p => if p.1 = p.2 then (1 : ℤ) else 0).2
    rw [htwo] at w588651
    simp only [w019962, w247315, hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at w588651
    ext j k
    have hjk := congrArg (fun M => M j k) w588651
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hjk
    rw [Matrix.zero_apply]
    omega
  have hB : B = 0 := by
    rw [hC, add_zero] at w070737
    exact w070737
  refine ⟨hB, hC, hD, fun v => ?_⟩
  have w795422 := (h v).1
  simp only [w625440, w247315, hB, hC, hD, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    sub_zero] at w795422
  exact sub_eq_zero.mp w795422

private def v452367 (x : Fin g × Fin g → ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  (w140685 x).map (↑) + Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)

private lemma w812480 (x : Fin g × Fin g → ℝ) : w137641 (v452367 x) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases hjk : j = k
    · rw [hjk]
    · simp [v452367, w140685, hjk, Ne.symm hjk, add_comm]
  · have w588651 : (v452367 x).map Complex.im = 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [v452367, w140685]
      · simp [v452367, w140685, hjk]
    rw [w588651]
    exact Matrix.PosDef.one

private lemma w432843 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ≠ 0) (h : w004090 γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * w105714 γ τ := by
  unfold w004090 at h
  by_cases hd : IsUnit (w105714 γ τ).det
  · calc _ = (_ * (w105714 γ τ)⁻¹) * w105714 γ τ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      _ = τ * w105714 γ τ := by rw [h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.mul_zero] at h
    exact absurd h.symm hτ

private lemma w713084 (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) ℝ)
    (h : A.map (Int.cast : ℤ → ℂ) * (X.map (↑) + Complex.I • 1) + B.map Int.cast =
      (X.map (↑) + Complex.I • 1) *
        (C.map Int.cast * (X.map (↑) + Complex.I • 1) + D.map Int.cast)) :
    w625440 A B C D X = 0 ∧ w019962 A C D X = 0 := by
  let φ := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hcast : ∀ M : Matrix (Fin g) (Fin g) ℤ, M.map (Int.cast : ℤ → ℂ) = φ (M.map Int.cast) := by
    intro M
    ext j k
    simp [φ]
  have hX : X.map (↑) = φ X := rfl
  have key : φ (w625440 A B C D X) + Complex.I • φ (w019962 A C D X) = 0 := by
    rw [hcast, hcast, hcast, hcast, hX, ← sub_eq_zero] at h
    rw [← h]
    simp only [w625440, w019962, map_add, map_sub, map_mul, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul,
      Complex.I_mul_I, Matrix.mul_assoc]
    module
  refine ⟨?_, ?_⟩ <;> ext j k
  · have := congrArg Complex.re (congrArg (fun M => M j k) key)
    simpa [φ] using this
  · have := congrArg Complex.im (congrArg (fun M => M j k) key)
    simpa [φ] using this

theorem w962030 : w765251 := by
  intro g
  obtain ⟨x, hx⟩ := w541597 (Fin g × Fin g)
  refine ⟨v452367 x, w812480 x, fun γ hγ hfix => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · left
    ext i
    rcases i with i | i <;> exact i.elim0
  have hτ : v452367 x ≠ 0 := by
    intro h0
    have := congrArg (fun M => (M ⟨0, hg⟩ ⟨0, hg⟩).im) h0
    simp [v452367] at this
  have heq := w432843 hτ hfix
  have w031928 : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ = M.toBlocks₁₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ = M.toBlocks₁₂.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ = M.toBlocks₂₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ = M.toBlocks₂₂.map Int.cast :=
    fun M => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨w206190, h12, h21, w209487⟩ := w031928 γ
  unfold w105714 at heq
  rw [w206190, h12, h21, w209487] at heq
  obtain ⟨w795422, w588651⟩ := w713084 _ _ _ _ _ heq
  obtain ⟨hB, hC, hD, hcomm⟩ := w629295 _ _ _ _
    (w324447 hx _ _ _ _ w795422 w588651)
  have hA : γ.toBlocks₁₁ = γ.toBlocks₁₁ ⟨0, hg⟩ ⟨0, hg⟩ • 1 := by
    ext j k
    rw [w662884 _ hcomm ⟨0, hg⟩ j k]
    by_cases hjk : j = k <;> simp [hjk]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ.toBlocks₁₁ = c • 1 := ⟨_, hA⟩
  have w056674 : γ = c • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks γ]
    rw [hB, hC, hD, hc, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [SymplecticGroup.mem_iff, w056674, transpose_smul, transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hγ
  have hentry := congrArg (fun M => M (Sum.inl ⟨0, hg⟩) (Sum.inr ⟨0, hg⟩)) hγ
  simp only [Matrix.smul_apply, Matrix.J, fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.one_apply_eq, smul_eq_mul] at hentry
  have hcc : c * c = 1 := by linear_combination -hentry
  rcases mul_self_eq_one_iff.mp hcc with h1 | h1
  · left
    rw [w056674, h1, one_smul]
  · right
    rw [w056674, h1, neg_smul, one_smul]

end w439130.w611278


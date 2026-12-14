import P.M83323

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892

noncomputable section

namespace w140342

variable {K : w186652} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : w167906 K}
  {T : w424533 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X)}

private theorem w465852 {L : Type} [CommRing L] [Algebra K L] {p : MvPolynomial (Fin (r + 1)) K}
    {n : ℕ} (h : p.IsHomogeneous n) (a : L) (x : Fin (r + 1) → L) : aeval (a • x) p = a ^ n * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

private def w000605 (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) : MvPolynomial (Fin (r + 1)) K :=
  ∑ k ∈ Finset.range (q.totalDegree + 1), X o ^ (q.totalDegree - k) * homogeneousComponent k q

private theorem w892464 (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) :
    (w000605 o q).IsHomogeneous q.totalDegree :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    convert (isHomogeneous_X_pow (R := K) o (q.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k q) using 1
    exact (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm

private theorem w737939 (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) {L : Type} [Field L]
    [Algebra K L] (y : Fin (r + 1) → L) (hy : y o ≠ 0) :
    aeval y (w000605 o q) = y o ^ q.totalDegree * aeval ((y o)⁻¹ • y) q := by
  set x := (y o)⁻¹ • y
  have hy' : y = y o • x := by rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  have e : ∀ k, aeval y (homogeneousComponent k q) = y o ^ k * aeval x (homogeneousComponent k q) := fun k => by
    rw [← w465852 (homogeneousComponent_isHomogeneous k q), ← hy']
  calc aeval y (w000605 o q)
      = ∑ k ∈ Finset.range (q.totalDegree + 1), y o ^ q.totalDegree * aeval x (homogeneousComponent k q) := by
        rw [w000605, map_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_mul, map_pow, aeval_X, e, ← _root_.mul_assoc, ← pow_add,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = y o ^ q.totalDegree * aeval x q := by
        rw [← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]

private theorem w162286 (hψ : w818322 T ψ) (X : Set G.X.left) (hX : IsClosed X) {o : Fin (r + 1)}
    (ho : T.w449565 o) : ∃ Q : Finset (MvPolynomial (Fin (r + 1)) K), ∀ (P : T.w300491 v864631) x, T.w588642 P o x →
      (Set.range (ψ v864631 P).toMul.left ⊆ X ↔ ∀ q ∈ Q, aeval x q = 0) := by
  classical
  let Z : Set (PrimeSpectrum (w837537 ρ o)) := w757807 ψ ho ⁻¹' X
  have w512847 : IsClosed Z := hX.preimage (w757807 ψ ho).continuous
  let J' : Ideal (MvPolynomial (Fin (r + 1)) K) := (PrimeSpectrum.vanishingIdeal Z).comap (Ideal.Quotient.mk _)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J'
  refine ⟨s, fun P x h => ?_⟩
  set φ := w700387 x (T.w400288 h).1 (T.w400288 h).2
  have hP := w273281 ho hψ h
  obtain ⟨x₀⟩ : Nonempty (Spec (.of v864631)) := inferInstanceAs (Nonempty (PrimeSpectrum v864631))
  have hsub : Subsingleton (Spec (.of v864631)) := inferInstanceAs (Subsingleton (PrimeSpectrum v864631))
  have hrange : Set.range (ψ v864631 P).toMul.left ⊆ X ↔ (ψ v864631 P).toMul.left x₀ ∈ X :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨z, hz⟩ => hz ▸ Subsingleton.elim x₀ z ▸ H⟩
  have hx0 : x₀.asIdeal = ⊥ := (Ideal.eq_bot_or_top x₀.asIdeal).resolve_right x₀.2.ne_top
  have e1 : Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set _) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, w512847.closure_eq]
  have hx : (ψ v864631 P).toMul.left x₀ =
      w757807 ψ ho (PrimeSpectrum.comap (φ : w837537 ρ o →+* v864631) x₀) := by
    rw [hP]; rfl
  have key : ∀ b : w837537 ρ o,
      b ∈ (PrimeSpectrum.comap (φ : w837537 ρ o →+* v864631) x₀).asIdeal ↔ φ b = 0 := fun b => by
    change b ∈ Ideal.comap (φ : w837537 ρ o →+* v864631) x₀.asIdeal ↔ _
    rw [Ideal.mem_comap, hx0, Ideal.mem_bot]; rfl
  have hφ : ∀ q, φ (Ideal.Quotient.mk _ q) = aeval x q := fun q => Ideal.Quotient.lift_mk _ _ _
  rw [hrange, hx]
  change PrimeSpectrum.comap (φ : w837537 ρ o →+* v864631) x₀ ∈ Z ↔ _
  rw [e1, PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro H q hq
    have hq' : q ∈ J' := hs ▸ Submodule.subset_span hq
    rw [← hφ, ← key]
    exact H hq'
  · intro H b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, key, hφ]
    have hq : q ∈ J' := hb
    have hle := (Submodule.span_le (p := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) K →ₐ[K] v864631))).2
      fun q hq => RingHom.mem_ker.2 (H q hq)
    rw [← hs] at hq
    exact RingHom.mem_ker.1 (hle hq)

theorem w456703 (hψ : w818322 T ψ) (X : Set G.X.left) (hX : IsClosed X) :
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), v178736 σ ∧
      ∀ P y, T.v753664 P y → (Set.range (ψ v864631 P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
  classical
  have w307765 : ∀ o, T.w449565 o → ∃ Q : Finset (MvPolynomial (Fin (r + 1)) K), ∀ (P : T.w300491 v864631) x,
      T.w588642 P o x → (Set.range (ψ v864631 P).toMul.left ⊆ X ↔ ∀ q ∈ Q, aeval x q = 0) :=
    fun o ho => w162286 hψ X hX ho
  choose Q hQ using w307765
  let Q' : Fin (r + 1) → Finset (MvPolynomial (Fin (r + 1)) K) := fun o => if ho : T.w449565 o then Q o ho else ∅
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma Q'
  let e := S.equivFin
  refine ⟨S.card, fun i => MvPolynomial.X (e.symm i).1.1 * w000605 (e.symm i).1.1 (e.symm i).1.2,
    fun i => ⟨_, (isHomogeneous_X K _).mul (w892464 _ _)⟩, ?_⟩
  rintro P y ⟨j₀, h₀, w095346⟩
  have hat : ∀ o, T.w449565 o → y o ≠ 0 → T.w588642 P o ((y o)⁻¹ • y) := fun o ho hyo => by
    have hu : y j₀ * (y o)⁻¹ * ((y j₀)⁻¹ • y) o = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have := T.smul ho w095346 hu
    rwa [smul_smul, show y j₀ * (y o)⁻¹ * (y j₀)⁻¹ = (y o)⁻¹ by field_simp] at this
  have eval : ∀ o (q : MvPolynomial (Fin (r + 1)) K), y o ≠ 0 → aeval y (MvPolynomial.X o * w000605 o q) =
      y o * (y o ^ q.totalDegree * aeval ((y o)⁻¹ • y) q) := fun o q hyo => by
    rw [map_mul, aeval_X, w737939 o q y hyo]
  have hc := T.w400542 w095346
  constructor
  · intro H i
    have hq : (e.symm i).1.2 ∈ Q' (e.symm i).1.1 := (Finset.mem_sigma.1 (e.symm i).2).2
    rcases eq_or_ne (y (e.symm i).1.1) 0 with h0 | h0
    · simp [h0]
    · by_cases ho : T.w449565 (e.symm i).1.1
      · simp only [Q', dif_pos ho] at hq
        rw [eval _ _ h0, (hQ _ ho P _ (hat _ ho h0)).1 H _ hq]
        simp
      · simp [Q', dif_neg ho] at hq
  · intro H
    refine (hQ j₀ hc P _ (hat j₀ hc h₀)).2 fun q hq => ?_
    have hmem : (⟨j₀, q⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, by simpa [Q', dif_pos hc] using hq⟩
    have := H (e ⟨_, hmem⟩)
    simp only [Equiv.symm_apply_apply] at this
    rw [eval j₀ q h₀] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h₀)).resolve_left (pow_ne_zero _ h₀)

end w140342

end

end w630365.w167906

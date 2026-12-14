module
public import P.M04990

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w601603 w812110

theorem w473788.w118227 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : v178736 ρ) {ω : w473788 ρ} {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.w126505 o ξ) (hΛ : ∀ b, ω.Λ b = ∅) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : v178736 σ) (w786965 : ∃ i, aeval ξ (σ i) ≠ 0) :
    ω.w524619 o ξ σ := by
  classical
  obtain ⟨i₀, hi₀⟩ := w786965
  intro O b hk w529691 w538510
  obtain ⟨h, hh⟩ := v768555 Φ (hΛ b)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  have hδ : ∀ i y, aeval x (w408473 (h i) y) = Φ.D i (aeval x y) :=
    fun i y => w475676 (Φ.D i) (hh i) y
  let word : List (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k → MvPolynomial (Fin (r + 1)) k :=
    fun l y => l.foldr (fun j y => w408473 (h j) y) y
  have w601594 : ∀ l y, aeval x (word l y) = (l.map Φ.D).foldr (fun D f => D f) (aeval x y) := by
    intro l y
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [word, List.foldr_cons, List.map_cons] at ih ⊢
      rw [hδ, ih]
  by_contra hno
  push_neg at hno
  have hlt : ∀ i l, O.valuation (aeval x (word l (σ i))) < 1 := by
    intro i l
    rw [w601594]
    refine hno i (l.map Φ.D) fun D hD a => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hD
    exact ⟨Φ.e j a, (Φ.w164313 j a).symm⟩
  have hx0 : aeval x (σ i₀) ≠ 0 := by
    obtain ⟨e, he⟩ := hσ i₀
    have hxs : x = (ξ b)⁻¹ • ξ := funext fun l => by simp [x, div_eq_inv_mul]
    rw [hxs, w883088.w465852 he]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w529691)) hi₀
  let φ : MvPolynomial (Fin (r + 1)) k →+* O :=
    eval₂Hom ((algebraMap k K).codRestrict O.toSubring hk) fun l => ⟨x l, w538510 l⟩
  have hφ : ∀ y, (φ y : K) = aeval x y := by
    intro y
    rw [aeval_def]
    exact eval₂_comp_left O.toSubring.subtype _ _ y
  set P0 := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) with hP0
  set I : Ideal (MvPolynomial (Fin (r + 1)) k) :=
    P0 ⊔ Ideal.span (Set.range fun q : ι' × List (Fin Φ.n) => word q.2 (σ q.1))
  have w290253 : ∀ i, ∀ y ∈ P0, w408473 (h i) y ∈ P0 := by
    intro i y hy
    rw [hP0, RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  have w767968 : ∀ i, ∀ y ∈ I, w408473 (h i) y ∈ I := by
    intro i y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine add_mem (Ideal.mem_sup_left (w290253 i a ha)) (Ideal.mem_sup_right ?_)
    refine w585371 (w408473 (h i)) ?_ c hc
    rintro _ ⟨q, rfl⟩
    exact Ideal.subset_span ⟨(q.1, i :: q.2), rfl⟩
  set Q := Ideal.comap φ (IsLocalRing.maximalIdeal O) with hQ
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hIQ : I ≤ Q := by
    refine sup_le (fun y hy => ?_) (Ideal.span_le.2 ?_)
    · have h0 : φ y = 0 := Subtype.ext (by rw [hφ]; exact RingHom.mem_ker.1 hy)
      rw [hQ, Ideal.mem_comap, h0]
      exact zero_mem _
    · rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, hQ, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hφ]
      exact hlt q.1 q.2
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.IsPrime.radical_le_iff ‹Q.IsPrime›).2 hIQ)
  haveI : p.IsPrime := hp.1.1
  have w028249 : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
    rw [← w738058]
    exact w809194 (w408473 (h i)) (w973808 _ (w767968 i))
      (Ideal.radical_isRadical I) hp y hy
  have w456186 : P0 ≤ p := fun y hy => hp.1.2 (Ideal.le_radical (Ideal.mem_sup_left hy))
  have hle := w726105.w249423 hρ Φ (hΛ b) w529691 (fun i l => (hh i l).symm) p w456186 w028249
  have w205544 : σ i₀ ∈ p :=
    hp.1.2 (Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨(i₀, []), rfl⟩)))
  exact hx0 (RingHom.mem_ker.1 (hle w205544))

end w387988.w430892

import P.M45309
import P.M95348

noncomputable section

namespace w439130.w705092.w494574.w209264

open w541206.w676963
open w541206.w676963 Set Cone w541206
open scoped LaurentSeries

namespace w751292

theorem w020001 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem w096455 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem w753714 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : w569116 R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [w569116.c, w569116.map, HahnSeries.map_coeff]

theorem w919503 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (D : v296206 R g n)
    (ρ : R →+* R') (p : v185394 n) : (D.map ρ).v493246 p = ρ (D.v493246 p) := by
  rcases p with p | p
  · exact w753714 D.tow569116 ρ p.1 p.2
  · rfl

theorem w319597 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) (p : ℕ → R) (y : R⸨X⸩) :
    v080867 (ρ ∘ p) (y.map ρ) = ρ (v080867 p y) := by
  unfold v080867
  have e : (fun l : ℕ => (y.map ρ).coeff (-(l : ℤ)) * (ρ ∘ p) l) =
      fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l) := by
    funext l
    simp [HahnSeries.map_coeff]
  rw [e]
  by_cases hf : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite
  · exact (map_finsum ρ hf).symm
  · have hs : (Function.support fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l)) =
        Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      exact not_congr (map_eq_zero_iff ρ hρ)
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), map_zero]

theorem v478784 (cells : w541206.v476208.v174840) {K : Type} [Field K] [CharZero K]
    (O : ValuationSubring K) (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g)
    (D : w569116 K g) (w573381 : D.v225906) (hn : D.v645707)
    (w046396 : ∀ p ∈ w541206.w740608 g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : w569116 O g, D₀.v225906 ∧ D₀.v645707 ∧ D₀.map O.subtype = D := by
  have w264725 := (cells.w930249.generate K O.toSubring g D hg
    (w096455 O hq _ (Nat.factorial_ne_zero _)) w573381).2 hn w046396
  obtain ⟨D₀, h1, h2, h3, -⟩ :=
    (cells.w930249.w814691 K g D w573381).2.2.2.2.2.2 O O.subtype O.subtype_injective
    (fun j w => ⟨⟨_, w264725 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end w751292

theorem w751292 : w570808 := by
  intro w686596 g n S₀ Q co cell hg hD K _ _ r M M' w365541 w167635 w721173 O ev w225198 w926297
  obtain ⟨z, hz, w490566, l, hl⟩ := w926297
  obtain ⟨b, D, w050337, w734129⟩ := (hD.w382262 K M w365541 z).1 hz
  obtain ⟨⟨⟨-, -, w804313, -⟩, w547519, -⟩, w675665, Φ, hΦ, -⟩ := w050337
  have hq : ∀ c : ℚ, (c : K) ∈ O := w225198.2.1
  have w023342 : ∀ p ∈ w740608 g n, D.v493246 p ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := w490566 q
    rw [← w734129] at h
    exact h
  have w046396 : ∀ p ∈ w541206.w740608 g, D.c p.1 p.2 ∈ O := fun p hp =>
    w023342 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
  obtain ⟨D₀, w961853, w143865, w428092⟩ :=
    w751292.v478784 w686596.cells O hq hg D.tow569116 w675665.1 w547519 w046396
  have w264725 : ∀ j w, D.c j w ∈ O := by
    intro j w
    rw [← w428092, w751292.w753714]
    exact (D₀.c j w).2
  have w107972 : ∀ i j, D.val i j ∈ O := by
    intro i j
    have w618899 := w686596.w158682 K g D.tow569116 w675665.1
    refine (w618899.2 (D.val i) (w675665.2 i)).2.2.2.1 O.toSubring w264725 ?_ j
    intro j' hj'
    exact w023342 (Sum.inr (i, j')) (Finset.inr_mem_disjSum.2 (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj'⟩))
  obtain ⟨w671894, w231999⟩ := D
  simp only at w428092 w107972 w804313 w547519 w675665 w734129 hΦ w023342
  subst w428092
  let D₁ : v296206 O g n := ⟨D₀, fun i j => ⟨w231999 i j, w107972 i j⟩⟩
  have hD1 : D₁.map O.subtype = ⟨D₀.map O.subtype, w231999⟩ := rfl
  have w180136 : ∀ i, w884527 D₀ (D₁.val i) := by
    intro i
    obtain ⟨h0, w328243, hmul⟩ := w675665.2 i
    refine ⟨Subtype.ext h0, fun j hj => Subtype.ext (w328243 j hj), fun a b => ?_⟩
    apply O.subtype_injective
    have e := w751292.w319597 O.subtype O.subtype_injective (D₁.val i)
      (D₀.f a * D₀.f b)
    have hm : (D₀.f a * D₀.f b).map O.subtype =
        (D₀.map O.subtype).f a * (D₀.map O.subtype).f b := by
      exact HahnSeries.map_mul (O.subtype.toNonUnitalRingHom) (x := D₀.f a) (y := D₀.f b)
    rw [hm] at e
    rw [← e, map_mul]
    exact hmul a b
  have hv1 : D₁.v225906 := ⟨w961853, w180136⟩
  refine ⟨D₁, Φ, hv1, w143865, hΦ, ?_⟩
  have hdisc := hD.discr O D₁ z.1
    (w751292.w020001 O hq _ (Nat.factorial_ne_zero _)) hv1 w143865 w804313
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₁.v493246 ∘ co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₁.v493246 ∘ co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom ((D₁.v493246 ∘ co) i)) =
        (D₁.map O.subtype).v493246 ∘ co := by
      funext i
      simp [w751292.w919503]
    rw [e, hD1, w734129] at h
    rw [← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₁.v493246 ∘ co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end w439130.w705092.w494574.w209264

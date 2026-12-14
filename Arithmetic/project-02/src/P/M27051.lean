import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w313954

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

theorem v478784 (cells : v174840) {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g) (D : w569116 K g) (w573381 : D.v225906)
    (hn : D.v645707) (w046396 : ∀ p ∈ w740608 g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : w569116 O g, D₀.v225906 ∧ D₀.v645707 ∧ D₀.map O.subtype = D := by
  have w264725 := (cells.w930249.generate K O.toSubring g D hg
    (w096455 O hq _ (Nat.factorial_ne_zero _)) w573381).2 hn w046396
  obtain ⟨D₀, h1, h2, h3, -⟩ := (cells.w930249.w814691 K g D w573381).2.2.2.2.2.2 O O.subtype
    O.subtype_injective (fun j w => ⟨⟨_, w264725 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end w313954

theorem w313954 : w491937 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' w365541 w167635 w721173 O ev w225198 w926297
  obtain ⟨z, hz, w490566, l, hl⟩ := w926297
  obtain ⟨b, D, w050337, w734129⟩ := (hD.w382262 K C w365541 z).1 hz
  obtain ⟨⟨-, w675665, w804313, Φ, hΦ, -⟩, w547519, -⟩ := w050337
  have hq : ∀ c : ℚ, (c : K) ∈ O := w225198.2.1
  have w046396 : ∀ p ∈ w740608 g, D.c p.1 p.2 ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := w490566 q
    rw [← w734129] at h
    exact h
  obtain ⟨D₀, w961853, w143865, w428092⟩ := w313954.v478784 cells O hq hg D w675665 w547519 w046396
  subst w428092
  refine ⟨D₀, Φ, w961853, w143865, hΦ, ?_⟩
  have hdisc := hD.discr O D₀ z.1
    (w313954.w020001 O hq _ (Nat.factorial_ne_zero _)) w961853 w143865 w804313
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₀.v812463 co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₀.v812463 co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom (D₀.v812463 co i)) =
        (D₀.map O.subtype).v812463 co := by
      funext i
      simp [w569116.v812463, w313954.w753714]
    rw [e] at h
    rw [← w734129, ← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₀.v812463 co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end w439130.w705092.w541206.w676963

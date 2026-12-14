import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w852196

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : v827334 L K} {b : Fin (X.M + 1)}

theorem w614891 {q : PrimeSpectrum (X.w667821 b)} {g : X.w667821 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : (g : K)⁻¹ ∉ X.w461946 b q := by
  rintro ⟨s, hs, h⟩
  apply hs
  have hs' : s = g * ⟨_, h⟩ := Subtype.ext (by push_cast; field_simp)
  rw [hs']
  exact q.asIdeal.mul_mem_right _ hg

theorem w145708 {O : ValuationSubring K} {q : PrimeSpectrum (X.w667821 b)}
    (hO : (O : Set K) = X.w461946 b q) {g : X.w667821 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : O.valuation (g : K) < 1 := by
  by_contra hlt
  push Not at hlt
  apply w614891 hg0 hg
  rw [← hO, SetLike.mem_coe]
  exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt)

theorem w904435 {O : ValuationSubring K} {q : PrimeSpectrum (X.w667821 b)}
    (hO : (O : Set K) = X.w461946 b q) {s : X.w667821 b} (hs : s ∉ q.asIdeal) :
    O.valuation (s : K) = 1 := by
  have h1 : (s : K) ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact w784135 q s.2
  have h2 : (s : K)⁻¹ ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact w085385 hs
  have w860464 := (O.valuation_le_one_iff _).2 h1
  have h2' := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation (s : K) * O.valuation (s : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (w475423 hs), map_one]
  refine le_antisymm w860464 ?_
  calc (1 : _) = O.valuation (s : K) * O.valuation (s : K)⁻¹ := hm.symm
    _ ≤ O.valuation (s : K) * 1 := mul_le_mul_right h2' _
    _ = O.valuation (s : K) := mul_one _

theorem w641118 {O : ValuationSubring K} {q : PrimeSpectrum (X.w667821 b)}
    (hO : (O : Set K) = X.w461946 b q) {π : K} (hπ : v454792 O π) {g : X.w667821 b}
    (hg0 : (g : K) ≠ 0) (hg : g ∈ q.asIdeal) : (Ideal.span {g}).IsMinimalPrime q.asIdeal := by
  refine ⟨⟨q.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hg⟩, fun p hp hpq => ?_⟩
  let P : PrimeSpectrum (X.w667821 b) := ⟨p, hp.1⟩
  have w158248 : P ≤ q := hpq
  have w220496 : g ∈ P.asIdeal := hp.2 (Ideal.mem_span_singleton_self g)
  intro c hc
  by_contra hcp
  have hc0 : (c : K) ≠ 0 := w475423 (q := P) hcp
  have hvc : O.valuation (c : K) < 1 := w145708 hO hc0 hc
  obtain ⟨j, hj⟩ := hπ.2 g hg0
  have w984722 : O.valuation (c : K) ≤ O.valuation π := (hπ.1.2 c).1 hvc
  have w237831 : O.valuation π ≤ 1 := hπ.1.v277543.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, O.valuation (c : K) ^ N ≤ O.valuation (g : K) := by
    rcases Int.eq_nat_or_neg j with ⟨N, rfl | rfl⟩
    · exact ⟨N, by rw [hj, zpow_natCast]; exact pow_le_pow_left₀ zero_le w984722 N⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, hj, zpow_neg, zpow_natCast]
      have hpos : 0 < O.valuation π ^ N :=
        pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ.1.1)) N
      exact (one_le_inv₀ hpos).2 (pow_le_one₀ zero_le w237831)
  have hg1 : 0 < O.valuation (g : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
  have hw : (c : K) ^ N / g ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN hg1.le)
  have h1 : (c : K)⁻¹ ∈ X.w461946 b P := w085385 hcp
  have h2 : (c : K) ^ N / g ∈ X.w461946 b P := by
    apply w727194 w158248
    rw [← hO]; exact hw
  have he : (g : K)⁻¹ = (c : K)⁻¹ ^ N * ((c : K) ^ N / g) := by
    rw [inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero N hc0), one_div]
  exact w614891 (q := P) hg0 w220496 (he ▸ (v807956 P).mul_mem ((v807956 P).pow_mem h1 N) h2)

theorem w857208 (hD : v342224) (X : v827334 L K) (b : Fin (X.M + 1)) {g h : K}
    (hg : g ∈ X.w667821 b) (hh : h ∈ X.w667821 b) (hg0 : g ≠ 0) (w767044 : h ≠ 0) :
    {O : ValuationSubring K | O ≠ ⊤ ∧ ∃ q : PrimeSpectrum (X.w667821 b),
      (O : Set K) = X.w461946 b q ∧ (O.valuation g ≠ 1 ∨ O.valuation h ≠ 1)}.Finite := by
  have : IsNoetherianRing (X.w667821 b) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let F : Set (Ideal (X.w667821 b)) :=
    (Ideal.span {(⟨g, hg⟩ : X.w667821 b)}).minimalPrimes ∪
      (Ideal.span {(⟨h, hh⟩ : X.w667821 b)}).minimalPrimes
  have hF : F.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  let f : Ideal (X.w667821 b) → Set K :=
    fun I => {y | ∃ s : X.w667821 b, s ∉ I ∧ (s : K) * y ∈ X.w667821 b}
  refine ((hF.image f).preimage SetLike.coe_injective.injOn).subset ?_
  rintro O ⟨w419318, q, hO, w573381⟩
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨w419318, b, q, hO⟩
  refine ⟨q.asIdeal, ?_, hO.symm⟩
  by_cases hgq : (⟨g, hg⟩ : X.w667821 b) ∈ q.asIdeal
  · exact Or.inl (w641118 hO hπ hg0 hgq)
  by_cases w504241 : (⟨h, hh⟩ : X.w667821 b) ∈ q.asIdeal
  · exact Or.inr (w641118 hO hπ w767044 w504241)
  exact (w573381.elim (· (w904435 hO hgq)) (· (w904435 hO w504241))).elim

end w852196

theorem w852196 : w286548 := by
  intro hD L K _ _ _ X a ha
  choose g h hg hh w767044 hgh using fun b => w997823 X b a
  have hg0 : ∀ b, g b ≠ 0 := fun b h0 => ha (by rw [hgh b, h0, zero_div])
  refine (Set.finite_iUnion fun b =>
    w852196.w857208 hD X b (hg b) (hh b) (hg0 b) (w767044 b)).subset ?_
  rintro O ⟨⟨w419318, b, q, hO⟩, w573381⟩
  refine Set.mem_iUnion.2 ⟨b, w419318, q, hO, ?_⟩
  by_contra hc
  push Not at hc
  exact w573381 (by rw [hgh b, map_div₀, hc.1, hc.2, div_one])

end w439130.w633140

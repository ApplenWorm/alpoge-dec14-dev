import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w675977

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : v827334 L K} {b : Fin (X.M + 1)}

theorem v674953 {O : ValuationSubring K} {q : PrimeSpectrum (X.w667821 b)}
    (hO : (O : Set K) = X.w461946 b q) (y : K) : y ∈ O ↔ y ∈ X.w461946 b q := by
  rw [← SetLike.mem_coe, hO]

theorem w074865 {O : ValuationSubring K} {q : PrimeSpectrum (X.w667821 b)}
    (hO : (O : Set K) = X.w461946 b q) {s : X.w667821 b} (hs : s ∈ q.asIdeal)
    (h0 : (s : K) ≠ 0) : O.valuation (s : K) < 1 := by
  have h1 : O.valuation (s : K) ≤ 1 :=
    (O.valuation_le_one_iff _).2 ((v674953 hO _).2 (w784135 q s.2))
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (s : K)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, heq, inv_one]
  obtain ⟨t, ht, w630299⟩ := (v674953 hO _).1 hinv
  have w082701 : t = ⟨_, w630299⟩ * s := Subtype.ext (by
    change (t : K) = (t : K) * (s : K)⁻¹ * (s : K)
    field_simp)
  exact ht (w082701 ▸ q.asIdeal.mul_mem_left _ hs)

theorem w148252 {O : ValuationSubring K} {π : K} (hπ : v454792 O π) {g : K} (hg : g ≠ 0)
    (w964395 : g ∈ O) : ∃ n : ℕ, O.valuation g = O.valuation π ^ n := by
  obtain ⟨j, hj⟩ := hπ.2 g hg
  have w237831 : O.valuation π < 1 := hπ.1.v277543
  have w452736 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1.1
  have hg1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 w964395
  have hj0 : 0 ≤ j := by
    by_contra hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
    have : O.valuation g = (O.valuation π ^ (m + 1))⁻¹ := by
      rw [hj, hm, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hlt : O.valuation π ^ (m + 1) < 1 := pow_lt_one' w237831 (Nat.succ_ne_zero m)
    rw [this] at hg1
    have hmul := mul_le_mul' hg1 (le_refl (O.valuation π ^ (m + 1)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ w452736), one_mul] at hmul
    exact absurd hmul (not_le.2 hlt)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  exact ⟨n, by rw [hj, zpow_natCast]⟩

theorem w948902 {O : ValuationSubring K} {π : K} {q : PrimeSpectrum (X.w667821 b)}
    (hπ : v454792 O π) (hO : (O : Set K) = X.w461946 b q) (htop : O ≠ ⊤) :
    q.asIdeal.height = 1 := by
  have hbot : q.asIdeal ≠ ⊥ := by
    intro hq
    refine htop (top_unique fun y _ => ?_)
    obtain ⟨a, s, ha, hs, hs0, rfl⟩ := w997823 X b y
    refine (v674953 hO _).2 ⟨⟨s, hs⟩, fun h => hs0 ?_, ?_⟩
    · rw [hq, Ideal.mem_bot] at h
      exact congrArg Subtype.val h
    · change s * (a / s) ∈ X.w667821 b
      rwa [mul_div_cancel₀ _ hs0]
  have w800715 : ∀ p : Ideal (X.w667821 b), p.IsPrime → p < q.asIdeal → p = ⊥ := by
    intro p hp hpq
    by_contra hp0
    obtain ⟨g, hgp, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    obtain ⟨s, hsq, w217862⟩ := SetLike.exists_of_lt hpq
    have w229887 : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hs0 : (s : K) ≠ 0 := fun h => w217862 ((Subtype.ext h : s = 0) ▸ p.zero_mem)
    have w699383 : O.valuation (s : K) ≤ O.valuation π := (hπ.1.2 _).1 (w074865 hO hsq hs0)
    obtain ⟨n, hn⟩ := w148252 hπ w229887 ((v674953 hO _).2 (w784135 q g.2))
    have hmem : (s : K) ^ n / g ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, hn,
        div_le_one₀ (zero_lt_iff.2 (by rw [← hn]; exact (Valuation.ne_zero_iff _).2 w229887))]
      exact pow_le_pow_left' w699383 n
    obtain ⟨t, ht, w630299⟩ := (v674953 hO _).1 hmem
    have w082701 : t * s ^ n = ⟨_, w630299⟩ * g := Subtype.ext (by
      change (t : K) * (s : K) ^ n = (t : K) * ((s : K) ^ n / g) * g
      field_simp)
    have w660186 : t * s ^ n ∈ p := w082701 ▸ p.mul_mem_left _ hgp
    rcases hp.mem_or_mem w660186 with h | h
    · exact ht (hpq.le h)
    · exact w217862 (hp.mem_of_pow_mem n h)
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro p hp hpq
    rw [w800715 p hp hpq, Ideal.height_bot]
    exact zero_lt_one
  · exact Order.one_le_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)

end w675977

theorem w675977 : w219377 := by
  intro hSC w795290 hD L K _ _ _ _ X n O hn hX hP
  obtain ⟨htop, b, q, hO⟩ := hP
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨htop, b, q, hO⟩
  obtain ⟨O', w157548, w494166⟩ := w795290 L K n (X.w667821 b) (hSC L K X n hn hX b) hn q
    (w675977.w948902 hπ hO htop)
  have w214820 : O' = O := SetLike.coe_injective (w494166.trans hO.symm)
  exact w214820 ▸ w157548

end w439130.w633140

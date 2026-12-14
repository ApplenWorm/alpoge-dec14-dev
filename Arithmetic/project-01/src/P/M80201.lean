import P.M33801

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open Polynomial E291425

noncomputable section

theorem A.w960728 (O : ValuationSubring w687479) {a b : O.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem A.w399761 (O : ValuationSubring w687479) {x : w687479} (hx : x ∈ O) : O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff x).2 hx

theorem A.w578423 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : w687479) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) : O.valuation (n : w687479) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have h1 : (u : w687479) * p + (w : w687479) * n = 1 := by exact_mod_cast huw
  refine le_antisymm (A.w399761 O (natCast_mem O n)) (not_lt.1 fun hlt => ?_)
  have h2 : O.valuation ((u : w687479) * p + (w : w687479) * n) < 1 := by
    refine O.valuation.map_add_lt ?_ ?_
    · rw [O.valuation.map_mul, mul_comm]; exact A.w960728 O h (A.w399761 O (intCast_mem O u))
    · rw [O.valuation.map_mul, mul_comm]; exact A.w960728 O hlt (A.w399761 O (intCast_mem O w))
  rw [h1, O.valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem A.w501890 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : w687479) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, O.valuation (n : w687479) = O.valuation (p : w687479) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, O.valuation.map_mul, O.valuation.map_pow,
    A.w578423   O hp h hn', mul_one]⟩

theorem A.w649029 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : w687479) < 1) {N : ℤ}
    (hN : N ≠ 0) : ∃ e : ℕ, O.valuation (N : w687479) = O.valuation (p : w687479) ^ e := by
  obtain ⟨e, he⟩ := A.w501890 O hp h (Int.natAbs_ne_zero.2 hN)
  refine ⟨e, ?_⟩
  rcases Int.natAbs_eq N with h' | h'
  · rw [h', Int.cast_natCast]; exact he
  · rw [h', Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact he

theorem A.w257238 (O : ValuationSubring w687479) {y : w687479} (hy : y ∈ O) (Q : ℤ[X]) : aeval y Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hy i) _

theorem A.w398844 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : w687479) < 1) {y : w687479}
    (hy : y ∈ O) (hy0 : y ≠ 0) : ∃ K : ℕ, O.valuation (p : w687479) ^ K ≤ O.valuation y := by
  obtain ⟨P, hP0, w595624⟩ : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPQ hQ
  rw [X_dvd_iff] at hQ
  have w611094 : aeval y Q = 0 := by
    rw [hPQ, map_mul, map_pow, aeval_X] at w595624
    exact (mul_eq_zero.1 w595624).resolve_left (pow_ne_zero _ hy0)
  have key : ((Q.coeff 0 : ℤ) : w687479) = -(y * aeval y Q.divX) := by
    have h3 := congrArg (aeval y) (X_mul_divX_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, w611094, eq_intCast] at h3
    linear_combination h3
  obtain ⟨e, he⟩ := A.w649029 O hp h hQ
  refine ⟨e, ?_⟩
  rw [← he, key, O.valuation.map_neg, O.valuation.map_mul]
  exact mul_le_of_le_one_right' (A.w399761 O (A.w257238 O hy _))

theorem A.w972399 (O : ValuationSubring w687479) {χ : w687479[X]} (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ O) {a : w687479}
    (ha : χ.eval a = 0) : a ∈ O := by
  by_contra hao
  have h1 : 1 < O.valuation a := not_le.1 fun h' => hao ((O.valuation_le_one_iff a).1 h')
  have hsum := ha
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hsum
  rcases Nat.eq_zero_or_pos χ.natDegree with h0 | h0
  · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hsum; exact one_ne_zero hsum
  have hb : O.valuation (∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i) ≤
      O.valuation a ^ (χ.natDegree - 1) := by
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [O.valuation.map_mul, O.valuation.map_pow]
    rw [Finset.mem_range] at hi
    exact (mul_le_of_le_one_left' (A.w399761 O (hc i))).trans (pow_le_pow_right₀ h1.le (by omega))
  have he : a ^ χ.natDegree = -∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i := by
    linear_combination hsum
  have h2 : O.valuation a ^ (χ.natDegree - 1) * O.valuation a ≤ O.valuation a ^ (χ.natDegree - 1) * 1 := by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel h0, ← O.valuation.map_pow, he, O.valuation.map_neg]; exact hb
  have w713276 : O.valuation a ^ (χ.natDegree - 1) ≠ 0 := pow_ne_zero _ (lt_trans zero_lt_one h1).ne'
  exact absurd (le_of_mul_le_mul_left h2 (zero_lt_iff.2 w713276)) (not_le.2 h1)

def A.w180574 (O : ValuationSubring w687479) (p : ℕ) (E : Subfield w687479) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ k : ℤ, O.valuation x = O.valuation (p : w687479) ^ k

def A.w144177 (O : ValuationSubring w687479) (E : Subfield w687479) : Subring w687479 := E.toSubring ⊓ O.toSubring

theorem A.w872123 (O : ValuationSubring w687479) {E : Subfield w687479} {x : w687479} : x ∈ A.w144177 O E ↔ x ∈ E ∧ x ∈ O :=
  Subring.mem_inf

def A.w159822 (O : ValuationSubring w687479) (E : Subfield w687479) (a : w687479) (g : (A.w144177 O E)[X]) : w687479 :=
  g.eval₂ (A.w144177 O E).subtype a

theorem A.w966675 (O : ValuationSubring w687479) {E : Subfield w687479} {a : w687479} (ha : a ∈ O) (g : (A.w144177 O E)[X]) :
    A.w159822 O E a g ∈ O := by
  rw [A.w159822, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((A.w872123 O).1 (g.coeff i).2).2 (pow_mem ha i)

theorem A.w577131 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (w710571 : O.valuation (p : w687479) < 1)
    {E : Subfield w687479} (hE : A.w180574 O p E) {x : w687479} (hx : x ∈ A.w144177 O E) (w573381 : O.valuation x < 1) :
    x / p ∈ A.w144177 O E := by
  rw [A.w872123] at hx ⊢
  refine ⟨div_mem hx.1 (natCast_mem E p), ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact O.zero_mem
  obtain ⟨k, hk⟩ := hE x hx.1 hx0
  have hp0 : O.valuation (p : w687479) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have w876976 : O.valuation (p : w687479) ≤ 1 := A.w399761 O (natCast_mem O p)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hk
    rcases m with _ | m
    · rw [pow_zero] at hk; rw [hk] at w573381; exact absurd w573381 (lt_irrefl _)
    · apply (O.valuation_le_one_iff _).1
      rw [map_div₀, hk, pow_succ, mul_div_cancel_right₀ _ hp0]
      exact pow_le_one₀ zero_le' w876976
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have h1 : O.valuation x * O.valuation (p : w687479) ^ m = 1 := by rw [hk, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    exact absurd h1 (ne_of_lt (A.w960728 O w573381 (pow_le_one₀ zero_le' w876976)))

theorem A.w844931 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (w710571 : O.valuation (p : w687479) < 1)
    {E : Subfield w687479} (hE : A.w180574 O p E) (g : (A.w144177 O E)[X]) (hg : ∀ i, O.valuation (g.coeff i : w687479) < 1) :
    ∃ r : (A.w144177 O E)[X], g = C (p : A.w144177 O E) * r := by
  refine ⟨∑ i ∈ g.support, monomial i ⟨(g.coeff i : w687479) / p, A.w577131 O hp w710571 hE (g.coeff i).2 (hg i)⟩, ?_⟩
  conv_lhs => rw [g.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial]
  congr 1
  apply Subtype.ext
  show (g.coeff i : w687479) = (p : w687479) * ((g.coeff i : w687479) / p)
  have hp0 : (p : w687479) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  field_simp

theorem A.w387711 (O : ValuationSubring w687479) {E : Subfield w687479} {a : w687479} (ha : a ∈ O)
    (μ : (A.w144177 O E)[X])
    (w159613 : ∀ μ' : (A.w144177 O E)[X], μ'.Monic → O.valuation (A.w159822 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (ρ : (A.w144177 O E)[X]) (w457600 : ρ.natDegree < μ.natDegree) (w079759 : O.valuation (A.w159822 O E a ρ) < 1) :
    ∀ i, O.valuation (ρ.coeff i : w687479) < 1 := by
  classical
  by_contra w713276
  push_neg at w713276
  obtain ⟨i₀, hi₀⟩ := w713276
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = ρ.support.filter fun i => O.valuation (ρ.coeff i : w687479) = 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = ρ.support.filter fun i => ¬ O.valuation (ρ.coeff i : w687479) = 1 := ⟨_, rfl⟩
  obtain ⟨w641148, w619423⟩ : ∃ b : (A.w144177 O E)[X], b = ∑ i ∈ s, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  obtain ⟨w750059, w130301⟩ : ∃ b : (A.w144177 O E)[X], b = ∑ i ∈ t, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  have hsplit : ρ = w641148 + w750059 := by
    rw [w619423, w130301, hs, ht, Finset.sum_filter_add_sum_filter_not]; exact ρ.as_sum_support
  have w639332 : ∀ n, w641148.coeff n = if n ∈ s then ρ.coeff n else 0 := by
    intro n; rw [w619423, finset_sum_coeff]; simp only [coeff_monomial]; exact Finset.sum_ite_eq' s n _
  have w994970 : ∀ i ∈ s, ρ.coeff i ≠ 0 ∧ O.valuation (ρ.coeff i : w687479) = 1 := fun i hi => by
    rw [hs, Finset.mem_filter, mem_support_iff] at hi; exact hi
  have w646152 : i₀ ∈ s := by
    have h1 : O.valuation (ρ.coeff i₀ : w687479) = 1 :=
      le_antisymm (A.w399761 O ((A.w872123 O).1 (ρ.coeff i₀).2).2) hi₀
    rw [hs, Finset.mem_filter, mem_support_iff]
    refine ⟨fun h0 => ?_, h1⟩
    rw [h0] at h1; simp at h1
  have w447799 : w641148 ≠ 0 := fun h0 => by
    have h2 := w639332 i₀
    rw [h0, coeff_zero, if_pos w646152] at h2
    exact (w994970 i₀ w646152).1 h2.symm
  have hd : w641148.natDegree ∈ s := by
    by_contra hn
    have h2 := w639332 w641148.natDegree
    rw [if_neg hn] at h2
    exact (leadingCoeff_ne_zero.2 w447799) h2
  have hlc : w641148.leadingCoeff = ρ.coeff w641148.natDegree := by rw [leadingCoeff, w639332, if_pos hd]
  obtain ⟨-, w976867⟩ := w994970 _ hd
  have hc0 : (ρ.coeff w641148.natDegree : w687479) ≠ 0 := fun h0 => by
    rw [h0, O.valuation.map_zero] at w976867; exact zero_ne_one w976867
  have hu : (ρ.coeff w641148.natDegree : w687479)⁻¹ ∈ A.w144177 O E :=
    (A.w872123 O).2 ⟨inv_mem ((A.w872123 O).1 (ρ.coeff w641148.natDegree).2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, w976867, inv_one])⟩
  have w295639 : (C (⟨_, hu⟩ : A.w144177 O E) * w641148).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc]; exact Subtype.ext (inv_mul_cancel₀ hc0))
  have w173594 : O.valuation (A.w159822 O E a w750059) < 1 := by
    rw [w130301, A.w159822, eval₂_finset_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [eval₂_monomial, O.valuation.map_mul]
    have w571671 : ¬ O.valuation (ρ.coeff i : w687479) = 1 := by rw [ht, Finset.mem_filter] at hi; exact hi.2
    have h1 : O.valuation (ρ.coeff i : w687479) < 1 :=
      lt_of_le_of_ne (A.w399761 O ((A.w872123 O).1 (ρ.coeff i).2).2) w571671
    exact A.w960728 O h1 (A.w399761 O (pow_mem ha i))
  have w077274 : O.valuation (A.w159822 O E a w641148) < 1 := by
    have he : A.w159822 O E a w641148 = A.w159822 O E a ρ - A.w159822 O E a w750059 := by
      rw [eq_sub_iff_add_eq, A.w159822, A.w159822, A.w159822, ← eval₂_add, ← hsplit]
    rw [he]; exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt w079759 w173594)
  have hv' : O.valuation (A.w159822 O E a (C (⟨_, hu⟩ : A.w144177 O E) * w641148)) < 1 := by
    rw [A.w159822, eval₂_mul, eval₂_C, O.valuation.map_mul, mul_comm]
    exact A.w960728 O w077274 (A.w399761 O ((A.w872123 O).1 hu).2)
  have w795580 : (C (⟨_, hu⟩ : A.w144177 O E) * w641148).natDegree < μ.natDegree := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt ?_ w457600)
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [w639332]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hN
    · rfl
  exact absurd (w159613 _ w295639 hv') (not_le.2 w795580)

theorem A.w604755 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (w710571 : O.valuation (p : w687479) < 1)
    {E : Subfield w687479} (hE : A.w180574 O p E) {a : w687479} (ha : a ∈ O) (μ : (A.w144177 O E)[X]) (hμ : μ.Monic)
    (w624881 : O.valuation (A.w159822 O E a μ) < 1)
    (w159613 : ∀ μ' : (A.w144177 O E)[X], μ'.Monic → O.valuation (A.w159822 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (g : (A.w144177 O E)[X]) (hg : O.valuation (A.w159822 O E a g) < 1) :
    ∃ q r : (A.w144177 O E)[X], g = μ * q + C (p : A.w144177 O E) * r := by
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    rw [A.w159822, eval₂_one, O.valuation.map_one] at w624881; exact lt_irrefl _ w624881
  have hrv : O.valuation (A.w159822 O E a (g %ₘ μ)) < 1 := by
    have he : A.w159822 O E a (g %ₘ μ) = A.w159822 O E a g - A.w159822 O E a μ * A.w159822 O E a (g /ₘ μ) := by
      rw [eq_sub_iff_add_eq, A.w159822, A.w159822, A.w159822, A.w159822, ← eval₂_mul, ← eval₂_add, modByMonic_add_div g μ]
    rw [he]
    refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hg ?_)
    rw [O.valuation.map_mul]; exact A.w960728 O w624881 (A.w399761 O (A.w966675 O ha _))
  obtain ⟨r, hr⟩ := A.w844931 O hp w710571 hE (g %ₘ μ)
    (A.w387711 O ha μ w159613 (g %ₘ μ) (natDegree_modByMonic_lt g hμ hμ1) hrv)
  exact ⟨g /ₘ μ, r, by rw [← hr, add_comm]; exact (modByMonic_add_div g μ).symm⟩

theorem A.w605468 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) (w710571 : O.valuation (p : w687479) < 1)
    {E : Subfield w687479} (hE : A.w180574 O p E) {a : w687479} (ha : a ∈ O) (χ : (A.w144177 O E)[X]) (hχ : χ.Monic)
    (w859501 : A.w159822 O E a χ = 0) (hχ' : O.valuation (A.w159822 O E a (derivative χ)) = 1)
    (g : (A.w144177 O E)[X]) (hg : A.w159822 O E a g ≠ 0) :
    ∃ k : ℕ, O.valuation (A.w159822 O E a g) = O.valuation (p : w687479) ^ k := by
  classical
  have hex : ∃ n, ∃ μ : (A.w144177 O E)[X], μ.Monic ∧ O.valuation (A.w159822 O E a μ) < 1 ∧ μ.natDegree = n :=
    ⟨_, χ, hχ, by rw [w859501, O.valuation.map_zero]; exact zero_lt_one, rfl⟩
  obtain ⟨μ, hμm, w624881, w517617⟩ := Nat.find_spec hex
  have w159613 : ∀ μ' : (A.w144177 O E)[X], μ'.Monic → O.valuation (A.w159822 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree :=
    fun μ' h1 h2 => w517617 ▸ Nat.find_min' hex ⟨μ', h1, h2, rfl⟩
  have w157548 := A.w604755 O hp w710571 hE ha μ hμm w624881 w159613
  obtain ⟨h, r₂, hχs⟩ := w157548 χ (by rw [w859501, O.valuation.map_zero]; exact zero_lt_one)
  have w000881 : ∀ f₁ f₂ : (A.w144177 O E)[X], A.w159822 O E a (f₁ * f₂) = A.w159822 O E a f₁ * A.w159822 O E a f₂ :=
    fun _ _ => by unfold A.w159822; simp only [eval₂_mul]
  have w284325 : ∀ f₁ f₂ : (A.w144177 O E)[X], A.w159822 O E a (f₁ + f₂) = A.w159822 O E a f₁ + A.w159822 O E a f₂ :=
    fun _ _ => by unfold A.w159822; simp only [eval₂_add]
  have w162504 : ∀ f₁ f₂ : (A.w144177 O E)[X], A.w159822 O E a (f₁ - f₂) = A.w159822 O E a f₁ - A.w159822 O E a f₂ :=
    fun _ _ => by unfold A.w159822; simp only [eval₂_sub]
  have w682459 : A.w159822 O E a (C (p : A.w144177 O E)) = p := by rw [A.w159822, eval₂_C, map_natCast]
  have hp0 : O.valuation (p : w687479) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hh : O.valuation (A.w159822 O E a h) = 1 := by
    refine le_antisymm (A.w399761 O (A.w966675 O ha h)) (not_lt.1 fun hlt => ?_)
    have hd : derivative χ = derivative μ * h + μ * derivative h + C (p : A.w144177 O E) * derivative r₂ := by
      conv_lhs => rw [hχs]
      rw [derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hd, w284325, w284325, w000881, w000881, w000881, w682459] at hχ'
    have h1 : O.valuation (A.w159822 O E a (derivative μ) * A.w159822 O E a h) < 1 := by
      rw [O.valuation.map_mul, mul_comm]; exact A.w960728 O hlt (A.w399761 O (A.w966675 O ha _))
    have h2 : O.valuation (A.w159822 O E a μ * A.w159822 O E a (derivative h)) < 1 := by
      rw [O.valuation.map_mul]; exact A.w960728 O w624881 (A.w399761 O (A.w966675 O ha _))
    have h3 : O.valuation ((p : w687479) * A.w159822 O E a (derivative r₂)) < 1 := by
      rw [O.valuation.map_mul]; exact A.w960728 O w710571 (A.w399761 O (A.w966675 O ha _))
    have h4 := O.valuation.map_add_lt (O.valuation.map_add_lt h1 h2) h3
    rw [hχ'] at h4; exact lt_irrefl _ h4
  have key : ∀ K : ℕ, ∀ g : (A.w144177 O E)[X], A.w159822 O E a g ≠ 0 →
      O.valuation (p : w687479) ^ K ≤ O.valuation (A.w159822 O E a g) →
      ∃ k : ℕ, O.valuation (A.w159822 O E a g) = O.valuation (p : w687479) ^ k := by
    intro K
    induction K with
    | zero =>
      intro g _ hK
      refine ⟨0, ?_⟩
      rw [pow_zero] at hK ⊢
      exact le_antisymm (A.w399761 O (A.w966675 O ha g)) hK
    | succ K ih =>
      intro g hg0 hK
      by_cases h1 : O.valuation (A.w159822 O E a g) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt : O.valuation (A.w159822 O E a g) < 1 := lt_of_le_of_ne (A.w399761 O (A.w966675 O ha g)) h1
      obtain ⟨q, r₁, hgs⟩ := w157548 g hlt
      have H1 : A.w159822 O E a g = A.w159822 O E a μ * A.w159822 O E a q + (p : w687479) * A.w159822 O E a r₁ := by
        conv_lhs => rw [hgs]
        rw [w284325, w000881, w000881, w682459]
      have H2 : (0 : w687479) = A.w159822 O E a μ * A.w159822 O E a h + (p : w687479) * A.w159822 O E a r₂ := by
        rw [← w859501]; conv_lhs => rw [hχs]
        rw [w284325, w000881, w000881, w682459]
      have H : A.w159822 O E a g * A.w159822 O E a h = (p : w687479) * A.w159822 O E a (r₁ * h - r₂ * q) := by
        rw [w162504, w000881, w000881]; linear_combination A.w159822 O E a h * H1 - A.w159822 O E a q * H2
      have w573381 : O.valuation (A.w159822 O E a g) =
          O.valuation (p : w687479) * O.valuation (A.w159822 O E a (r₁ * h - r₂ * q)) := by
        have h5 := congrArg O.valuation H
        rwa [O.valuation.map_mul, O.valuation.map_mul, hh, mul_one] at h5
      have hr0 : A.w159822 O E a (r₁ * h - r₂ * q) ≠ 0 := by
        intro h0; rw [h0, O.valuation.map_zero, mul_zero] at w573381; exact hg0 (O.valuation.zero_iff.1 w573381)
      have hK' : O.valuation (p : w687479) ^ K ≤ O.valuation (A.w159822 O E a (r₁ * h - r₂ * q)) := by
        rw [w573381, pow_succ'] at hK; exact le_of_mul_le_mul_left hK (zero_lt_iff.2 hp0)
      obtain ⟨k, hk⟩ := ih _ hr0 hK'
      exact ⟨k + 1, by rw [w573381, hk, pow_succ']⟩
  obtain ⟨K, hK⟩ := A.w398844 O hp w710571 (A.w966675 O ha g) hg
  exact key K g hg hK

theorem A.w068324 (O : ValuationSubring w687479) {p : ℕ} (hp : p.Prime) {E : Subfield w687479} (hE : A.w180574 O p E)
    {x : w687479} (hx : x ∈ E) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (p : w687479) ^ j * x ∈ O := by
  have w876976 : O.valuation (p : w687479) ≤ 1 := A.w399761 O (natCast_mem O p)
  have w175621 : ∀ j : ℕ, (p : w687479) ^ j ∈ O := fun j => pow_mem (natCast_mem O p) j
  have hp0 : O.valuation (p : w687479) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_cases hx0 : x = 0
  · exact ⟨0, fun j _ => by rw [hx0, mul_zero]; exact O.zero_mem⟩
  obtain ⟨k, hk⟩ := hE x hx hx0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨0, fun j _ => mul_mem (w175621 j) ((O.valuation_le_one_iff x).1 ?_)⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le' w876976
  · refine ⟨n, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (p : w687479) ^ (n + i) * x = (p : w687479) ^ i * ((p : w687479) ^ n * x) := by ring
    rw [he]
    refine mul_mem (w175621 i) ((O.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [O.valuation.map_mul, O.valuation.map_pow, hk, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0)]

theorem w534400 (O : ValuationSubring w687479) (p : ℕ) (hp : p.Prime) (h : O.valuation (p : w687479) < 1) :
    ∃ E : Subfield w687479, (∀ a ∈ E, O.valuation a < 1 → O.valuation a ≤ O.valuation (p : w687479)) ∧
      ∀ (χ : Polynomial w687479) (a : w687479), χ.Monic → (∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) → χ.eval a = 0 →
        O.valuation (χ.derivative.eval a) = 1 → a ∈ E := by
  classical
  have hpQ : (p : w687479) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp0 : O.valuation (p : w687479) ≠ 0 := O.valuation.ne_zero_iff.2 hpQ
  have hchain : ∀ c ⊆ {E : Subfield w687479 | A.w180574 O p E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield w687479 | A.w180574 O p E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨z, hz, hxz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact (hc hz : A.w180574 O p z) x hxz hx0
  have hbase : (⊥ : IntermediateField ℚ w687479).toSubfield ∈ {E : Subfield w687479 | A.w180574 O p E} := by
    intro x hx hx0
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hq : q ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    obtain ⟨e₁, he₁⟩ := A.w649029 O hp h (Rat.num_ne_zero.2 hq)
    obtain ⟨e₂, he₂⟩ := A.w501890 O hp h q.den_nz
    refine ⟨(e₁ : ℤ) - e₂, ?_⟩
    rw [eq_ratCast, Rat.cast_def, map_div₀, he₁, he₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  obtain ⟨E, -, w132949⟩ := zorn_le_nonempty₀ _ hchain _ hbase
  have hE : A.w180574 O p E := w132949.1
  refine ⟨E, fun x hx w573381 => ?_, fun χ a hm hc hr hd => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0, O.valuation.map_zero]; exact zero_le'
    have w538510 : x ∈ O := (O.valuation_le_one_iff x).1 w573381.le
    have h1 := A.w577131 O hp h hE ((A.w872123 O).2 ⟨hx, w538510⟩) w573381
    have h2 : O.valuation (x / p) ≤ 1 := A.w399761 O ((A.w872123 O).1 h1).2
    have h3 : x = x / p * p := (div_mul_cancel₀ x hpQ).symm
    rw [h3, O.valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  · have w278159 : a ∈ O := A.w972399 O hm (fun i => (hc i).2) hr
    have hsub : (χ.coeffs : Set w687479) ⊆ A.w144177 O E := fun c hc' => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc'
      exact (A.w872123 O).2 (hc n)
    have w428092 : (χ.toSubring (A.w144177 O E) hsub).map (A.w144177 O E).subtype = χ := map_toSubring _ _ _
    have w903800 : (χ.toSubring (A.w144177 O E) hsub).Monic := (monic_toSubring _ _ _).2 hm
    have w000881 : ∀ f : (A.w144177 O E)[X], A.w159822 O E a f = (f.map (A.w144177 O E).subtype).eval a :=
      fun f => (eval_map _ _).symm
    have w859501 : A.w159822 O E a (χ.toSubring (A.w144177 O E) hsub) = 0 := by rw [w000881, w428092]; exact hr
    have w376265 : O.valuation (A.w159822 O E a (derivative (χ.toSubring (A.w144177 O E) hsub))) = 1 := by
      rw [w000881, ← derivative_map, w428092]; exact hd
    have hT : ∀ y ∈ Subring.closure (insert a (E : Set w687479)),
        ∃ g : (A.w144177 O E)[X], ∃ m : ℕ, (p : w687479) ^ m * y = A.w159822 O E a g := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, 0, by simp [A.w159822]⟩
        · obtain ⟨m, hm'⟩ := A.w068324 O hp hE hx
          have hmem : (p : w687479) ^ m * x ∈ A.w144177 O E :=
            (A.w872123 O).2 ⟨mul_mem (pow_mem (natCast_mem E p) m) hx, hm' m le_rfl⟩
          exact ⟨C ⟨_, hmem⟩, m, by simp [A.w159822]⟩
      | zero => exact ⟨0, 0, by simp [A.w159822]⟩
      | one => exact ⟨1, 0, by simp [A.w159822]⟩
      | add x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨C ((p : A.w144177 O E) ^ m₂) * g₁ + C ((p : A.w144177 O E) ^ m₁) * g₂, m₁ + m₂, ?_⟩
        simp only [A.w159822, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_C, map_pow, map_natCast] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
      | neg x _ hx =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        refine ⟨-g₁, m₁, ?_⟩
        simp only [A.w159822, eval₂_neg] at h₁ ⊢
        rw [← h₁]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨g₁ * g₂, m₁ + m₂, ?_⟩
        simp only [A.w159822, eval₂_mul] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
    have w107972 : ∀ w ∈ Subring.closure (insert a (E : Set w687479)), w ≠ 0 →
        ∃ k : ℤ, O.valuation w = O.valuation (p : w687479) ^ k := by
      intro w hw hw0
      obtain ⟨g, m, hg⟩ := hT w hw
      have hg0 : A.w159822 O E a g ≠ 0 := by rw [← hg]; exact mul_ne_zero (pow_ne_zero _ hpQ) hw0
      obtain ⟨k, hk⟩ := A.w605468 O hp h hE w278159 _ w903800 w859501 w376265 g hg0
      refine ⟨(k : ℤ) - m, ?_⟩
      have h5 := congrArg O.valuation hg
      rw [O.valuation.map_mul, O.valuation.map_pow, hk] at h5
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← h5, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    have w737560 : A.w180574 O p (Subfield.closure (insert a (E : Set w687479))) := by
      intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      have w333658 : z ≠ 0 := by rintro rfl; exact hx0 (div_zero y)
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_div z)
      obtain ⟨k₁, hk₁⟩ := w107972 y hy hy0
      obtain ⟨k₂, hk₂⟩ := w107972 z hz w333658
      exact ⟨k₁ - k₂, by rw [map_div₀, hk₁, hk₂, zpow_sub₀ hp0]⟩
    have hle : E ≤ Subfield.closure (insert a (E : Set w687479)) :=
      fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    exact w132949.2 w737560 hle (Subfield.subset_closure (Set.mem_insert a _))

end
end w955610

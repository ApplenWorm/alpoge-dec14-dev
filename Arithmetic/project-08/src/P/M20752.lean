module
public import P.M37975

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve

open Classical in
private lemma w815731 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (w955988 W p T).c₄ =
      -48 * W.a₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) := by
  simp only [w955988, w605643, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, h₁, h₂, h₃]
  ring_nf

open Classical in
private lemma w462583 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (w955988 W p T).c₆ = -864 * W.a₆ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * (k • T).xRep 0 ^ 3 + 6 * W.a₄ * (k • T).xRep 0 + 4 * W.a₆) := by
  simp only [w955988, w413811, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, h₁, h₂, h₃]
  ring_nf

private noncomputable def w061006 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -27 else -27 * X

private noncomputable def w019559 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -54 * X else -54

private lemma w868213 (K : Type) [Field K] (j₀ : ℤ) :
    (w529820 K j₀).a₁ = 0 ∧ (w529820 K j₀).a₂ = 0 ∧
      (w529820 K j₀).a₃ = 0 ∧
      (w529820 K j₀).a₄ = HahnSeries.ofPowerSeries ℤ K (w061006 K j₀) ∧
      (w529820 K j₀).a₆ = HahnSeries.ofPowerSeries ℤ K (w019559 K j₀) := by
  unfold w529820 w362772 w061006 w019559
  split_ifs <;> simp [HahnSeries.ofPowerSeries_X, map_ofNat]

private lemma w171559 (K : Type) [Field K] (j₀ : ℤ) :
    (w362772 j₀ (0 : K)).a₁ = 0 ∧ (w362772 j₀ (0 : K)).a₂ = 0 ∧
      (w362772 j₀ (0 : K)).a₃ = 0 ∧
      (w362772 j₀ (0 : K)).a₄ = constantCoeff (w061006 K j₀) ∧
      (w362772 j₀ (0 : K)).a₆ = constantCoeff (w019559 K j₀) := by
  unfold w362772 w061006 w019559
  split_ifs <;> simp [map_ofNat]

open Classical in
private lemma w044969 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (w529820 K j₀).toAffine.Point) (T₀ : (w362772 j₀ (0 : K)).toAffine.Point)
    (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k : ℕ, 0 < k → k < p → (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (w160204 : ∀ k : ℕ, 0 < k → k < p → constantCoeff (xs k) = (k • T₀).xRep 0) (C A : K⟦X⟧)
    (hC : (w955988 (w529820 K j₀) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (w955988 (w529820 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A) :
    constantCoeff C = (w955988 (w362772 j₀ (0 : K)) p T₀).c₄ ∧
      constantCoeff A = (w955988 (w362772 j₀ (0 : K)) p T₀).c₆ := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := w868213 K j₀
  obtain ⟨g₁, g₂, g₃, g₄, w614427⟩ := w171559 K j₀
  have hC' : C = -48 * w061006 K j₀ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + 2 * w061006 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + 2 * HahnSeries.ofPowerSeries ℤ K (w061006 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (6 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 2 +
          2 * HahnSeries.ofPowerSeries ℤ K (w061006 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hC, w815731 _ p T h₁ h₂ h₃, h₄, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hA' : A = -864 * w019559 K j₀ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * xs k ^ 3 + 6 * w061006 K j₀ * xs k + 4 * w019559 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 +
        6 * HahnSeries.ofPowerSeries ℤ K (w061006 K j₀) * (k • T).xRep 0 +
        4 * HahnSeries.ofPowerSeries ℤ K (w019559 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (10 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 3 +
          6 * HahnSeries.ofPowerSeries ℤ K (w061006 K j₀) * HahnSeries.ofPowerSeries ℤ K (xs k) +
          4 * HahnSeries.ofPowerSeries ℤ K (w019559 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hA, w462583 _ p T h₁ h₂ h₃, h₄, h₆, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hs₀ : ∀ f : K → K, ∑ k ∈ Finset.Ico 1 p, f (constantCoeff (xs k)) =
      ∑ k ∈ Finset.Ico 1 p, f ((k • T₀).xRep 0) := fun f =>
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [w160204 k hk₁ hk₂]
  refine ⟨?_, ?_⟩
  · rw [hC', w815731 _ p T₀ g₁ g₂ g₃, g₄]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 6 * x ^ 2 + 2 * constantCoeff (w061006 K j₀)]
  · rw [hA', w462583 _ p T₀ g₁ g₂ g₃, g₄, w614427]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 10 * x ^ 3 + 6 * constantCoeff (w061006 K j₀) * x +
      4 * constantCoeff (w019559 K j₀)]

private lemma w422127 {K : Type} [Field K] {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : K}
    (hp : p.Prime) (h : w036597 p j₀ a b l θ) : l % p ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hdvd two_ne_zero
  have w313712 : (p : ℤ) ∣ 1 := by
    rcases h.1 with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact (dvd_add_right hsq).mp h
    · exact (dvd_add_right (dvd_add hsq hdvd)).mp h
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using w313712)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
theorem w191016 : w377023 := by
  intro w733223 w489801 w343312 K _ _ p j₀ a b l θ T x₁ w777010 hp w729210 w691869 hT hx₁ w250994 w836948
  obtain ⟨T₀, hT₀, hmul⟩ := w733223 K j₀ p T x₁ hp w729210 hT hx₁
  choose! xs hxs w160204 using hmul
  have h1 : xs 1 = x₁ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs 1 one_pos hp.one_lt, one_nsmul, hx₁]
  have hk := w422127 hp w691869
  have hk₀ : 0 < l % p := Nat.pos_of_ne_zero hk
  have hkp : l % p < p := Nat.mod_lt l hp.pos
  have w180663 : l • T = (l % p) • T := by
    have := (mod_addOrderOf_nsmul T l).symm
    rwa [hT] at this
  have w855952 : l • T₀ = (l % p) • T₀ := by
    have := (mod_addOrderOf_nsmul T₀ l).symm
    rwa [hT₀] at this
  have hxl : xs (l % p) = w777010 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs _ hk₀ hkp, ← w180663, w250994]
  have w737795 : (l • T₀).xRep 0 = w551388 j₀ θ (T₀.xRep 0) := by
    rw [w855952, ← w160204 _ hk₀ hkp, hxl, w836948, ← h1, w160204 1 one_pos hp.one_lt, one_nsmul]
  obtain ⟨θ', w425588⟩ := w489801 K p j₀ a b l θ T₀ hp w729210 w691869 hT₀ w737795
  obtain ⟨C, A, hC, hA, h1728, h0⟩ := w343312 K p j₀ a b l θ T x₁ w777010 hp w729210 w691869 hT hx₁ w250994 w836948
    fun k hk hkp => ⟨xs k, hxs k hk hkp⟩
  obtain ⟨w772902, w970366⟩ := w044969 j₀ p T T₀ xs hxs w160204 C A hC hA
  refine ⟨C, A, θ', hC, hA, ?_⟩
  rcases w425588 with ⟨hj, w308950, hc₄, w857313⟩ | ⟨hj, w308950, hc₄, w857313⟩
  · exact Or.inl ⟨hj, w308950, w772902.trans hc₄, w970366.trans w857313, h1728 hj⟩
  · exact Or.inr ⟨hj, w308950, w772902.trans hc₄, w970366.trans w857313, h0 hj⟩

end w387988

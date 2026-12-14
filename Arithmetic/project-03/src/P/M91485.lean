module
public import P.M52388
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

public section

noncomputable section

namespace w439130.w611278.w681870.w292688.w613191

open IsDedekindDomain NumberField
open scoped WithZero

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

theorem w696981 {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  · rw [← WithZero.exp_log h0] at ha ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
    rw [WithZero.exp_le_exp]
    omega

theorem w165170 (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (S : Subring K)
    (hc : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ S) (hS : ∀ i, u i ∈ S)
    (P : MvPolynomial (Fin g) L) (hP : ∀ d, w.valuation L (P.coeff d) ≤ 1) :
    MvPolynomial.aeval u P ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ => Subring.mul_mem _ (hc _ (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hS i) _)

theorem w571680 (hloc : w441746)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) {δ l : ℕ} (hl : l.Prime)
    (w815067 : w.valuation L (l : L) < 1) (hu : AlgebraicIndependent L u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K)
    (hδ : Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ)
    {π : L} (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (C : Type) [CommRing C] [IsDedekindDomain C] [Algebra C K] [IsFractionRing C K]
    (hconst : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ (algebraMap C K).range)
    (w721131 : ∀ i, u i ∈ (algebraMap C K).range)
    (hprim : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ (algebraMap C K).range)
    (w026012 : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1)
    (D : Derivation L K K) (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K))
    {x : K} (hx : x ∈ (algebraMap C K).range) :
    (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D x ∈ (algebraMap C K).range := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, mul_zero]; exact zero_mem _
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  have w452736 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have w760032 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ fun v => ?_
  set O := (v.valuation K).valuationSubring
  have w869306 : ∀ z, z ∈ O ↔ v.valuation K z ≤ 1 := fun z => Iff.rfl
  have w469434 : ∀ z ∈ (algebraMap C K).range, z ∈ O := by
    rintro _ ⟨c, rfl⟩; exact v.valuation_le_one c
  have hunit : ∀ z ∈ (algebraMap C K).range, z⁻¹ ∈ (algebraMap C K).range → z ≠ 0 →
      v.valuation K z = 1 := by
    intro z hz hz' w333658
    refine le_antisymm (w469434 z hz) ?_
    have h1 := w469434 _ hz'
    rw [w869306, map_inv₀] at h1
    have w961853 : v.valuation K z ≠ 0 := (Valuation.ne_zero_iff _).mpr w333658
    calc (1 : ℤᵐ⁰) = v.valuation K z * (v.valuation K z)⁻¹ := (mul_inv_cancel₀ w961853).symm
      _ ≤ v.valuation K z * 1 := mul_le_mul_right h1 _
      _ = v.valuation K z := mul_one _
  have w737661 : v.valuation K (algebraMap L K π) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr w452736)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v.valuation K (algebraMap L K π) = WithZero.exp n :=
    ⟨_, (WithZero.exp_log w737661).symm⟩
  have w143865 : n < 0 := by
    have h := w026012 v
    rw [hn, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact h
  have w764786 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [map_zero, zero_le', iff_true]; exact zero_mem _
    obtain ⟨k, e, he, rfl⟩ := w055689 w hπ hc
    have he0 : e ≠ 0 := by rintro rfl; rw [map_zero] at he; exact zero_ne_one he
    have w806057 : v.valuation K (algebraMap L K e) = 1 := by
      refine hunit _ (hconst e he.le) ?_ ((map_ne_zero _).mpr he0)
      rw [← map_inv₀]; exact hconst _ (by rw [map_inv₀, he, inv_one])
    rw [w869306, map_mul, map_zpow₀, map_mul, map_zpow₀, w806057, mul_one, map_mul, map_zpow₀, he, mul_one, hπ, hn,
      ← WithZero.exp_zsmul, ← WithZero.exp_zsmul, WithZero.exp_le_one_iff, WithZero.exp_le_one_iff,
      smul_eq_mul, smul_eq_mul]
    constructor <;> intro h <;> nlinarith
  have hG : w481207 w u O := by
    intro P
    rcases eq_or_ne P 0 with rfl | hP
    · rw [map_zero]; exact ⟨fun _ d => by simp, fun _ => O.zero_mem⟩
    obtain ⟨c, P₀, hc, rfl, hP₀, hP₁⟩ := w986708 w P hP
    have w634209 : P₀ ≠ 0 := by
      rintro rfl; obtain ⟨d, hd⟩ := hP₁
      simp at hd
    have h1 : v.valuation K (MvPolynomial.aeval u P₀) = 1 := by
      refine hunit _ (w165170 w u _ hconst w721131 P₀ hP₀) (hprim P₀ hP₀ hP₁) ?_
      intro h; exact w634209 (hinj (by rw [h, map_zero]))
    rw [map_mul, MvPolynomial.aeval_C, w869306, map_mul, h1, mul_one, ← w869306, w764786]
    constructor
    · intro h d
      rw [MvPolynomial.coeff_C_mul, map_mul]
      calc w.valuation L c * w.valuation L (P₀.coeff d) ≤ 1 * 1 := mul_le_mul' h (hP₀ d)
        _ = 1 := one_mul 1
    · intro h
      obtain ⟨d, hd⟩ := hP₁
      have := h d
      rwa [MvPolynomial.coeff_C_mul, map_mul, hd, mul_one] at this
  have hrank : ∀ z ∈ O, z⁻¹ ∉ O → ∃ k : ℕ, z ^ k * (algebraMap L K π)⁻¹ ∈ O := by
    intro z hz hz'
    rw [w869306] at hz
    rw [w869306, map_inv₀] at hz'
    have hlt : v.valuation K z < 1 := by
      refine lt_of_le_of_ne hz fun h => hz' ?_
      rw [h, inv_one]
    refine ⟨n.natAbs, ?_⟩
    rw [w869306, map_mul, map_pow, map_inv₀, hn]
    have hle : v.valuation K z ^ n.natAbs ≤ WithZero.exp (-1 : ℤ) ^ n.natAbs :=
      pow_le_pow_left₀ zero_le' (w696981 hlt) _
    calc v.valuation K z ^ n.natAbs * (WithZero.exp n)⁻¹
        ≤ WithZero.exp (-1 : ℤ) ^ n.natAbs * (WithZero.exp n)⁻¹ := mul_le_mul_left hle _
      _ = 1 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add, nsmul_eq_mul]
        rw [← WithZero.exp_zero]
        congr 1
        omega
  have w924802 : (l : K) ∈ O := by
    rw [← map_natCast (algebraMap L K), w764786]; exact w815067.le
  have key := w010675 hloc u w π O hl w815067 hu hfin hδ hG w764786 w452736 w760032 hrank D hD x hx0
  have hle : (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) ≤
      2 * padicValNat l δ.factorial + 2 := by split_ifs <;> omega
  have e : (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D x =
      x * ((l : K) ^ (2 * padicValNat l δ.factorial + 2 -
        (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2)) *
        ((l : K) ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x))) := by
    rw [← mul_assoc ((l : K) ^ _), ← pow_add, Nat.sub_add_cancel hle]
    field_simp
  change _ ∈ O
  rw [e]
  exact mul_mem (w469434 x hx) (mul_mem (pow_mem w924802 _) key)

end w439130.w611278.w681870.w292688.w613191
